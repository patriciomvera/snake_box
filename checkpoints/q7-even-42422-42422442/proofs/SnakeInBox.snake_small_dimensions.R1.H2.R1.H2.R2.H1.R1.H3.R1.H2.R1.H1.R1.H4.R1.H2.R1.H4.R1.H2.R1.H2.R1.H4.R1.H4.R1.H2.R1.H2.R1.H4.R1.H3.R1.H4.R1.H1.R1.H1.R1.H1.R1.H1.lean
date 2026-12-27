import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s30283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 6124985642184786214924) (lf 57349)) (node (lf 90673421184014633310388236) (lf 1008901984982138926) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 1144026463994478620) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 9372080996614564446262) (lf 15638257831) (lf 15638257831))) (node (node (lf 1122313) (lf 3473751) (lf 7231952420594004721684) (lf 1122313)) (node (lf 11216124835161333661712) (lf 1135019267223158860) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762974726248130400632900) (lf 9372080983420424912926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194347) (lf 1130481580922486792) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946329093) (lf 100066497314832) (lf 9002893914660080746552) (lf 1946329093)) (node (lf 105015777091751) (lf 14362001424) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687700) (lf 131955623329876) (lf 123159866687700) (lf 123159866687700)) (node (lf 16443416757) (lf 16845553686) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966579351) (lf 810734798842003486) (lf 14966579351) (lf 14966579351)) (node (lf 16980091053) (lf 1008893184392282140) (lf 16980091053) (lf 16980091053)) (node (lf 15101305049) (lf 819750794525327406) (lf 15101305049) (lf 15101305049)) (node (lf 8523800687) (lf 7969624018563054534664) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1204363) (lf 3457327) (lf 6789194529629104635916) (lf 1204363)) (node (lf 8707709976289488486540) (lf 1144013269854871604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 100066161770526) (lf 1663115) (lf 1663115)) (node (lf 16175145189) (lf 9298122889031309770816) (lf 16175145189) (lf 16175145189))) (node (node (lf 42333143932939) (lf 3539297) (lf 9076770943156391444500) (lf 42333143932939)) (node (lf 16308953267) (lf 1080981571400237142) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 11677532206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1974385) (lf 1098963530357309448) (lf 1974385) (lf 1974385))) (node (node (lf 5838725143) (lf 131954482479120) (lf 9076689904751377694788) (lf 5838725143)) (node (lf 3825655861) (lf 810743593928343568) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 7895990184446622285868) (lf 1827019) (lf 1827019)) (node (lf 17114783975) (lf 882796796832153638) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 1144003926154002462) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 17046683676) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 8265096203806836424750) (lf 1876163) (lf 1876163)) (node (lf 8389533761) (lf 6493929528659879837704) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 6493920524759159963662) (lf 9463472261)) (node (lf 97318524510375) (lf 918841539252813888) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062970472097464516) (lf 9371720695450234617886) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 1135024762163740744) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81604190059559036492267526) (lf 3482023) (lf 118757322850326) (lf 81604190059559036492267526)) (node (lf 101716973740181) (lf 1144052852273938499) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215052822) (lf 139650057355316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1085498367919587504) (lf 972854491231772684) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825393685) (lf 98966985670684) (lf 134153707094086) (lf 3825393685)) (node (lf 1564861) (lf 954863182198259728) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 918828887084433452) (lf 6241820701) (lf 6241820701)) (node (lf 16577667257) (lf 891820488761327684) (lf 16577667257) (lf 16577667257))) (node (node (lf 56628540203047) (lf 16107044899) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 1080959575597105180) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 9371810779537410097204) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 101164197019656) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3375433) (lf 118756785979406) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 116561319460936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770662473870) (lf 9371810767442782191646) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127590573) (lf 9371909876321398472788) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175837705) (lf 3391869) (lf 134151425392676) (lf 26939175837705)) (node (lf 1499191) (lf 10603446288) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 139650862661696) (lf 1777753) (lf 1777753)) (node (lf 68727329300533) (lf 1130534357884059662) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 221203) (lf 117660831105052) (lf 221203) (lf 221203)) (node (lf 1548349) (lf 1080976068271767568) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 9371900847131911159852) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 15570264168) (lf 2056435) (lf 2056435))) (node (node (lf 11745468587) (lf 954857689941966892) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 918839882200645660) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8855401024664405458996) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 127552476479496) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 90119) (lf 3309861) (lf 7969660049559096819724) (lf 90119)) (node (lf 97318390292645) (lf 1144009973803499566) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 1135023662652096540) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1080969471201968192) (lf 16577781959) (lf 16577781959))) (node (node (lf 9195012228) (lf 3277145) (lf 8707691946493453205524) (lf 9195012228)) (node (lf 132504104607917) (lf 1144026463994478659) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726248130400518164) (lf 105564659515436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192058031) (lf 747682759421771784) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 105557613084688) (lf 9002902921859335503928) (lf 46732801187861)) (node (lf 100617327796375) (lf 17046683664) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 131955757547606) (lf 778323) (lf 778323)) (node (lf 9298262528114529304756) (lf 1107970730551590934) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15101075615) (lf 864777994370547742) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 11543085084) (lf 4362592287) (lf 4362592287)) (node (lf 942181) (lf 864786790799114286) (lf 942181) (lf 942181)) (node (lf 1148555360443678942) (lf 7969633025762309292040) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597587) (lf 3244337) (lf 7969822179145682452492) (lf 1597587)) (node (lf 26941189349415) (lf 918841538581725238) (lf 26941189349415) (lf 26941189349415)) (node (lf 59929625468997) (lf 116558836432926) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742795) (lf 9371954901322555981888) (lf 7315742795) (lf 7315742795))) (node (node (lf 42334217805837) (lf 3178857) (lf 6789194535126662774806) (lf 42334217805837)) (node (lf 31339638579237) (lf 1080987066810892384) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834291348) (lf 131953073193006) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856913457) (lf 698139315498287116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447049751) (lf 139648916504592) (lf 130855037943876) (lf 47832447049751)) (node (lf 12416639157) (lf 1135002771930857488) (lf 12416639157) (lf 12416639157)) (node (lf 2056403) (lf 7527082324569524437036) (lf 2056403) (lf 2056403)) (node (lf 16577781943) (lf 972868789379727398) (lf 16577781943) (lf 16577781943))) (node (node (lf 29140078338053) (lf 11678277678) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325167) (lf 864785690750451740) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 8855446057362144362542) (lf 1892547) (lf 1892547)) (node (lf 1729451534465105984) (lf 7969669054559328321544) (lf 1729451534465105984) (lf 1729451534465105984)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 6789077437138304417806) (lf 10000375941)) (node (lf 97318524477583) (lf 1080969474624847936) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 810734799177547806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 7896161338824648720460) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961448981879698046982) (lf 3309941) (lf 135249997512726) (lf 9961448981879698046982)) (node (lf 103916265447573) (lf 94560953008144) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 117659958689846) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506990739632) (lf 1130533258238197772) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 5973155863) (lf 107214597963804) (lf 127557845188696) (lf 5973155863)) (node (lf 2056381) (lf 105557948629008) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 1135001672419442732) (lf 15101305045) (lf 15101305045)) (node (lf 15638143161) (lf 1130522266879852612) (lf 15638143161) (lf 15638143161))) (node (node (lf 100617059360903) (lf 17046986878) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 98960878764060) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1080962874132201524) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 9002839845076273135624) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 6789077440436839301140) (lf 4765048839)) (node (lf 26941189365777) (lf 131954482479176) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430150867) (lf 1080950779504295966) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 9372081013107238862932) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225005488064806920) (lf 3539325) (lf 107763280150566) (lf 1225005488064806920)) (node (lf 31339772698647) (lf 864777994168942608) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 15033172040) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724904574675183108148) (lf 828747553519894548) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478020865789331144716) (lf 131948912074780) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389140541) (lf 1080980466318344208) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 9371954890327439704108) (lf 17114603743) (lf 17114603743)) (node (lf 8389566557) (lf 15973179502) (lf 8389566557) (lf 8389566557))) (node (node (lf 15772016811) (lf 1008913530458210348) (lf 15772016811) (lf 15772016811)) (node (lf 1026932878448541828) (lf 1135012667535654940) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986815079) (lf 9372026952319524274228) (lf 7986815079) (lf 7986815079)) (node (lf 3375389) (lf 135249057988616) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 9076464693983683182604) (lf 1138821)) (node (lf 130304007577765) (lf 954862087988478004) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745161) (lf 1144031961552699420) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 8855355995265201438784) (lf 1908841) (lf 1908841))) (node (node (lf 1122438) (lf 3473755) (lf 8560172037099036901396) (lf 1122438)) (node (lf 131954281685166) (lf 1008922877850550356) (lf 131954281685166) (lf 131954281685166)) (node (lf 117112149942421) (lf 117659287601196) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114718443) (lf 1130512367248523272) (lf 17114718443) (lf 17114718443))) (node (node (lf 116560313360530) (lf 112163272884240) (lf 130854232637496) (lf 116560313360530)) (node (lf 7010591510958326464662) (lf 864785690750451728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679963) (lf 138553498501216) (lf 679963) (lf 679963)) (node (lf 13798732086116386390102) (lf 882795697320525860) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 15033958558) (lf 954852741804097566) (lf 15033958558) (lf 15033958558)) (node (lf 8523341879) (lf 12885426204) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 954858784151896110) (lf 942183) (lf 942183)) (node (lf 9408965512754617893054) (lf 6493920521460625080328) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 108861046964236) (lf 1409359877)) (node (lf 25841409253391) (lf 963870381587324982) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124496039062568972) (lf 138549069316126) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726059) (lf 954875276826345544) (lf 15906726059) (lf 15906726059))) (node (node (lf 94567463469188) (lf 3342697) (lf 7969822184643240591382) (lf 94567463469188)) (node (lf 31339638464533) (lf 1144037461594194016) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 105565196386356) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584194609) (lf 747682759690207244) (lf 7584194609) (lf 7584194609))) (node (node (lf 118208171532423) (lf 86865915133980) (lf 8707836088069808390212) (lf 118208171532423)) (node (lf 516157) (lf 98960878764048) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 8855247897879028072492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 882802294390292528) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517413499013) (lf 1335368) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 963864884028997660) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 819754093060210740) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 91268592222216) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 9076473702282449567758) (lf 13221666949)) (node (lf 96218744414351) (lf 1135012667535679552) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966907023) (lf 7896026205547059920926) (lf 14966907023) (lf 14966907023)) (node (lf 130307900154029) (lf 9371900864724097204300) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911367) (lf 3228023) (lf 96768029491236) (lf 96217938911367)) (node (lf 103915996881045) (lf 105557411463184) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 139650191573046) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662515) (lf 698140415144149006) (lf 16443662515) (lf 16443662515))) (node (node (lf 5973155849) (lf 4832387100) (lf 135254426697816) (lf 5973155849)) (node (lf 2056383) (lf 1144019866924613648) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 8265060173910305767468) (lf 16980353237) (lf 16980353237)) (node (lf 1108019664322756792) (lf 16845946950) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1035923583015338118) (lf 878297596391964716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 1080962874132037660) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 7896125296833490157620) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 8560172030501967134728) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3539277) (lf 9002686729286012026900) (lf 13355786375)) (node (lf 62125695688721) (lf 139651063988296) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134419) (lf 8855355976573503766558) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 9372081014206750490710) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10134659219) (lf 3244417) (lf 7969822198936891752496) (lf 10134659219)) (node (lf 65424633159703) (lf 1144001175226662928) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 116561923440716) (lf 6510288981) (lf 6510288981)) (node (lf 16443662517) (lf 16845537300) (lf 16443662517) (lf 16443662517))) (node (node (lf 85837127663780156267462668) (lf 138551552344092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 1135039055815114768) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 810743595270570030) (lf 14967038111) (lf 14967038111)) (node (lf 114852565098911132447113276) (lf 16510050422) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 24741897609229) (lf 1144008874291871788) (lf 24741897609229) (lf 24741897609229)) (node (lf 47833655336967) (lf 131948912115740) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449927751) (lf 963870381587365942) (lf 7449927751) (lf 7449927751)) (node (lf 3490077) (lf 9002983960264349253640) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 7969669056758351577100) (lf 1138823)) (node (lf 130304812884109) (lf 1135006073083625524) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679563) (lf 1144052852273938460) (lf 1679563) (lf 1679563)) (node (lf 1621353597059760200) (lf 8855392024062220468288) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13624254603) (lf 3375457) (lf 127553281785876) (lf 13624254603)) (node (lf 12282405043) (lf 1144030864524427348) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771093) (lf 139649520484396) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 16845438984) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 117653516083216) (lf 9002983986652628320312) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1008900880973791248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 139654889193596) (lf 1810635) (lf 1810635)) (node (lf 13798732086115580952630) (lf 16845668388) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 319523) (lf 1080953531370700830) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 14362001436) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1144009971320029230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8523751521) (lf 7969660047360073564168) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 134149814779916) (lf 4630618117)) (node (lf 91276186993368266130636814) (lf 1135007172595253302) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 112713566560397) (lf 7527046288075924013086) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 1080980466318344264) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891447050372) (lf 3244399) (lf 7969876227838769135638) (lf 918828891447050372)) (node (lf 93089501971846011145191444) (lf 1135039060579942512) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 117659824472116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107185) (lf 882790748511567884) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870386419851410) (lf 94562496643100) (lf 118760544075846) (lf 963870386419851410)) (node (lf 516147) (lf 1135006070465789968) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 9371765739143089799212) (lf 8389402717) (lf 8389402717)) (node (lf 16577896665) (lf 882806692436803640) (lf 16577896665) (lf 16577896665))) (node (node (lf 1026919682631049378) (lf 15033172003) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953559225) (lf 1144008871808172060) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 7527136372163099492404) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7305703361494888349704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 96766553096206) (lf 1006706695)) (node (lf 7010555477762724118670) (lf 112155286896707) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122059348295822) (lf 864777994706092062) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104396091597) (lf 9298239989218691383372) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 783713206178758790) (lf 3342711) (lf 118758262374436) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 123151744991248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 117660629778496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 891797947900542990) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056277933637640) (lf 116559171977244) (lf 135255500439656) (lf 1261056277933637640)) (node (lf 1400987) (lf 138546787188752) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 7896161321232462676012) (lf 6510338135) (lf 6510338135)) (node (lf 1024123) (lf 14496784472) (lf 1024123) (lf 1024123))) (node (node (lf 3154485291) (lf 864785690951942188) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 954863182198259740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 8265096207105371308084) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 7969885227341442498568) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 7969786154746709934100) (lf 11208417415)) (node (lf 62126769446929) (lf 963882476215304259) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327403610181) (lf 8855401012569777553438) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503521126143666995246) (lf 9372081028500401651824) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161436819) (lf 1335312) (lf 9002983982254581809200) (lf 14161436819)) (node (lf 93696104703966975552176150) (lf 12214255632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509781) (lf 138552156323916) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980549845) (lf 747682760361295894) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551960982613777399830) (lf 10940039198) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 774706000279355420) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 8855247898978539700270) (lf 1843297) (lf 1843297)) (node (lf 1139548161054572732) (lf 5460866824533992112136) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 59926672416781) (lf 864786790463569966) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503909063) (lf 963882476215304220) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 8855401025763917086774) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 78074720927756) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 6493920523659648335884) (lf 90117)) (node (lf 90673421238059478307651596) (lf 1080959579020197934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 963886874261880860) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 918839882200711232) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140924421) (lf 3490135) (lf 101165002326036) (lf 1140924421)) (node (lf 106114751783085) (lf 1135019264605519939) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762089264516544363790356) (lf 95669054717996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192090799) (lf 698139315229851656) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3557007381) (lf 100060054863888) (lf 108863999754296) (lf 3557007381)) (node (lf 101717107859607) (lf 15033171984) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 138552693194836) (lf 761939) (lf 761939)) (node (lf 139104664461525) (lf 1044920335768289302) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12819095695) (lf 819744752982736926) (lf 12819095695) (lf 12819095695)) (node (lf 1564735) (lf 1080950779503951900) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 7896026214343152943150) (lf 123709958095064) (lf 123709958095064)) (node (lf 69826975227999) (lf 6124958618387998687240) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1335435) (lf 3506479) (lf 96766418878476) (lf 1335435)) (node (lf 8707709974640019669132) (lf 864791188510081078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 105563719991326) (lf 1679437) (lf 1679437)) (node (lf 131957033582820) (lf 9371909865326282195008) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 24740957921293) (lf 3162467) (lf 8707908119275567382548) (lf 24740957921293)) (node (lf 16308920467) (lf 1135024764781297750) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 112161863598126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 1130537656016338952) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175943) (lf 138549404860432) (lf 118760409858116) (lf 3691175943)) (node (lf 4362543159) (lf 864786790262095888) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 8264925065921484406828) (lf 2056415) (lf 2056415)) (node (lf 17114783959) (lf 891803996086911014) (lf 17114783959) (lf 17114783959))) (node (node (lf 1400995) (lf 1144001175226966046) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 783720896249823260) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 9371900848231422787630) (lf 1876131) (lf 1876131)) (node (lf 8389402689) (lf 6789077433839769534472) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 6789068429939049660430) (lf 10000343173)) (node (lf 97318524510351) (lf 954868679756505152) (lf 97318524510351) (lf 97318524510351)) (node (lf 990904631520952460) (lf 783713201413275678) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016824881924623630630956) (lf 1144031961552699464) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9961448974183116652550) (lf 3178869) (lf 127553416003606) (lf 9961448974183116652550)) (node (lf 134702591025331) (lf 1144052856904466556) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038389123694614) (lf 105565330604086) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367919587504) (lf 972862741059141644) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972877333) (lf 98960543219740) (lf 135253218738246) (lf 5972877333)) (node (lf 1548467) (lf 1080963973643681808) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 954857684640268332) (lf 8389369933) (lf 8389369933)) (node (lf 16443580633) (lf 1130512371275055172) (lf 16443580633) (lf 16443580633))) (node (node (lf 10846928735012479320070) (lf 16107462768) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 581699) (lf 1135002771930857500) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 918833285130944564) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 7969822176946659196936) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3408201) (lf 127552879132686) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 117653516124227) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 918821190503039006) (lf 1728595) (lf 1728595)) (node (lf 130307497500845) (lf 9371954912317672259668) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035244958226898321416) (lf 3416479) (lf 135250937036836) (lf 10035244958226898321416)) (node (lf 31339772796967) (lf 774706000279355408) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 13690830920) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329169461) (lf 698140415546802196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302683) (lf 123156241842204) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 1135019264605519888) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 8855401020266358947884) (lf 8523603999) (lf 8523603999)) (node (lf 2056427) (lf 16846225512) (lf 2056427) (lf 2056427))) (node (node (lf 11611234443) (lf 954857684640227372) (lf 11611234443) (lf 11611234443)) (node (lf 125908377182341) (lf 954868679756480540) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 9371909858729212428340) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408153) (lf 129751499767816) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 8559955859918876213260) (lf 548871)) (node (lf 97318390292621) (lf 819754099167117364) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745221) (lf 1144030862041055260) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 1144019866924679232) (lf 16577781927) (lf 16577781927))) (node (node (lf 9195012228) (lf 3359067) (lf 8781478922788425629716) (lf 9195012228)) (node (lf 105564995961004) (lf 1144026468625399884) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311307530437) (lf 11543314476) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114734831) (lf 828747552714588168) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136283269) (lf 107215269134352) (lf 118759604551736) (lf 117110136283269)) (node (lf 135801968418967) (lf 783720896249823248) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 138552827412566) (lf 778315) (lf 778315)) (node (lf 2023543) (lf 747687708499165220) (lf 2023543) (lf 2023543))) (node (node (lf 1573022) (lf 86866250981406) (lf 1573022) (lf 1573022)) (node (lf 8523358271) (lf 11677319196) (lf 8523358271) (lf 8523358271)) (node (lf 827459) (lf 7896071250339426730030) (lf 827459) (lf 827459)) (node (lf 1148555360443678910) (lf 8707502788712033533960) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 8707691942095406694412) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 954863187500105782) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 117658348077086) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960523) (lf 9298239982621621616704) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 9002803823975835500566) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 1080987068958376032) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 138550143057966) (lf 1761367) (lf 1761367)) (node (lf 7584210993) (lf 666609718919331852) (lf 7584210993) (lf 7584210993))) (node (node (lf 100615985488019) (lf 139646432993296) (lf 134153572876356) (lf 100615985488019)) (node (lf 12953526455) (lf 1144009971319816208) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 7822230229749414133804) (lf 1728667) (lf 1728667)) (node (lf 16577650871) (lf 1044926383417786406) (lf 16577650871) (lf 16577650871))) (node (node (lf 10773132750418740527108) (lf 12080930868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325151) (lf 94562832187420) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 9298239972726016966702) (lf 1892515) (lf 1892515)) (node (lf 1729451533659799616) (lf 8707538817509052563464) (lf 1729451533659799616) (lf 1729451533659799616)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 82472901722126) (lf 11074117765)) (node (lf 131403519221927) (lf 1080969471201927232) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097415308) (lf 9297969747952281223198) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873069) (lf 8265096220299510841420) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938911371) (lf 3342709) (lf 8707836062781040951318) (lf 96217938911371)) (node (lf 101716973625493) (lf 95660598853648) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 123157516910646) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 1071941932861472780) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825377289) (lf 105564055535644) (lf 129756868477016) (lf 3825377289)) (node (lf 1564851) (lf 918839882200645648) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 1144008871808401452) (lf 15101305037) (lf 15101305037)) (node (lf 135256306680024) (lf 1130533261996294212) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 127005875364007) (lf 17046683715) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 918833285130780700) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1135006070465953844) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 82473304375316) (lf 9597689991)) (node (lf 62125695688749) (lf 138546787188803) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309199059) (lf 1134993975838048286) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 9371954913417183887446) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1225005488064790536) (lf 3359103) (lf 127554489745446) (lf 1225005488064790536)) (node (lf 65424767508519) (lf 86866250678288) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 16107044936) (lf 6510288983) (lf 6510288983)) (node (lf 13724936101521842143284) (lf 882790749048438804) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10478164980977407000588) (lf 131954482479132) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074925) (lf 1135023662652096528) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 9372026947921477763116) (lf 15101321375) (lf 15101321375)) (node (lf 8389566525) (lf 16846274670) (lf 8389566525) (lf 8389566525))) (node (node (lf 8633859947400709554314) (lf 1135001675037114412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276495052932) (lf 1144019866924613660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 9372080995515052818484) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 8560262102494514708488) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 6493929530858903093260) (lf 1204357)) (node (lf 103915728511117) (lf 954862082686738484) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101460469257547055112) (lf 1144037459110920220) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13282160193960349040712) (lf 9298077853035035983936) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1122436) (lf 3490139) (lf 8781532965983954173972) (lf 1122436)) (node (lf 131954281685164) (lf 1080980466318344259) (lf 131954281685164) (lf 131954281685164)) (node (lf 121510599237781) (lf 123156845821996) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773485231) (lf 9127026696) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087049461892) (lf 116559171977232) (lf 134152767569976) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 94562832187408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 139653010145376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086116386390070) (lf 891802896575283236) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 15033958558) (lf 954849988058832926) (lf 15033958558) (lf 15033958558)) (node (lf 4228243487) (lf 589852) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 963865983540854830) (lf 843843) (lf 843843)) (node (lf 8523849841) (lf 6789068426640514777096) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 118756651761676) (lf 2483101701)) (node (lf 61026049810471) (lf 1008906383028650038) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285601153036) (lf 139648580960286) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943787) (lf 963882476215304264) (lf 16040943787) (lf 16040943787))) (node (node (lf 112159649513604) (lf 3195245) (lf 8707691947592964833302) (lf 112159649513604)) (node (lf 64325255864357) (lf 1144037463741677664) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 12080185396) (lf 65426781003799) (lf 65426781003799)) (node (lf 7584161841) (lf 792718755963994124) (lf 7584161841) (lf 7584161841))) (node (node (lf 118209782210711) (lf 1335324) (lf 8781623064364780814404) (lf 118209782210711)) (node (lf 499763) (lf 918833285130780688) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 9297969755648862617644) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 11812429872) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229502117) (lf 1597512) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 1008900880973791260) (lf 12953575609) (lf 12953575609)) (node (lf 1990851) (lf 7527091336166825705524) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 7969741112153366380552) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 6493992582353198022670) (lf 13221798021)) (node (lf 131403384971407) (lf 1144019869408149568) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040648847) (lf 8855256897381701435422) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091621) (lf 8265105227498765598796) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480967) (lf 3252619) (lf 101166076067876) (lf 10671480967)) (node (lf 134702322458773) (lf 4832067600) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 12885491776) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 738675560569667598) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261038683465875464) (lf 13086818332) (lf 129757942218856) (lf 1261038683465875464)) (node (lf 1466539) (lf 112155286896656) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 8855355984270085161004) (lf 16980353229) (lf 16980353229)) (node (lf 135255501242552) (lf 1130522267014070342) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1035927981061849222) (lf 810742501865848876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 1135006070465789980) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 8265060178308352278580) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 8707745983091911983112) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 90169885884436) (lf 10134610055)) (node (lf 35737416605713) (lf 954875282128011340) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309182611) (lf 9298077834343338311710) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 9298240000213807661152) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 4496523280) (lf 107763951239216) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 11543085072) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 117661435084876) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 972862741596012564) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302559) (lf 139648916504604) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 1144046255204073488) (lf 8389107757) (lf 8389107757)) (node (lf 2089183) (lf 7527082325669036064814) (lf 2089183) (lf 2089183)) (node (lf 139104664527069) (lf 16846340214) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 59926403964965) (lf 1144008871808360492) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736542807803314182) (lf 138546787188764) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 1135007169977581622) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 9076770936559321677832) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 8707538819708075819020) (lf 1204359)) (node (lf 6936768500368374268044) (lf 1135006070465912884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 94568603549726) (lf 15772262603) (lf 15772262603)) (node (lf 1621357445551800392) (lf 9298113881832055013440) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 11476787339) (lf 3408225) (lf 129752305074196) (lf 11476787339)) (node (lf 12148170899) (lf 1144030862041055299) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 98967723868206) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040911023) (lf 1130522262853320712) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080563219) (lf 117660831105040) (lf 108864805060676) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 1080958476085461008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 6715398563727063498796) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 1062939682415673380) (lf 17114783987) (lf 17114783987))) (node (node (lf 352291) (lf 1080971123556745246) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 15033171996) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 7896125293534955274286) (lf 1892581) (lf 1892581)) (node (lf 8523751489) (lf 8707529810309797806088) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 135249326424076) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 1144014371850010678) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629957) (lf 7895981169550786134046) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 1135023662652096584) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112161729912964) (lf 3285391) (lf 9076680872263355498518) (lf 112161729912964)) (node (lf 93091568025198314593337380) (lf 1144046257687216240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 123157382692916) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192074417) (lf 891797947766325260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963870385950048390) (lf 107213926793244) (lf 127556637229126) (lf 963870385950048390)) (node (lf 516139) (lf 1144013269854748688) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 864785691287486508) (lf 6510321693) (lf 6510321693)) (node (lf 16577896633) (lf 12349300792) (lf 16577896633) (lf 16577896633))) (node (node (lf 1026915284114751620) (lf 15033720928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559217) (lf 864786790262095900) (lf 12953559217) (lf 12953559217)) (node (lf 7315726437) (lf 7822284277342989189172) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 96766150443016) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 7969786151448175050766) (lf 1543577607)) (node (lf 8781505959783715651750) (lf 112163272884296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855441318030) (lf 7822284265248361283614) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104396091565) (lf 9372026965513663807564) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9346855575561) (lf 3449251) (lf 127554355527716) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 131948911755280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 123158187999296) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 10403037198) (lf 2007157) (lf 2007157))) (node (node (lf 1261056277933621256) (lf 116553870237724) (lf 130857722298476) (lf 1261056277933621256)) (node (lf 2056363) (lf 139646433034256) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 8265096202707324796972) (lf 8523620447) (lf 8523620447)) (node (lf 1040507) (lf 16846094424) (lf 1040507) (lf 1040507))) (node (node (lf 3020251147) (lf 107213927022636) (lf 3020251147) (lf 3020251147)) (node (lf 97926681115941660810297348) (lf 963870381587218460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 8855392017465150701620) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 8560181037701221892104) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 8781442893991406600212) (lf 13355901063)) (node (lf 11216124835161333678124) (lf 963882483530252364) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48933972254741) (lf 9371909846634584522782) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503584177088541573166) (lf 2056219) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1220629) (lf 94562496643088) (lf 107764488110136) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 12885426192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 139651667968076) (lf 14564384981) (lf 14564384981)) (node (lf 16980549813) (lf 828747553654112278) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960982613777399822) (lf 774708756708950046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980123837) (lf 864777994168942620) (lf 16980123837) (lf 16980123837)) (node (lf 6510338137) (lf 9297969756748374245422) (lf 6510338137) (lf 6510338137)) (node (lf 1139548160517701820) (lf 5534653800828964536328) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 59926403915789) (lf 918829992434565166) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 1008918473160097820) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 9371909859828724056118) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 7969633027961332547596) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 6789068428839538032652) (lf 286725)) (node (lf 90673421238057828838834188) (lf 1135002774548742190) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745223) (lf 1008922871206674460) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 954868679756546112) (lf 16040911047) (lf 16040911047))) (node (node (lf 4899086345) (lf 3539287) (lf 7969822183543728963604) (lf 4899086345)) (node (lf 132503030849709) (lf 1135019269370642508) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632852) (lf 98967589650476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735783) (lf 1130484879457419272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704491029) (lf 107214597963792) (lf 7969885253729721565240) (lf 5704491029)) (node (lf 135802102669479) (lf 16107044880) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 139652204838996) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 1071941933532561430) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14966579343) (lf 819741998096760862) (lf 14966579343) (lf 14966579343)) (node (lf 4362592311) (lf 1134993975837704220) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 9297978763947629002798) (lf 843877) (lf 843877)) (node (lf 69826975227967) (lf 6493893499862860808200) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1597579) (lf 3178801) (lf 7969786150348663422988) (lf 1597579)) (node (lf 8707709976289488437388) (lf 918834390481076278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 10603790366) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 8855446067257749012544) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 3195235) (lf 90170020102166) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 1135024762163740739) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 116559910174766) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946225) (lf 1107970729612066824) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838921751) (lf 138546787147792) (lf 127556503011396) (lf 5838921751)) (node (lf 4362543157) (lf 95662343831568) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 9371729710346070769708) (lf 1826971) (lf 1826971)) (node (lf 17114783927) (lf 11141341222) (lf 17114783927) (lf 17114783927))) (node (node (lf 1466531) (lf 11544059948) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 810742494416699420) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 8855401021365870575662) (lf 1925351) (lf 1925351)) (node (lf 7584096321) (lf 7305586267904576503816) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 6124994650483552600078) (lf 11074084997)) (node (lf 131403519221931) (lf 963875879145463872) (lf 131403519221931) (lf 131403519221931)) (node (lf 1062962225558880396) (lf 7895990176750040891422) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016382146554406048989228) (lf 1144046255204073544) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961448981879765196810) (lf 3195253) (lf 129752439291926) (lf 9961448981879765196810)) (node (lf 99517816152213) (lf 86863432089616) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 12214403126) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990128) (lf 1044920335097200652) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3825393673) (lf 100066497314844) (lf 8560262136579375169606) (lf 3825393673)) (node (lf 1548459) (lf 1135007169977434128) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 963864884029227052) (lf 6241755165) (lf 6241755165)) (node (lf 16443580601) (lf 13154607172) (lf 16443580601) (lf 16443580601))) (node (node (lf 10847144907794593103878) (lf 16912769148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614467) (lf 1144009971319816220) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 954862082686779444) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 8707691939896383438856) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3424585) (lf 129751902421006) (lf 2617434119)) (node (lf 1450033) (lf 117660831105096) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 954849988058873886) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 9298239993616737894484) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1224988445433233416) (lf 3441021) (lf 8707836070477622345764) (lf 1224988445433233416)) (node (lf 31339772796951) (lf 810734797835190288) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603593) (lf 14227767368) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724936101522781798484) (lf 738675560972320788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269907) (lf 123158389325852) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 1144026463994478608) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 9371909854331165917228) (lf 15101321431) (lf 15101321431)) (node (lf 2072701) (lf 15838961772) (lf 2072701) (lf 2072701))) (node (node (lf 15772000427) (lf 963864884029186092) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276964839618) (lf 963875879145439260) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 8855446060660679245876) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 130851011411976) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 8707529812508821061644) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 864790088998453300) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166948361) (lf 1008923970718318620) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 7822338327135587500096) (lf 15503777959) (lf 15503777959))) (node (node (lf 9195012228) (lf 3391835) (lf 107762072190996) (lf 9195012228)) (node (lf 131953275027628) (lf 963886874261880899) (lf 131953275027628) (lf 131953275027628)) (node (lf 134704738771155) (lf 112161729380396) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735727) (lf 882790748243132424) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 98966046916740) (lf 13086818320) (lf 127555697705016) (lf 98966046916740)) (node (lf 105015642742935) (lf 810742494416699408) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007711) (lf 139652339056726) (lf 1007711) (lf 1007711)) (node (lf 69826975162423) (lf 792723704772952100) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1835166) (lf 918823944785068062) (lf 1835166) (lf 1835166)) (node (lf 4228309039) (lf 12080021532) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 9298023799943902789678) (lf 827427) (lf 827427)) (node (lf 1148555360443547838) (lf 9002650693891923230728) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1089541) (lf 3391797) (lf 107761535320076) (lf 1089541)) (node (lf 61026184060967) (lf 954863182198366262) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601153092) (lf 123155906297886) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960235) (lf 9372026958916594040896) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 3260777) (lf 7305739397988488773654) (lf 112711552835723)) (node (lf 29140480991253) (lf 1135030262339436640) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 139649654702126) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194665) (lf 698140415009931276) (lf 7584194665) (lf 7584194665))) (node (node (lf 118208171532435) (lf 139651063988240) (lf 135253084520516) (lf 118208171532435)) (node (lf 12953526453) (lf 819754091852234768) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 7896017206044386557996) (lf 2056395) (lf 2056395)) (node (lf 140204310421687) (lf 1071947981182058534) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10773348923200854310916) (lf 12886237248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 918828887084204060) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 9372026949020989390894) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 90169080578056) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 7969669057857863204878) (lf 13221601413)) (node (lf 131404458762415) (lf 1080971125838446656) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040681671) (lf 819741998432305182) (lf 16040681671) (lf 16040681671)) (node (lf 139104127639757) (lf 8855392030659290234956) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671480971) (lf 3162487) (lf 8707908120375079010326) (lf 10671480971)) (node (lf 134702591025317) (lf 98959536390160) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 131953610063926) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 1098963530625744908) (lf 16577896691) (lf 16577896691))) (node (node (lf 5972860937) (lf 105557613084700) (lf 130856380121176) (lf 5972860937)) (node (lf 1564843) (lf 954868679756480528) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 7822338316140471222316) (lf 16980386013) (lf 16980386013)) (node (lf 135256306679992) (lf 1071964473856475204) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 819750800901554310) (lf 17047249022) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663171) (lf 963869282075574300) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1144013269854912564) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 107761266884616) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3440973) (lf 7969669061156398088212) (lf 10134560903)) (node (lf 35737416622097) (lf 138551552344136) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916691) (lf 1144001175227007006) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 9298239994716249522262) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1543675923) (lf 3383707) (lf 129753513033766) (lf 1543675923)) (node (lf 65424767508503) (lf 918821190502694928) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 16912449608) (lf 5973401673) (lf 5973401673)) (node (lf 16980549875) (lf 891797948303196180) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478164998020038606868) (lf 138549404860444) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 1144030862041055248) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 9372080991117006307372) (lf 1827031) (lf 1827031)) (node (lf 8389500989) (lf 16375832692) (lf 8389500989) (lf 8389500989))) (node (node (lf 1417261) (lf 1135001672419401772) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 112155286896668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 7527136373262611120182) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 8707836055084459556872) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 6789077436038792790028) (lf 1335429)) (node (lf 130304007577741) (lf 963869282075697204) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101532535098123517960) (lf 1135039055815114780) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1621357445551800420) (lf 9371864829330008408128) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1006739467) (lf 3539291) (lf 108861583835156) (lf 1006739467)) (node (lf 1466419) (lf 1080980471888609364) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 131952938975276) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040943791) (lf 10402988040) (lf 16040943791) (lf 16040943791))) (node (node (lf 954862087049461892) (lf 116553870237712) (lf 8707836081472738623544) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 918828887084204048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 138554572243056) (lf 1827037) (lf 1827037)) (node (lf 13798732086116386258998) (lf 1130512369127571492) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1835200) (lf 963857187447791646) (lf 1835200) (lf 1835200)) (node (lf 8523341871) (lf 13690830876) (lf 8523341871) (lf 8523341871)) (node (lf 843811) (lf 1080959575597318190) (lf 843811) (lf 843811)) (node (lf 8523849825) (lf 7305577260705321746440) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 129751768203276) (lf 4630585349)) (node (lf 61027123585063) (lf 1080963973643788342) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249124504285601103884) (lf 6420241643651337650206) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9224444023324234301610) (lf 1135019264605519944) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3244397) (lf 7305793441184017317910) (lf 918828891447050372)) (node (lf 64325255864341) (lf 1135039058432458864) (lf 64325255864341) (lf 64325255864341)) (node (lf 65427317907479) (lf 112162266251316) (lf 65427317907479) (lf 65427317907479)) (node (lf 13577312605488510992432) (lf 792710508485935116) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 819742003734659206) (lf 548892) (lf 9002983993249698086980) (lf 819742003734659206)) (node (lf 499755) (lf 954862082686615568) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 9371756731943835041836) (lf 6510321749) (lf 6510321749)) (node (lf 9372058511608756486326) (lf 16845766704) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125905692565637) (lf 13691805772) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575601) (lf 1080958476085461020) (lf 12953575601) (lf 12953575601)) (node (lf 1990819) (lf 7896026217641687826484) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 8707610875103090622472) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 90169483231246) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 1144019866924638272) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845455) (lf 9297978755151535980574) (lf 16040845455) (lf 16040845455)) (node (lf 132507057823949) (lf 8855401037858544992332) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222791) (lf 3277175) (lf 107763145932836) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 112155286536208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 112163071557696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 747682759824424974) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056275651919880) (lf 112155286855708) (lf 130857453863016) (lf 1261056275651919880)) (node (lf 1466523) (lf 116553870278672) (lf 1466523) (lf 1466523)) (node (lf 1135030266232471756) (lf 9298077842039919706156) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 134155989614776) (lf 1071965573368102982) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 8486322024707295297670) (lf 819749701120606252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734143692805) (lf 1144013269854748700) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 8855355988668131672116) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 9002893888271801679880) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 6789194534027151147028) (lf 11208351879)) (node (lf 62126769446957) (lf 954875276826345539) (lf 62126769446957) (lf 62126769446957)) (node (lf 8929188018558074372242) (lf 9371864810638310735902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 9372026976508780085344) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 13086457872) (lf 118759067680816) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 11677319184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 123158993305676) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 1071941933398343700) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551816850382935736334) (lf 139646432993308) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107741) (lf 1144052852273938448) (lf 8389107741) (lf 8389107741)) (node (lf 1826975) (lf 7896017207143898185774) (lf 1826975) (lf 1826975)) (node (lf 1139548161054703836) (lf 1098997064119549979) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 26941055082509) (lf 810743601377476654) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 139646433034268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 7896125297933001785398) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 8707908112678497615880) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 6789140486433576091660) (lf 1335431)) (node (lf 8707709976289488486564) (lf 1135014320561684532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 95668115193886) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551784008) (lf 9371900858127027437632) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 134150351650836) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 1144030866671910996) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 100067235512366) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718383) (lf 1130533257969762312) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691175955) (lf 123156241842192) (lf 7969885260326791331908) (lf 3691175955)) (node (lf 1515577) (lf 1135001672419213328) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 7527055302971760164908) (lf 1810587) (lf 1810587)) (node (lf 16577880279) (lf 1071946881670430756) (lf 16577880279) (lf 16577880279))) (node (node (lf 417827) (lf 1134996726899245086) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 16107044892) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 9298077843139431333934) (lf 1925349) (lf 1925349)) (node (lf 8523620417) (lf 8781316786604770230280) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 8707836057283482812428) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 105557948653632) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 8855211861385427648542) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 1144030862041055304) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3342703) (lf 108861718052886) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1144046259834699888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 131953475846196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856689) (lf 10403020812) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870386419851398) (lf 95668450738204) (lf 129755660517446) (lf 963870386419851398)) (node (lf 417835) (lf 864791188308672528) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 7527136367765052981292) (lf 6241820749) (lf 6241820749)) (node (lf 16577798361) (lf 16845832248) (lf 16577798361) (lf 16577798361))) (node (node (lf 1026919682161262724) (lf 15033172035) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953526449) (lf 963865983540641820) (lf 12953526449) (lf 12953526449)) (node (lf 7852597349) (lf 7896071253637961613364) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 7969786148149640167432) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 9076590795872761413646) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 116559171977288) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130856783528078) (lf 8855301933377975222302) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057627309) (lf 9372081008709192351820) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175854093) (lf 3187075) (lf 129753378816036) (lf 26939175854093)) (node (lf 9002857884217955877012) (lf 138546786828304) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 131954281152576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329415253) (lf 16845488142) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 237595) (lf 116561319460892) (lf 134156257230956) (lf 237595)) (node (lf 2056347) (lf 954875276826345488) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 8855392013067104190508) (lf 6510338079) (lf 6510338079)) (node (lf 2072827) (lf 15570108443) (lf 2072827) (lf 2072827))) (node (node (lf 3154468875) (lf 918828892922937388) (lf 3154468875) (lf 3154468875)) (node (lf 97926681115943859833552900) (lf 1135007169977434140) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 9298113875234985246772) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 8707754990291166740488) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 9002803822876323872788) (lf 13356032135)) (node (lf 11216124826914795126800) (lf 1080976068271767619) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 64327403610133) (lf 9298239963929923944478) (lf 64327403610133) (lf 64327403610133)) (node (lf 13503584177088541540398) (lf 698134917183275016) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1946329107) (lf 107213926793232) (lf 7969876246530466807864) (lf 1946329107)) (node (lf 93696104730988573316399126) (lf 13690830864) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272279) (lf 117661971955796) (lf 15101272279) (lf 15101272279)) (node (lf 16443547861) (lf 882790749182656534) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546511) (lf 783715955963707422) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 918821190502694940) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 9371756733043346669614) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9335178535360133824700) (lf 6789032397843495747592) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 90671650296583557193433100) (lf 954858789453594670) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 1080976068271767580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 9371954895824997842998) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 5534689831825006821388) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 81373255860236) (lf 548869)) (node (lf 90673421238059478307602444) (lf 1135002771931029550) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166964745) (lf 1080980466318344220) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 963875879145504832) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205138888510980100) (lf 3211609) (lf 8560117993903508357140) (lf 9740205138888510980100)) (node (lf 132504104607919) (lf 1144026466477916236) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974708232082422267924) (lf 100067101294636) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194343) (lf 738675560167014408) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704687637) (lf 105564055535632) (lf 8707755016679445807160) (lf 5704687637)) (node (lf 135802102669463) (lf 16912449552) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007709) (lf 123159664394326) (lf 1007709) (lf 1007709)) (node (lf 139104664330421) (lf 1098963531296833558) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140077751713934) (lf 864780749256523806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 1144001175226662940) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 9371765740242601426990) (lf 876645) (lf 876645)) (node (lf 115457101795695841518534718) (lf 78074452492296) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3211569) (lf 101164465455116) (lf 1335443)) (node (lf 1433647) (lf 918834384642531382) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 112160789856286) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 9298167925027583557696) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217707533) (lf 3342691) (lf 91269531746326) (lf 42334217707533)) (node (lf 1482805) (lf 1144031961552699459) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 123156980039726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211049) (lf 698136016963354636) (lf 7584211049) (lf 7584211049))) (node (node (lf 30238650327059) (lf 138551552344080) (lf 129755526299716) (lf 30238650327059)) (node (lf 106115288719541) (lf 918829986595848208) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 810742495758942252) (lf 1728715) (lf 1728715)) (node (lf 16577781975) (lf 16845684774) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351717) (lf 13087637548) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 819749693805658140) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 9371909855430677545006) (lf 1990887) (lf 1990887)) (node (lf 1729451534465237088) (lf 82472499068936) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 6493929531958414721038) (lf 13221568645)) (node (lf 105015240155303) (lf 1008911880586788928) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472097464460) (lf 7084360459103108497438) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091627) (lf 1144052852273938504) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961448981879765196806) (lf 3277173) (lf 130851950936086) (lf 9961448981879765196806)) (node (lf 134702322573477) (lf 229392) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881991) (lf 112162400469046) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124957360) (lf 1062934733606715404) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5972877321) (lf 100060054863900) (lf 8707836089169320017990) (lf 5972877321)) (node (lf 1548443) (lf 1144014369366392848) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 1080958476085690412) (lf 8389369885) (lf 8389369885)) (node (lf 16443449529) (lf 16845930564) (lf 16443449529) (lf 16443449529))) (node (node (lf 10847144912192639614982) (lf 16913031292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 680003) (lf 864790088797028380) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 963869282075738164) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 8781478916191355863048) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3457353) (lf 6493929535256949604372) (lf 4764917767)) (node (lf 35737416622125) (lf 131948912115779) (lf 35737416622125) (lf 35737416622125)) (node (lf 7718232147) (lf 963857187447832606) (lf 7718232147) (lf 7718232147)) (node (lf 9298240007368016167116) (lf 9372026969911710318676) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1225005488064806924) (lf 3506557) (lf 9002983975657512042532) (lf 1225005488064806924)) (node (lf 34638441930775) (lf 819741997224149008) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973401685) (lf 14362001480) (lf 5973401685) (lf 5973401685)) (node (lf 13724936101522781667380) (lf 747682760227078164) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1269899) (lf 131952334995484) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 1008922871206674448) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 8855446056262632734764) (lf 1843423) (lf 1843423)) (node (lf 8389566573) (lf 16846258284) (lf 8389566573) (lf 8389566573))) (node (node (lf 11745452171) (lf 1008900885470511148) (lf 11745452171) (lf 11745452171)) (node (lf 954875284410613892) (lf 1080969471201902620) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449944167) (lf 9298239976024551850036) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 134149546344456) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 8781316788803793485836) (lf 1106053)) (node (lf 97318390243469) (lf 918833290969448500) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 1080981565829988380) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 7896125303430559924288) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9195012228) (lf 3440987) (lf 7969876226739257507860) (lf 9195012228)) (node (lf 1080969475564880044) (lf 963886881576763476) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311307530389) (lf 116559775957036) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194287) (lf 1130511267736879112) (lf 16175194287) (lf 16175194287))) (node (node (lf 116558232961156) (lf 112155286855696) (lf 129754720993336) (lf 116558232961156)) (node (lf 135801968320663) (lf 819749693805658128) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 131956428636256) (lf 680011) (lf 680011)) (node (lf 69826975031351) (lf 828752501791981604) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15033958558) (lf 918821190502998046) (lf 15033958558) (lf 15033958558)) (node (lf 4228309023) (lf 12214255644) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 9371810776238875213870) (lf 876647) (lf 876647)) (node (lf 1148555359906676926) (lf 5534689829625983565832) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 872488965) (lf 3424565) (lf 7969876222341210996748) (lf 872488965)) (node (lf 61026184060943) (lf 954870335600754742) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249052438445024641036) (lf 131951999451166) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726091) (lf 9372081002112122585152) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3309929) (lf 101165136543766) (lf 112711552835717)) (node (lf 64324987412517) (lf 1135030264486920288) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 100067638165556) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695729) (lf 738675560435449868) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488007) (lf 89620801110044) (lf 8560262135479863541828) (lf 100615985488007)) (node (lf 105565532897460) (lf 864790088797028368) (lf 105565532897460) (lf 105565532897460)) (node (lf 1663131) (lf 8264952087519248678956) (lf 1663131) (lf 1663131)) (node (lf 135805995245751) (lf 1098969578946330662) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10773348927598900822020) (lf 589859) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362543153) (lf 954857684640038940) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 9372080992216517935150) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 7969732104954111623176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 8781325797102559870990) (lf 11074183301)) (node (lf 131403519221903) (lf 1135012670153392192) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624729743) (lf 7527091324072197799966) (lf 13624729743) (lf 13624729743)) (node (lf 139104127639725) (lf 9298113888429124780108) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222795) (lf 3211639) (lf 91270471270436) (lf 11745222795)) (node (lf 134702591025301) (lf 100059182235664) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 138550679928886) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 1107970729880502284) (lf 16443662547) (lf 16443662547))) (node (node (lf 5973155861) (lf 107215269134364) (lf 134154915053656) (lf 5973155861)) (node (lf 1564827) (lf 1135012667535654928) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 7896125292435443646508) (lf 14832804045) (lf 14832804045)) (node (lf 135256306548920) (lf 13288824902) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1035927981531652258) (lf 783720904101576748) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728707) (lf 1008905279020367900) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 7822338320538517733428) (lf 15906709733) (lf 15906709733)) (node (lf 3211535) (lf 7969876220142187741192) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 8707538824106122330132) (lf 11208302727)) (node (lf 62126769446959) (lf 139646433034307) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309215443) (lf 7896125284738862252062) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 9372026971011221946454) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 101166881374256) (lf 82814444134824463330082835)) (node (lf 30239992635415) (lf 1134993975837704208) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 17046683720) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443662549) (lf 10403086356) (lf 16443662549) (lf 16443662549))) (node (node (lf 10478164998020038606860) (lf 138546787147804) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107765) (lf 1080987063388209168) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 7084360467899201519662) (lf 17114587351) (lf 17114587351)) (node (lf 68727329366077) (lf 16846323828) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 26941055131685) (lf 1135014320024813612) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 116553870278684) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 9371810780636921724982) (lf 7986864231) (lf 7986864231)) (node (lf 3473693) (lf 8781623031379431981064) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 82472767504396) (lf 1597573)) (node (lf 130303739076749) (lf 1008905283517022260) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1144046255204073500) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 7896161332227578953792) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9597722763) (lf 3318163) (lf 118757188632596) (lf 9597722763)) (node (lf 3691421747) (lf 1135023662652096579) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 138550008840236) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718439) (lf 9127813128) (lf 17114718439) (lf 17114718439))) (node (node (lf 116560313360516) (lf 116561319460880) (lf 8781623057767711047736) (lf 116560313360516)) (node (lf 9076626847213796245654) (lf 954857684640038928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 139654083887216) (lf 1810643) (lf 1810643)) (node (lf 13798700558169410289718) (lf 11007123492) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 303139) (lf 1008895937332641822) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 14227767324) (lf 8523341855) (lf 8523341855)) (node (lf 942187) (lf 1135002771931070510) (lf 942187) (lf 942187)) (node (lf 8523849793) (lf 81372987424776) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 130851279847436) (lf 2483134469)) (node (lf 61026049777679) (lf 1080971125167358006) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 774706002158518302) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1144026463994478664) (lf 1941613) (lf 1941613))) (node (node (lf 112161729912970) (lf 3162479) (lf 107762206408726) (lf 112161729912970)) (node (lf 64324987297813) (lf 1135039055815114819) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 116560312827956) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 828747552983023628) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963857191810515078) (lf 94568939094044) (lf 9076770969544670511172) (lf 963857191810515078)) (node (lf 1007677) (lf 1080962874132037648) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 7896026213243641315372) (lf 6510321741) (lf 6510321741)) (node (lf 16577896681) (lf 1062946279485440048) (lf 16577896681) (lf 16577896681))) (node (node (lf 810742502000967812) (lf 14228414548) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115557171377) (lf 1135001672419213340) (lf 106115557171377) (lf 106115557171377)) (node (lf 8929278100447367282850) (lf 864790089333997620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 6789194527430081380360) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3211591) (lf 6789194530728616263694) (lf 1105927)) (node (lf 131404458745999) (lf 1144021520621748288) (lf 131404458745999) (lf 131404458745999)) (node (lf 130856783528134) (lf 9371765731446508404766) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507057823917) (lf 9371909871923351961676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745353871) (lf 3309943) (lf 108862657576996) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 116553869918224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 116561118134336) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 882790748645785614) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261056277933637652) (lf 112163272884252) (lf 134155988795496) (lf 1261056277933637652)) (node (lf 2056371) (lf 131948912115728) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 9371864818334892130348) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 1107994370387132486) (lf 2056315) (lf 2056315))) (node (node (lf 1400875) (lf 864785697394393132) (lf 1400875) (lf 1400875)) (node (lf 97926681115943860034904130) (lf 918834384642424860) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 7896161325630509187124) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 108860778528776) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 96766955749396) (lf 13355835527)) (node (lf 62125695672337) (lf 954875284275494988) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 7896161313535881281566) (lf 1744981) (lf 1744981)) (node (lf 13503584177088541573222) (lf 9372081019704308629600) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14161207443) (lf 86865915133968) (lf 127555160834096) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 12080021520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565960) (lf 131955086458956) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16980549861) (lf 738675561106538518) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960965571011592206) (lf 139651063988252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 10603446300) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 8264952088618760306734) (lf 17114587295) (lf 17114587295)) (node (lf 1139548161054703804) (lf 1130533264412213352) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 59926672416805) (lf 819750800632234030) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736550504384708614) (lf 954875276826345500) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 8855355989767643299894) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 9003056017858387312648) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 90169349013516) (lf 1597575)) (node (lf 8707655931444491223180) (lf 1144013272338382900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 98966650126366) (lf 1925323) (lf 1925323)) (node (lf 16175145191) (lf 8855401031261475225664) (lf 16175145191) (lf 16175145191))) (node (node (lf 1155085) (lf 3514795) (lf 8781623037976501747732) (lf 1155085)) (node (lf 12282388627) (lf 1080981565829988419) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 105564793733166) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372026984762366017710) (lf 1071941932593037320) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3691241495) (lf 131948912074768) (lf 8560181070686570725444) (lf 3691241495)) (node (lf 35737953558581) (lf 1144008871808172048) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 7822203208151649861676) (lf 1827027) (lf 1827027)) (node (lf 16577880247) (lf 792724804284579878) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 1134993975838007326) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 16912449564) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 7896161322331974303790) (lf 1990885) (lf 1990885)) (node (lf 8389533793) (lf 9002677715489687502856) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 5534689832924518449166) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 918839882200670272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 9297933719155262193694) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 1080981565829988424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603766799) (lf 3457393) (lf 7969885235038023893014) (lf 25840603766799)) (node (lf 93091568025196665124454420) (lf 1144052854756982908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511405016791359471638) (lf 138550545711156) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507124990184) (lf 16845471756) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1543675913) (lf 95662008287260) (lf 130855172161606) (lf 1543675913)) (node (lf 94905178124558540946620442) (lf 918834384642424848) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 7896071249239915102252) (lf 8389369941) (lf 8389369941)) (node (lf 16577798329) (lf 1071957876786708536) (lf 16577798329) (lf 16577798329))) (node (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 1008901980485435420) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 8855301945472603127860) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 7305739390291907379208) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 101164599672846) (lf 4764803079)) (node (lf 8781505959783715651726) (lf 116553870278723) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783495310) (lf 9298023791147809767454) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104127590605) (lf 8855401042256591503444) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175854089) (lf 3219847) (lf 130852890460196) (lf 26939175854089)) (node (lf 9002857885867424645268) (lf 139646432673808) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 138551351017536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415221) (lf 1071941932995690510) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 253979) (lf 117653516083228) (lf 9003074076237361938520) (lf 253979)) (node (lf 9224227824150015983770) (lf 1008918473160097808) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 9298113870836938735660) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 15570526312) (lf 2089211) (lf 2089211))) (node (node (lf 7181033515) (lf 918841537910636588) (lf 7181033515) (lf 7181033515)) (node (lf 125908377247941) (lf 105557948629020) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 9371900851529957670964) (lf 16443547813) (lf 16443547813)) (node (lf 3358995) (lf 118756383326216) (lf 3358995) (lf 3358995)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 9076590799171296296980) (lf 7305658333200028598407)) (node (lf 11216124835161333678096) (lf 1080976073842098252) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 64327135043605) (lf 9372026940224896368670) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735787) (lf 698136016694919176) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004465171) (lf 98960543219728) (lf 8707746009480191049784) (lf 29139004465171)) (node (lf 101717107957927) (lf 14227767312) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 123159530176596) (lf 15101272277) (lf 15101272277)) (node (lf 16443547829) (lf 10403102742) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819095703) (lf 810737553727979550) (lf 12819095703) (lf 12819095703)) (node (lf 16980091061) (lf 963857187447488540) (lf 16980091061) (lf 16980091061)) (node (lf 15101321433) (lf 7084369475098456277038) (lf 15101321433) (lf 15101321433)) (node (lf 2089087) (lf 76974940848136) (lf 2089087) (lf 2089087))) (node (node (lf 90673421238059478307651620) (lf 963865983540813870) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 1135019264605519900) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 9298239977124063477814) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 6051198665889813790732) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p30283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237440a87c3038e021c17082f1029a00b401a90a520e6435407891b70f1e04ec0c0849109a94aee3e4884110be48e295cd0d90c024acc95bd1ef256b051c85252b3a1b24ac60a890d2a55f01243c752ad878617d425683f4a557092c8f452a984960742947d28f102d4a9e007801f0bba12541f54213892e043a105c21304160d7a952c89710294a8e2908440a54316b434f529fa53a186486e85bf042a435421f80b4a53b16ec30c4007918e484c454400180f2433c03d90d70bf201cc82a800300020014003822b24fe07140b988171082217c1fa84ab095a04e418390e2a53708b40e252998782172423c83daa437434406f9055249609541289263087e10e410e845706f2159c0c844dd8796486a26dc4db0a3e137294bc46909b14a5623d83daa2eb0f248ba52938092492a948c2f124e94a3e42088b10c294a36019802f203d4a2e2fa84b707e94a260c0925ca50f225c3e343198c1201c41fe4317862e0d2c18c520b832e482a93ac19924e94a16022928380e2023a940c19905d6071c912861aa4ff066411581c5018249f640887d191a61f4293dc4cb07f949e6009800f026949de0078136a4eb17b403281c685bf1c8c392813885b70b7c1a182daa34701f48d152738ae61a2c3c451af875246ba938d2710f461e7468c52719a221e5c689526f8a3614541d2878c827b01040448019016904e609e801b027147b639291eca4db17a42de86cb0c2622a446e88cd0e2519c620c84588cdb03c4086459d8ce21674336481b9182206a935c5eb0c3149a642a9238a4cf076411e52658c5a1a7a931c097016149860539034a4bf0e84188525d81e204da92dc59b0b3a1a7a92cc7dd086221344385257814e2fea92ac8411161494e2ec9192835b065c01b81fb03594946316866ea49f025c06c4435873610d241ac8db1069493610e822503c602ca925c097016549260b380b2a48f11ac36c524590ae490e46f88c4a4830b04086523f8346078c015522380be488a91ec2eb038d48ee00e85b6a47317e4463c3c307e5201e40388bb118d48de14c835ea46b0d1c1ac821aa467014408752318342181c2db522f90961f0a916c56708b1200e04388032457237c3e2482991a620a2914c617244f0714912c84b1151209646e8824a4470f0c1f9808710aa23743e1522183c20962472c8e510ef236c43b521f81b2116290ec3c92437011c1f552198b6e1d843698530a42f01441f5521587820f62909c8dd10a948460cb81aca41f01b4045520d8ec21b3c298520b8562170401d81aea41316fc2058618a40f078404d80d8a40b1c1c3bc478f81e2043a05dc57707561e3a05bc0b7002202ea901c75f0ade1ccc3c64e7782be0e3c08f81789ceb0e7c381c75f0e361e32379c7030de616da3bdc75f073e15a43c6860306f615343bd862d23f914162b48e72886b0784141825e886310c428284349ce71d7c1cf878e9c5312f4713c7bb0ff138967398e291c4a1e4c7134e739cee39d43cb8e729cef1e6c3d08e76a403154c3bd51ff883e1d8c2b986910f1e0d3431a51fd8eba1de43bd86cd0bae16da088c1110026045a049c093001e02428fdc06d01211ece02883e68f6300343d987b0a3f31d7c38d878d0a3e1b623f2c8db0fc947de2e983e4a3eb1aa42f3861aa3e71e0467751f18b8206b28f7c1a10606074a8f6c3a50f1547ae26483fca3d3068430081d0a3cf026c12880d8a3cb1c5c2c48618a3c705f48ec813d026e0e8412180f506be0eec0c551e185420d7a8efc54f088d477614c8312a3b305f48ec80d8a3b7014424e8112a3b3008409b51d791ba22a28eac0f10275474e3af8790a3a30f240cf80530055473e2ec843b07c947362ec843b07d9472e2a78530916f22a446e88b68f6b1ed44644ee19dc23b7c29851c98bc2014c1f451c7912e2142405c17d026a008406c47b991be200a123c7b9101502760b3809c8483091c120835ea38b02940538bb4a3871814306825aa383152c8d8c41908851fd68d887f4a37f1d7c3c751bd8c16074a8ddc69d236907560d081d4a37303d409a51b781e204d28dac41908b946ce06b825ea36323b444c51af8ebe15cc34e878ea35b068430681d4a3570de41df47cb91a61f2a45ac8d3116946a62a5844291e3234c47851a78eba1dea8d2c8df109d468e30681d2a343226443dc8ed10f5467e3ed889a9033238c40c4883913e220a3ddc7bb10fd4676441889f106d466e4288897101146661bc9178a32f20bc46d87ec8f171d7c3c5400b801600042df83d90c32465642788df11552c9613c826f1649464e316866891cf078412d48bfa2d2239a3dec7bd117d464618d835304c5463e0d181a506bd45e60f082209a8f45e45ab82731a8d46361a2825aa3171ef43ec80e68fd721143edc8e30fd51efe3df87da905b238c4165189879a0f3c298518788ca12f28c2c0af0362088a8c1c63d0405460614c917ca2ff0da41b38bf2a2fb07841be835ea2f705742a3816ca2f309d413c8b12a2ef11d42984d81870e0e146c051758bba0faa451c8011097237440647c18f82212a3d7c7af11461662410c8c11041207e476881ea2e703c4015517188d2128a470c8e311c145be421916d91da1fd23fec89f0ff923ae47688eaa2d7166445488dd114545a63df87f0a2cf0574051816f22cb039c8b1c7eb11c61f528b0c41f08ad) (ReplayFast.packedGroup 6 0x436487190e10d964bac969808f219e011c02184a90bee43548398851109e11ec2e4889711be232446b88870dca4b3438852eba1b242940478043028641ca960d0d325d64a9496052ed8342468a975d0d30f6a4292972c71725fa205a970c72b062d1ed60478043028241ca033c1171f5a436c86b87b50e921cfc3a290d921c6438425686cb00ce429496990cf00d24ab442b88df109e12a404752cd8f2a13da254c02d008e4a6486a40678bea0f0c033928b10ba225c46b871705c20bc496690ce894b129428b84a88f6b435c86987b525834b0486c52cf8086022a0e9c06903a54b06047804310b3053c83947b587861cf43a190e321c21b2c047802d008e010c86a90730b920ad423f83db0f6a1ba2412c72b09b51f461e483ea8b1b4b543c882e125d6438a061c0c30fa22162248c84f11be01a497a427f838a09fc412880c830701040454117a1b63c6478b858d022e16e40c183cb0bfe4b7c86987490e8a4364870814d0b924b0483990d5203e01441f580db07fa126c24890550ada113c29852c18b86172486e931121a94ade17481c68307045c2c4858521ae017c0c190d30e921cfc86c90e3029a051c95684ad20e6429442e80f1112e235c38b82e1236e04ec2b8817d08b24aae29384d48307435c0a8818321b148f621f83ec8b170f2498644998b1616242c284b725160bb421ec85d25f21c5a0c1c117028a052c852907301e20944957901f01b610f482a90cf02fa060c09b84cd21c5094624b8499261e43520e9d2ad04a21e4208bc11703a6434c3a490d9029a051c83990a5077a48f480f80db20aa05f40c5523d80921e3c0c5819522e715240c0858283a7074c9894791833248f20e9d31721c6074c0c190ce83a7045c02f83c3087a407c955885711be213c0418151259e43620c2c2eb05d24b94871418380ba0bac97092d4822f434406f80e120aa407c04b92ed0e921cfc86c90e3022e435c1e581d3219e066402e85f70306089c0e2880f11be213c96090d5029a051c0269073214a26c48b94183a1c63c6492781850306114c3c890df0f0208b465641d38e924adc86c4117a5da1cfc87190d101be415402f811703a6433a976d0d325da4c4e96f90d6a5db4c6487190d300be045c98990cf25da217298cd0d3262f1cf496e53158c4e1912970c8171082217c21c52d1859e044233bc7810ced4a962ff83cb24f510f607080db21a210f482a521b8cba1b1221ec24923d110e602f923884a34a9442e41d3833217d4989885d112e205496a81c505c20bc4113880b2149045e0d0805f07de3c6478b90d101be038482a901f012e4c4c42b88df109e045c01680350062435483983c9256600ac21e843901e614c40c2921b249d045e30083c325c218040d08f191e2e4b3c86991ef214a07440e9813f0742094417f907306be012496882c9022d4c4e2fa88c6a6230f2c2e7930d809a10fc1f452ff8ada14c2975c4cd02754ba640788df109e4b3e0a2814b214a41cc078804925a2043a960c0350782038480f83d907b6108c23d92b320e547ae1e585fd23d54af696b90d2a5574aac86f92b98be2231a959c04901be492c82a5265809202ca2c6d0db257216342c485852566437497f90e32582433c02e92cf21a61d2486c92bd079617fc97487c90f8e210444b88d9102a0ff40e284ab044e1c443bf878121be1adc93252cf80ba0bac0e3880d11ba1f0c9758086a5834b3c96090d2a59f180495990dd259e435c98692dca61f1724870530d87963c6478b874307fa43842b684c509f6172486a91f7239e4c2e21b8530a6131c6c2db52b38b8643843a1874525654c1e02f92aca60b1b441af5303829641cc0be925ca59f4b742c292cea603021c0a88147029a00b486990a520e60b3c33652c18e924b0486c52ff8e7a1cfc95952fd90822362452c8df114a166297dc13f21494be644b88d68f6b1ed442852f791ba2332970d0d902a24b8297ac85724714b8e0a390d8a5b3008405c52b9a1b63c6497192b90bfe4b6486c92df21a61cfc87192b7219e066402e85f725d21f1c44b8815038e07140a3814d05c2089c8529073236e05fc0c0817d0f1a4154115823721a2437c35e9264a56f17fc95b52f3a1be114c82a523d8bee48f2978c30503a54bbe1e0803507b54bb61758897102a4b52975d2c725b9485e1e49216a5cf17e491152e3a1b6437495c83cb25b2436497190cf00ba4b7c86992e90f8a237c462873f0e8a438c87086cb0ece1b9423b847908fa43549739072a5d317fc1e58f191e2e021c0a3814d005a00d494690a520e643542e983eb07d20ff4234849b0872134429852e78ba6485a972c4d321494b8e96c90d90bfe4b7c970d2b721a54b7e96c92dd82a24362915c7db0fed1c660f4835e8e2b48ac42745918e32164438a52db833217dc17881c6a5b34b643a490d2a5b317fc1e583fd2593132c96b52b9a1b6435c95c92c921b54b5e0a290a4a5ab06642fc81c6a5a718048f752c9a58e4b2487185f524454b4623b849707b64352964d2bb219e4b2485292cd060a051486952cfa58e488a966c601259706840e952c98c02068418781d2a577017c96392bb010d4b1e0168035006241cc86a8497258b0f242e983eaa58705f482a52c18c024ada95fc22b03894ae695992b9219e1cfc95ed0d70bf2066486c805f21c64ab442e8855112e)) (q (ReplayFast.packedGroup 6 0x17c00085eb000643440a5907304a20064007807320aa49a480f91d7253d0946078805f0002163492e881702fa210482a88b1203e49ac12892ae811f3eb402f80010bd60f0c04783f3902e21041f9445fa1a63eb402f80010bd60f0c00190d10342117c25583f510ba215444b88dd115e235c3e1848f21c60fdc93590e10b1216fc24c871721aa4294170849500f20734124814b20aa41cc86dd2af203d123e7d6845f21a6133496b445fa1a63eb402f800321a23c6478b8067214a01e422f88410f92052c83980f124ba4a2409d83a302fa0c2482a901f0092082c95780b10926123c86d501fa03e4a348f2c0db010d0fce42f83f2919b0f2400085eb24d64a742dc923d21b9231e7d6805f102b1f24420845f90be0004003c5eb118d000e7d68001000e104422f84ab258e435c46692b3256a433c2f68147214a01ec26990e3102a053483988d905c246dc0b9817d20aa037c93f8003010d23662f68199038e205c42088b111b2479295ad25525694b1e0008411078617ac02f83f510ba215444b88dd02a2051c0a688af0f86434c852907301e20fdc87082cf2602038480f8c9b8092043222fc0011f5a001c2088c9b119a4acc0a390a524aa433c2f6845f102e2104458814d20e603c48edd2090c3243542de90e1059e476a92ac1a124a9117e00085ed03320714428845ea2e7033c015481580021f243e38841112e22c440a91f510a24bca64dcfad000e435c46680010822339c25690e3095e429418384e1027213ac2738ce922e63392466cfad2562001e7d6800121b2001c1e58c9b0e821d1c95990e321c21acc2f485bd0d96185445488dd101a233496392c907fa12ac2658717214a4b7e17082f125da433a964c60d0c0a433c86f929b83324a6a64dc00721b23eb486992c921a6001c1e58fad028a052c852907300f603c492e813b074605f482a805901be0ff482a90d304ca00042f286090c1a181418990cf21be098414c822b0d52326c192827ea5bb01ec1fe51778a960ff400d84190ace45da963c00100fa01dc867885120a94ace02e92b30342433a43fc51310fe236c44752b380ba016c86790a524ab0c0c8d148518bda214286dc0990a610b262df85e70d52185a003d0d91f5a000486b840905921d1c870800707ed0b267d690d3029643647d690d721a60514852805f000210242f5907305924abc80f928d01c2021c3e4884111621acc30d42c980be0004204849704a24354164926a8937038404343f78b7a49aa003c05f000210242f5800687b3182c97842c9806a00042df83c1115622bc46f8897109e1f1c1ec808708460384959901e830b1f2492a8616812349543e4400187ee0b24852807b0122436c0c2874921b23c5c78c800107ee0f2c2ff82c9214a01ec20690d507fa133c2b6849a8593061486d874921b20fdc0a1907305923eb4960c071259d0b260c282c921b5126e2e9849aa54b01ec95248c5891e14c224dc49b0e230534839445188a214c22e1c3cb00f6134c1fe41858b860614839804307ee4a0c2e14185830a43640a790d288bf08b49794185a1a6117c86783f721b617fc1e585c300e20ff40c284ab23d6438c2fb874321c21b2c38b88cf11be23143da92cf21aa41cc15a88d28b87434c1fb8fad0b861c4242cc49d07d51c467d690d321b64b7c1fb449b80a20fac1f4849b0e21170e03d92d688bf434c1fb85c321b2117c42c807d259d170e1fb90db00fa434c95290a50b86436c96083f688bf117c7d652c180fa4b7a22fd0db07ee01f496f90d287ef436c86b83c308be015c9638fad00da01bc85290cf0bf24b0486987490e7e1d1486c90e321c212bc17883f6a59b1aec31152c1a58e3eb496692c121b14b3622f92c71f5a01bc867806d214a0ba486b85f900ae0f0c86d873d0e86438c87084b707ef1b2c38b83f711a94b1e86b800121b6101c20190d921aa1d2490b8886a583117c0368149214922ce1d6818a90b7237c459445fa1ae000486d845f0e92216a22fd0d708be216c0004711883214c222fd0d70e2202460488fac88b7116c290845e91a7172423f86e890b7436420383ff1f5a1ed486a43f79176216c1fb47cd91ba1f3245cc8d311714afe0fc85c508564c5295ed2fb20e509fe0cc827e8e23434c00090db0806435490b8710a57719e440b88411179485e2e984a8910f1c44869483982fa04da2c6c0690b191ed6023808a8e23052c83945c38f6a3eb2254c497242d10f64768839067d09368528067a1a605147d64001a1b6019c000807b00e242947d6824d05931d2497142c1877a0a4a126c0711f5a01ec95e400180ce015c86d90d709520004036806f214a433c2fc87490e7e1d1486c90e321c212bc95686cb05e210f2000d0db00ce12a486b8f191e2e3eb42e190cf0bf21d2439f874521b2438c8709307095a1b2c42e889711ae1c5c38882e105e21e0485290df0002434435d814d20e60ef419782c105920a44126824506bd0006039905500ae037c428880d11ba1f0c04392c700024362428c199257d1b962b385828b873eb403c90a525c61d24254c09321a6435c7d692dd21a60f0c02b92c7257a01e403990cf20aa1cf43a192bb21c6438406d8791203e4ba42dc85c90b8643542c590dc822f173c31686b70cd5023e17492d480cf045c7d690db00ce0f2c2ff83fd09564b043a4873f0e8a) (ReplayFast.packedGroup 6 0x1dee3bd850482db05740b6417582be05d20bdc15f02f51dc63ac87708357065c0d541af832e06ba0b7c15d02dd05c60ae817082d305740b4416b82ba05aa1ebc3c107ad0f761e083dc82f3057c0bc417782be05da0e1c199038507160cc81c48f0f1d6c3c343f788160fda3ffc84d0ffd1fce42687f28fbb21343ee483d913e20f23f3c89f0fcd1ede42087b68f9321043e4486f918221ba433c8c110cd1f6646087d890cb236c432482f91b620ba41dc8e310751eb647187ac90d7238c435483f91da20fa077c8ed01dd20c64768830911f22ec46a400d91ba00322ccc8a70b31144e44a8512911b223c289488b9122144a41fc88b0a2520f6449851290772234289433f907e0cfa3efc83d067d1eb641d833e81df1f7c077400d8f5a00323dbc7b70019433e03192b886330f2c18c50a58ec2491a0d6c5c7035941ce3af9272a0ab01a491c501f8eba48023d9c3c90f653eb61e491ce9e330f248fb4f1780f247ba46fc07523cd1b663b086d883d7068c0f547898ebe1e223c6c75f0f1907460d081d0839f06840e741bd833e06f20dcc19f037106ee0cf81ba839b06840e643e787920f9a1f6c3c907d918d63b186348ef31d743bc47778eba1dda3bac75d0ee90a960d282a488eb0f3c23a41b7833e06da0c3c163030d1df63ae877c87d30f241f443e587920f92187c079061d236603c92d291af0e9490140bb8ebe02ea466c07d2359231e1e491c891630d4c1a6831287b311a426a422588160f6210fc21f068a089244bc51908b922263ce8de8910f1a8c30948138a260cfc409889290eb1a3c36343f7807a0fda42ec10d10b3008405848558796132418c484f8c5a199a2c5c5d90b15205e148917d052520561d091808fe31fc419f8813913e20fa000c0930001203642088168fd70e9c0c947c78086483a3c8c2ff06bd1c460cc91f5045a489a27bc419088d1346035808a87fb066411686a924510fd6912861687e7011c90743eb8c0618b42db43d9807a48248ca83f6876f1e449128618861f068418791bc838f0684182860b039d019e20c8456800706841ec40019f5a0004047840f0812104486a90d721b20f24001805700ba016c86790a50c1a49ea001cfad0002023c20790d50792104486c840921ae000c8688f191e2e019c24b80510f660fac2dc859f0b46166c2ec85dd21ba43840e384ab0992132c87190a50bd24b7c365871711aa22ec40988ad24ea185486786a300fa4aa486f41c7a2ee1402033c0671f5a0004047840f21aa0f2420890d90812435c1db84cb00f649541fe90cf0bca181486f81c7102e2104458874721c216f41edc6a70c29071e1e4807b07fa181486f81990bca071c0e282e1046e4b0c09c43b7a57a3eb2033cfad0002023c20790d50792104486c840921ae0edc24b805107d6166c03390a509964b721dbc8871f590c1e44d820b91c621d2047cfad0e22433c02e80010e22433c2f683f507960edc10584ab011e436400190d11f5a203483983f3214a133c26984d100f6438c46c82e1236e0f6c86a8307115a22bc45d889711121f1c1de817d20aa407c9578477032a15e427b43db80020f042df8035241222ac45788df112e213c3e3817d07b6415423b90da8e230fd41db808f21b24ad47d643f7878216fc94a43f5841612ac04790d91f5a000486b83c30bd6017c1fa885d112e22bc1fb814d21c241cc93592090b7243541e4805110b10c1e02880011e323c5c30c929d0b7216f486e90e1093a0fb48e6930a8417023c86c8fad00020edc3f5820b21c617a418380f10e2201ec92a91d5219e0b840cc805d038e205c42088b123b51c4610590e3011e436486b84ad19cd0c1e7d6808f0e224362105c7eb076e000c8688fad1e323c5c183880d20e603c48ea81390032003c02b807b00e605fc86b9055102a407c920820b0161203604790d9029a3eb23f5c3f32149170e3f583b087e7023c86c81471f590ede04790d925623eb2126d20d0a6203dc23a408f800643447d680011e323c5c047824d0956131c26484cb21c6429402d814521a64b7c46c90cf034201f430691a303a20bfc18082490482061c1db818a849b023c7d6824d25660934047800321a2000478c8f1707e6429403d85c321c617a48f190550e8e43842de861911522374406858d0c1a181486790df033208dc0e2448f87820f6a1f9c24d0002123c86785ed0b86438c9488817108222c41f986188b871d04126448f811e117e1e5807d08bd09367d690d3049a015c02d8059214a4c0c82a424d8002434c24790e30bd2023c12685c30c1a181486790df0d4e4a022e1c08f0b1b01ec24cc3cb07f9123e04786091f5a05142e190a488bf18341fe44398c12170a128c1990bda4ada047cfad0002435c1e185eb00be023c12884ab091e0fd21f9c5bd08bd094686b8fad00be09448528499219e16341f98fad00be04e421c885d112e22bc42a901f258510e621c8fac90ab00041fb926b21c216fc86a8495009a23321f9c0010bd60f0c17083f325a9163646390d68933435c0478251214a000c86881a1060601e48f781cd0c0e092422d425184a2438c86b808f1f5a017c1e180012516123e42e8897115e0fdc22fc74721c1094686b8741011f3eb402f800121a6117c867808f214a094426684ab21c60bac46c42519f5a017c40a90d308be433c04790a51f5a))) (q (q (ReplayFast.packedGroup 6 0xd1c1ac82210c4e1a949c08e7d1e6e3ac40e885e50c024dfc762538183f24e049c5c42b19194e060fc8e8d257703845794f37845a17cc02e92bb03893c6e11780d91d4d3b1e78d93811d8d3c6e0fa81f91e353c36786822f04563cb2786c52f0a4a14742958ed5045a3b82759c16702c603624eec34706b2088429781650a3a059c9c58f371d664e3478681fb13ba4e3c22449dd9e1a07ec0b2816713ba10ac798938f87922694015538d9d663cdc1a38359044214bc0b2851d02ce067c8e8802b08923cc421589df12ae028c488538b9eca0d1c1ac82210a5e1474223816502ce3af40fc89dd270e0f2401585a307d148be917808693bb05940b389dd13be00aa9c3d3871d794e262f59222a70f10ac7a253858f7222ac30a5383814a23f24e8c16502ce27444e7802aa70307dc757537f82ce05948e88eb9008a013c73e8ea9081e437423f8ecd0bbe052c9bf8eb682ef04840bb48418aa20dfc420537f859a06e232ac0a902dd192632486550b6d4df62b8872b026613629bdc53b2625042e085870109494de6096813100554dde2ad875b02ba14ec41d537583ce097a9b9c3c9079a11029b8c6530c8e16da37ac6f50e0a16da450c5590ab6388a3eec53b26dd0cd63ee88a0840f149c29084d88403081c19a8200a6df0dc4051816ea6db44947f084032275239629f86e30ee223949b4536b898e11629b4c46509ce12129b1c36504ce4d8a2d6c5ad0e110986391856f0f190976130834d04b94d9e3919072a6cb01dc24c536383b2080a9b0c637234d4d7e32c8440a6bb1a349ac47c18f82144a9adc56926b30ea48df53578a9a469a9aac39b04b5073e30581cea6a71b8c15e535186f6469a9a7c075039909ae13581d90c7e02a410148dba5da116a210c43911b60c4a04ec42101394d362ed81baa6770dc497f86e30fe623a499d52a18b4e4a829a5c6d308e94d261818079236d4d1e2b98e72a68b176c0dc53438e4a1e329a0c7fd10454cfe40f823ca67b07641358202a67719042a1877085770cf40f782baa6731a348f653378df61de2325c6570c9616da99ac62d0bae199a993c381264d4cce39584d8a6630a6416c532f8df24caa996c5d90fa146768ce82f6a6570e042a68778a65320d43fc53278a9a4c52992c5dd07d14c8e30381cea64301d412f531f8fe621e298ec21b2637176c0de531987f216da98bc0fb05b14c5632d91a6a627040c0b6530f88d2127a986c50b08654c2e3208c14886302a42185307824a0bda981c2af08794bee14b843c840b0abc102443187a64bfc97d8430a6034bec21752ff86d614f4054810902e14bf62fd8622a5f721bc3f752f98fb61f8a97ac7d90ff54bce2e68036a5e301140dd52eb8ba6188a974c5f90389204e2328812a5c700dc0708802a5bf16140e241d580ea075296ec03301c2200c95f52d78ad21e326f8c47f1be1238e03a88e2905710f441582bca56b178495a52a9809e4aa296ac6d105494b4e2b9878ca59b012408a52c98d66186a963c04f0bbe0b4c0de52c3809a0f9a95fc5c1006d4af62f0805307d949f6943927c830b17ac20480330b820612319c63303d54ae61d2878ca40b17042f386a9240a00da8f2c02f00b2479295bc4cb11b54ad602987d0830b061404344c7898e131429852b3846e436a165c2cb02194ac624b87b2893b014424e488b90de222a228c44f08a14a6e2f9929aa553175433ec2cb037919ee15992a88b1f19ec2c7867ca55f173490a52a98b9606ba94fc41b0c694a762ff8622a52b0a6418a52918c1a0742945c579032900de01b81f524214a2601e82b1035d223643b888ca507177c0de52818a2a136293fc5d5037548163dc9204a4fb22bc30d527b88d24bfa93ac54f09ed49ce01f85cd24e60ac44298247035d49ce23d848ea4d317840de411b8236003292ec34d0441491e2f081ba9067083c0dd444b90660bda222c4450a32112a920c5f900d208b442f523d8cba1b0a0eac2550c0e0752471c25511c523161d183148927124c46250cf8dda16da3efc399077d030e40d87de80c7018c867822f018548e614c82d4a453182c0e8522783d216da063c51f0a4e1172062c0c700120312902c8ab0c25480e292852f08b148062d28666a3ef15d40c351f58af2063a8f8c56b0b0547be2a58582a3cf106422051e3874a0d7a8edc579031947662a6877491832304372425180ca09428ebc83f0fd1473e2a58440a39b16f430c4df18b92123a626cc4d18ce047c6f84c4d824a048462651c999ce048461251bd8aea0e8c0c351ad86820c6a8d1c5d307d1435686a80c6a323011c941461d88ba106404cc0990165186e30e85850c35460e2ec84f6893b12748ba518180e223528bbc577030d459e2b485829e2b107404e4f139e263c5429850e387424642870c5cf0d6e188a86fc743094d437686c85bf007a22ac8d2848e90a3018442850db8bda071286cc5bf0c2d435e3028498a1ab49f40e150d38eaa1b343a9485f90be4152868c51f0a4e116242fc85f101b20340e248ed8496238e30381d09183145446048dd8ace19c246dc60d093123562ff84989183146422c424da312093245dc37122cd2176024885c87fb17b41fe47118bda1c421dbc5ed076d202e039880a914f01cc8ec489f86e6460a44ac05910a1224e2fd92cc91231a9495f484d832e47c2420c75d2409) (ReplayFast.packedGroup 6 0xd3c339822d2536096c40787b902ce05948e8800103ea06ac5d189d102060144777418f9e66224401b852f0a3a110c5648f691e4a017494d8811117220a42f9822d0b9e0d1c292851d02c62b8c350827f0cf209f41d6862503da063c33789dd0b052b8e2e786229593438401b48a38dda1de2404cee7027e053477c92a51e511f2e35b92ea87ef00247af40639d623cb479180631da9065e01780351d71061645181c4823700cc0178eae80133a541a3835902ce059400482cf23a2086c0c28f3302c6104420488911eb23af494680011e9e065c0fa92bf08a6435c4008edb099623ec571809500b2046c77f4185801205940b3818523a20b3e74a840f1e8906160048f33030a05940b38411081e10244488f451eb23af47b480011e9e0f2435481f5257e2014414827d045a3c940d092b700563bfc028813f1ddd061673e8e9f1d0e1aa42f385c1270a4afa048c0a91615002674a8f33112200243598b0480133ccc74a80090d4222440c2802f059e02449c4852f0a4a14742958f1325ba481402e80591eaa3c8c4718ed8812300bc448816502ce474404893891e8102460178f4f0bd6017c04842cf80123d6479980091d2a061430886c70d42224493e802f23ca021c02d8ba508a63b420c2c8910d423b0c0c283f71d5e00cc1679287115e1a8430d42cf810e016c16743f7830a0f2c0b28167033e00ac0278ea9027e0b3e5d28eac830b05940b38ebb030a17ac02f91d11d7200d4048c09121b106167578ebb00be0612112c52f0a4a115a0eac06907f9018e04a80dd00c500260ea8e951e66002475c92c901c200bc4579287010e05440a3805f00ba3ce477e8f4124aa3c82004cf33006e0d640b2834702ce474410d80091d7902ae028866c80131764004816702ca4744000400981c200bc0fa92bf25ba481440288090f72002402f87cb250e22ac055861b08461a8433583f70c5a3d520eacf3303aa4a1c45792c883ab08946a085bf059e469445582c924122b2493585ed1e760fdc75d8f551eae3c8c8f2830503aa3b621fbcebd1ed247942298eda859f00d42df83f7091e4a6423b8f3b1d06038404382cf00ba3cbc9688ee6859f0b3c741cea925a23b32167c16301c2021c0a3805f1d064d2408882cf1e0d3a0e77692551dc535360b2804f021d08966a08e7d1d1608942f485ed1d4a000c7444225807216fc0b28619044a22ac74191a50f72123c94c92f308ee3a8474382cf009e04526a0c1511d292eae3169230974b05940b184cb026d2b262f4861893bb1d0c3bc48278df21de2352c32b031509ee3008622806f00dc79941f996262eac0528d40806f00dc7b241ad9a9a04145d64037868e0d6411089dd006e3a5475e852f0a3a011c224804703f209ea01bcebd006e03840fc81ad13ba0d1c1ac82210a5e147422386a51d8e4e1c7af8f4f00a600040cb92bf1002114c76d805915911a96297851d088e00dc0fc89dd068e0d6411086a51ebe10246a046a580be03849c38f5f00a61abc0c28000806f07e40d689dd005a0d1c1ac82210a5e14741aa86a5034e065c2e3803710023a3422388270786017c97184031e8a3db402882dd1dde0adc5d28d29014203f400648278a5e147422385c7006e20040cb80e103f20d1c1ac8221104e2b260168b15159223ec9c380a100a2003407e8eee904f01644134e8d9d1a3b1e07081f9068e0d64110852f0a3a111c58a4e8da70e01442118f19092a3bbc0a68f58904f3b6c2298f4e8e2b1c5404346a5800207e41a38359044214bc0b2851d02ce4744224827ba70e32320d6c9dd005a06b4413827b03ee171c9088805116a1a9474f80471e991a9613d85c703ee189c35286451d2a011c9c34827868e0d64110852f0a3a0f4422488271d2a011400048278b8a00b40fb9211100a202445a91c7104e3b2c74f842b00862eb49bf83dc904f17141e886270d4a4e1c322427b84f6014c0238e8684f73a340228f10835b0d641a781ad04b6089c4ee802d104e3b1c13d85c72422201441488910d6209f2413c359069e06b412d89dd068e088429781650a3a059c8e88449104e22460708ebc904f013c0b3816523a2089c0b18f370d4a3af40fc827d104e216c4488eeb027e052c762cefd1e720a06181927884f73b1c7578f1d01c21a9413e882710b6224478880511dca08be0b28163029604fc7878ef7060604d20d6cec5045e06b413d8e8701c20d1c1ac82211d8e2bca048c091010d06b613d822f068e0d6411089dd1d8a4aec3528ec702ce058c0d6880510524e0414080d91cfd0a0613d834706b208844ee8ec52576189c76386a50b8e06b440288b51052190c070828101c23b1c1a38359044214941a791bf0f2e2c7a13dc34706b208844ee8ec525763b1c13d4d1d82a23b0a13dc34706b208840b381631e36320a117c34706b208844ee8ec525763b1c68e8eaf0b8e1a940168163242220144148eb31d4e08bc459827a9a3b147429789dd008e11241a3835904423b1495d86a51d8e059c0b18d1d035a201445a882911224e0406c8ed6a70308bc06e827c9a3b011c0b381631e2210ac68e822f01b23b4a95dcec70a5e147476592bb1d3e011c224938b1e994aee95d8ecaa6ff041477a4ec5868e0d64110852f02ca14740b391d108923b1479bcf4d1d9610ac0fc8c8c9d8b1474297816702ca474422489dd008a)) (q (ReplayFast.packedGroup 6 0x3d3c2c9807b00ee3bfc00681451e7500c631686b70d3e0b242db402f800e00dc017803100b6065c08d8ea9242e4aa42f9405b9eca000c01b8033006a018c02d8f1080c73d940018167042e02c201bc03700c60fbc7b280070b9e149431686b704fe199c3348423042e023c33882cf1e4a124475642cf82ce058c12a807501b1023e040808e84ff000c0318f6502ce02cc33280b081db007c91d40639eca001c00183ef00c6002400e85cf0bf6007c31685b70d6e0d5429580ed0db21bc437681bd246a19a2076c01d0b9e17ec00f862d0b6e1adc38d827e80c7017c44880870f86212c3e2800907863ccc003852f0a4a147429582cf00c601e491185850b2a17c47658ee11e0a4b8c04a87b101da05143e5406387de018c78692e8859f2244004807525ce488c2f88f2c859314941a7870284ff14bc292869f01aa11620fac4231d8d000e7998003044a001c13f86010006003c0048f650a5e14940fa825508b109fe792805d0006003c0048f65000e0b2413f85fb03ea089c7a785f910bd09fe0df802d001e09fc1678ed924823b7a167c05d01be021c3e1884b24264a6c82a8f548593003c004804d1e8a100c7a7427f86b20d3c12d8eb28007003c0038f650a5e14942ff8003037e43840c7845c83eb005400b85cf068e147431686b70d3e3ba40d5c667015e19a2001c2c904fe001c2ff800f0012012c024804d002e3d94292834f0a3a14ac0fa84a11e8a3bbc7ac82cf08f606ac00191bf1ed23dc43c08d04887f173494443fd820e041456643f795fe041456342cf9e8a3bbc0008f3b24e63d620fac00f068e0d548f592a50e920b540fa8eef00023dc477f8f3b05620bb46d842cb820605a2164c007001e0024024880884ff001c00780090092013433c827f1ddd001e0408f650596001c2c582cf1ebd08be0cf804b0055001e0038f5e80b710fc9244007859602047b28167000e00b401a80331d5a02e410b808e800f001c165805b045e215c1e58593009a3d12117c2cb000e016c1e5822f0b260134024804b1e623d34354884c845f0b2c003805b059205940b383f723a200047b48f331e4a170411743f79e42063c02e8f311dae037c0438f311e1a0fda164cf651d5a003c924405b800e016c164805700ee3ccc1fe8f248593016c00382c910af3c9402e8f3308a60ff676d80df245e2252164c05b0b7e0f440038f33031e3c34164805907ee037c04343f78f864a1c42588af21b63b32164ced51ed208be02e83fc80b7001c1e582cb0b26012402d8f331dde0fdc1e58593009601f42df8f690592179c35488ab21ba1ee411743f788a63ccc140c0df1db5016e16580070796164c0248eef000e0b2c2df805b0f8a46943dc848f00fa0f2c2c9804b0b7e08ba02dc3cb0b26012402585bf00b6021c140845305933da41648f328503016476d405b801e058c45588af234a1ee4943848f010e016c1178ee305022e941fb422f9dce08ba426c1631e223bac2e08f4d0bce185c45587b9241604fc762400785960894003802d006a3adc7b2400781023d940b38007016602c442681ed042e214c768808e909b108c42b40079eca003c42680b70846001c8d288579dca3ab2426c04b001e02040f680070f72213404740079dda215c0038f4e9ddb059c0b1805f00ba01647918ed904aa0362773c107035d3b46123884c9d8f07b405c4eb7a4923ab621f8f44859700247688073001e3b1c0178ead028a0b2c75b4ec79d8e3d3c7738f5e9dd347f4292834f0f193b9e2f584091122488a772c5bf24293b4676392029d9b3cac79682c91e41003676d8eff1d7a3c94766802f012a08ac0064ecd810e47941654ec79e66002403b807d1d8e3c941158eda9d8f0d3c004807706b201f412c889115e9018e0318f1e838f012c763400386b20d3c0e3932100051cce0298eba84270144109431b8e660c6a763c5db042e06ea761c6bd0b9e19aa75dc21126993ae63a482d8801b00343e14eb1848e4842401c359068e059c05980b700960872248c491255d164e0b28167034201f401541c38b9a00fc4019210830b06149084127843a0306297851d02ce02dc058804d088100360cc87cd109607140e180c10b26049c0064eaf8ac605ea752c60909313a862dd86169d1b49c466d4e8b9e663da494d8f249d1304a43878f089d0f01f49484e8396122c1c3cb8afa9cfb3b6c75e80db1d29084e0b282129a83058c0c54d1d8a5e149422e4b53865a0efa589c427107d2c2e0b1818c91232c2c7998b13112239f2165c1650062046c1658ea896272c2c79980e11d292c2e799800900d63b6c06e8ebc9593047c0518eac93bb0f2c22b400981260022472c10711c92746785822b1da520a65a98ad301522c4a0c7c359069e059c0b180d908a6096a01bc3ef044900260c7852f0a4a115c01b80091ebe20462e7880f8d6e4bf23e5cf1d1e7e4aa477a418f8012063c7af46258dda1b620d5c1a10355063e0c785250a56189492a87490006136446a46799eb210347a246258a4a058c0c78347069e147497681f50b060efc0c845f39a3a3ada1fbcef302a23ba213fd2a504fb04fc77f41f5869e0d548f592a50629063e0c78e948357173c1aa852b0c5a16dc3a2873f0db1063e75e8f2507ee17fc0c781f503563da20fac3f70bfe1f2c01b41ab80ba0d1c1ac816702ca474410d802f1e66) (ReplayFast.packedGroup 6 0x9943ac89bf1376343c5cd815d06ea151c8b7811903021e4c689875f1e2617043918f3901f603c48bd813b0fd21fbc00787d910de043c380923b248218dc1f586630b9e33d43aa80a50926105c2194f399a1e1e4c6898f131e713e2e7c687671f153ce64dd89bf1e820fac79c524190620e342e08f390e163d3414a843d04620bf279ccf390b8145be5cd83751a1e1e4c68985c1017645bc07d917b0fde1f6468787931a26070c05e923ba3aa03a28b7cd0f0f26344c4dd89bf1e8245ba91ac7931a2546ce1be806d011206c48d9522fa3a2336a911c2992445489e3858786a4471c9418952138a4a0d7a908c013027540968128fbd01b6416a8e8c3ad23a23442904c7250b8147468e88ee6a40b13cc0ad5203850a07848bec3a722f947468e88d10a30f139c8c3418fa4060cf411c823b017a1e040c78186a4070bcc17a81190f02061c05e823ea3f31cac0998314a3d7047c17b51d18f2e47428f2c5631ced23360e788cd039a01e426d51d5810a33a28e8c1930b2a344a8d9c04305a946361918ccaa317005c087518385360b5a8bec68f236545de32d85baa2e7170c0b4516f8d2208ba0fac0bb0cfe07d28b2cefd09ad0d3e29e834e9e6f3cdc65350e1a31247f286dc5c3059143660529164a1ab15cc8da50558762215c1b38bb29ee3196480f4f6d86ce0b227b4cca7017e30b27acc5750d1e035c8da4f57850a07841d4868d04fe14bc30588e69eab19749494f4f8ec607941af4f4d86fa06cc37f82d685df057c8b6881f05de10f277bc5631ded3d1639292d29e8306cc37f82da9e77462c3fd481d81ce1efc40e40cd81a60332792cf2507613ce68ff822e9e6f30b47708d0682f70e4c0bd4f1d81aa45ca068c0d11e393b8605f83931dc13cce0518ed11e634d8c797c81b0fdd3cb632e86be9e5715cc34591be9e5301e40e84f0b83b23c2c768418f8232063a792d16f02e90336066802a9e47027c2c94f2186a60d141ac8f069e3f0d4c1a282d69e3b032c0154f1b853a1b62424c2d705b2013c0dd47e78fce2122554caa9155616da789c29d0de247e2788c41f0c693c3e37f874c9e1b0df48be918f053a16da785d33f0fd10bbe11c82ef02e91cc642287db1da11cb6398872c9e1309cc6494efd8a4e115a297c25b1dfa097a0f5c41b083a07aa060c51d0a5e03042234f07a31e489c1af4f03809649fa77fc12509793bf603a92ca9df30a741af4ef7817e05ea77ac12902e9392e60282c91c953b1e76382dc93bb0f344ee4ef399ea0b245cd4eed804204ea775c26d194d3ba603581c29dcf1e846874ee58aee0eac8e946998d3216da396c72d0b6d3ade3208eb69dc315840bd4edf8fb60b2221dc0bf08753b6e42183b09db30e8c1af4ed783ca18d2419c04b10653b56094856102f13b462a3936e9d9b16dc76281cb06253b1e1a982229d8b1c7c39485b69d6f029c1014eb381f60a5416c4ead8d021a1c2db48c585322312754c56d08b91a2634186890b6d3a8603090d49d17159c38145f3873617ca404c5ed1d410aee1b582ba8be3106440445cb8ab217c2047c5e7011d00ce2e5803291cb0dbc47241778ac205da714c36d262520e6039883882c3017495940ef82c203ba6f8c3710ca936c62b391b49a3b159c8f745bb86fe16ea2c9c3750b2516162b98584974b152c27b4acd807a37c2407c575101d2746029924693530dec9ab43eb873e39cc1f5878c8cab151432a48bb8a8a170c32a48958a7e04141ba816c910f1c7c394864890bf15a495c485786ca09cc1d8484d8a824dba164c5450591203e1d380d7030d20268c184428f971a3405d47c5826646f23e1ce2902f11c560bd92f501d11c0e22e85190b0519e62b0812102f1199613b88ba8be70a1c8c683be8be3138c8c345c18aee0eac3c645bb8df61dda2cac68b0175164e2a3816e8b0b1a5c390878889231974110443b823e05d21fac545014a0d3e07387d30faa45b4435930d02f50bee391878885030a0422e42f98cca407a167c6910b6d0b26052816e8503493c03b845684ff0ea4346878a845f1c8498441f5875615dc05d878d0d0a4c220e2c26f04da2d5a0e1c3ab22ed065e21b843b0a61063e17d833905f1046e02492d92599023e2dd888680c7153c20c927a80b701b48ea40579e061a8c782403782ca059c1174033856e06ba018c07b174900be1fa81c48007000c0178071006100be001852f0a4a00bc018c183001100be03584588007000c74a400d807e173490840078cba02ca001cf65000e173c40782250006001c7b2852f06b214941a783cb0b260034004807704b200c422e400d8796000c2c9800d00ee063a006c00d1eca162c1e580030b26001c2ff83590a4a0d3c12c8d1d0c5a1adc018869f0cf247ac3c6400d801a00bc7a7400d80060f2c2c98037031e0f2c0018593001a017402c8ed4801b0f2c0018f330502059c0b28037005600340038f6526223d140cf80071eca4c441e580030b263ccc01a80870f8a1f0c8d2884b0066015c21192af242a274496f405780060f2c2c9819f069e0d6412c8f3302ce02e40f681c313a226a2019c1671e1600cc0fa81c2806f00340038f6526220f2c00185931e660d641a7805700ee096401b8031803a17fc1e585cf006100de1408f451d1600d491740339e163c840198715255d00360018f33005e00244488057003e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a0620c845d0d0246ca5dfc2991db12e063de8ef692cb45b40bb49638ac2139c94447fd8a8618ec3b847bd8ffa0cfa308c2d70bb621221a7c195036237f41bf896325b218446fe87bd06fe1de42a98bfb12c606c45d980a70eee18dc4208c05177e09a46098395069e2e041ce92c892c737f43de837f0eee194c0d886110ef225944b18d230d721af4424829d26e21d3428c85150c12115a691cdfd06fe3e82308c19503624ae469192af1bfa0dfc3de88410eee1de431b85330aa6392c6b38d510c224b646b44611814a06c44208d5b072a19d40828611047d0d3e05f834e9a4706c469192b91b5209dc0518dfd06fe1ef442087771b4218dc42687ef103608040d382d706964b2295ccdfd06fe1ef442087771ee218dc65392b91c970dc4051826903b2392c971cf2f04054b7e0df83129bfb37f45cd418f872a207c418818ea59b0eb40ca529186460ec26fecdfd032945c603981349bfb37f40c6839d25993cae27d91709bfb329c1bb87bd031a0e741df82651bfa0a6416b82d9034e03ec95c83710146076494881689bfb0ddc653818d073a0efc13287bd1a2205743ac83752572028c0ec8ed10fd21fbc40d81fd034e0b5c14a843d1e5637f296ec04d24c54b661cf92c8899b1cd42668571030d4ade28784bc8f7b1ef40ca524fa49e003c93152b385161b124f4c0a5200d1ef637d818d0f7a27a44b2816306ee0e743af918f256d27a63de818d13d24aca968c54f08814ace1ce816306ee1d7c8c78aaf256d2aae3f687e502a927a60c68ca70f7a4b444f480a303b206c4957816306ee0e743af918f1da21fbc05d85c11036227c55586030d9a1a4437f85b693d30e740b181b10dfe27a41bb875f231e4aca968c18d073a3cac3dec18d073a1ef4966c1b106ee4b2614683be8f7b2e6c65392b90f7a34440518269257f47547c647bd8e021ef2731c57523691ef66888ca7017a063436d87bd072a37f43e28e628f7b063465392b906e2028c13481d91da21fbc40d81fd034e3adc3f4875902ba0e741bb843d052a0b5437f86f10f794aee2b88133030d1ef605e87bd0aea47dc3c780151d5a46d467a52b98362324a6fec38d072a37f2725c371109a392a95bc6ff25671bc416752af84e209a46b352919e5e07f291ac7f324694a361cf83bea45f0e7c79552278bae174435f51d182ba1fc28d9c45d0d0e16dc32485dd0881462e0ec87f085cb0b9421e51638a52146c25050ab8fde206c1005067994e09a464947c38aee46220d8c1b103291efe2b087c2847b1efc11e505da2c603aa0add2f902b5413e2a0904ea0b7493c007924aa0af4bb423050518a820d9c827c10502d90b1e1a982c7043941163ae85c1017615dc30190e09dd73bac66d4f8387360efa0d8c32d03611c16082936883630df40d886b587360a0c1df41b183621ad4382818c8f7b005c014810e8e0b1d741be839f02c6463c2bb870510820efc37d85bb1f063c4c108829b07d6462c16d46b59a26329c0d8837d05f233d482282891a1e19d4132884119fe14f41ca8b9b014a04140b586118fd21fbc475886f0f7a1bec2dd86370d6a10cc308850b244e1d32822c37d1f430efc7c2c39d0319010e96780430036043a396c573237e1e34348872c8e0b0df438286610eed3e0e1be86fb0b76084416b4f698db608543bb47eb8cb61b0211fc0a502d506c611f81b107361faa7aac375059106c611f81b1073e0eac0c94c2d86ea45ea0d8d1d10362336a477c61f0ea506c611f83b3047e0e640d89323039e4d3c0e6807907320e746658f69185a344c08f90510f02413a0d8c23f073206c466542e388de1c743788f1a8467192c78885b6836308fc1ce922f24fa0e641c1834d069634446538f69185a344c77b85630fee1ff4477811f036208cc82291b323aa3e0a119c233045a1e1c175905e8467415c82382eb027246cc82e8f85099a054482d41b1985a047c2b1815f194e202c0d890a7215e1d641be82e305d61e1c11682331f421eb40a5876b20ce42ac1698f5489232e6c1ba85931de6027c248527d95663442917c3b5047f08fc8d7922f24fa064a944c4650f8549f693e823f03c245f49178e24a4fb08fc8d7922f047e0a14712527381ae098a92ac60b0a5d48be196922ea48f10047eb522f847e0a0c91741b180d606c2920c299062108fe8e8823f19b53ba60368ee8847f0cb411f523ba2da47927aac21d1eaa086a91ac8e90ee1001e003821a847f474466d823f245f0df41df52138a2a459628c84609e7309c4687449389260bda0d8c37d259e060c04481b105aa0d4c10d44178ada459211fc23f23a20ef466d423f9a2248bc20b823f246939ae16a8701021d398e7358c131cc6151c44a81051e713cde305807503a108fe14c81bf051209941be8ca71a1e48ec7b48c2d07261e4c689875f11ae3cdc3fd8821047e08e433981d7242639ca91dc2891a1e1e4c68985c101760c3c47181c2a46b105c91782891a224c8c0e7878b1565488e035808d0022036220bc417031945be23a85309f1b164c8b180e2859f15cc2c282cf237d2ace91a8d0e882f48bc1448d1102c62acc20b4f39a63e4da2559c29906260df47a792231e9a1ca438f8aa91566208c7624ab38f262ac2411c79315651efe3df8822882f329c20b8cca858b0b141af4417a45e105c688449390621fa220bc1630512) (ReplayFast.packedGroup 6 0x2aca6d0c2970fe21952559c37102d2400c3f7811110bb206c2a8936104050aa61de837102ba0a4c1bd88571ee246cc1ce8117077e099465d8ca71a263bcc0ec875b072a0aa242bcb9b05260dec08b8371014632ec65390671a1e076408181690fde206c10186370c7e407c67a47cb8fe205a238cc6370c7e407c6e942a986f61fa43f7843d10360aa410181fd0c6e0ab480f9351016e154408890048d1b210c42b4633874a3d1219dcda10fd9094e129863283df07bc21e423b8fd21fbc21e881b055106fe18981bf04750aa619e82a903f90a4e0c68293063a34445cd854719264dbc3ed8845022e32ec1b6833b2626336c1d892710f420e1c05d8d0f0d1a329a19dc293063a34445cd854719264dbc3f7881b0fd220c4051811719760e741de832b19961c6414b885d1a2617043e582610e16343c96c8d07113e049419d82f690bb32ec665829717361d641b6815d072210f40eb92f2852706340c88d111736151c649936f0fda21dc3f7881b22d2028c3ac811719760db40ae905704ca0a4c0818ab3050e329c0ec8eb703fa080c67a86370b2a344c1ca833f052a0abc1548d671a0e4da467f854f09ee217482c91d51f250a4e1458cdb05261e5c3e58d12a0af06540c883a31a222e6c2a38c9326de1fbc40d87e901461d6408b8cbb06da05741df8103068a415c8be8ab2a0af324c65d8ca720ce07640fe9057055210f490483951a2509fe0c6827f05122aca8bdc7932412344a810c21d1f07012c415c5d5037909fe1cc91aa832306545cd8d11022e32ec0c8834506c20d041bc83bb19261c64051827f1a1e4b6431e86991f060adc15990752042012495c427f99263b443f480a302ba1d64665811719760a5c13f8d13072210f41908103105607bc82bd02110ba41d282ac10926a53b9e2e887089dab1a3c36245f38a8e38a213fc27f0d1a49542f946fd8dfa1d52398c36d0a8204240b64491871e3b520c8c117197634446658b9b0322124466d831f070a3b9c98990550e62324a773cd110322124466d8d111dce3d5c74644919a464cfa0c8cb9b02ba045c65d8ccb052e34443ac836f03221c64653838d20ae3bac66d831f0762210c422843d0fb6075c779917b0b2603ec084809f19fe1244148865d26c6088c1f083df037912462488ee6a0af332c653838d0e3234445cd8547022e32ec14b9057031a0e741df82891c521fa441891651a261704130870b260e341a8b2c7931a1d415e08b8cbb0642332a7c2c3a725e520ae1b7882b1da13e0e05190ab1da13ce602992689057040c3f6882f05711bae094856105ee4ca40bc41918db61bac4158c931a222e6c05186990c7a343c69193430321348e1438f8290571bac38cc1171976324c6538d1119962e6c14b81d906e63b441c6875923a11bae0ca86b50db6045c7c283bf0512063437581d71976329c6888ccb17360dbc14b8321071a1d640ae810310551bd68cb82bc8dd7058c132811724fa1d7c05d85c1231e0d7c30186cd25aa03d4014801303864a0c05e86910b6e175c111809f1a224afc5cd46e78dfa16da34cc54706ea48d42c9462f844208740259282899f3ce4653434f80460054059425d8096012416a424da3ca48ac6f842458dd6162437342438d261a62120d38d242202d20d8c0d70aea462434a824d0cd618bc22e4117832a0cb41a791af022d0606007810e822f045c12e81b1069e4e041cd8b0b06fe1d7414c835f0e32463c0c686f504820914121884124820c4c95d81810256348c26785a70b36182423a91650eba4d4429884190cd5348e3c78d228deb0dfc7c144cf86fe005c37a84cd85b2013c16b4117a7020d3c1cd825d06fe06c49c58353053a133c3bc87770a2a14642a9818d01ae415c31681170d361334335538d8032003c05a538b84ba0dfc0d884cf0c221dda267c6fb04b9093640785750832118429884cf04994e26012801701614e162b1839702f11c1e1bf87070aa21df2757c3971d5d4e061a7839b04ba0dfc1438b52a6ff035c46dc68f11b54d8e2a784490a4e129a9abc7f311090116691804505a94c5e3809316a69f49e4045518da31a336a82bd05704c54d3634791b4956748245594ea39d461d9c74e5349814e03aa8ddc57701ae46ea990c385076109761a79321032606c412e829326871f2c7465321a642344299fd1af15654c861a7825d235e0a1c55953198baa174416d52eb81ae4c8212ec34f235e4bac98c819303620d3c7128f5922fa035c407868f03d2097446c8f170d82166c33753218d1e097297ad2f502e9236e46d825ca6330cb497553139e12336a266cf0f099a1d52523ca470f2e2ac204ec1e701394c460d181a104b5107e20f927a9a470b5469181baa5d74bac0ca53098e1e1e1a38cc7630e311a5634a869b0b6d4bf62d28668a5f304bc095802aa5e7035c40792af00f20962975c34f25d30ddc7c14ef98ec23be2973c04900960b6a96ccc9304ee343a957d2af04bd4ae693180b10032079c9ba92af84b2181c965528986fe4cda92bd1b3176602946a84633813618ca82cc1830082006405840db9f76416406d9022a3f3154c80f864d208946ce05192569db316541474e4b9dd2022a6fec5951a1d0d3e1a7832d032936a60df83109b431f940ab4d6988ba116c20f93189acf0e8c8fc4d5b874a4d0a691c2d50bbe0b62609d25901d5)) (q (ReplayFast.packedGroup 6 0x175416b517b97d638540528b509c2f13c42758e169d8f14ec29b853517ed014e0298ec6858f0df4163516f9efe3f8c2158fcca08b145482251698aa611028b2c29b06ae0a748b7500186e20dd48004b79814a2de24b2c965113143c629c853b173d43862d185b10cdd0b4e46382d2a1b714e429d853717fd0b4e25082d3093d0046008800f01b1433e3ed8df0a15744e48a484091fbd41e69c38f64a0cf4aac22b505d8bb20f9282cc34b06820b723fac7f502f12df605380a316f9415e3af829923c53b1e1be804d00a23b1a82ac4990b4e11d25d4c0a517513bde1348d8a9d633ac477b4f9f81be3f7a77bcc9f1f3e3222758cef71d61411628c845698472b84611826d1839400627a8d489f6f126422b4f9f84d22bea7b4c32315f13d167798fbd029641e2758ceb115e93bde139826d19053bce8788fb7029a41d225cc55909713bb600c8eec9d63099c57946ef8a2e1b62118c39302be08c2373c6ef0dcd1c662a887189d1b02a431f90ab1be12ace2c28573156619348ff4ab3956603fc1a0878c8cab02a431f86549ca70e4c33c4dd382c6374c0c34dfd80b22c0a179d16d1ced08c68b68831087a05d411882f29bcb173c8c9433d873e4b4a076c33d01da16da6e9c30b06bd32ee1d5920904c204ea185c30b197536a67bf9033029a401a697c6e302123e7a010c021003603621fac393017e0fd2076c0ed004a0362665c6610dee1dda65dc0f50da91bae8d7828c8dab1b54152423b852e05c61c786ea8187057411d80c302e1329e052905d059108a61c882288e2b02fc38a4c93872a3bda602c2950db606c2100c10304012e6e2b89296955b1cac09b4a4783964b824dcc37b03af0e640eb48a386f6070244bc133101d01fe09883fb00fd209e38e87270c95207e30492188f63041c9b4478783b20dac3d6470d852e0c848f546f586de1dc2157c321057907fe40c87ad055e07fa08ed1930c5a047211cc7f70ff61eb4410829525be08e2379c38111451b461c0835e83630db40d88730892748ac770433d8046007406c419187561d7c0b1918f0926469a041c33d052a36a411c4059832a020c8d7818d0322020c02c81170da2154467f8b9b1976329c39887e910624824665838d052e1704385839f04c2341c09286e186420bda368c379073e1d7c0b1918f26a2124e3279044832306345cd8d110a8e045c65d8ca7010601641bc86d119960e340c88297073e09842e083bf1a0e1c2c18e8e29024a124a36bc7db1c5106461de81908da3020c688917b1bf9197e1c692fa8b33465c71444cf852e1fc2239c36d0e62465c82a44718dae11c415240839a26020c239818d032a016414183a7070207840eb92f288e706347468d110106016414181e10f2645f468742f985420c4a17ac515112d0b2e23986d8857f394c0528c0c8553008400980b285270084059427f84e2039a114c55f2611020e041818c840709b486d4201820e30120efc38105f1077615f81a70439076e36f88a48107020c0ca41bf8e561d4a0c7ca471559020e0df8ccb1a26020c688811719760a5c3ad8ca7072a2e6c1b6815d073a01641bc82f919ea3bcc0818321014a1fa43f787ed087a1f6441782bd0db61de43bb85150cb6133c0c7823101cd06fe1ce805906f206fc0ebc32b077d06fe6538d130106344402c82891a1e19d4132875d0eb60e5408b8cbb17360db40ae839d06f2058c19582f919ea3bcc0818545014a1fa43f787ed11d6207c3ec887701ce02f495d8d0723ee157c3c3870b037e10f40eb823106be0c240e08cff02224da47b490008383154441341bf867a0a540df40839a26329c1ce805906f2070466581db022e32ec14b8b9b0a8e1d6c1ca836d02ba26e44de805903da040c71483210fd21fb4418843d105e075c0ee81df057a0ae437086df034e1e4c10e821b1a1e197404f85750105076e6898059051245920e0c32b04fe01620d8c1090de9048e02080b2823b166c34f4083810608a417982f50232048c08e870d23ee1664925802d0f6d020e0ef818f046207047c6859901063ac20d4c6590ee9016602c8c9281ff08bc077c5531a5d01660ca8b9b031a0a4c154805906f6348c143880f25d60c0c9bf4059a5b2045c65d8293055206c40b980a306e2089c4de89b91a1e33d477985450c7e1fa43f786650fb2206c43793490402080c219805903520cf40ed850f0192203c3e781190f6203fc07741b1a5b2045c65d80a306e20b2c1bd85530ef2407c32f864d0c6e0e6c3ae8163231e028c1b881170fde206c10181d706be1b440b1875d0aea203c06b81b1231203d4379869525aa072c1314d7786f61de2697c65f17671bdc3ba4ab38aa6407c3bc864d0cbe433a154c2a9031921762ff85b690af154c32c84f68e331be43ba42a985520652155c0bd0f89030e15882ab018607f211dc36b04750aa638c8bb3022e34bc149837b0552058c3ae839d231e47e405b92570176170430185770d22438408185510222401a38cc2a90b2a329c149837b0552058c3ae839d231e47e442b8b9b03b209a408b837b24ae1c6405b83bd1e891c665e78de51aee1c646e983710cab4cf4797865490af0e74149837b25910aa66498b9b05260dec42b8f71016e0aa4653837123660dec08b826903b22acc82b8dd3020a19546ec885d0fdd415e08b837b236609a40ec8f458206) (ReplayFast.packedGroup 6 0x348858fdf080644e421c81452181003608d80ef001a174c2e785d50e7e1cdc39e82e907aa10fc7f380011f8200fc23c82b3048a19ea21fc73f0ba6046c7e683d5881a054487d42e987aa10fc7e28fd30f261e841ff8ce11fba1c9421c8cc325da3eac1748fb4887f10340a884ee87ab18ec3cf87a119aa347466d41f3856e420a08dc00d19a6046c07785cf0e6e33b43ba854d0f4a33a208dc0ef001a1e8466940ef8e7a1cdc31085cf0ba60034077843f0236337419186291999046e08d87370e7e173c2e9873d0c420034077843f1c1216e471c879707aa139c0f9411b82361cdc39f85d505b61bac88945b98e7a1cdc39f85cf0c42174c077843f03e611dc67590f109ea343a08dc621197a188467585b902351bae39e87370e7e173c31085d301de10fc0f9876721fe0ffc206910725823f122dcc73d0e6e174c23b873f0c42173c00680ef087e33742dc8ccd063e07cc3d190f11a1d16e6310800d19ba1cf439b85cf0ba603bc314843e82371cf439b873f0c42173c2e9800d01de10fc08d8cdd1a021b8c3148ccd063e440439e87370e7e173c31085d301de10fc0f983ff081a16e2314c7250f2e345a2dcc73d0e6e1cfc31085cf0ba60034077843f22123f243d191810e46347471244ef89de440208dc73d0e6e1cfc31085cf0ba60034077843f02363402277c76721fd07ce0f9911482371b8c66e8cf707a644d488084e5063e34243958ccc81df16ec38c82cb01de1dd42a68ceb173a32f46808c9519ee343c277810901520f4c847811b205d11261a083430872117c188443f8c4234521eace450e4638fa173c5270a32127a172c51f0b050b7e1bb9241077d091e39592ec83e71d9c88c400d8ba6173c31085d50e7e1cdc39e844905be34740064181803606020d7cfed19d5003622488070e7a1cdc39f85d50c42173c2e9844905be16e468782471a021cf439b85cf0ba61124310873f0baa0b7c67588e5226a0f54211870b0f2a345c3928723199a34240068767024a024c8658faf0872100c8a3400d88ca156429c87590b9e17542dc915f1eea439c88c876d001a201445a82e5090a21cc41f81af0c5207cc32242e581f60ac498c8cbc835f21ec2e582e705c90036232843f035e0034242829703e621cc43d843d05ce172a123cceb1a1e239489a842308ee1e5468b8ff122be439c01f83dd10a6091c00681ed03ee1bac87c4ff18ece439488a803f0cf6466c1ee48e589de13a468093291a110b7e16f880719d6343c47284e91a121c8c3ca8d1691cb452c3b3914e900f1e7c6fe42df900e33ac671863b1fe2339416f8ce70e461e4c67742df89ce2394659879306ee0b5c6778299198a062409282df21953fc667584a50a92127c07d818908d230945c98ce7239215843c9922b19de0e3c1c98725235e3272403c093100e2bf40428faf09e613b4678930f19e5201e40383d309e644d2403c8071fe244d689a876722613fc604990f10c7643fc0a88fd2900f201c20683ff1fe218ec878cd0109da152424f84691a113fc60498fdd1f8a10e40a48faa900f024c7d788071fdb02145824faf9fda1d9c7f848078c76452a224c7370b9e4c8c2e986210baa1cfc39e8d1519da112467c90f1267e2c1c04980851f5e3fb47e18ff1100e3f3a99fd32309e613b46818d0b261f152498750f1a64634546768d1121e213a46858723267b1e6468c50f1a64633e46768d150002452c8a791232216201e31f82b307a60034122c8070489112639b85cf264633b431085d30e7a4cfc688933d2692340c2a784a5093e03ec29384690892342c04f8559173e43c49b0c16b26a7467c2be5349a646344429a8ced267a345438587991a320e7c3928261199e342c9a1c5591dff11942be889910f63bfa99fc73d1a394a8e2a592a30b054cf627484ef1a16340c994c54f261d4c8e1bd8776a45730b49158178a3c738a491586788c9b196438c40ff8e32170432680fe9e6f0dec7b8478b87521e2a77ac36d02d901d603a91e89997478c22d41cf9e6e073a0dbc1b70372003c2cd92ca94cb135453247eb85121faa11fc545047d0b2e1c08cca80770e3c77a4033807600ca067c36d26f50276067809c85470a8c165531386b2000c31b834704414c262b6936a91770dc445d442180f61082983c4f509e238126bfc3911afd4bee265858ca0cf15b48334d8787160e1c1c28d86a5e713d42788ce4a5cf0b5c24e82d482df0dc40b752df86820c52532d2df14ca138c53052df89d213bc54751d58ba6475296cc55b0aba156463d52bf871219e295dc45f08b505ee05f817a81bb036c06f80dd1efd4ae6291852d08b94aae2b684d6a507006400780b0a4fb18342db526989ea352a92ac04d07d140967cf90f49ff7409492a8f8901c23fea8f1cea90931418618784d4916f22dc30a45e38dfe178a029c05307cd178e0d985e2846716dc0f282329f3f3e7c8304feba25e3f3c8f18feaa4af166c24c525581ba037c7c041cf861e46f40e7524186960d0416b51f7a64607441d1812f23ed48d6079810ea3d7067c8f55219a5ce492a908c5230a5a115a12ec25d24c547e62079122977f058c5df51d5809a1f428a2c36702dd44be8ea912f080645128f5c1a30439478e2008fd8a3ab1024207911ca367176c33751ab8bfe411277ecefd09bd465e46383e50f66177416d51938ba2))) (q (q (ReplayFast.packedGroup 6 0x179415389d100ba1d7c35387810c2622ac92186e908ee4af47968d1680fb001443f805f0c023d8a02fc05f0e923d8a02fc741000a3dcc79c82cd1ede1b2c79382a700ba16f430c88ab24861ba423b92b48073345c3ca8d14806b1b2c95692450dd1002e002800b10fd00be2568d0880173d2402f4005806a01743b1835b0ec20d443ae819f08823d441e581bb000a3d9c2ed8667010e192c7a18f350c0a3c9c12d8f6b045a3282002c1bb03da3d1c01a8f511e923d8c2df83c1079601743b1852d06ba148c28d819f0c6e126c7b780051ed6189c35185e7011e22ac454885b234a190c01c8ebf041e1b0c4e087af0d961b7c7b98cbd0366207a002c0351ea23d247b181bb1e8e16fc02e87630ebe181400286a10d5e1a7c79a820f04963afc7938e91007100160dd819f0ec21d8c01a8f51079618142db81b503663d247b1802f1e7a126c7b78f470b7e017430d88ab1152469401c8acd1d7e3bc410780050bda17a47938f7300fa0c3c7808145259e3a62002cf6f1e8e46945668ef11ec616fc79e83c10a361d74294800b08f63d6c24f929908f200141eb8d03196e18e40ed400b9e7a3d8c7b78f470b7e0f043ae8f730d960c149768f2703320edc17587af001618e4667430586a20d5c3368314805f00d47a88f491ec6126c7b781bb03da3d1c2df8e7b00ba1d5c0178f2725da01f417083051ee61b2c2f484251ed623b479a86af0c2622a497b87170956435a212c5e90d9616fc1e086270d46023c93688ab11521e143c1885b234a229497b86450c86066c002819d0e2e1094214876f1026123a017c0351ea2126c7b781bb1e8e11042e28f491ec616fc02e86191156469401c8ebf041e3cd4357802f25263b722e2cf491ec616fc02e8ef11d222b3224dc0351ea20f2c02e87630a5a1d841ae85230a361d740cf85df258e3d0c40f849b0e8e3ae224dcf731e4e0d441ab8f3d06260bac66241bb9e8e00d47a88f491ec616fc220805d0eba067c0dd8ebf09363d9c2158039234a22ac2e28f6f0bbe3d0c67c8c8d1e4e18f440445c59c4a3d1a24dc7630eba46ca0ddc04b0376177c7b781c71ece01744d7447b9e6a0d2468781d71ea5021e3b1875d0bb608443374035806a3d1a02fc5fb242100d6043805f006a017423d87430e8a3d6c0a78f3c88f726bc7b7408780be00d407d844100ba146c3ae8529010e177c2538f630bd63dbc23f8d0319e218ec86e40879ec6017c2e2805d010e20cc75f8039234a22ac3754087810e017c02e8f350d5e33aa043c05f0c6e01743508f63010e20cc36440878b8a17ac30b88ab234a00e475f405f806a110402e876306920d443ae819f1ece176c337866704221a8479a87331ec617ac86e847b08fe3d6c7b787471f6900d677892c7093611dc027844100ba3dbc2e486dd1ec61754954882b19ca3d9c645842b1d7e20cc79a80931d32017c01a92ef10a61f2404380df24323b72645c75d115d1b7677892c71ede126c2208fc91ece1b7479a8e2519163afa712c75d085622be3b38cf88dbb11dc7e48f670bd64b1c7b785c9009e017435786171156469497780391c4a3a6224dcef1009e110402e80931d32017c01a86dd1d7e3f747b18ce308561bac7b388af1d764a1c24d8f349fbb4b1c7b7805d19ca26bc7b34ce58baa01743b1875d033e1ccc33346dda58e3dbc2e4844100ba1d8c1ad876106a21d740cf81c71ece322c79a86dd0baa1d9c4e385b70c0217ec793825b1ed608b465549af8eba1d9c67646dd87861d747b185eb0d5e33944d78ced19c6185c36e863922d5322e220805d0eba083c6768ce30c82322a712cebf011200649324039807238927e4c04f00ba0d241a885db1d7619f479a8fb59e7a0efc7a9c3af19a51cce3b187610e653ae616691630e112d869388b609d3746842be4b6190a2338245ec78119c1214666d879519bd19f6027867c8e6726cc30f85b680bb024c39988c700ba3a642018f4680bb01747a847338e664ad4220c52d0a361102399c52d0a361ccc220c443038e1102399c8510e664aa4963887f242e17f43a748518e66024c02e851b0a52214479c90df16c121461a4851b06ae14a43808eb909451cce7b1805d01263a642048f5087b70f54463405d9f6a01747a943d58a5a146c39983d5088d01767e488bd033e3d1c2f0887f1e8618147938f6b10fe17941ed805d118e108c4e881ed115622a442d884b10a2191631386a30c8921461f78f670e66214245ecfc91e8e3ce495a87011d35203640688bc9f933d4c2078fb5a50a3a627bac3111a1d3d4e7b18f49833e175442e4d0f8ec21d7c3048d0e9e871d8c3b083cb24f9214679a885125363dac7a884531db93a6e2de8f6e9d23465430c4e8f94d229b43c98a7090bb1d8c3b083cb10b9389621592149a1f132439a4b6196c23a6c7a984031e912d865b08e8f080e3d0a5b0c3ff081a3a42472c5e1095122d679380691ea121fe3b18761033e0f242f085b6805f0184115802e900f21c43f98df0900b0cb4691476d8eda2dc43208b608edb18fc31e8b628dd716fc200926a8c3317b430c402f8bda00ba118c38906c60a5c1d88231108519ee082833b209d18a61bf854d266d16e61cf878c89df10648e5443f8f7219ea1eac20f13a10ba61078f02848b21fc261411b99861e6c66840ef812600362e9873d001a448c39e873f0236) (ReplayFast.packedGroup 6 0x19bc49d90790c82029c764918888fb0bfc4df8017004a11f4520894f0166242c05284588b53007c004918906920d6c002821a8a730bfc4df84250afe160401f801f002e00943ae9327231202e41a380090d72469a291c9b5138e19044d3447d85fe26fc01f8017004a02cc23e84590d162a2c4bb80a51259123e2ca818a88fb009400b80b305fe26fc01f879708b211f448888f5124e02a499388fc88fb0bfc4df803f08fa255c54280a3264e277a23ec2ff137e00fc05280a7091d11662128ebd1d7e16042bf918885ff0bfc94544558366148c81942ff8a721e542ad8459007e0bfc32286af0af225c422a86a908fa287414484a786f20cb47d042ff807e0bfc35b83b685ff0dec9918579007e0bfc7d087450d910bfe01f801f002e1aec17f4455894e13d422a44a789c206cc2788a6088ab1abc25384548a7300fc35789cc89430ddc2f3449b89e2126a23ec539150a2b0c4b889ef0ab64d4c6f84479939a1e544e34459807e11f44e3803f0d5e1e544e6419d833a1baa22aca6d0f2a29c21dbc01f002e0bfe044871684ab047c0c2c0bf04d2411a01fc185137e00a401f4185807e109425085810c7100fe01f844305fd00fe2d485af0d3e1e0c01f899b157a0bfc1e4896b030a02f475783b70fee077c8e087db1e462ae20c2c3cb079a11642b383b6807f0bfc2d485af0d3e089c2d083cb079a11542b3854b059a116431b8255049e000c8c4875d0cd207b400283cb07923c9c45a8f471ea200042fc803f0b9a061222ac9bf0f32273217fc2ff08aa007c00b808b0dd63a3a22ac5a90b42188a187c00504390bfe2d785a908f2159c4df84550a4a145434f830f0eba16bc2d485a1003e0e6c1bd93510cd60784141835f077e096417f92ca88f316a42d7869f079a0f2c22c875d049e11e48c4854d0f0606323c2c9bf06021e443cc8a7f12d61e144904791925a2a2c4bb8a9d0f0b041411f465586e219523c1c3cb079a15d406b845887b70a0c1ed44438b5e16841e683c92712110c22285530cd10ede1e683c9076e154c0ef84dda712110a014c029003e12842bb83ab0c7214cc94592090b72098465d870b0f06228c2a98025002e02cc014810f09ba25844a4895d0ab213ac77f44dd89ba2a3c48d8a7b020a27a226ec55909d615f444c887b09ba049451789051452029424d44dda0d6405c2e584dd014a245a3c1c4a1075615dc94585b90e16098490486390a661abc3c18785146e2a844908ab909d604942ac857d1132226c43d87db0b963d5454a854f14fd1e163cf89c68f0725ac3cf89708edf052c83647578a761aa2399c37716a51c5e4d986eb87960f24375936d08021c562048fcc8e231cf42e046eb87960f2488d825b2275056e827810502b5129e014801707920f3c2a886f9094d1b7e867889a8c73058c31c46dd89e215f48cf904e8d870eac13046af8796007c1e680250ae61a2c2308595235e036229cc5390a6e2a12354c57d233e033a351c39323c519f6092867a8cdb040c0ab46458a7614dc4ab464387261c5231cc75f0f85129e420810d094d189e1c0865b0eed186e1c0931488fb154c23e46198e624c7c2424617a00a400c7ff82b303ee1dc2309c39f04c1182e1a5870105b1179e19387de8b8b0ddc2e245df8aa64a222e2c299064e0b622d9c299064e0e64188452392a6296c05489da89bb041453b44a18796007c1e680250ae646bc90f449b820a4d82247c971264e24ea23ec3cd07924d7a23dc54d0dc911e600f801724920022220c54d22cd10a61419198884b06cc4d943dd8e121d521edc39b244106ce00b801f011606ca187c30f149a1e7455e430f8f4a0c3a1ebd12f080e1044206911e87ab0ffc2028fd0876f16bc2d485a10b660d745548823155d0d761ae87990f2a2ae21aecabd0f3e2b0a187c79914ad0c0654a8a910f322a720d9c1b306010c162058fda86033f7c1e583c92246100c89c42cd8a964dca125c56713b906ce0d983cb0792092a12dc40f248d092e7e683ff1fad06ce20681b2845b07547aa419d803e005c045419b833606743d6420f832a076e1bb880483ab029498041d381f630b20ddc86f085906d63f68877090506ce1e583c9080e446a047c47f07b9017e180879080bb166c2d2866a80b7041c0818b96806b32dc0828b8c805f128499284a2801715346bb40058a52148c3b0876300ba00141e489d10bc221fc02f8f5b011e3cf401a8477257a0f5479a800b1ec6016c30692310c163d447b5923d1ee61354354802e80b7016c26e81511d31016e7938f51116a074c3888f730c063daa01ac08f1e7a017c7ad800510fe148c1a883570a5200d47b18f490bfa180426a83130292053c78081511de2016c74c4035811e3cf402f8f5b006a4b1c0a78ef0806b001443f85e500ba3dbc8e6805d000a21fc79c82a700be3d6c7b785bd006a3dac45592430dd21b2c7b986090c163d4479381d507b63cd2047c05f1eb6001479c82a710fe17844e8805d0a3614a4166867d1ede128c77892bd08fa0f5479a800b1ec616f401a8f6b0d5248f43ae875f065a399c043ce650f2e386201ac6050c0e180c7a888b5006a3dca03ec72709a9017e03e805f1edd01f600284952569017e02f80051e720d241ab86db11ca0b6202fc0051e720b347b7807d10fe017c3058f730b7a1b2c3b183c90ec217849188f6b0c02)) (q (ReplayFast.packedGroup 6 0x740138135023e0aec3fb938485770e641cd89f706420a5c1b58383105a1eb415d83b321510456086839b07320e7c1ce8383022a07bc4f58abf1432267451c892d140907be0f7810d07360e641cf83830eb20bfc0af855d124e287c4f88a3b14120dbc0ec82970f5a1fdc73b49278f2a07ba17fc1ef021a0e7c1ce8795134107be044810d07360e641cf839d0706279c5588997146628044968a16822b1b6c00a8023021a0d043bc8553017214cc01388a3022a0e6c1cc839f073a0e0c49381ef143e28ec4d08a09150e25cc54c836b052e057c0ec92ff015204243f48eab087907be0138015022a07bc4bf8a0b141e250405482ff02dd07be3ad836b03de26344c8898312fa24bc97f829703b247420f7c36b0eb6057c0f7895913fa28ac53981d91b4107be0af836b0eb6067c0f789f7144a25140ec92ff015204243f493031ffd07be0af836b0eb6067c14b892d127a27ec398810901521fa47ff81ef200524b614b815f0eb61e1c3fb91e4924f04341cc839f073a27c44e9897b13aa278449b873105ff48ec3f4410d821a0bfc044875d0ebe2714490c9c90f2a26ea17fc10d06922d4a086c015034600740d28023021a0dec1af8003001218dc80f80b8821b24841dc89a506ee0d8400a8023126627142a380b111f24dbc37087f311d224cc2a389ab002a009c0cf810d05fd24860d181a506be005400e802301620022489c39d06f6463a003c379002a068c0cf80230512001c8f548ed91da244c55f491b949e29243c98a52922f1e844b349138f362ad2045c70f02e102264d589110b4616d40458709004e00540868933138a005400e808911f226dc4d880851a5d244627f890d8a921b923e1c4ff0a921f0a485c70f01b9241627f8d1c91fb47c40c5467d89ce19f247ac29708e523b63cb87a1157523962a484ff0b050d3e41389c4811711ec00a834f09fe009c08989ab09fa13fc2d180150fa200742d584990116041c4d888a99f2e4254201908c869f11ec27f8027002a044c00e8a1114ba022c489808512b20d3c08188a91ef122d604292049153028c05289e103be29ca443c46309050d3e00a80230162077c1a7487f82324e1242fc6f91e55216e08f8efa90a7005401381a5033e39ac16b48338ad24d72413c79713911b864d280a31265037614b86e081b7036c06e8f8701c23fe2411c0a7014a2ee23b6c76d162a2c6c31d8b1c8b5316a47d390af029641aa2d4c5a91f2e051484145a9828204fc7e0425984be16a412c481f87aa3f2a068c25f2622034200cc019001e02ca409c33b185920263ac853f107520162a2810506ba0f4c3f787ed10de21dc217850f0905110e221878c8feb159c26c87df8a2e160a2b7c0a325c61f72251c7230dda1a442b7449f8ad216e2055c4a30156127a2b7c56f0f111f262a687c38aca160a3d7c5690a9a1e3422191be8c33150408486188f2304844b146918d2e1a4421547858f0a1e4c3cd8cde8f0b34643d08ce08f07337468b87971a291dee02c891c8e5b15cc73a47178ef2145428e878d231e08ba2abc5a506520a642d3859b0aad1bae1c086f30596469c327842a8887180c8d3862d08851b9e392885e8d5f18b4302842a8d530d5c3ae8349000a0b5438443d98aca0f6207fc55d0fea15f200bc01701fd08ce00b82328d2b005c5594689802e1b9a340c01725f119ae00b88268c97005c34a4243802e090a324c0170d01191600b8d688c73005c75642cf802e0b3a30bc0170e5917e600b8f1c819b005c06640d1802e03422f3c0171e19173600b8f068b6f005c79041f5802e07d2117c017045d16be00b88868b53005c5d545a1802e192a2abc0171d9914e600b86888a47005c76243eb802e0faa26ec01726f111f600b937088f3005c3244459802e48fa22ac0170ef5110e00b91fc8857005c2db402b802e00aa17dc56f05f5109619491dc879f012493143cd808e0f9a1e5d229062a07321e4c7630eba173c333406f80de166c0e843b788d213e424f435d820a05aa02dc353068a0b52006c5fd001a188a01ac05b00690c061808cff09d633f2180c4f109ce341a01bc017006e0022125c01324ed00fe8a590330856448a014c4f11ac1007e43b886c802f092c0ca824b031a00fc00b85771ce5005e00b801f049626fc01f83cb079a00a445181df0c8a1e1418087db09e2226c2be855708ad06761cc819c866b0c9c8ee41bd87360a0c4734017849626fc357801f05120de42d08017066a0cb40de84790cb63cdc9264335803e0a241bc824b1f410c3e19a857c85ff040c30b41b386e2413a0cec327252900a6014835c816b0e5c33c408d810a03aa012c15f0eb60e5c5c0401f804a110c00f4025849626fc357801f1e6e11e200fc3cb003e005c1e4819d016a44f4893808d1fc6100c01240b5876e16bc2d0866f136606cc1bd803f07961d0c8228778804b296c4ed8017004a02d4930890c833b00fc31b830f0d7e067417f430f8c6e092c4df83cb002e0f3c01280b50a464c8c9a888a30e861cdc28a8a6508a90bfe4ed8a5b0c7e29a2166c35b061d092e125803f85fe26fc212854b007e0b3432e83c9079a1372212c9b50a7211f417f89bf084a00fc00b80250b0215fc05985a908b202a49c145398a7211f417f89bf084a00fc00b80250b0215fc05988f50b9a16a614485a88b9b25c42d785a10792) (q (ReplayFast.packedGroup 6 0x12c01346af814a05ec05f82711e751a5e0f082850c5d1a561e283c710751a4628f80cd08ba43440e186970b191a262a687470e821de41a092d68d0301dc46a466b97ce2fa43c98bea80930124149810e8c970da43ac838906460bbc76d4649814e0764134881d0b6d191632d86c488870e7c1bd8553088518e619688a3022117e62b380668b6b16d4081810717dd16d65e481051b8916c63c287828b5f16f43744007800e24da221c007088516ae00389008b47001c48b45a1800e1aba2abc0070d2114e600386ea8947001c2514523800e1eba26ec0070aad005e003801688fb001c42e4233800e08ca23cc0070d291186003868888ab001c340442b800e19aa1f5c0070c95090e003824287c7001c32443bb800e19121d2c0070c710b3e00382ce845f001c1d241f7800e17e2066c007019907d600381f4834b001c11741a3800e16ba0d0c0070b41067e0038538831f001c2914185800e0faa086c00709b902c6003847c8113001c23c4065800e1152015c0070855009e003802a804b019496d4015a60a1de2003c1f7000e04344d64007802a068c0cf802506f2087431b8003034a001c0c2402386ce170c828401d81523cc46f8401580460054347818f050e07dc2d5801d0162009c22d83bb1d15009e00a8023050e063c044802714a60a144eb89070d1e06844c380bd1d5e1fdc3ed8ed112950eee27e8498804f008c00a818f050e07dc01380b0834306840d183a724e50a462b284fd23dd02260fb89c48047008c0fb818f0111008e011818fa35e0052011c77b03ee008c4094185938a27243c989c2802b00540118184802b00541484185802a07dc3bd89c50f3e270a00ac01503ee04364e287a3004e26ea076c11f06463c9200ac015051226b2058c185031d02260448abf0f322ad2044c79f0f2a2aea00ac01503ee2714490828b00470ef41dd8088802b0a2c1dd83e303ee16c42d585a3002a16d401181a5021a02c429280ed1ce6118437089cf0d1619a4501863d1ec91b8614583bb034a149473985b50b4616c42d5810d01da005401180b107c607dc132875112f602fc3708ea68ea311842d885a3033e1d4449780bf1da63a9c0fd868b0cd23d923a8c1d91da2028c3f78ea7103602fc44f868b1331118650289eb12da267405180bf1d4d0f8e0fb892307c6241c3d1802712390f8e0fb8923077a0ed41dd83e31252069429291bf0d160a321f1c795123a0226429808885cf1a2c86a424786fa415a0f7c46909f213620f4c3a70da106160c281ef14a5079e23484fb252e091c26b413188d213ec2b683f900f9042e27d890d031a203c0968131112e035c1d3868f08d213ec2b6894125d6098c14383530346079c0f4802b021610e438e872708c210ac34483e305cd042e23484fb0ada13541fc86890db210ac31083e30ea2042c1974941a5da418249ec6c70c5a1b22186c30d06120d7a49dc71f05420c5249bc5510df21c6432986470ef21d2c1a1861f214a10aa235c46b09dd1bf607786fc926747bc496c56b0315249e14291789237004c007813a843f087c79c8444922f1a0440748e3973e1e4c5ce485fa10a04fc7e146a987420d4c15082588577148415d435d8ec21aa2047c54106b900f601e808e87ab101c1ea460791c6181a386c6b71bc91ad62a8885e87b313e41ec43b786f21ad219ac39906690d6e2a483b686730d341ad42cd86920b320ffc36b03fd030e1b880c285df0e3417740838672020a120ceed048119162b6864480a7417402946078c0e47da119c6390465185e1aa91648b6f0dcc75b40d3871e1c3203fc0d300fd06461c08190874b0e9430b435b86b616da489cd010f323412480c37b073e110a47cc2a10db1110e2218e7291db1c2c19e41a5834606943af839f06bd1b463ae86d0904f0ea41af481391da246a293c31f11750aee293844d09a907de15d8195057607dc0c6434f86da0b2218dc0bf05ff43647b642bb8c5202220fbc1630eba244a05cc1031025009e18d84fd004e0c6c2b282ff002a067c011808910a60d041be834f057627ac8f78a8101724384054882714720c8c81588bb03ee4072413c1a1034a1cac189434f8112009c429834106361e5c13089c8804f0d3c18d89c501120ca4413801d004e1b0c09a87f485770e241c58385133a2afc15d8a38869f0c6c391834e8927124c768431b875a0c6c0c542dd85ba1d1c16a431b869e165418d87a113850c6e18d80888f5b119430c431b875a0d3c18d837d021a062a18dc34f15460bfc00e80270dce04ec51c831b024a27ac17f80150046248c05882730146404a18dc6e714720c8c1c28367075a09941d8884322da4afc4ce80bb0386093c76c42ff92da245c4b683ad03161e5c2ca897284cf099c1d8410d82c6043215dc3a303420694099831a8353154c0d442ad8aca13e42c142558e8217020f7c795149d06163d1879d157d04560518168821b1d7c1d5918e804b04340128341065a214a012c1ef021a0e744bc8025021a0e7c1cd89f1073228ec1ce801d004e04d408f8a09003a008c06c81851251009608a810d07360aec013810d073200741ce81350736008c06c8025134a095447c4025821a0e6c00e8023073a03641cc8015004e067c4ea8a39141624040ec826911460dac05f802520a6044c15690408577273c1cc839b13ee27d43ad815f073a) (ReplayFast.packedGroup 6 0x5e42a0815d045e0f041e383c50eb620fc439877a845b08bc0748413154e0484116422f81d2104c11785630ac22a9a117c0e90376062420989950abe268a074c1bb031205e403280e9113e250448b899e803f0f041e383c5003d08b60bc854102ba06ec1e083c7078612ec34a887d0eb2082c56086e9090106ee0bc84130376291451e84e507820f1c4a6815d0a820414241887310f245b43f9822d14aa22540d9816d14a22764198854d032219e44c4422d878e0f143ad855f107d05e60dd81790a05075637588850ffe19e41c991af13f105e60bc8413078e0f0c0ea822d154e29bc0c489a31256158409084ed09762204433894a845b01940c480e9113e267c47b8547045a24144c740e9893e1c2c0328413078e03a4552878302421efc1c991af140d03a628284130846298c4af89190a8e0214917869d153e27fc05f827101d208b43328f8d146229e44f2809f045e198c5d24423893e1c2c2b0875902be0f1c1e183c50242130c43e888510761ffc2a3881283ab05e42098a8d1536019454b81891012264a0bcc42303762534211889f072e1d44211842f082604840bc87f90f76075437547518846104c4af442f8826157c4af44238846104c2178a8d14be218c3a88189132510be45184ff031210bc68e8784885f057421787d70eb6104c1e383c50ac60e5c41d87f71a3a222a217c15d0eb60f1c1e2842f0abe20ec28987f70fe602d44cf8f5511ed108e3ad84130376290c522855f120a28fc2118908885f1d6c20989950fbe246200fc53d085e007c241441389fa104a40ec6c3131103a61c6811f017e03a2209c4130376242420981bb1a3a28fc4a681bb0a8a08b423d8a508fbf158c211c5450845104e30987df07820f1c1e28413031223cc47b892b02ba15142b183970eb620fc42e87e910d2047c6f88e29085a240c47d88ff0c6e12844d48289124a1e4c48f44138c261f7c2b281890825108e1e083c7078a0574052881c8827108c4938785082625d41168ac08827108c3c283c1078e0f143ad841302ba0294217886910e220fc3f985630b26267a209c75b07820f1c1e183c5113e25440af8563010a20fc4308413121a13cc4ad422d87820f1411647df8aca1f7c68e8189131e22cc08f8a270232159499948b39a3a06244c785651166184c54448b38eb6158c1cb885d0a66160a20dc41b0055215e616854723ad1e163c2896f0a8a2a0a34ac3c707861a520f7c56503dd1e0e55284ed14d507564af84ed12a106ee0dd88fd09c224dc47e84e103aa22cc27f8857125e16543c1879715351e0e491878285cf1a2c173858526ca17e242bc4190a96196442b91690eea01348ba48fd916615ac0dd91ef11fa29e43618a8903761e5c3e48a8291fb06ec2b591ef14b225542768923121a29d23ebcd1d131d075645987d711fa06ec49881d509c224de27f8a75124625520eac1bb14b207542768a790d861e6c54441d58376296404281d492631f5c4988d1c83ab0f041e181d492631e6c3d084ff09c224bc23c893112e924862b3880f01ae36c4338869b25f6347247ec7d711fa24da48acdb1121f435c33848fd8376243c2a5894722cd1f5e53388fd09fe1f5a47ec1bb1a3a29f2074d2f501d107567ef91392322448a0ddc1bb03aa253a3ebca9309e625120eac1d526ce07543eb870290cb139c531486389e613b454647038ad21a2c83987030b064114304936483ab1f5c48688fd0fae108c1e083c7078a2454490853d10ca0754042894b10c621ac105842f0902120c05386db020e24e44a1805301263f3a47ec7d7075a24542798a6f11fa15343cb8a6a922b24540ea895a928313cc4c54929810a3f7a3ebc9290fae25d43eb892903aa24aa498c923153524a627e84e109fe24a4546892312bd24a627f895309c225042ca89291261254e0dd894f92d2075448f494b87820f0c0428412928b25144b4494987ce0f940079256911b223424147d78fae251e27f84e112432484479494592462a4a3ebc79709fe13840ea87d7125e06ec4b493271271219649189508faf029c13981d512a202141e083c301d6104c43287d6928315843758e27257d06ee0dd893f82e622ca0ddc3c1037624fc4a0854d12a223cc13c80850f3625d40c889390c7e029c60949418f4206ec4b7493f926206ee0ea81bb126f1e6c49541bb926e0eac0dd49378f4224dc4cf41bb8ad21e343d081d5124a15343929289120606ec47f49378c521b9c4c0898503770e142a283c1078a38a42e187ef0d6206ea2e1c367064a170c714492f92de248c54b49299246264a493c54d0b05248e1e083c7036924861e083c7122a06d62a08105036a414248ec2991acd1a5634a887d0975245e2a383c1078e04140da8894920f4c7c82749018fb63d5244fc189126107561e083c51eda15140ea48538ac60e5c33c84e710a5222e33c8a78903b222c21748098eb2057c1e383c50ac204844048a9b12b6151c41f885d0fd20e3c373889e901315840af83c7078a139c404881c913f251c44a8a2c90bb057c1e383c50a261ffc0bc48538ff21eec375481d90fa1baa409c8f302f624fc3d7c69d26b51e162a3854312a91e0e3cb89748ef7041424147518ac21bac44287ff01691bae1e383c3024212ea374c6db0015140e4888a4289130ddc91b4487890e140c24446e183c20d0c14f821d124e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c7148895185a140c6e88e4901f60de4271832d0c1515ce5808f550fd21fbc8b6881b031248bc2bd842d03aa15cc2db8d9312221a546cf41d586f20752216c42d1bf6369c1c7843a8af7244463b869518cd15ce6908c931ac905ee0bd8b990d6a15cc8d787d28ae7342458091af1eaa1fbc43787e922da02942a3863b0f261ffc63d850b1cee37ec19583b70b3a02dc81a417b96022e6420986b502f61f4c05285730af61e4c3c28da482f733cc5808f550fde21bc3ec87e9106245b4052854702f51f7e6228c790caa30ea0bdc49f0e1615a46ad8b010fbe30ac0bd850b0ffe37840698df88fff18ec219417b82f639dc6c147df873e2c0439987d784ca023467347d39caa1e4c72b478599261e4c3fb89011ca91bd608181051bad1bbe29f86e30de91bae347934d0d8e1a042fc44c3974a130c8e046e98ace0c242a582890cba2e9436491e7015e18843e846e185124a3235ac189082516de13481d90b6d1a7637886ff07491a5605284f310091a1620c91e70a620f44443467f871e047c332c105245519363f787d90119176e2b581630ebe13bc236841923820f84348457b9cde369c72b82710a8618ec240457398f61e4c63c455d87a2121a261c0112659120605f80e70fa61f548b6886b261a05ea209c4130901128e1c38da68827157420984a3098514d61c680dc8947128c2ca85348abb130c2098e210aba1e94736455d9c421e742ca8e708a6b1e7c3d18e1e8a27388c3cc8e1e867f0a0c19f45039da23d546a744e385121cca261c413032512e61398ef689471e543d18e22885f10bc73844138826120602c8b008827104c685879f1a1110be3cf8e6e8827104c9178d0c885b324c8f28d828827104c68344238f321e5473644138f2a342a1e3c1a10dc10f161c0852287870b2c167c573059d0f060098474859f1e3438d82ce861313fc8f7413b84c60c2407a807902750cfe19692e8860f161429c42fba0e61a2c38d8585034208cc31086be83ab0a240eb41299dca114c0e141098702077c1f2905d0bba1dda00fc5dd07c9005e00b801f139503a638085c4803f042428180170252104c00f87950f322adc17d87f3126a05741e283c70a0614ec3ad855b107a033c50d8377065a1c040ed8a07072a03a44f6837103b205b4759833e81d30bec3f98503126a033c50d837701d20a247d04129926a140c29d815d078e0f140ea875b0ab620fc43984f1025107560848017126a2b040ea88790fe622520eac01702122b043ac893503aa04143c241d58a0624d42bd81288213007c00b81090fda1fcc43b82fb11462a6c281869d03a90bee49a85030a7605741e383c50eb6156c2894109803e228c00b89350a0614ec0848a9b0f322a4c79b8a751be2278c8bb8e291425042600f8017126a140c29d83c1078a1cc40848a210b760cb494486fb0c6e154c5448df113e60b2c327842d10da21dc0ea84e109c61d3c3df8aa683ab24d42818129820a14d2084c50309e224d4281855b02ba1d6c094401f802e108c49a85030a7605741e383c514aa1d6c2ad87950cca20fc52887e9003e075452186950211075649a85510c9a186c51f8df113b1042649a850302ba04a200fc9350a0614ec1e283c702ba20fc3f481091486007c094c105085d042649a85030a76210435a8a0d01f63bd200fc6e90a05005e2118503126a04a43cf80170956184c13082fb0e4612041a583a913f2161423c8a3f0caa2764165853909461bbc2ab40178a0604a43cf8423126a005c1cf81d50902228c546830702124a242dd832d0df63c4c28a8553030a176c53c82cb05b6279407d80a9003d0c1e21181290a061e7c00b81d5060e12020eac4230252140c3cf84eb03a90c1e45186ea848b0e7c2b9872d059e1bf43c641d5802e091447683c2802f005c1228a451312075425c8a44802f091449a85030a760f041e285c10e160c1c5228a5107861a542a88719002e064431b8a3f13b2201c21643078b821c2c1228307078612e62758502878724d4281853b078e0f0c74d84b8860f1dfc49a85030a761204451869d151a04142be83070a69091628189350ab215742408245132a29141d581bb0e5a46bc1678a7913fe0b2c32a89e4848b184c40e4129848a19fc211859526ce48bc8398a4513121c2c09442458cfe108c49a85030a7605741e383c3078a292c3098a9f0ab21a143858125048a130c55b887d11461f6c41d8a93066e413a094c5030ab20f1c1e181288d0b108c19e8a4a8cff18cc2118a23245e28d228fc7251ab6147c312926f23da1a1433f80b1176600aa312c2a10c4904265468a150a0624d439881090fda21dc29a47bf8e4e1c7401541c1870207023c2c93502ba0f1c1e288568f0711bc78d477b8cc21df2117c3df07c2155c11791b4848b24d42a3875902ba0f1c1e183c504891d462589120821b15c40868186825304a42488e2709851bae27884eb151919963ce86648dd313c4521469d89e213ac54d861315191a5652284e3148514d61e083c70a6a120a332c7991495140e07489bc89032a943098a50885f0f041e383c50a6a2232211c0e9259908be11784ee88272a5c3ca8a9a845f11b4066422d8aa216aa0ddc577088505e63a3877881d3104c0bc81bb01d208bc116889f12be214c4ba422f82f211dc209886310c908b607481bb031208bc11689a2845f) (ReplayFast.packedGroup 6 0x3aa177ce5f0f32398211ec4f11cbd030672a87991cad007607681950a9a0bbc993801d0cb21dd4060856709ee0f8c0dcd2dd23cd00760c5819501da0bbc9938b01003a099425c92eb01ae1a3c95d401d832a0bbc076864b1602193407685670a9a160c99386291222007404ed1d90dee1bb43a183a50d7d0076580809d085a02dc07686370ca6417400e409d9ba2392472b8e3307160c6a00ecb010a060444076801d0e721bb41d28389013a06e404980550b462e6411e82ff11750e262368389206e1e0481d401d8ef20d041a2801d01ae1a3c95d8262803b007481c902d08fe401a00ecc03003a367a281cd650716140a326d327085a383c69f8be51be21fbc3ec808d1c0d192e24782ee8a073564696831b1a89128e192810322e50bbe0ca84a30c960bbc0768b0108f239bc1c581df0a0618a468e8de11c7e13fc18d8e5e8947062c076819505de11e43258b0104f218a468e892109fe11b4251464b85de2c04076819503be140c3148dbd17ca347427f818b0222040c490828f20ed149e3c387d485ff0c8c1928db485df33640ca80ed16020bbc17f8e55235e39bc1c586291bc238fc60785450d2a170c72f81c10a050bfe0ca8cd905de2c0407691af04f2149c72b838b05fd149e13c879b1822390c052864d1ed9128e3cd83899bc63984721831b86c60c9408383b10fce22d2177ccd9032a03b458084a305de39546d28c0f0a8a0e1c31485c31bc10bbe17780ed032a2c0466c84a31b360e1c17fc6291ba22fe41b385c302060c942a083b11c92211437c87db265610b40b442ef99b21e6c5808cd909461ad41778c111b4e0c6c63d42ef99b20e2407681950c522c04251854d0dce0c1c14780b7085a3ad437482ef177a35d469085271b050bbe32580bf05fe2f345d882ef17b51ba63ef8b7e8d6b03b40ca86291602128c66c86b508da30446f185450b851ad607681951602128c2a68191051e02dc21690228d2f006c24c46918702196c34b862687c7106490683e28d1b02c45d941a585960692342c6ed0749192e1b383631799090e16585390de6090c390878a82af041c0ab45738a7614dc5fc455d8cc2193c01545138a261e943ce8e6e8a07157428144b9897215ca2edc681208915ce690826d1a7d157613982771c3d140e69f82791ac5128e2518d8b04f23692251c26d04e2387a177c1d9017e0e1c18f82ef0d1911b61c584a2845f1d7c2bb846b045d10ee607879918210a06607828118210836104820d06bd10b621680a7014a2ec2216cd4f01462fe2173c79f00b10a063cc8c0c82f71e6468640ed9a1603b40bd84130f5e1e5c686423d87160e146fd40f98ec24782076c17b082610ec07c80ed047a1e5c1738da6847b192c2168b0104da0e1c2b384190f2e31ec6b28911017e076435a8e430fa6021404f828101c619cc11e442d8a962c043cb8d1d1aca1f5c2708ed11e6624443f686370ece398443b91e7020a1572076c17b082603b40bd846d01f205ec1d6828f08762c042098785083209b42b581630a961d7c29887a11a3a17046b1842d09fe1c6c39c8f331cbe11d43b3810501e641f207cc43b02f6104c07c83ad031616540b1865d0a9613dc057809f23ce159c58087971a3a1f5c27084ff0a8e451473091751c861fb4082808510ee1a140498ea287830f043e840f982f603e4236c7a11b4903e607c841302f603b60768b0081f32c040bd826d070e10ec20985030a8e170c3cb87a11cde058c20c85670a961d7c8b383ab08da14c42e08741059e1c6c23a80f91e9a32e2281c42d02f511b60b184190ace152c3af85db0a6202bc2368690887705ec58086e9100e10ec28187ef103615cc325c3ad091d15ce2b988130b6e1e5c6b24017802e1eda240c017114910ee209817b0dd2201c58088050876366c6a78c6f04da07643cb80bf0c96395c3738df488770e24488843b1a42364c6cf82730c82029c1e99259011910ee2a1826d0f2e10ec4048d6518f61904053848090131b9c404443b84da0da419183b1108621148b688190b6e10ec61d480998a234dc05f8648900f0eb40c588071602165440441e383c61152404c5731012204e3cb8da690133db43f787d9014a09b404687971c85201e3cb82fb182120163cb87d78b2a3042374c17b1602104c374842c8f0b1e843cb8e6e87130e241c38c448dd31e841b48e551b4a3db41c3826d0fb61e5c4228e6f07621b9c1918df881db1e841b48c791b4a0e4c05f879704da39bc37380ed199915ce3cb8e56885b1e84607417b99b210b42098573050e1ba40bd46eb90b204da374c5670dd5182e34086c68ae7104c0bd8573085917c624584ee8ae706242b3841912221ba435a87d30f0a0a02216c42d235e34243c98d0c885b104c5cc817b031217c458085670832347427f86b50fa6027c14085930fd21fbc8b687d90c1610b41958785085a0e641bc83bf04ca15cc0468d928fa72e9499691c08d6b159c0078011122917c624f85050ad20e7c0c4854b1a3a0b3c3a085f1013e164c3f787d90d6a1e169279283121d1ad61cf8b0106f21f5c1df460b988a31e46338271011915ce6498d0c82f705ec2098b990ae60a1c580857b016e159c34786c70d8a024c31080db0cde1a048b0457b850e0e6c0f081d50d1e1b1c297c61f0a5d15ce58085470ae6366c0c48c6f017e48bc72b8eaf0fee)) (q (ReplayFast.packedGroup 6 0x1c9c1fc906686d30da41b38bfe899f040c915431b86e2133a029c2e300a60c6a24dc537093513560548b10894f129c6e0449b8152126a253c7991b7d11c614b918a88df04146dd43db89ea023429b87d50fb221ac44e84330a1615f21e3c08d1c8d079e6b5863b1ad9073692d85a080fb4a2c03e828306f2075c03e8579039a035c0c641cd80fa15b4945857916160a0c1bc839b077e078421a83db0d360e6c19684711e2e4bb426f874109ad07260f081c88157000c1e3931280ff1554584407d8af20634945846f05120de41ce83bf065a4a2c237807d0af20a241bc839d077e13ec0f3809300fe02ac434842b0e7e1b22055c28906f20e741df813109f615c42348187039a18843a287af01561464253873f214a0d4c11044a78d6e332a0e6c13109f60a24307407d80fa4a2c23782890af2129a03ec579031a4a2c1bc846f0512075c1ce83bf063a135403e81cd0a5215563ca8b068a532dd45a38b6d167623d456f44d5a51648bc23741e78ada04c40f3446fa516184c03e846d960a1e6458441e79e52079a20fc763083d0e2639782f8839f15b40e78e871df90ace31685fb0d6e1a7a0f9c2b303e507260e48389006e0d7a025c28303c20de4025444d829e3e5a214c00311220f1e31b880287130a840e583c6861b14ec24d42939a2a2e747aa8cf681bf417c87780df1f8108ce87b8fe101be418a0f2c46f0e5e23e20d7d27900320a4a03ed28b06f215e403e81e10506075c7c2818c809710a4025821c80fb01f40f2928b0af20de41198fa105120b2c0d787430c461de42fd91aa835f08cc0f282cb035e16ec37d864f0f7e1d320d7c07d251615e41bc82331f420a2427d8613022206ba119c07d251613ec0f28613065a1d1c31c8627035f024c0d780351f2d06be0d78799010a33ba0f2c07d251615e41bc81e50e9214a47d041e5a516184c03e8885051215e427d80930d8e1b2434386370cba0684001855520ba1d84226825b107d01f694581e506f2222c2bc818d04660c349458379071207940eb832d0c260e7403e442d89e2301a15dc4f11a0101f60b1807d0a720aec0be85a287131c7441e42bb8ada061c17a812d085901f62b6846d07f205f4868807c84674a2c1bc81e511164a2c049832d110a0de40f281d70ada0aec310861f0e7e1d14119846f071213641a984d502fa207442980aa84434084110485381b60bd47c186b70439207615d873f0ada4a2c1bc81e503ae0cb43a288850c3e1884119838909aa11bc26c817d06a62334309809301b63e0c10e865d10a50aee0f28885057604c4307c6c9127a10ac230874a85774a2c0f288850af20634196837903ae15e40b1839d0c1e15b436386c90cba195c21581a10aaa207415d87610a61222e2bc8fa0910f3f7c81980e121e91b561af84710daa1362149c293026922161dd928a907b1c9c39d883c90af1c9c077862283cb07948ed483d8aba1dda294c2890777184c185c83d00710796945839d06f214a4144809310ae0b2c0f2800d0c460eec0be846c83cb0b2c3ae857102c61d4c3aa90d30e561c9c3df86fb0aba07947a7881d1ba63c4418584532555215e94580930c26215a440c28303c20de498e842890fb3d147798151029e3e42439c59b240121c62d3862290db4a7426d4869831a05f45cd48658032060a431cc330f2a30c2430ccad10bb1e54655485989e213d471e87951c750f7686983dc90af20fc27a892890a74bcc7fd92c3107e02147de8f891f663f3c1158ca507a6328a41fccef0f2a33b241ec79f267920ee84b8fdf027e43021ddc74f0ea6174431185fb0b4e0eea413d20d1dcd14a61de928a88e314a4238835e903b11bc2388f4f0055135623884d509b20fec8dc430d8c3614748bb875d039a0c32157c29702060aba40cce130f2a3852409c57916c12026208840b1f991b7629d86dc900f13d407f48059eda1f6c42292908fd71fac3d2879d0f4639e23f5c7eb0f2a1e6471547eb9c5a1e7c71747e78d8e1b1430f81a08fbf0df48c247d78dfe18843aa405387ca177402947b784f209b465447af826208ca3c5c1051ca102be1f080af08891dee70e8dc10e622faa38ace0517be1cc46db41e983c207a2307c5a70b361c9c384874a8097012c925430d8ada1a4430d83810596189c28b86ed074a08cc393861f07f2183c90984df00f2237c010830d02690736901856d0c360b2c31385170dda08cc1d287270c3e0fe430784df00f204cc0e6421f815e087a226c44d098d1be65698b550e622cc20b5c16b17e10f8e1c086f70ef502b61f180ad004d1ba61fe8ad702062cd2111d2b5265a088a35ac75f03c2209a0bdc17b15ed198e3d18e588ca32dac5b183d316b11936194891c8c9713c45b645a38a2e4a022b9c6630ca200aa1f1c3e3004d140e0498054858b0014162425ba6da096c38a911a89730e2c1ca8d7e885b4a84216869e88db0fe439384da88b311bc26c442d854a3d3a1f1c4591e290e2623786d88637068411986210bc50afe630879518bd0a061408b750f3e2dca140c7950f322dc20bdc31f15f1030607680c1003a15e40c686270dda0b2c8bb82890cb60dec1ce83bf0c5e1d140f287eb0d0e00aa060c0ed003a0a044518b0103be10ec2bc8573018205ec7378e5f0ab6126a140c0ed05960c6c00e40c1857e0a0405280c086370e7c16742ff8296) (ReplayFast.packedGroup 6 0x15e43ca841309d61bd415f871707060e4c6c781e1050a1a3c36e825e8e2f0484275853701fd1bd6275807d25b214dc0ea857d10c622648b68e7719a102e619080b88dbb02f44b2857c8d8309bc1368b708d230df45df4535824a14d2342c327247119de56b8df1162d192e092812115cd055e092815684131bd45e681071805016e104805a866f0df43af86fb0b760b2c3278716811f0574232904f011e041419b46498f622f8a31cc353068a0b620f1c1e31189183e11f8f55020a34644518d04866f120c19b8b12884f082c3ed84eb0a6e1194082808f26ee109c2414435886a06f402581cb0ab9134e4518dda847b228c6cf41b7914608f2003c719000e194c323818e82171d4c18a83130c3e3ca203ed28b021601f40db83bb8f3233da0dbc61300fa33ea0b5ce290366373a048c803175901f62bc8195036e024403e91af0776228c0b58625039e2e8429b8d05093713c415541cf8a6e2b7c5b6864b039d05ae04891db036e0eec451807d074e14dc2ad87990d0a0cb4399826502d500a629b80290ab61e6418644618ab61e645b4849b15b506de2bc810b0329043626984cb0e95042e8ed8091101e1a3c44b80d700fa0e9c143917d25d64dd41a2810d077e236436080b70216076c82e8111036e140a0abc32102ad0c365da91c5061a3572014c6251772358401481ce826304c42304485992a1e6464c4471963e1e6458d4469987a190463e4045a59e01121edcacf014e2e9a0e4c00503910afe15f879d0f46320215dce291be234d2075c11f071e133a048d28b0c2603ac65180eb195a0aec2ad928b114601f429b80eb012215f42788ca48123024444d87db0c7237c45c5436b86d636bc3cf8dac86d71e543cc8daa857703ac1b58daf178a03ac03e8d250c822cac05385371eaa1fbc3ed886f113610cc6cc850b05750dae42e80eb81d61ffc94540eba516184c07542ab814a073e082830d011e142c28487ef0fda21bc43b81ce840b18fc98541cf88660dac24240eb839e01f41028d5716ca03ac94588a31ca213c40ec826918024dbc2aa87ed0fb618dc43b889b26a24c8c2be85510db61424728878b090908160e782ab174208141348df10fde1f64053808d811a33ba155c1cf1611081603e8c9881d7073c1028c01039e08145b2807d1aae09a49b780a30fde1f6407580851c6d081603e81cf0af20814140860f05560f6c60c82e7182d0f6e0ec86550aaa0f1e3208e78855735b41738d6a840b073c10282ab15be029c1348c190c820f6c5fa42ab80fa2ee2102d28b039e1a44155807d0c4a10f43f787d9103611a410282690b6e0f1a102c37103b205745ba8af1168e19041ce838d063608141328733167511a60e7807d163e11a46b086951a9511a6945869100fa073c620839d055634e46b68625087a1f6c44d87ed105e1fbc437846924d214a2234c50b08661d9c23882af1a690aae03e846918322ee456f8b8705561922234c07d0c4a10f43f787d9103611a403f85b71a3111a61958b1f18821f146b380bd0686039c13281d6887b164c6f88d6c86d718dc40e431b9be202a4971420586e619043ac8df101521fa43f78699087a206c10241cfa5161e543cc855b063601f40e78e591aa6228c7268bfd06e21b720e7d28b063619dc23481cf0e4e0e543ad8afd196a07641b58cc7052e0c3c5ca472780fa32320e7d28b06361a440e78c268d2315e40b9818c8cef0c6c322c79519f10c3e0ae87f126dd0aee27a857c82d702dc15d857d113622743ed87d90cc61a44075830f204e052c0b5431ba5160c6c322807d0ab61e641468677073a228c3998685973a3404278849b0eae34c233bc31b00fa0a3494586450f32228c4dc855b057615f444c916d199a479461746458efe0c2a27dc19d02210c6e2ad807d06362e2456380a704d22e4c187c4f5061e023218dc07d25160c6c4518469072a156c3ad857902ba06340e784fb03b237c41b887e9087a37c43ed889b093615f427a86451b8913ee27d836d0eae1b7427a8d42839f04cc19592e10c0e073a322c2971989149e31382cb0d0a1912234c6fb05c616ec19684690e5d13ee6938b0d0d2a34aa234c0b10d7a1c9c3a6431b872a156c3ca875b2516476c03e80b706361e542ad877f10b215f444d889d0fb61f642348bb715ba19dc5f944699be22c746a486951abd0c6e03e839d08d213ec9be847106362f745db8add17e62f4c13480a709ea023414b8ec10a4d11c609884fb05c60ddc19687010e661f5c4248755074a00ac1a986bd1e210c6e18d84710eae15f436f8d3288e3057427a90010faa35246f984711b950c6e0ae8b1d168a2ce40ec831b1be11ffe3ff90da903b1b6c99148039c5234a23ffc8a31d8d1f5680082c88f7f029c5bc47af8c7618fc61f472f86f61bec2dd91770e660cb41a586108d3f1bb40154691a38a198a33bc085014e09a4075466395b637c458d46399746023c68f4091812202940538ba281230244565462590462b7c0548b1e8c1f09a41388d6a8adb1e9433145438f3a33ea168c5430ffd073695081cc855f0db415742c585a20b12117c163045d12261cc848888d71d842354391872215b22b8d1770d21030603e80c08adf1c7c31244dd8742137201ec5c9007908c618f82308adb049448540d1874e03422aac3710add14a629d857c89bf17bc33b44d78d0e))) (q (q (ReplayFast.packedGroup 6 0x3e7215ed09f02963fba15cd117211605347e340f181e248ca135c603005506162a8818483ff0dc418d41fb86e209aa0b4c38506ca0ec4422815d02060a5c0b441f1888a111c1f0841d004d05a641687db02da05a415c82bd0a0e07ec0f881fe85ff4d0493342f789ce19ea179c8430a1a0bca121c4db0b4616848d341a58752090c28a93590f1a1a4c0d242ef86ea1b8c39888bf0ff90b2e16583810b0a0f0c183834b05de47fc34f877685df145c327855d0ee6069436c42c79d961e0476742c386fe148a15fc621033d0aee340845c854b188432b86c8836f1c7c14c81b6845b0e943f341b78de23c6c99884cd246906ce82e8f190d91022e14b808a802b002c4d485d706f615343ae839b050607841db80ab0da2005416183eb086a0a9400982a9110106161c0877d0e0e18ba0b5c2c70c5d03fe8929149081a3f82048cfeb07ae207a03ec0d70d5100e6061802900fa02440b5818509d606dc29d8633045a03fc1d585c10e1606cc3d283671bee049419180390cf637544208e4c836714ec2758ded024a00e46dc8841066e383469e85cb26ae06ca116c56d1c261e7c70841b797c21e945fe41859c1e1e9472a416b81fe165406140399c521fb43f282ab007237b207fd1f50123030c014807d036e476c2bb85c10b5608b4385853301222fe42ac84eb24123a6c07f4091836e030c8ed85770b5614cc116802900fa15e40b581cf1cea024437d85bb065a06142e78500812313ac2ac9353012106de01481b70f3e33e20dbc029036e33da155c321067638a207fcbd701fe2fda149c1250242313a133c2671796041c5fb4267820604146e741b7a45e030e0db80c300520eea11ec0fb01d106de0148cfa8187030c0148542818700a40db816b0ab2476c01480c3047a206470a8be122ee21042938d3d1c1a37b40d981250e1e0a4c3f4423d805201f42bc86110479030e0b58579032a00a411e8b95005233ec27580290af2030c13387e9106232d41c88cc684cf228c088837b1c5202446e78db30512189c082870f1f421cec3a390a081871d6c451811106f600a40ea832b137202dc691826519460e5465a810315fa323405181d9018508f63228cfa82d700a403e8cf2812305ac04841b78a761ffc5f040ff824a461a014c02901cf0eb4945408f86ca0e1c1334039864a19b2014d28b00fa476c01c80290b821c2c2bb822d0a6e073c07f9209011e06dc2ac84eb0afa226444d889d10f61f6c43587d9047a0aac2e58119024a070c5d383db017a09dc07342ab97b20afc5d7423d8cee0aec56741b780fa00e401491db0aee08b4180408f845a14dc0db855909d615f444c889b0fb6082c6f8808f191d06de29b8b010936356432a91af047903fe03e80ff23b600e401481cf0b821c2c2bb822d0a6e48240db8c0f180e10b49a18ccc836f14dc0db855909d60bfc5b4866316861fa4092829390f6461a0dbc1b70a6e2c041558e5e839f0e741e1402980fa03fc01c843d0a6e0a4c45182f70f320bbc31281cf0ab215f4014889b0fb637c45d042f7914610f41778b9d0ab214dc17b82ff8afa1b7c18642f788e211845b942ef887a14dc177429380fa03fc01c843d23b614dc060855905261e642be889911361f6c10588a305ee183c5d042f795be023c5b642938182156421e839d0a6e0a4c19686fb0b761ccc10882db01f62c142be889b0fb608fc5ce42938ab20a4c5ce853705561d5c26942938ab22b6c3ab8b368073476c03e803905ee0a4a15fc0a7024a18fc15f42f78f3e170438585370af2104c2ac84eb0afa226444d889d106221ec3ed886b0fb248245838ccf024a12f45cf850f059208fc052843306620ccc35882ff05ed0a4e2bc807d082613ac2ac80ff0a6e15f444d87db05262c1201cc0ff0a6e01f4211855909d615f444d87db00721e64217860f050100e607f803885df0bbc21d82ab16010cee081833a887b13ac278851311460bba217cc170f3e3062211c423085d03fe07f85950af2064c91780fe884f220c28884bc857704942e540ff81fe476c945843d0af201f430880b70a6e15c42758559084e15f444d87db05762e82308c39d11461bec19685bb0e661af4280c5010ea9109e45184271712044456380a7006a401a061c0c32009109e2ad84eb0a6e15f43ab889b0fb6109c6f88d2a8ae3228c03e8301960214dc2bc8b9919fa0c04155443d80fa03b42ac84eb0ae21894308843d1741184629b93528ae313ac2ac8795173e1e5429b857d11361f6c6f88c968a4f0dfc37d85bb06520a6430842bfa56e10ca0e0c345077d03fe29b807d01fe189c0e091770db60afc4508e17018215f444d87db0ef614dc2938bc7084e36ea293c20b0fb6033c32442c58dc61ec207fc07d01fe149c40941e386fa058c1d1832905324cc426682d71e9e3d34162818f03c5149e1ce80ed09c615c42938ba08173049405c452789d6156429b857d0a4e1d5c44d83751dbe2cea2b8c795173e149e27585590eae32fa07fc0ff018213ac313857122ee1b6c30d85510a6e0afc36e852717d637043518d8e8dbb311c5bd87ad18b5149e29b8121072e02d440387f70fb61c5215fc2890a4d097e0828dde81ff01f429b857904be104c27580ff057e1b7471740ff83aa1bd4275853719023804090838f01fd1bd661884eb0a6e1b76090839701fd097e03e92d90a6e) (ReplayFast.packedGroup 6 0xa16038849884c3113c263420f89ca1eb20fed16d10fd04c620f8130839f00a478440ff866e0cc48fc80fe839300a466d41bb805233a20c6ced70055045e3608b2881f3159c29840dd8052045a01cc3ad0071033e3d0879718fd00ee0af836f0eb20a5c3de803a80b300a402c40c38d9e11d2060c02916ce2d345b5806516d902e658482791a2d02260f083a101f2067c14281e1074203e424d81cb0392068410e4067820e040c605403985f646bc0444029807202e401483db007202e4033802903f902e601480c3017200a4033881281131a2c839858525661c6c0444067841e019c01c844b005346bc01c802880cf48bc1e1820f245e0e4401cc0390182019c3d2879919c1019e0338039018233743ce8d168183033c03380390182030c0ef84848183033c1bd80390186154c3bc86db11460374033847101821f7427887db0c32226c284852881bb019c01c846c819f019c01c830a8183019c01c8912811b2ea469e40678072030c03385791eb2063203fc31f06c5019e9458039018602348ed8f37019e03b4060807f01ba06ec3ca875b1e6e0db464b8067039d06ee79b836d007234643ac8c9900ce06ea067c0cf011b00e479b808c81bb217401c8cac819f3cdc29d80cf0fb6226c06e8039107d073e0ae87dd03b21fa432f8cce837705743ee81d90fd2197c66840dd8ab213a42be407f8072030c03f80b98af23cdc0ca406782660cac03392e080ff01fc01cd28b23b648242538579007203040e784db01720b9c25c8b9e8173129c8ed9209007203045ce82ab199900e68d791db0376476c2e0870b241215dc0b18613075a129c3af857901da156426d80b905ce00e427584b917ba10b414b838d024a0c8406e846b106e1074441826081731564269875909d6333405c838d0556049419080dd176a0d94213883689b7136c3cf8add05562d1226dcadb05562d0a269cc15055637fa0ddc1bb007112e627585590ead129e917859523e9126e14288e686c70d8c9904471973a1e645d043db841e0f6a237c8f111a107f60fe80c288d746742e542ab8a760aaa05ccdab178213ac05c42ab89d60aaa231c34325bd1186237845d8206041c5f142ab824a0aaa225ccc10f3232f20fec1fd094d0f761ee88710e11111e25c8d8f071a37ba221c65b030907c62a781f082d70d4c0b5443d8a821c12033cf5900cd0cc62708330841b001410642c58a7e0b120f4c16303d110ee87e911908fe421221ac63d1cb907360548b0e818f031c0e690d083f74bfc79781fa886718945b2442fa19245442579142885b2f0c0dd8bba88470ce431a41e783ce355a20ecc070f3e30221ebc27317110f563df8b7d18710c1624a830486ff19dc5ae420f86fe0a9c0148579041e076c0c9437f86fe0a9c01491af0615083e01c82a7005215e410782a7005246ec2ef830a860b274424b82da81233fac04883d707aa0c1220dcff31f5212dc7ec44138e860b6a1f5c27319290f3e8c988488797430425b9138877744dc25b90b8873b167c2cd873486d71bc434e8280861f1dbc7d4428da53e00aa140c6c50d8e187c04441bf865206fa014c02923b508be0a781492455039e8bb852680c70f2c2d9402980c608bc07380291ae5039e031822f01ce35e414087991af90a06031822f1642039c6bc928b0af215dc22182e71af508be0738063045e030c2ef836a845f00e4073822f2515098625e846309dd08be117830e81cf165403180e701863cdc43040e780c6039c6b78d8f0186177c3ca8d8c80c7018c57b826100c60a0405d85c10c0615dc945803903be030427585791cea15cc1468cbd05ce32fa146c37903be1b8439d874101260a347d78cbe851b02146594261850215dc03180e704c22cbc01c844316721e7c2ca8b3684c3018c14083ab04c215dc2bc8039051a4a2c2218413073a0eec69982e71a610eee29d84eb0ab2106a1cecbd30f3e2f42146c5950503018c2bc83cf051a0a040ef80c2851b018c1e78423083a4a2c1dd837b0186154c1ce83eb09ea021414683bf012605e47de442396761e6459b42818502108c3cc82e71bd5108e6f487951bcd107613882691a610fae6e687991b910f3e94583bb07873cdc06143bb80c60e42033c5751d0e181c033439199821e5465f4063a5160e440318595007208be2bb83ab065a1cb42dc8721059e024c00685731e9a3d042f1829b045e48ca1c8c06325161654187c37707560cb496441fd8fd6154c1e1406380c6030c2ef808d97421e545cf406381ce030c2ef808d0f2a2c1c046830b072a1d6c29d83bb03da0dc40ec87dd014609a41c8830f0fde1f6c31b82951036226c0fe81a7079e15d42ad853b02c615e41f5841300c64c1c2be43eb8ab613ac2be43cf86ee0cb416b82d50d3a127473183cf08890eee3ca8579192e0f7c428408d8bbe2c241f580c119321f7405187ef0fb209a404640638832018c1dd927525a24b7495c43eb8a76156427583eb1932106e9a987dc87d70c2c1ef928a87c31c040f143df873a138a1edc7a511110f0e94487ea87771a1c20c846b074a02241ef92d0872307642aa437fa512154c01c4365852e0e343c3844a867711148ef83df08350cde1988fde86670d0c8d64331901203fa18dcfe1215610147eb430d80a20fa2183c07b026d0c0609f909a857b175c2d6866e85730ae415e814f02a2)) (q (ReplayFast.packedGroup 6 0xa4003854d0216194c323818f0cb61964073842d0ad60e8c08880b700aa187c7618f190b0602c428187430e920a8c17c893b0ef23ca41a280d080ab042c01481890cb610b402a828b0d8d092608886e906a50156146842d0d8e042c073865b268a00a432c80b7000e04441d1856b0a9a194c323818f085a160c0bc809320ba015413183030492061a131c34507460ccc1c8826286a702dc758828b20f641fc801878108650a36014810b0cb2196c07380070312194c323818f0ea613f4107c01d0e9a1b6c3a984e10c6e0a341078b9316621eb45aa4339816e40147c990872102103c0fc428d812602dc08881f7006a40147c9808503f107de0fb8cb5171a32dc34a8cb283ef0c946698b91191233542188cd68053042c3298647031e196c32c80e70a3e10b40ca88a306e207dc05b8111005240448078781083d042e08593270a2106a60d486be821710b408586be841f2b1c57f820f15ed042e1468471085a188430f802b02160a2c0ca83390a9a476431a87430a42160a085c6210c3e0a340158471085a4d449918287076a0cac28c87430e6e042c1a98634851b1bb42b785170ee906a630f8621085a06a47b886ed068a0a32238c6c5085b14c42754029805211c4216454f8496483a298c54d0dca14c435b874323b114c627f93270c5215342a781a900161de408883410aee14c42da81f9016e401a2bbc4530c0a4bec2b38187031514c627f854f0352476482e85308a9f1bb437b83a483f3153c0fc42c9a64647640ca41c58dce33141c38b93088245fc68e81c5252221143ed8ce305922d643d08b04800f13fc0034575a3ce15c695a92e68adb1bdc8ec455d9b6e1e6c65e455b8b6a30b46e54251a51e0942031c2990732018a2acc3770d09074e0e980e888d71cc445f86ee873b028c1ce41cf839e07220fbc51303ee11aa25cc15d014607643e544a38b320aba02cc05916090a4e25182931be9112e18585cc884f151c17f40f98a96106407c41f783ee12e4054842683ef029c051844a83db07b40fb84328a9f07b42a7882901462fb22aad029202a051c7be45438eba118658285430f421e6c5ba441789d6116c0be8416811b144c04680a317c11176230845d178d154e5f38c170f2e30522a8c79716c90c4665e81030621153e28988288a872d3c3c98b508a7f152493d441789fa105a29dc513200d14e629c90bf220a05147ec45398a7242b40a38fbe8a7305240a88fa48a6f43ec88184031f8114ce15986bb044114c6049825a8a5302147e0452790561b22292c80b01b5140e9a2850288e304142384513814a029c5c4451183aa0652287c4db06e108b6152822c8a1b1e6c640450582723134102431b863642ac20884072275125e3cd8c1881e3125c07844c989923a92269c4c720a9128e149811f18dd11b666a8323198d11a60678c7c886b13f43e443c789ce1eb21cec36709450c4665e8107180d0c3e5ab8d9504da382217fc39723c50bce2e0871b0176180c34681f48463047c03f82f30461037606e83708373152c0dc8ba4848b13fc12242c7a01a40ac0a7903c85834a0c86b88dc84fb166c97e425d8a96479a127c393017e0bfc7704225844a41bc859814b1f5508961129089027e3f12112c14502823e6a102c205061e05440a78f8e840b3e8c858814d20d107de31280a31801079e0f381f70c7e10d20fbc3c71cb5059e5d6863d17fd05963d78c390c7a31ca093c46918e103565da820517f901163b689a9097211b431f84d2804f0594013804503ed0246090812518a5015e13e8eee808b003c01b402785060a1c160812705060d1c1aa80d5008a09241418287024e0e6c127822504ba05941a3835502ce058c0138137099a497c58587370d9a14141ce87350c521c0439c85a50c1219a468e8f65232e02446758c4d00ad097629291dd23a6058c0b29171058e0d1c1aa825c858f058c18882c70a1a143c0518ae115f23a24580450f82c62ddc5c78e89173114360b18c1b190e3a24648431182c630cc64c8b0917422b246684225824e09240b285250a56058c1cd822523ba45c426c84fd1615089618884c9049e0892188c5250a3a160c5854127850e0a0c124816506aa058c1cd812705820c4418980731559049e143828316160b04127828702c605948b88093024e3c1474f81451e7d049e0b1816522e2049c2868111044a1a9c3e186811ebd14360b1816522e20b5604985a8824f058c65e8ccd185e0c8442d4037801200dc1ac8347000618dc093400586ae001416a450184e2190a27ac5d30bb21b22278c87315c513be22986c689bf1e042f784ef0e26165c2c488b709bd13be2f788d1111e22e445684df0b0e1852100c56102421992014c029040113ae0148dfc89d300a48c644db80523baa269c02916dd12e60148b5e894f00a43d3449b80521eaa242c0290f5111c60148dd888db00a458c446b80523542227c0291a21112e0148bfa885b00a45e7442780522b6220fc0291a2510760148cfe87b700a467a437180522c0a08ac37102290b9e38582e6878716747b243a997d2029470943a1a41216c21c8c0cb08a90dee06b818a8247025c09140898c6e195c001808886cb1ecc02887d286c7173c427433787ce4b0c0238f7e8663317c3c98c5c863f38843c98e1e86171d843b1802a85f7153429c42e787524b5a155c34124b9) (ReplayFast.packedGroup 6 0x373405a84351b8d034e0dd87e922da034c0ab818e81a7034c0768175037600e40c48c4882eb184c0dd87ef103606241718c6b02f60a440ed8c6318862bac2db8c37051208b2069c1bb00721fbc43787e922da03b427e861301a633148f2838f1cee047c7238b5b1b9a05d428580bf1b3234740ed833f1c6e391431282d081a706ec27e832b0e561d4c3a785d101a6128419a819d0c023ca4143862281a71cac30981bb00721fa48b68dcd270a04640f781a480731fa48b681bb0072034c0c880ed02af124405a8156832306ec0c7c1891849055e66286e719dd034e01c87ed10ee1fa48b681bb1726002c0c488a30db6034c633843d18c9034e0dd806519de02d46734039807233140dd80d317261fb44178613055e1b6c0058157031205ee6348c6d0f2631aa0abc7e922da479467740398376034c27e8d1d09fa0cac39587530e9e17441cc82a704f613f439587530e9e1744189838906aa00e42a48130807300e40bd870881a7055c0e280d303761b9c67781910eca03b40c887ed10ee1fa48b681bb058a02d40c741c5854e04440dd85b501a60754195829109fa07e405b9009200a024c0a88f788323034c0dd82a70fd245b40c88007038a39040c488d718d6391c9c28119034b159419584fd0e56136410385a30a5606920e2c0d3000e1fa48b681bb0dce391c05a82028323001c0dd87e922da06240c8922f1c8d064663581bb0a9202d40e240d38fd220c48b681bb198a0644003818901a631ac8f28e468407062463541c5855a39020c8cb93198a0a5c19084730321034e0c4849f1066184c38580ed01a614d46214191a45e06ec3f4916d02ae38f48f2818f831231920abc9110375039e1548c9a80ff334c01cc19103761b9c66280e70c52063c59884410072083c592807f108e1f940dd83ad09c213fc27e8b5502ae0072073c1bb00721b9c66287a101ce0e1c1078b25038a13fc71d832300462e4a0e2c03901ce1a840e281ba831f06ec22081bb00721b9c662820f164a1a841d684fd0d1200741918125031e0b2c14790a91236483c1208524831f06ec01c86e7198a18a4344832309fe083c59286a1075a077c14781110b6a41d2073c20f127e310c1d5803903760eb43d085c11b2e1c8c3928523031e00746628b9306c2039c6c84039841e06ec1d681910dce33146c08b9306ce00e4191824309fe13f400e80e716aa36441018e30848706ec0c8824326ce1c0a121c03917260d9c10781bb03221b9c6c08cc5075a0c3c5ab880519ed00e65c98367037606443738cc5075a00e468e84ff09fa38e4073801c83230644677420f832246bc67741fb852200720dcc65d0d9106463cb819119d906c60dc84f7058236c20d2c74f104e1d4a0c8c79b000e33aa0bdc191172618a42da811102f638146e28c651c62002c032836d0a8a1b6c71e816d09460e5c3f48cc523c645b44dc81fb050606c20bdcb93034a05ec0c587310fda21dc3f4916d06da15044d4800b00ca18dc36d84a30f6233144dc8265039607ec6368d9907ea38da0fdc1cb1372099419580651352001c0fd8c6918c6319c6218ca709fa1cac33a808105720acc3a941fb992610d46c941cb886a2c020bdc629000e1d9465e8db71b8631246b880651b9a158c357817a834b18a46598b930a82153439887e90fda45b443b81b126560f8c1c082fb0de600540d286db18b2382c25187b11d5e4e146628e07017a046439481cb09fa090c87141b1800e334c4d4800b00ba1bdc37681f9016e188c015900b0c5a403c3538cea83232e4c31481890b6a04440c88db71c0a380c5a4853d069e1fb443b81fb1b1206c405b853a836306243148db726560bec0f486db052a128c3d881b1198a381c18e8133148d07ee0038189169218a46db834f0fda21dc3f787d9014a14f470481fb04fe34ec05e932b0db6128c3d88cc50f8a381a0c8c629022216d4003820f1c72001c5c98cf70a7a18a465e832503120644722838b0b86351c1878249a65630140f4420f8c5204442da879b19de06462a686e70882064412a8cc503f202dc191900483ef370c3988e30831f18a400384ff088233bc0c7855c835334746e1418f99a613fc2208cef17264cbc003838b031e32545828d470739063e27f84410f3633ba0bdcb590c522cc2085c4e7020a2aac82740f5901e035c347858d08b5039e092832305ed034628b82e4813b1b942ed8e8a80530f9482e856c800f13ac2a6809d000e00a40054007813a001c2758629065d02c67cb908d081e426204ec18f000e13ac993862901ea13fc04980e70312042c04e8637016203440fb817b15f5034608883390dd214a42da40b189d6039c993818f016e03d4085862909fe044404e85030c6e15341798189085a187c3a1873d0d7a02c43bc82a3068a0344758824903ee43ba04ec09d09d5063e21686590351042e27584ff085a0f9482e922723b1039e00384eb01ea13fc21a86290272044407340f588f613aa073c03520d60154610812518550156090811f199100a63a386e4800f00a400380e70222042c329864700520a3432c865b00aa001c0c780e70a3e10b413186a5016e1d4c27e905d0126083c4dc83b501ea096c0fc85b5201e47cc80840f59d0e0c5c189807b01ea04da131c05504c60a1c0c5426380aa098a146c0550216191c32d86591d86098e4dc818a80ab)))) (q (q (q (ReplayFast.packedGroup 6 0xa1c0f582972506018c11c429783d605b479b80ed02de05dc3fb87db024200ec275854b05120ef468e904b049f063c8d88305047107ae0b68f3701da05bc0bb87f70fb600ec275818905120a1c12581c7114e483c73e81eb049e34720f5c52d03d6122411c424f82da13ac01d8f370512057c8d480f10ab208e65c68c851da232fa0e3c24b25061baa0b7c16f034702f40b684eb0512159c8da88dd0d722e94941829121ad05be01d816d09d606242a58f3705120a1c91786e5077a05bc155818f23620c1460f416f82de306a0c7c16d09d606241448287022905be2b391b50ce630746188b7718660e540c7415f93a2473c0e391a8822b493c26140839cfe4c2201dc28702da3cdc27581890076020c14880ed186204541938d850dce36ba08ac28902da3cdc275803b052203b472987f70fb62e7c0818115192d020e0b684eb03120a4401d8f3705120a1c0768b9f186232ac1c6810306da0a5c3518c970a0e12e201dc16f061e057c0ec816d09d60a440418f3701da02fc249803b171d057e0b684eb0522020c0af816d1e6e03b42b08287193a03ac5c5415f89d606241438c1c810713ac0c482870106307418784eb0dce020c0af854726de1fb443b816d1e6e0a440768287064e0b144888da282bf05b479b84eb052203b414383271789020e275832b07320c3c1b7875902da3cdc14880ed050e09940ec816f02be0e4c05f8679049e1fdc3fd82390ce61e1c41081a30d7e020c39b88a7012602147c5416f89d60c3c0b68f37052203b40c48b770a8e028c0b787ed10ee0b144888c28861f05b479b84eb052203b40c48289050e0c3c3738b890672306c2a386a2867330d42138d24861f05b479b84eb052203b40c48289050e0c3c68d8c350ac20ce2187c16d1e6e13ac14880ed03120a241878c1a867303ac5c4430f8ac20e4c09084cf171105b6049828902da144c05b80851efd06b60498f7e82db06b40b683da835b0a1c651416da45e33ec003828903122e5467c830f0a8e0ce41ea80a319261fdc3ed816d122206b219cc5930fd245b46498c26864f02d43fb87db05120a1c6558b8b1da2320a155c289050e493a135c7550ea609ac363405b865a0a24399834b1e9a0de406e805b09fe16042b8809d05560c9c36383390de2168419dc09302ad0ce6196837901ba13fc2b884fd05b21d3404981810c060cce24c8156864f1d0c39e861f05b213340d092351e350aae1a582ab0d9201243a182d8813b19748f3405b81ba075419682890e660d2c1a683df06f2024c04e82ab122215c402d8332813b024c32e8327013a1c049638333043502763aa874f0d6e10ac04e432785b2051c378832702710cce0d78049028d0c9e21588ef034109063418240863718142c6430f86ea0dcc5c4426b8d9a09aa186c36704f2329a181d09720d612bc84a402f8a9200ba17cc3bb223909c666e8afb04e2327a01cc41500710bde206803885e7103c01c42e9881600e2172c4ed00710b4e272803885a3102401c42c3880e00e2160c40500710abe2018038855b100401c42a987fe00e2146c3f1007109a62088038836f0ca40db41ed8c4a07b2128c5ed04a1018e1938062808b18dc022424f84d2093a01dc38f007509fe1d48b4e84c71d7c2a1416b868605aa130c6b706c5096e6c38446800b0d2400242598ba64872122c2c301b9090e31480dc82d30c8c0b442418616179a11ec325064632ba111c7851cd908862e9830c841f007445180ec840f007403280ec840b1b0c309818a8407464c78741f989e600e20fbc8b1084a0c4c1a18220834b1c7422c41658072024c2798928810b021401c412782ca049a0a3c1a5028d05ee0bd90ee81c321f4070817b82f63f02070c1f701c236a20fbcf97029e221a0d2c1a5040907b60f68d5683df13bc0ab41df84c212620e9cc8d04e633520d4d043028641220a3c20510be050c0a38f92829b20ec0d48143029a3e9a0e2c60d0c02055a0ddc537007106a684b906b028e3e5a07fc0ff0071030e2288261091a030a0d2c141029205147cc419180ce2f52058c0390162235445440cb8bf6116a044c1e10cae02240658258831f09a4785417b81c2409a0bac31b0071055e12d803881a70f4c01c407f8982142425f4039807201fa02dc65d254500e60dd81890072016c069815711461be20abc0d31146034c02d8039172616d411f811503ee077c6a187311a4d034e02d803903762e4c069855b1b9613fc0ab8f550351055e02d8b3081a700e45c985f3037638a42a28e350e62241471d405b80b618a40dd405b81a600e45c98ced0b26027c02d889516aa3d547688e311a861e4c71c84e305121974155405b81a60cb40dd8b93007233b42c9809f185a03ec1bb88951c7a2d542b4849f073e39d43908f551da21ccc7188d4300b615cc3ef82230889034e1bb81bb01a60a6419388410942055c5ac81751c6a1c0427f874f0eaa133416b87290e3e3aec174833a82eb00e45c9823d047d055e069803903a62e4a069c1bb01d22e4c01c80d301f630b442081bb02ae13e45ac823f1a3a38d20abc1bb0a920ddc380832d09fe1d543a785fd0e6a0a7436982d71a3a0b4a069c0d3037503a6196824481a71524380832d01d213fc79580930a0900e60dd803902ae062462481bb0c52034a0abc1bb01a6153494481bb01a6019401c87e922da) (ReplayFast.packedGroup 6 0x3f8a0b3cb9106462e3a06ac0d5171218fc0b3416b9812040c0afcddd020a2f4a084c3e50bba0f3482e85e104ce1ba40428fe71fc60cdc0008767014a144c15b810917a504ce8a5913d25f64312095c51726fa062a085c1190a2a145c27e933281eb076487a40bd8e56109205cc5b308720cd2057c8390ce102b62298439038502260d0818c80fb02141444059832a016403a809d04ca02e407a81e11722041403e8cdf112a1fb44178877011202b41be8cb1058a007409980ae815b07841d181630d6a0d7c05685b081130dd40f083a3052a0d0c14c82a1196202f4371808903b901f62a681e9070201f40b5877c80fb01f40f440f5817208e407a800719bd03d605c8c89172208e403a809d021632c432684dd01e9042e02c884d0fda21dc0ca933b058a07ec0e940b9832a09cc05c827f0472326400380e58f2e325a05cc27900ea058c04e826503c2039414c8247102a07a40568d150f2e02e2072c19500ea09e402c809d24062e7465e8325017a092468a40bd8eca0e82057c4fd104a0e8c8e1880f112e04bc24c40ad87460d243b080ac80b301d404e8265015e016466b8cdf017a07840f4818500fb198403e40bd800e08e202cc0af04e6016405e8007192d02f602c920300e9016613c8059015e08e40f5932f1a290166057807504ca073c20e81c9089e078413c844300b102be03a809d0eca02bc0e4827900b24ce493840af9222027437381ff19ad02b604482cc80eb01d426d8eb1049e4c9c1368cab013a15ac6ad8797195901d626d8075003a13f4056809d00ea007428b937c815b1b9426d407589b615ac03a84e711ca09da03ac4db013a3ac45c8856b049e0e8c1328085015a061c05e80af19aa19748f781b90e9201d439e81f6815f136c758824f264e337c0528f550fde1f6407240ad89b6093c0428eb117224c9c66f8375023202b40578cd512021f8a057c4db013a3ac45c8824f264e337c1ba810b02aa09dc08183e1196102b6758824f0cba027408c812f0256042c13b80af03e2115404b80ac82b710bc1e584b1095a42f206ec2b121390276049815f010a3f0406e832f04860274042815f19aa064c1b48b9503f2056a06ec093013a062c06e8265043e07ac1118cd6843f0cbc121808502ca034c12a8fcd036616c20c9c0dd044607aa0acc0d3185103760ac81cf0a1e078413280dc82f713d492a415989fe05643e1801c82b3021404982e51fbd037e3aa8f2b04420d6a04ec265013a143c0e781e101bb3e140c9409d8556024c13280dd013a114c148860a813b02744968308813b0a4400e82650126027475880dd01be05640af821f02f6162c0f786b70bf1087e04980dd04ca18dc0018eb102be0cbc14e86f1043e1b1c12982571df20d841148cd7198619f45c8422984e6088c1eb867d190d087e3a4873f01a21b620acc265013a3b54758409d8a96099432e8159043e06e40c5856b06124b1404e415984ca486c0dc85fb0126037414882a5003a05641148d41048108a6148801d05ca021404980dd02be202c1148125198508a67d187491f51056617280850ce6057c1368d410482327409281590fc245b447592bf045232b40fa8c228483095c120415f852e08f4274831d060a13fc27e815f0555037e14082bf01bd057e2a582650ace10641b58617061e3ac40af868f10ea3c7c920852e861f0df432e8574860b0a5c49984e8852f0ebc11e84e9063a024c2368305052e1c0418788c705b608843aa430f998602141ad84a5003a0b940928b911f52029477692651f010a5e182808508da0ebc11e831d0126465c14b430588da02141d7823d09d20c7404984ff232e335c0698fcc852f335c144c1f9052d08f611e8cc3064232c206fc1ef0d8e13d40cf40dd81ba0c3c155826501b6021406f86c9060a13fc2c581571f9a4bb47d888db04563ac40dc8288860b099406d858b01fd037e13280dd0556001c04283050e921d0c39e857f01be3f9c7f483af19be1d9c7f186b71fca1e2445e43058556099431080dd01b60c7c1828f9f01ba0aac1328007061e02147e692a305523f5c17292ed01da3ec43e1822b11b60a2218fc6b71d15037613280dc861f02147c34305809a34741f442ab849e08e40f0818b04ca3e1206ec0dd09d20cbc06f429781a63f3a144c27701a6328a143d12d22860abc7f4427f847220cc75840998ace026486b861c8133159c3388099245909de66b826d194909c6052827f22f61e4c67b424f8f6e09c211cc23904ee09e4644423987d63372111c00704e609b46478ca51a063d5c0ffc7971a0907ae66b82791a0107667dd82f721e5068e01282f125c9063e62b879318a905de08e84f682df05bc18f879b044505be73887851c4505b6172841a822b13fc996403b80760dc4144828702da152c0c481150d720a440d8411586e2159c8da8911022905b6144803b06e202dc5798ac715fa02a40b689a9160e190481a416d80762bf4563828915e60a1c57a81d904ca18dc0ff40e383120dc2041c09301fd00ee0d1808509d600ec0b6854b0aca160c04987c30832063c7408082813f158c33f403b82da3cdc076816f04ca05dc3fd87d90076027c04280e2807705b4275818902de3cdc076812103d604e41de81770fee1f6c68e904b007605b4275854b1e6e0a2412741eb82da3cdc076816f02ee1fdc3ed803b0512)) (q (ReplayFast.packedGroup 6 0x13aa014c02909d5093e47284ea849b249c275424985f613aa123c36509d5005600a84ea848b1f4c2754241924213aa11dc68909d508e62fc84ea84632374275422f8f8613aa114c91109d5088e1ec84ea84431b94275400b801613aa10fcdb109d5083674584ea840347bc27541fd9a3a13aa0eacba509d5073699584ea83974c9c27541b78aca13aa0dac4f909d5069e27f84ea834b13f427541a18ace13aa0cec54909d5066e2b484ea831f15ac2754189831213aa0bbc58309d505c62c084ea82d31534275415d8a9613aa0aac57f09d5047e27585f91b6213f4340411da25a3fa41799158822f13ac268804123224702085c4eb0ace0c242a586b723ce47545d2410185a23fa207ec4eb0832152c2b3817703624a0c08e827d1f6d03ae0428460819f033c0d040e98b9e11f2071c73d066503068e084ea80df2744743806f02ae49fc00791e880df01bc97840a18bb203fa04fc8d5001e468a048d31b0a4d01e6092818f012101a63c98e1a80cb119427381b4808b045c13682791b5500e6709879b1cb9005e04f801715f20114374832b06e21b9c01c8b05011e15140c4806500161b6c0348b0100f202845b682ff1669028627381050f5a2cea03ccc29078e2b92034c371011e00e4582804506561ba40c4843500cb0dc4373854500d20284032807916021e4c2b284fd0e562ce43a787531dea174438487e903fa0692050cb6d0f262daa03cc10500c9011601c8b0506e2023c1bb8189065a090c05086e703ae06dc0228b0100d203045b5810516e901161b8837705320e64121832d09fa1cac05e81bf04060674300807923d20cfc2258045078503061cc83770f2618ec1ba8265053215145b688950fe623a43b886db26620b5c0d38d4d041a3a3458f40a184860dc40c48039160a005c5a08b4515ce22543f4879310f62d1c24f82050e162c043258561230d00e600b8371011e001c01d809f00720624196805b0e66128457380b702aa465c1c18b41168a08040fc80d3160213f48174039813e001c00b808f0dd200e45a08b2d168a07e406986e3090e21e43f985f28073027c1b8803b0dd204441cc832b03aa075c1a1803901421b2405b8f19011e00fc0fc8afe814313f40d9807f0d9100e604f837100761ba40eb834303aa0cac1cc8111000e417415e803909fa01fc3a68449067501fe39e8093062a0c4c03c80b0807300ec0eb832b0e9e024c395844903b1005e1b88911002e00e4071807f000e30a45b68b6b071e047c8f2856324561fdc37487db00b60dfa03fc07f013f24441b8407f960a038c01c8017011e15146148b6d0f262dac8f282430fee1b5c59a403986e2062401c406596760bbc5ba4039802e00e4121806500b62c145848793160d01a6578879315dd019617081cd15c100e600b803900ca11dc08883fd06e2023c003800b160a11dc01481f901a6424c84786a70e864242032c47706e201942a69351001618b42eb86ed0b4200ac2fd80290675019600b803980ca023c2a28039094501965728b39013e2cea01cc6e3160d005e00b837103122b8200bc20516020e3c00b808f0a8a478c57b4017840a2c041b8849f0e1601943bf83ad011e0624074801701822bbc1c78790802f0e7c1b8873300762c14196818906ee0814580849f0e162b841ba8759024a0a9c0ae838f0ac21244100922b0fee1fec3fc80fb020203f43ed88e10336219c41a87bb0b261ff405086db05b20a540b882fd045e052c25e807f08ce01a400b88cb0b5e234c01c408f86e205a457680eb16962b540478b650ad201945b186e7040a2cfc580838f040223945ae408f82d22bb42b18397011e2ccc0758b4b15aa0ddc196824316c61e4c582803b0e66075c1a58b3f023e19fc915931716b903ae0478b3301d62d941108b05011e2ccc121821e81d7090c114408f81d62d8c04788a316ba0dc40328b6502d22bb456a81050395023e0758b63000e2c145a5808f0f362d92047c16915da2d2c0758b6304460dc43738205167e2c04047823b05ce2c9a075c16915da0dc40858b650dce081459f8b010ac203ac56a410b82d22bb41cb8563021608c4580410b82d22bb42b1839706e2159427e858315aa03ac267810b167d08c609084cf15a9088e5a58325044508a63cb8b6282d30dc40c48b4b02d22d941148b630f36001c58242298aa205a61b883ab0b2a2c140b48b15078a087a0b4c595160a0eac0b48b33048a087a047c32306e24afc8b68843011e2c549938b0504de08c4111c24316650886917848e843f1e845b1416995aa09d41b881690dce2cfa105cafd01a62bfa0ffc93d04d5073657c8af3158e2bf41268b0882ab073456740a996c62b740548b1c820b139c2a0810508ca157c09080b50fee1fe410587e50f76120c0aa82af097507ee580813902221ba432590708173117c05c41f79ed22bea0f8d01b207a052481541eba1f6442c17b8fc083a7074c89541c383863f920d1c5f703450776180813283b307648918fcd0586446a0ecc1d905ee0abc89c41d99fae0aa47ef41cf839e449a0e1c1c32251074e7f382f7229d073e89e82af1fc5008e5ff80231c9d072687d8fc105e644320e1c2af227d06e63a48412819f033c286846883430cc46304195855e42f20bbc54b02ee2e943e9827d001e12642fc4193a2823f9c157912a831b0bcc7f3418585e6) (ReplayFast.packedGroup 6 0x15c2061c1a7258a013406187110482047c15981d4819705f411840c3804e062a03fc121019d00de05c8037034e01fc01b81a5034e25240ae88d50932435c2d3859b043e0f04254845106ba1d3205cc0271a8101fe00792a7258a1d3201bc1a5034e252422f802708721324007932d006e3504154403786ae0d447ba4027834a069c03f8189019606c408a92b51292071c013800b0e9a0b6c05c84c9006a343c007932d006e3b8c15440279292057495391750bba435c009835d043e030c0138010822b06c4049807f022a0ac20e3c1a700ab4ad402a41b18196024c03f81a5034e23540cac1810b510456049807f034e00dc1218104806f032c01b803b012601fc0c481a5034e03b405c85a9030201e486b934681730694065809300fe069c05c8105822216a2065c0370076024c03f8189034a069c06581570e861cf4005833d01da16a406e84fb00f1037685b81951f4d032e0d392b5012601fc2d48055893a04449198377230500de049807f034e032c01b85a902ae044424e92b505bd00de065817102aa06940d38055129203743a6849d254e45d42ee803721ae004c1ae80c3236903764a484c90036003c9a5932d022a06c202ac0930196069422f807f0312069c15881c9028a050402a8609093206047cb405583920ac418b811d00aa0bb461040cb812606940d3873d067a032c34088d501ba006406d8017802e2b1a06ec00f258a091410f825d25060edc15940cb8e86002c39e8155012601fc0c481a5034e032c06e92c51e32003c026810501b6071c8f4831704be07ea0e3c39b077e0d1423192ae820b013400881d50832115c1db868f24a5037608880ed050e06ec0c9825f010a037401a8f8e81bb12dc0a08f9481971d0c0c481a706ee1ccc16f834b0736175416c83cf099a016c08786230042032a03fc1a500fe06242a7407f834a069c0c4824b02721e3c1cc8191056e055c3a185c5034a06240c8813907320adc0ab8743001603b40c981bb0c66069c125878f038e01fc41584f10002022406e8767020901fe0c48191034a04e41cc81a704961e3c01d81d7068610840ab803500fd071e0c48191034a071c1db88a700c24a94118425f95fe2c1c3718af6838f06940e380c08323069412581a7258a00ca0b5c06704be06420afcb05002e023c31d8adc820f057c153810702d504166ee8bd3189604146f5421da11a3e5c157909484173f042268fde80f3048403c411586f204541ac821d034e4ad208ac2cd01f102be25b8fa68067069403083f3034e03c4105831b054200cc04283f6806701841f980af0112069c078820b06360a8495a80011fc23f5c2e386ad0bd6185445587b9241600cc7e087471fcd02be03081a704160c6c0aa905d022a004c05742a185424262105c1a700c2082c15e823907cd0afe19482da857b01840d3820b002620e422d42a185424252105c20b0b190a7e21b905c841725242cd821f0fa2004c41c4061a3f6055c265831b053e01840be821e80c3055c265829f00c201960d38189003a021457f8afb04160194563423785d60af2030c1570996117c7d8831b1fca3f8421c829f0b1a179408e86a70f0205f47c3823700c220342c7429f82ae132c14f86a502710af635384de853f055c2658139060e0a7c210839903150ade1838139053e1082158cfa721860bcc85b42ad80761b1a155c2d1218508961a480f8839f144c0d641b5896e3f5a0c2c1cf036a0612044c1850112073c0dac1b51e324b1402681d4836b06d47f182c3034e452a0dac089227906160448fe322a60b4489e4133802e2b12044c1b5026606148a9402b8d7600ac044828a83bb2c1400b8adf0f262b720dacfe3026606d417b8171229506d60da88d504424a940ee822504d3069c0c041dd8e9208820dac1a5044104ce7b2813303ba06d40fe825784ba10640d0815d0be2131c15441b5826606d40eecf771e96174c23e41b5a24e04cc7b281b503ba095c78c9152836b04cc0da81dd813e454a0dac51902c204cc1fc822125f606d49588f19214604fc866416182663f4c7fa85d302c20f941f4819d001e23540db81b502ed05862e98e9d1eca075407c804d0fa2122c0fe41339fc6449c15681dd08be0aac46392b11292067424a848b213604fc13483ef1eca3d9c876800122ba04cc22880330c0a4194400915b10960582155cf650555077613483ef1eca06d426281dd1ece03e20eed2b107ca166c0ee42ad84d2452a155cf670552122c07c42a983aa03e402687d10b3e166c34b84748203024c8ac810122850a861688f96807300e467b429d8d96068a0f2c8d90e7e094a09ac2a303ca04d214bc7971a050a5631d8e1484ef13d41f4418d9fee06347ea426f8a262c120efc07703bd096617c8259095a12bc85d42598ea242d2107d045044107ce13b826e833f1344118415b8bfa45448a182c305523fa489682590f6a088c107806d02b500ae015819f084503760f980dc8523215c13a886c84a316fc12842898d5a2c12140c797199d09fe1b38ca684ef09dc13f9124807300e43d087931c2909fe154913a84ef09bc16082e9223509d62e880ef0e9d09be8919139055a452212ec25d09d5045608a84ea805f00bc27540df81be13aa04cc09909d506c60d884ea84d723042754207840e13aa068c0d109d5095e29f84ea84a71fd427540f981f2))) (q (q (ReplayFast.packedGroup 6 0x17a403080350561006e00087490e8e004c0d28003004e024c01480370e82047422f86a106360ac4019801300021d240d28003004e024c18d82b1000e03b409290d7001e006c01840378b7e16f489540339f6200962f48615244a0092014c01300021d24892801300021d043a481a50006009c049811d08be001c3508747063a00a413280ed0066435c24c85e5013a0ac47ae8f6121d6455c8aa85c9006b1e040cc86cb096a12cc1788713119e234424088b911e218ac2c7849b094e08d43b587690f820ec2019c01300021d240d28027012601ec158800f00361d0408e845f1fc243ac178803180021d240d38085007a044c1948af88053004c00087410e92069400180270126047422f87470d8e07bc18d82b121ee43ac8ab906304660bc411586cb03460484750402780021d2419d8013834e00043a480030126001c0d2801300a24cb435f808901e2009c0c090d6804f00043a4807100021d243a08101034a03b43a384b71fae01ac8a0401380021d240d281a700260a847788eef02e2252402382a88027000c00380010e821d240d281a7002603b40198029006a2524013803104ad004e04e80290026015c74a40299d3204fc7804013834e4cb404e800f002641747d6829f00021d043a481a50052082401a84d301f100d60808071027e06d2014c1a7265a003c009905d1f5a176414f92b500021d1c3a08749034a0afc0198155032e0f0426985a7020201c4965813f1f623f9c7eb80af0539000e00087470e92069c001875d02d205e4005824304760b2401a8347006e00a4023845d06221e6c0b54047a65a003c00985d9243a0a7c150815509a6065a01bc001000600d43a48037010200f404e82b0806f000c0008747006a08ec121800b0e92069c049818d1f9a3e5c22e831108fe1e6c0338dde800700dc02e80790312000412a81a5034e011c07584611d32058c0b88155000621cc2ce92fb0932077c0c08019030e036c7cb834b0682084416e804e800706940d38095265a011c000818904aa03ac74c816302e205548d8841900ca000c10c82171f2e01bc0274047850a011c4394079806e01740d38095265a01e40c5409d80021d24019407980021d043a481a506560cf403080ed012601e41584095834a117c0d38013001e415424c90d70342166c2d2827d10e6087c0d5815d2362106412392b5243a02540c581bd002102560ae81a702c60624228834904c601bc042804f1d09017601b809300021d240ab81a7265a01441508fad053e4ad43a081010e8e06940aa805d02c6062412a804f08c205bc15f90590c2e01bc042809d00660d2405788171f710176000874902ae014415081a7256a1d1c3a081a5049601c402e832d06560cf403c820880bb013c02e905925a501c605c8fa6809f0c4408387a108b900de0498037009d01be0d281a70c2e0b72027c18500021d243a381a501da013c35691571fc201ae3b38085160d013e00087490e82040458280851fae00cc05740378126022400087470e92069c01b825d009e0214035912522ae1d9c328406b810a0a22027cfe1031a3f34356876719ee034c732403d827e4264179908c806f02240d280010e92069c4a48027010a00c415482891ec500c6109803100ad009e4a48e991d2a0aa2001c24101f900060008037004e069401e825d009e000c23c82b30482062a001c03d000200dc12e85cf034a013c2fd830b0c5a042c31b80c10e7a1d0c013870d035608542b980030546062c07c80cd0e220904063404f8832068415d8238807b000401b8027034a069c01e815700660ac402785a91a82019607c818101e64152023c07121ae045c10f403d800200f4038806b046100f60c18037018200060378065008e00f40d2800108be00dc04981c9028a02547e68fb104a23f8204ac001008e069c0d28027006e117c01e80950252072408e82ed062e046a04ac1c9028a0c5c149801d1f9a04840ac407f85023342037c047000200dc0d281a7063218240ca80e280cb00040d288d5008e46040d3819480bb01fc0b7404f8392051474c404780024a94019403d807a069400091810b52069401e800104d2235201ec037056200040d2807121ae215422f90af2186429c86382372191000601b8001007a024c06e403d804e069400e803d006e1cf404981bb050e05140da403d806e0cea01ac1a7005b090c08840058b9e13c431181cd00b9000601b8027034a069c000813905c200140dd81570e861cf40c982870d9600b410e814b056a3f5c7e685f508fe234c46192f70e261e040e188110592022414b87671c3500b6125878e800b06942a780018126009c0d2801d02fe05f40b98037034e06ec0ab87430e7a064c002878f03020124088802d009e246c21281c500ca074411380011fae3e1c7bf828d012a032421f87ce800b00dc0ab873d050e1d0c0c986cb0376009c01a82a70372001431c804702963e1c7e688d3118623243e691c7007a0694037891b1dda07dc0b380b3014a06b2037c73d02e61a442128f03039e01bc11380c4808f00dc10e4035806e06ec01381a5034e00d4058812f047900de0d38037008e0f3478c91970f66042415040b9855642f2023c0370172011c0cf40c3a1861ab486240b98172030c0d38104818700dc06581908173030c05c80330b5102e605c81a700a248cc91a829b044a) (ReplayFast.packedGroup 6 0x14045e24027814a238c0304015801e04cc052801500a10096000802d005e009c0128555029205147c0402f82860504814402d8002406480a8151029e3dec01380258452010a010c189003e18cc000802501f600a4076859d004207c40af81e701aa049c05a87f70fb608fc0074029914600b2012c1a10312007c319800100260092013d0051ffa0524804402581da167401082c7024e048480c8ffd029e4052010c00f00ae09ba00fc39900020adc1358073026e03dc00081fd003e092c1cc82b70a9e00bc01083ed03b1008600082750eaa177407f401f849608a43c7401597061e4c5c240118342004c00740098342004a003c001000e1a3c0d0800903160014014824f041a083c049803b0af60ab40ed8111016e1a0407080788013001c34780d70419001e00385950022001c0c7824f001200540e58e82802f00140008f19003e1d5200ac0091d62024c1458007031e000401481b301e90046003818f0052001c0048075031e00040128005049e05dc0498085003a04ac7dd8fc109ae0a2c029823c80130624003c00700121a2c0c583790076000402d82a5000a07fc03585328013001c000818b041a0054107807700b9001e0d080290316001c04981a1016e0004110851b0a3a06740108009041a083c03b80d9013601dc01d88d5002201e2004c0070126005c05b803b01b600242298513004d008601d86c70d92494435b80a0800b0004002802100e100ae335804d0aa500860d080290002001404980ff004208a44a4401b88c2006c03e800a8043024c0db8005000207f407f824f003e1ecc086814c80170104043879b00d10016015800b01261d1400081a103fa004c1278005001e3c64042808922de05940e98767009239946048f97004209fc083832d1c3500ae00580930e7e00ac00081fd031608a401280591e32007407a82530d7605f4106402b8002002c00380930e8a1cfc196832b0076062401581fd045200240d98111010a0b940ec814d01da0fec09a81af045a073a015d0250062221a005c0930e8a1cfc18e8001007e00cc005805f065a0cac19e818900de0b943258fa90056011a02fc0070c423a0c0fa818a8017002c39f805e8017024c3a2800103fa002a01fc079007d002e005800502be022203cc1b70002080400b403f836e1cfc00080790c4205dc129818b0a3205f401f8ea905c60e9203cc2050e8a118416480030009017e0d0818b00261704230404d8f42125a025c907087900e60d4814f029240fa019c01d001603b2018c015031500a60008200802b025c00181230166013401180030312416c05b82830312068405b801920b600e41bc80ab002a481c02583b70b9e0f241308667037a458402f92ec801f006c00783bd000200a413a80311126003a018c029001206840bb929d208900a6007801b077a00a4000910d2292053c0a8814921323f843e390c28053006c0078001077a002467b86ad0052443c8a5814f02a2052484d8fe30f8e030a014c00919ee1a9c000801b001e0ef43aa81890b3a4cd41419111229a054410692231fc9003e049800919ee023c0428fbb001e008635886ab1fc609847f2400f9f761acc7f04009803600ec018802104ee06cc0bd800f045e069c004809f01a200a2010c0930042008e00080fe8043006c049808f006200ec2ff802109321a0401140218062006c01d808f0852024c0d0822f07f600cc22986c501d2173c000818900720174337863100224d540ed81e502220382008c18900020084008810f01c20cac19683b30772202c36a405d831200ec1bc857b240e016c0088091043500e605b857b20b500ce11780310bfe006c0478085012600ec06d80b700923e5c02982668063006c01d81a10062093c0d940318062024c0ec81570d6e1d0c04488af032500c6000820e8047006406d401b8002023c0428039004a00740db822f040a05dc095801b0066096c01883d1079a01e482e801f036605843aa8fe704ca1d9c18e80231c2500c600080830037000401c8025003a06dc0bb812b031608bc78c805d012611b407a81eb00360cbc39f87450f05009600084ab012608a40458f1900f60094018408b81fe25240ba40398002023c0428cf70072066c3198205049e081c0c5808b05ca02ec2e080ad1fbe3ba472583cd259e246c0f9830321821cdc39f8141087502561bb832d07320a6439581bf017a080c13d408b9c1a1e84727405780ae1e4c0f6407b8002024c0ec4079800201c6049817480df062409c406b869a0702033c26d1b5901966ce80a5178501865d08cfb014a2c2202bc0a900ae144c0518bfe80bb016404740578152144c6aa405198ea02945c34047810a2b82020ce691cce1e8470e403f83160cbc0be87c4807b0e149484037967a2b445a78b4d06ea19f201ac4d515a100ce34782ad06f60bd2015caf915ee022c584401b8d7a188430f802b0a42006a018c01d0d0208a40fe8031041a1aec35b80db011e00fc1698afe806307f4110819d129100a636384f521ae1814185800f01f20fa2013d03320620b0c7bf40258032126446a859b24aa03fc09180410131006e30f802b0a3205da009c0010499000e0fe800180021d1c3a08749063a069400186a1000e004c013845f01260474014803700361b1c13280ed013a0ac401882f3004a43a2018c037031a3ec474b8e931fca)) (q (ReplayFast.packedGroup 5 0x9e00081fd002e003400e8021004e17ec124800f0016034c1699122804f0084002833b0046009c304843908a646f439a4021800a00040fe80bb0b821c6c2ab80ad005a00c400b833a803f012471780370d31004e0e682490e6e0082001c003002300340c54003800207f400680030026007c114811104420024007802b0022002c027805306ce1f6c422803d00fe04ac00e802989ce425a00fc5c107560b3c07780bb0026007c2ee80ad0675007e00685c107560b3c0778633065e007a009c013075600140204013801a000c009801d000207f4121800f0056004402983670fb6211401e807f03c61b6c380804b0015004e00081fd0486003c00682050c9a00ac02983670fb62114008803d00fd004600987970089000e00182430021000e0f083a7101e035c0018011049207a434d813a802346bc006802e800700444078119235e003444b812d00b200a4015805300061fb402187e5064a040c0a94029839a4b540f44011800207f4008401b807601440144007800e006a005c0070015000e1868002809f001c0274039800e00e40014059810a000a02bc51300050116003804480ab001c0f3402b800e00aa029cf6d000501461398002809b029c0014049800e38b2023c0070b39010e0038cbc807f001c147403b84f2000a01bc2951c5d004e001800704f2019a001c1a1000e0034001877f00261182001c03b001a2d4400182cb007d000e003800d00762b44001808f160a2d3c31d8229169a00dc2358b2e806f003401d8229169a2b445a78205160218cc59e803715d2158433f4041a5a60b3c07786ff003d00de114803b001a18cc1028b010756170416780ef0dfe007c18e8036807f003401d8b1115a2001c01d8003011e2c1432a91af164500ee0048007160a1e84583403984e200aa01ac19d01bd00ce0ce81308063000437e402f800e16c2016c00104e900a60038c94804f0004869402580021d3a011c0010ea5007e0008754802b023401a808e801b00140d0824f002a000400f8009000e008c021818100aa06248db8291001a03b446a825902da0abc29c40238012000400a82d5004601bc102800303ba0214105402380da06249a740218c120cea00fc0030126005c011401580020054395875304ea1d3c25582e1075a001c04a80930c4617ec2ff822302b604441ee82b90eca1e042c8846f0909005600081fd003e001c00a401f8312007c00080b700320edc031818301ce051a00ac1a10312007c319800100420edc0128027028e488c0098001028e0204076800f002a07740908561014a00b401480bf17821e4c032402980724132013c029001e009c0ee402d982e) (q (ReplayFast.packedGroup 3 0x4f4898902f00aa01340724011800a00040fe800d235e006c01f8009001e07f405b80572045001600081fd001a001400e82e500b202dc00a801e800b00040fe8205001a005c00480270015000e00081fd001a000c0088163000a008400c8025002e335c013824900260fe401185fb082d009e0fc800f0072001c0698865205d0096002800103fa00cc01a40198452006200fc0931f010066006801d004200040fe8017003e004c00780390016034c169902f0032060c003401f804e00040fe8017001a00740108005004a1b6c00f800d0002090c66b811108ba00a200fc00f005600e400580d305a644cc89b8781003d) (ReplayFast.packedGroup 0 0x114800300120044002800103fa0034023800f0016005c00380d303f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30283 : (runProg 6 (evenMask 217) (s30283,get4 s30283 0) p30283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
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
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h12 h20 h40 h64 h72 h76 h78 h80 h84 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z6904,(R u1 Z3 1)⟩,⟨Z1118,Z4402,Z1118,Z1118⟩,⟨Z1821,(R Z5164 u78 78),Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z5707,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z141,Z3721,Z7238,Z141⟩,⟨(R Z1227 u20 20),Z4614,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2157,Z5312,Z2157,Z2157⟩,⟨(R u103 Z2816 103),Z5960,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4002 u72 72),Z7694,(R u12 Z470 12)⟩,⟨Z1391,(R (R (R Z4793 u20 20) u72 72) u84 84),Z1391,Z1391⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5399 u20 20) u84 84),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u124 Z2988 124),(R (R Z6264 u40 40) u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4203,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1535 93),(R Z5068 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2474 80),(R Z5522 u100 100),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3216 64),Z6724,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,Z6971,(R u65 Z28 65)⟩,⟨Z1145,Z4467,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5196 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2665 124),Z5741,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z256,Z3764,Z7276,Z256⟩,⟨(R u93 Z1293 93),Z4680,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2184,(R (R (R Z5330 u20 20) u84 84) u100 100),Z2184,Z2184⟩,⟨Z2840,Z6018,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z519 12),(R Z4036 u72 72),Z7739,(R u12 Z519 12)⟩,⟨(R u12 Z1416 12),(R Z4813 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2319 109),Z5425,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3030 124),Z6410,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4250,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R (R (R Z5087 u20 20) u78 78) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z5567,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3279 64),Z6767,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7041,(R u65 Z62 65)⟩,⟨Z1175,Z4520,Z1175,Z1175⟩,⟨(R Z1971 u104 104),Z5221,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2754,(R Z5777 u100 100),Z2754,Z2754⟩⟩,⟨⟨Z321,Z3830,(R (R Z7370 u40 40) u104 104),Z321⟩,⟨Z1336,Z4731,Z1336,Z1336⟩,⟨Z2214,(R (R Z5351 u20 20) u84 84),Z2214,Z2214⟩,⟨(R Z2888 u128 128),Z6073,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4138 u78 78),(R (R Z7773 u40 40) u104 104),(R u12 Z568 12)⟩,⟨(R u93 Z1484 93),(R Z4842 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),(R Z5464 u100 100),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3088 124),Z6534,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z954,(R (R Z4297 u20 20) u84 84),Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5111 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z5607,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,(R (R Z6831 u40 40) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R (R Z7145 u40 40) u104 104),(R u1 Z100 1)⟩,⟨Z1199,(R Z4564 u100 100),Z1199,Z1199⟩,⟨(R u103 Z2029 103),Z5267,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2778,Z5842,Z2778,Z2778⟩⟩,⟨⟨Z365,Z3874,(R (R Z7543 u40 40) u104 104),Z365⟩,⟨Z1360,(R (R (R Z4768 u20 20) u72 72) u84 84),Z1360,Z1360⟩,⟨Z2242,(R (R Z5372 u20 20) u84 84),Z2242,Z2242⟩,⟨Z2964,Z6156,Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4168 u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1500,(R Z4872 u72 72),Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z5493,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6607 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),Z4342,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,(R Z5139 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z5639,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3432,(R (R Z6857 u40 40) u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z6910,(R u1 Z8 1)⟩,⟨Z1122,Z4418,Z1122,Z1122⟩,⟨Z1828,(R Z5176 u78 78),Z1828,Z1828⟩,⟨(R u113 Z2615 113),(R Z5713 u100 100),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3729,Z7243,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1242,Z4619,Z1242,Z1242⟩,⟨Z2162,(R (R Z5316 u20 20) u84 84),Z2162,Z2162⟩,⟨Z2820,Z5978,Z2820,Z2820⟩⟩,⟨⟨Z478,(R Z4007 u72 72),Z7702,Z478⟩,⟨Z1400,(R (R (R Z4798 u20 20) u72 72) u84 84),Z1400,Z1400⟩,⟨(R u45 Z2302 45),(R (R Z5404 u20 20) u84 84),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2997,Z6286,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z813 80),Z4211,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5073 u20 20) u78 78) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2492 49),(R Z5532 u100 100),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3258 u128 128),Z6741,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z6985,(R u65 Z32 65)⟩,⟨Z1149,Z4480,Z1149,Z1149⟩,⟨Z1941,(R (R Z5201 u20 20) u84 84),Z1941,Z1941⟩,⟨(R u49 Z2687 49),Z5746,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z267,Z3793,Z7332,Z267⟩,⟨Z1309,Z4694,Z1309,Z1309⟩,⟨Z2188,(R (R Z5336 u20 20) u84 84),Z2188,Z2188⟩,⟨Z2847,Z6034,Z2847,Z2847⟩⟩,⟨⟨Z531,(R Z4046 u72 72),(R (R Z7744 u40 40) u104 104),Z531⟩,⟨(R u124 Z1443 124),(R Z4824 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2323 109),Z5434,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3034 124),Z6422,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z900,(R (R Z4258 u20 20) u84 84),Z900,Z900⟩,⟨(R u93 Z1594 93),(R Z5091 u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z5577,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 (R Z3287 u60 60) 64),Z6772,(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z7057,(R u65 Z66 65)⟩,⟨Z1180,Z4538,Z1180,Z1180⟩,⟨Z1975,(R Z5237 u100 100),Z1975,Z1975⟩,⟨Z2763,Z5796,Z2763,Z2763⟩⟩,⟨⟨(R Z326 u39 39),Z3848,(R (R Z7375 u40 40) u104 104),(R Z326 u39 39)⟩,⟨Z1345,(R (R Z4753 u72 72) u78 78),Z1345,Z1345⟩,⟨Z2223,(R (R Z5357 u20 20) u84 84),Z2223,Z2223⟩,⟨(R (R Z2892 u104 104) u128 128),Z6084,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4144 u78 78),(R (R Z7797 u40 40) u104 104),(R u12 Z575 12)⟩,⟨(R u93 Z1488 93),(R (R Z4849 u72 72) u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R Z5471 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3098 124),Z6544,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z979,(R (R Z4310 u20 20) u84 84),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5117 u78 78) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R Z5613 u100 100),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,Z6836,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,Z7177,(R u1 Z104 1)⟩,⟨Z1204,(R Z4576 u100 100),Z1204,Z1204⟩,⟨(R u109 Z2110 109),(R Z5273 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,Z5852,Z2782,Z2782⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3879,(R (R Z7589 u40 40) u104 104),(R (R Z378 u16 16) u40 40)⟩,⟨Z1368,(R Z4773 u72 72),Z1368,Z1368⟩,⟨Z2247,(R (R (R Z5377 u20 20) u84 84) u100 100),Z2247,Z2247⟩,⟨(R Z2970 u60 60),Z6190,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4175 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1504 29),(R Z4885 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),Z5502,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3170 64),(R (R Z6614 u40 40) u104 104),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4352,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1761 u100 100),(R Z5146 u78 78),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2577 49),Z5649,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3451,(R (R Z6861 u40 40) u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z6915,(R u65 Z20 65)⟩,⟨Z1134,Z4442,Z1134,Z1134⟩,⟨Z1838,(R Z5182 u78 78),Z1838,Z1838⟩,⟨Z2628,Z5721,Z2628,Z2628⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z3738,Z7251,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4656,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2171,(R (R Z5321 u20 20) u84 84),Z2171,Z2171⟩,⟨(R u103 Z2827 103),Z5996,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4016 u72 72),(R (R Z7708 u40 40) u104 104),(R (R Z508 u76 76) u78 78)⟩,⟨Z1407,(R Z4802 u72 72),Z1407,Z1407⟩,⟨(R u45 Z2308 45),(R (R Z5410 u20 20) u84 84),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3020 u60 60),Z6362,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4226,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1566 29),(R (R (R Z5077 u20 20) u78 78) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),(R Z5544 u100 100),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3263,Z6752,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R (R Z7001 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z1160,Z4491,Z1160,Z1160⟩,⟨(R Z1947 u40 40),(R (R Z5206 u20 20) u84 84),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2714 113),(R Z5754 u100 100),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3800,Z7346,(R (R Z294 u72 72) u78 78)⟩,⟨Z1321,Z4706,Z1321,Z1321⟩,⟨Z2199,(R (R Z5341 u20 20) u84 84),Z2199,Z2199⟩,⟨(R u64 Z2855 64),Z6050,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z556,(R Z4123 u78 78),Z7749,Z556⟩,⟨(R u29 Z1468 29),(R (R Z4828 u72 72) u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z5439,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,Z6454,Z3043,Z3043⟩⟩,⟨⟨Z926,(R (R (R Z4274 u20 20) u84 84) u100 100),Z926,Z926⟩,⟨(R Z1627 u16 16),(R Z5096 u78 78),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),(R Z5588 u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,(R (R Z6810 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,Z7066,(R u65 Z70 65)⟩,⟨Z1186,Z4547,Z1186,Z1186⟩,⟨(R u103 Z2021 103),Z5252,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2770,Z5801,Z2770,Z2770⟩⟩,⟨⟨Z343,Z3853,(R (R Z7504 u40 40) u104 104),Z343⟩,⟨Z1350,(R (R Z4757 u72 72) u78 78),Z1350,Z1350⟩,⟨Z2233,(R (R Z5362 u20 20) u84 84),Z2233,Z2233⟩,⟨(R u113 Z2928 113),Z6106,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4151 u78 78) u100 100),(R (R Z7801 u40 40) u104 104),(R u12 Z585 12)⟩,⟨(R u93 Z1492 93),(R Z4858 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),Z5476,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3102 124),(R (R Z6572 u40 40) u104 104),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z985 u84 84),Z4316,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1712,(R Z5123 u78 78),Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z5619,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,Z6842,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3679,Z7185,(R u65 Z118 65)⟩,⟨Z1211,(R Z4588 u100 100),Z1211,Z1211⟩,⟨(R u109 Z2122 109),Z5281,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,Z5862,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z434 65),Z3889,Z7636,(R u65 Z434 65)⟩,⟨Z1380,(R Z4783 u72 72),Z1380,Z1380⟩,⟨(R u12 Z2255 12),(R (R Z5383 u20 20) u84 84),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u124 Z2976 124),(R (R Z6204 u40 40) u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z696,(R Z4184 u78 78),Z696,Z696⟩,⟨(R u29 Z1508 29),(R Z4899 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),(R Z5511 u100 100),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3183,(R (R Z6622 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z1101,Z4366,Z1101,Z1101⟩,⟨Z1774,(R (R Z5153 u78 78) u100 100),Z1774,Z1774⟩,⟨(R u49 Z2587 49),(R Z5666 u100 100),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3456,Z6866,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,Z6925,(R u65 Z24 65)⟩,⟨Z1141,Z4462,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5192 u78 78),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z5734,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R (R Z7266 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z4670,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2178,(R (R Z5326 u20 20) u84 84),Z2178,Z2178⟩,⟨Z2831,(R (R Z6000 u40 40) u104 104),Z2831,Z2831⟩⟩,⟨⟨Z512,(R Z4027 u72 72),Z7715,Z512⟩,⟨Z1411,(R Z4808 u72 72),Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R (R Z5417 u20 20) u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3024 u60 60),(R (R Z6372 u40 40) u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4238,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R (R (R Z5082 u20 20) u78 78) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R Z5550 u100 100),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3272 64),Z6757,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R (R Z7013 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z1169,Z4506,Z1169,Z1169⟩,⟨Z1957,Z5213,Z1957,Z1957⟩,⟨Z2742,(R Z5770 u100 100),Z2742,Z2742⟩⟩,⟨⟨(R Z298 u78 78),Z3821,Z7355,(R Z298 u78 78)⟩,⟨Z1328,Z4716,Z1328,Z1328⟩,⟨Z2210,(R (R Z5346 u20 20) u84 84),Z2210,Z2210⟩,⟨Z2870,Z6062,Z2870,Z2870⟩⟩,⟨⟨(R Z561 u76 76),(R Z4131 u78 78),(R (R Z7769 u40 40) u104 104),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),(R Z4836 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z5453,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3081 124),Z6494,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4293 u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u80 Z1644 80),(R Z5101 u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2522,Z5599,Z2522,Z2522⟩,⟨Z3328,Z6820,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R (R Z7110 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z1195,(R Z4555 u100 100),Z1195,Z1195⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5258 u100 100),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2774,Z5812,Z2774,Z2774⟩⟩,⟨⟨(R Z347 u72 72),Z3857,(R (R Z7539 u40 40) u104 104),(R Z347 u72 72)⟩,⟨Z1356,(R (R Z4763 u72 72) u78 78),Z1356,Z1356⟩,⟨Z2238,(R (R Z5367 u20 20) u84 84),Z2238,Z2238⟩,⟨Z2942,Z6134,Z2942,Z2942⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4162 u78 78),(R (R Z7806 u40 40) u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z4866 u72 72) u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z5488,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6602 u40 40) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u29 Z1044 29),Z4327,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,(R Z5131 u78 78),Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z5633,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,Z6849,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,Z7231,(R u65 Z128 65)⟩,⟨Z1221,Z4599,Z1221,Z1221⟩,⟨Z2150,Z5299,Z2150,Z2150⟩,⟨(R Z2810 u39 39),Z5871,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z3986 u20 20) u72 72) u84 84),Z7670,(R u65 Z452 65)⟩,⟨Z1384,(R (R (R Z4787 u20 20) u72 72) u84 84),Z1384,Z1384⟩,⟨Z2269,(R (R Z5388 u20 20) u84 84),Z2269,Z2269⟩,⟨(R u124 Z2984 124),Z6242,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4190 u20 20) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5058 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z5517,Z2435,Z2435⟩,⟨(R Z3207 u128 128),Z6714,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1111,Z4379,Z1111,Z1111⟩,⟨(R u103 Z1808 103),(R Z5159 u78 78),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),Z5694,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3463,(R (R Z6893 u40 40) u104 104),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z6905,(R u1 Z4 1)⟩,⟨Z1119,Z4406,Z1119,Z1119⟩,⟨Z1822,(R Z5172 u78 78),Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z5708 u100 100),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3722,(R (R Z7240 u40 40) u104 104),(R u12 Z152 12)⟩,⟨Z1229,Z4615,Z1229,Z1229⟩,⟨Z2158,(R (R Z5313 u20 20) u84 84),Z2158,Z2158⟩,⟨Z2817,Z5962,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z471 12),(R Z4003 u72 72),(R (R Z7697 u40 40) u104 104),(R u12 Z471 12)⟩,⟨Z1394,(R (R (R Z4794 u20 20) u72 72) u84 84),Z1394,Z1394⟩,⟨(R u45 Z2298 45),(R (R Z5401 u20 20) u84 84),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2989,Z6270,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z758 80),Z4206,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1553,(R Z5069 u78 78),Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u128 128),Z5526,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3228,Z6735,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,(R (R Z6974 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z1146,Z4471,Z1146,Z1146⟩,⟨Z1924,(R (R Z5197 u20 20) u84 84),Z1924,Z1924⟩,⟨(R (R Z2677 u84 84) u100 100),Z5742,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z261,Z3765,Z7278,Z261⟩,⟨(R u93 Z1299 93),Z4686,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2185,(R (R Z5331 u20 20) u84 84),Z2185,Z2185⟩,⟨Z2841,Z6020,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z520 12),(R Z4042 u72 72),(R (R Z7741 u40 40) u104 104),(R u12 Z520 12)⟩,⟨(R u12 Z1419 12),(R Z4815 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2320 109),Z5426,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3031 124),Z6414,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4251,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5088 u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z5571,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3280 64),Z6768,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z7042,(R u65 Z63 65)⟩,⟨Z1177,Z4527,Z1177,Z1177⟩,⟨(R Z1972 u104 104),(R Z5225 u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2756,(R Z5778 u100 100),Z2756,Z2756⟩⟩,⟨⟨(R Z323 u39 39),Z3842,(R (R Z7371 u40 40) u104 104),(R Z323 u39 39)⟩,⟨Z1337,Z4732,Z1337,Z1337⟩,⟨Z2215,(R (R Z5352 u20 20) u84 84),Z2215,Z2215⟩,⟨(R Z2889 u104 104),Z6074,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4139 u78 78),(R (R Z7774 u40 40) u104 104),(R u12 Z569 12)⟩,⟨(R u93 Z1485 93),(R Z4845 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R Z5466 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3092 124),Z6536,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4298 u20 20) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5113 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),(R Z5608 u100 100),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,Z6832,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,(R (R Z7146 u40 40) u104 104),(R u1 Z101 1)⟩,⟨Z1200,(R Z4567 u100 100),Z1200,Z1200⟩,⟨Z2083,(R Z5268 u100 100),Z2083,Z2083⟩,⟨Z2779,Z5846,Z2779,Z2779⟩⟩,⟨⟨(R Z374 u16 16),Z3875,(R (R Z7544 u40 40) u104 104),(R Z374 u16 16)⟩,⟨Z1362,(R Z4769 u72 72),Z1362,Z1362⟩,⟨Z2243,(R (R (R Z5373 u20 20) u84 84) u100 100),Z2243,Z2243⟩,⟨Z2965,Z6170,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4170 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R Z4874 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),Z5495,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6608 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),Z4343,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1758,(R Z5141 u78 78),Z1758,Z1758⟩,⟨Z2574,Z5642,Z2574,Z2574⟩,⟨Z3433,(R (R Z6858 u40 40) u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,Z6911,(R u1 Z11 1)⟩,⟨Z1124,Z4422,Z1124,Z1124⟩,⟨Z1832,(R Z5177 u78 78),Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R Z5716 u100 100),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3733,Z7244,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4620,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2164,(R (R (R Z5317 u20 20) u84 84) u100 100),Z2164,Z2164⟩,⟨(R u103 Z2821 103),Z5986,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z505,(R Z4008 u72 72),(R (R Z7705 u40 40) u104 104),Z505⟩,⟨Z1402,(R Z4799 u72 72),Z1402,Z1402⟩,⟨(R u45 Z2303 45),(R (R Z5406 u20 20) u84 84),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2999,Z6350,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4215 u100 100),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z5074 u20 20) u78 78) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2493 49),Z5536,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3259 u128 128),Z6743,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z6987,(R u65 Z34 65)⟩,⟨Z1154,Z4486,Z1154,Z1154⟩,⟨Z1943,(R (R Z5202 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u49 Z2693 49),Z5748,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z270,Z3794,Z7340,Z270⟩,⟨Z1310,Z4696,Z1310,Z1310⟩,⟨Z2189,(R (R Z5338 u20 20) u84 84),Z2189,Z2189⟩,⟨(R u64 Z2849 64),Z6035,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z550,(R Z4047 u72 72),(R (R Z7745 u40 40) u104 104),Z550⟩,⟨(R u124 Z1446 124),(R Z4825 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2324 109),Z5436,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3035 124),Z6426,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4262 u20 20) u84 84),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1595 93),(R (R Z5092 u78 78) u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),Z5582,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R Z3289 u60 60) 64),Z6774,(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R (R Z7060 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z1181,Z4539,Z1181,Z1181⟩,⟨(R Z1976 u104 104),Z5245,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2764,Z5797,Z2764,Z2764⟩⟩,⟨⟨Z340,Z3849,Z7378,Z340⟩,⟨Z1347,(R (R Z4754 u72 72) u78 78),Z1347,Z1347⟩,⟨Z2224,(R (R Z5358 u20 20) u84 84),Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z6086,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4146 u78 78),(R (R Z7798 u40 40) u104 104),(R u12 Z579 12)⟩,⟨(R u93 Z1489 93),(R Z4850 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R Z5472 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6552,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z980,(R (R Z4311 u20 20) u84 84),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5118 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R Z5615 u100 100),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,Z6839,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R (R Z7180 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1205,(R Z4583 u100 100),Z1205,Z1205⟩,⟨(R u109 Z2115 109),(R Z5275 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,Z5856,Z2783,Z2783⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3880,(R (R Z7606 u40 40) u104 104),(R (R Z379 u16 16) u40 40)⟩,⟨Z1369,(R (R Z4774 u72 72) u100 100),Z1369,Z1369⟩,⟨(R u12 Z2249 12),(R (R (R Z5378 u20 20) u84 84) u100 100),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2972 u60 60),Z6194,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4176 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1505 29),(R Z4887 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z5505,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3171 64),(R (R Z6616 u40 40) u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z1091,Z4362,Z1091,Z1091⟩,⟨(R Z1762 u100 100),(R Z5147 u78 78),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2578 49),Z5652,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3452,Z6863,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z6920,(R u65 Z21 65)⟩,⟨Z1135,Z4443,Z1135,Z1135⟩,⟨(R Z1840 u40 40),(R Z5186 u78 78),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2649 u60 60),Z5723,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z3739,Z7253,(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4659,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2175,(R (R Z5322 u20 20) u84 84),Z2175,Z2175⟩,⟨Z2828,(R (R Z5997 u40 40) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R Z509 u76 76),(R Z4022 u72 72),(R (R Z7709 u40 40) u104 104),(R Z509 u76 76)⟩,⟨Z1408,(R (R Z4803 u72 72) u100 100),Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R (R Z5411 u20 20) u84 84),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3021 u60 60),Z6366,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4227,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),(R (R (R (R Z5078 u20 20) u78 78) u84 84) u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),(R Z5545 u100 100),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 Z3266 64),Z6753,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R (R Z7009 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z1161,Z4494,Z1161,Z1161⟩,⟨(R Z1948 u40 40),(R (R Z5207 u20 20) u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2720 113),(R Z5755 u100 100),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3811,Z7348,(R (R Z295 u72 72) u78 78)⟩,⟨Z1322,Z4708,Z1322,Z1322⟩,⟨Z2205,(R (R (R Z5342 u20 20) u84 84) u100 100),Z2205,Z2205⟩,⟨(R u64 Z2858 64),Z6054,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z557,(R (R (R Z4126 u20 20) u78 78) u84 84),Z7750,Z557⟩,⟨(R u29 Z1469 29),(R Z4829 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z5441,Z2329,Z2329⟩,⟨Z3044,(R (R Z6462 u40 40) u104 104),Z3044,Z3044⟩⟩,⟨⟨Z927,(R (R (R Z4276 u20 20) u84 84) u100 100),Z927,Z927⟩,⟨(R u80 Z1638 80),(R Z5097 u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2518 113),Z5589,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3320,Z6811,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,Z7083,(R u65 Z71 65)⟩,⟨Z1190,Z4550,Z1190,Z1190⟩,⟨(R u103 Z2022 103),Z5254,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2771,Z5802,Z2771,Z2771⟩⟩,⟨⟨(R u103 Z344 103),Z3854,(R (R Z7514 u40 40) u104 104),(R u103 Z344 103)⟩,⟨Z1353,(R (R (R Z4758 u72 72) u78 78) u100 100),Z1353,Z1353⟩,⟨Z2235,(R (R (R Z5363 u20 20) u84 84) u100 100),Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6114,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4152 u78 78) u100 100),(R (R Z7803 u40 40) u104 104),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z4859 u72 72) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z5477,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6576,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z986 u84 84),Z4318,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1723,(R Z5125 u78 78),Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z5620,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3392,Z6843,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R (R Z7207 u40 40) u104 104),(R u65 Z125 65)⟩,⟨Z1215,Z4594,Z1215,Z1215⟩,⟨(R u109 Z2128 109),Z5283,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z5864,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3979 u72 72) u78 78),(R (R Z7644 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1381,(R (R (R Z4784 u20 20) u72 72) u84 84),Z1381,Z1381⟩,⟨(R u12 Z2257 12),(R (R Z5384 u20 20) u84 84),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2978,Z6206,Z2978,Z2978⟩⟩,⟨⟨Z724,(R Z4186 u78 78),Z724,Z724⟩,⟨(R u29 Z1509 29),(R Z4900 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5512,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3201,(R (R Z6624 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z1102,Z4367,Z1102,Z1102⟩,⟨(R Z1788 u39 39),(R (R Z5155 u78 78) u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),(R Z5670 u100 100),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3458,Z6867,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z6927,(R u65 Z25 65)⟩,⟨Z1142,Z4463,Z1142,Z1142⟩,⟨(R u109 Z1905 109),(R (R Z5193 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2653 u20 20) u60 60),Z5736,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R (R Z7267 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z4671,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R (R Z5327 u20 20) u84 84),Z2180,Z2180⟩,⟨(R u103 Z2832 103),Z6004,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4028 u72 72),(R (R Z7733 u40 40) u104 104),(R u12 Z513 12)⟩,⟨Z1412,(R Z4809 u72 72),Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z5419,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3026 124),Z6382,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4240,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),(R (R (R Z5083 u20 20) u78 78) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z5553,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3273 64),Z6759,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R (R Z7014 u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z1170,Z4510,Z1170,Z1170⟩,⟨Z1967,Z5216,Z1967,Z1967⟩,⟨Z2748,(R Z5772 u100 100),Z2748,Z2748⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3823,Z7360,(R (R Z299 u72 72) u78 78)⟩,⟨Z1329,Z4718,Z1329,Z1329⟩,⟨Z2211,(R (R Z5347 u20 20) u84 84),Z2211,Z2211⟩,⟨Z2873,Z6066,Z2873,Z2873⟩⟩,⟨⟨(R Z562 u76 76),(R Z4132 u78 78),(R (R Z7770 u40 40) u104 104),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),(R Z4837 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),(R Z5454 u100 100),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3082 124),(R (R Z6502 u40 40) u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4294 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1646 80),(R Z5104 u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2523 49),Z5601,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3333,(R (R Z6821 u40 40) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,Z7111,(R u1 Z90 1)⟩,⟨Z1196,(R Z4556 u100 100),Z1196,Z1196⟩,⟨(R (R u103 Z2026 103) u104 104),Z5261,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2775,Z5813,Z2775,Z2775⟩⟩,⟨⟨Z354,Z3861,(R (R Z7540 u40 40) u104 104),Z354⟩,⟨Z1357,(R (R Z4764 u72 72) u78 78),Z1357,Z1357⟩,⟨Z2239,(R (R Z5368 u20 20) u84 84),Z2239,Z2239⟩,⟨Z2946,(R (R Z6138 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4163 u78 78),(R (R Z7808 u40 40) u104 104),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z4867 u72 72) u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z5489,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6604 u40 40) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4332 u100 100),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1736,(R Z5132 u78 78),Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z5634,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,Z6850,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,Z7234,(R u65 Z129 65)⟩,⟨(R Z1223 u20 20),Z4600,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2151,Z5302,Z2151,Z2151⟩,⟨(R Z2811 u39 39),(R (R Z5922 u40 40) u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z459,(R Z3991 u72 72),(R (R Z7689 u40 40) u104 104),Z459⟩,⟨Z1385,(R (R (R Z4788 u20 20) u72 72) u84 84),Z1385,Z1385⟩,⟨(R u124 Z2271 124),(R (R Z5389 u20 20) u84 84),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z2985 124),Z6250,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4194,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5062 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 Z2441 64),Z5519,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R Z3208 u128 128),Z6715,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1114,Z4386,Z1114,Z1114⟩,⟨(R u103 Z1809 103),(R Z5160 u78 78),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2602 113),Z5697,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,Z6894,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,Z6906,(R u1 Z6 1)⟩,⟨Z1120,Z4414,Z1120,Z1120⟩,⟨Z1826,(R Z5173 u78 78),Z1826,Z1826⟩,⟨(R u113 Z2613 113),(R Z5710 u100 100),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3724,Z7241,(R u12 Z159 12)⟩,⟨Z1231,Z4616,Z1231,Z1231⟩,⟨Z2159,(R (R Z5314 u20 20) u84 84),Z2159,Z2159⟩,⟨Z2818,Z5964,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z472 12),(R Z4004 u72 72),Z7698,(R u12 Z472 12)⟩,⟨Z1395,(R (R (R Z4795 u20 20) u72 72) u84 84),Z1395,Z1395⟩,⟨(R u45 Z2299 45),(R (R Z5402 u20 20) u84 84),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,Z6278,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z759 80),Z4207,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1554 29),(R Z5071 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z5530,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3229,Z6736,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z6975,(R u65 Z30 65)⟩,⟨Z1147,Z4478,Z1147,Z1147⟩,⟨Z1930,(R (R (R Z5198 u20 20) u84 84) u100 100),Z1930,Z1930⟩,⟨Z2681,Z5743,Z2681,Z2681⟩⟩,⟨⟨Z262,Z3767,(R (R Z7312 u40 40) u104 104),Z262⟩,⟨Z1304,Z4687,Z1304,Z1304⟩,⟨Z2186,(R (R Z5333 u20 20) u84 84),Z2186,Z2186⟩,⟨Z2844,Z6022,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z522 12),(R Z4043 u72 72),(R (R Z7742 u40 40) u104 104),(R u12 Z522 12)⟩,⟨(R u12 Z1425 12),(R (R Z4816 u72 72) u100 100),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2321 109),Z5430,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3032 124),(R (R Z6418 u40 40) u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4254 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5089 u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z5573,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3284 64),Z6770,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7055,(R u65 Z64 65)⟩,⟨Z1178,Z4531,Z1178,Z1178⟩,⟨(R Z1973 u104 104),Z5229,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2757,(R Z5785 u100 100),Z2757,Z2757⟩⟩,⟨⟨(R Z324 u39 39),Z3843,(R (R Z7372 u40 40) u104 104),(R Z324 u39 39)⟩,⟨Z1341,(R (R Z4751 u72 72) u78 78),Z1341,Z1341⟩,⟨Z2217,(R (R (R Z5353 u20 20) u84 84) u100 100),Z2217,Z2217⟩,⟨(R (R Z2890 u104 104) u128 128),Z6078,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4142 u78 78),Z7776,(R u12 Z573 12)⟩,⟨(R u93 Z1486 93),(R Z4847 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R Z5467 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3093 124),(R (R Z6538 u40 40) u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4306 u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5114 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R Z5610 u100 100),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,Z6834,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3654,(R (R Z7147 u40 40) u104 104),(R u1 Z102 1)⟩,⟨Z1201,(R Z4568 u100 100),Z1201,Z1201⟩,⟨(R u45 Z2084 45),(R Z5270 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,Z5848,Z2780,Z2780⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3876,Z7547,(R (R Z375 u16 16) u40 40)⟩,⟨Z1363,(R Z4771 u72 72),Z1363,Z1363⟩,⟨Z2244,(R (R (R Z5375 u20 20) u84 84) u100 100),Z2244,Z2244⟩,⟨(R Z2967 u60 60),Z6178,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4172 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z4875 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z5498,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3158,(R (R Z6610 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1077 93),Z4347,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1759 u100 100),(R Z5142 u78 78),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2575,Z5643,Z2575,Z2575⟩,⟨Z3434,(R (R Z6859 u40 40) u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z6912,(R u1 Z18 1)⟩,⟨Z1132,Z4427,Z1132,Z1132⟩,⟨Z1833,(R Z5178 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z5718,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3735,(R (R Z7249 u40 40) u104 104),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4651,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2165,(R (R Z5318 u20 20) u84 84),Z2165,Z2165⟩,⟨Z2822,Z5990,Z2822,Z2822⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4012 u72 72) u100 100),(R (R Z7706 u40 40) u104 104),(R (R Z506 u76 76) u78 78)⟩,⟨Z1403,(R Z4800 u72 72),Z1403,Z1403⟩,⟨(R u45 Z2304 45),(R (R Z5407 u20 20) u84 84),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3017,Z6354,Z3017,Z3017⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4218,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5075 u20 20) u78 78) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),Z5540,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3260 u128 128),Z6745,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R (R Z6993 u40 40) u104 104),Z35⟩,⟨Z1155,Z4487,Z1155,Z1155⟩,⟨(R Z1945 u40 40),(R (R Z5203 u20 20) u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2708 113),Z5749,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,Z3797,Z7344,Z283⟩,⟨Z1315,Z4702,Z1315,Z1315⟩,⟨Z2197,(R (R Z5339 u20 20) u84 84),Z2197,Z2197⟩,⟨(R u64 Z2851 64),Z6038,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z551,(R Z4048 u72 72),(R (R Z7746 u40 40) u104 104),Z551⟩,⟨(R u124 Z1452 124),(R Z4826 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),Z5437,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3038,Z6434,Z3038,Z3038⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4270 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,(R Z5093 u78 78),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z5583,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,(R (R Z6798 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7061,(R u65 Z68 65)⟩,⟨Z1183,Z4540,Z1183,Z1183⟩,⟨(R u103 Z2015 103),(R Z5248 u100 100),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2768,Z5798,Z2768,Z2768⟩⟩,⟨⟨(R u103 Z341 103),Z3850,Z7383,(R u103 Z341 103)⟩,⟨Z1348,(R (R Z4755 u72 72) u78 78),Z1348,Z1348⟩,⟨Z2225,(R (R Z5359 u20 20) u84 84),Z2225,Z2225⟩,⟨(R u113 Z2921 113),Z6090,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4147 u78 78),(R (R Z7799 u40 40) u104 104),(R u12 Z580 12)⟩,⟨(R u93 Z1490 93),(R Z4852 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z5474,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6554,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4312 u20 20) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5121 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R Z5616 u100 100),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,(R (R Z6840 u40 40) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,Z7181,(R u65 Z116 65)⟩,⟨Z1209,(R Z4584 u100 100),Z1209,Z1209⟩,⟨(R u109 Z2116 109),(R Z5276 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2784,Z5858,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R (R Z7607 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1370,(R Z4775 u72 72),Z1370,Z1370⟩,⟨(R u12 Z2251 12),(R (R (R Z5380 u20 20) u84 84) u100 100),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z2973 124),Z6198,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4182 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),(R Z4888 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5508,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 Z3173 64),(R (R Z6618 u40 40) u104 104),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z1095,Z4363,Z1095,Z1095⟩,⟨Z1763,(R (R Z5148 u78 78) u100 100),Z1763,Z1763⟩,⟨(R u49 Z2579 49),Z5654,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3454,Z6864,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z6921,(R u65 Z22 65)⟩,⟨Z1137,Z4447,Z1137,Z1137⟩,⟨(R Z1844 u40 40),(R Z5188 u78 78),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2650 u20 20) u60 60),Z5724,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,(R (R Z7257 u40 40) u104 104),(R u1 Z195 1)⟩,⟨Z1254,Z4660,Z1254,Z1254⟩,⟨Z2176,(R (R Z5323 u20 20) u84 84),Z2176,Z2176⟩,⟨(R u103 Z2829 103),(R (R Z5998 u40 40) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4023 u72 72),Z7713,(R Z510 u78 78)⟩,⟨Z1409,(R Z4804 u72 72),Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R (R Z5413 u20 20) u84 84),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3022 u60 60),Z6368,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4231,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z5079 u20 20) u78 78) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2498 49),(R Z5547 u100 100),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3267 64),Z6755,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R (R Z7011 u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z1166,Z4499,Z1166,Z1166⟩,⟨(R Z1950 u40 40),Z5208,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2731,(R Z5759 u100 100),Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),Z3813,Z7353,(R Z296 u72 72)⟩,⟨Z1323,Z4714,Z1323,Z1323⟩,⟨Z2208,(R (R Z5343 u20 20) u84 84),Z2208,Z2208⟩,⟨(R Z2863 u40 40),Z6055,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4127 u20 20) u78 78) u84 84),Z7751,(R Z559 u76 76)⟩,⟨(R u29 Z1470 29),(R Z4831 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z5442,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3051,(R (R Z6464 u40 40) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z928,(R (R Z4280 u20 20) u84 84),Z928,Z928⟩,⟨(R u80 Z1640 80),(R Z5098 u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2519 113),Z5592,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3326,Z6813,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3642,(R (R Z7087 u40 40) u104 104),Z87⟩,⟨Z1193,Z4551,Z1193,Z1193⟩,⟨(R u103 Z2023 103),Z5256,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2772,Z5803,Z2772,Z2772⟩⟩,⟨⟨(R u103 Z345 103),Z3855,(R (R Z7523 u40 40) u104 104),(R u103 Z345 103)⟩,⟨Z1354,(R (R Z4759 u72 72) u78 78),Z1354,Z1354⟩,⟨Z2236,(R (R Z5364 u20 20) u84 84),Z2236,Z2236⟩,⟨(R u113 Z2934 113),Z6118,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4155 u78 78),(R (R Z7804 u40 40) u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z4861 u72 72) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2381 u78 78),Z5479,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6586,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z988,Z4322,Z988,Z988⟩,⟨Z1727,(R Z5126 u78 78),Z1727,Z1727⟩,⟨(R u113 Z2552 113),Z5621,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3393,Z6845,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,Z7227,(R u65 Z126 65)⟩,⟨Z1216,Z4595,Z1216,Z1216⟩,⟨Z2133,Z5284,Z2133,Z2133⟩,⟨Z2796,Z5865,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3980 u72 72) u78 78),(R (R Z7660 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1382,(R (R (R Z4785 u20 20) u72 72) u84 84),Z1382,Z1382⟩,⟨(R u12 Z2260 12),(R (R Z5385 u20 20) u84 84),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2979,Z6218,Z2979,Z2979⟩⟩,⟨⟨(R Z745 u16 16),(R Z4187 u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1510 29),(R Z4903 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5515,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3205 u128 128),Z6641,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1107,Z4370,Z1107,Z1107⟩,⟨Z1789,(R (R Z5156 u78 78) u100 100),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z5674,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3460,Z6869,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,Z6948,(R u65 Z26 65)⟩,⟨Z1143,Z4464,Z1143,Z1143⟩,⟨(R u109 Z1906 109),(R (R Z5194 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2654 u20 20) u60 60),Z5737,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z244,Z3761,(R (R Z7269 u40 40) u104 104),Z244⟩,⟨(R u93 Z1287 93),Z4672,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R (R Z5328 u20 20) u84 84),Z2182,Z2182⟩,⟨(R u103 Z2833 103),Z6012,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4030 u72 72),Z7734,(R u12 Z515 12)⟩,⟨Z1413,(R Z4811 u72 72),Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z5422,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3028 124),Z6386,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4246,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),(R (R (R Z5084 u20 20) u78 78) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z5557,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3274 64),Z6760,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z7017,(R u1 Z44 1)⟩,⟨Z1172,(R Z4515 u100 100),Z1172,Z1172⟩,⟨Z1968,Z5218,Z1968,Z1968⟩,⟨Z2749,(R Z5773 u100 100),Z2749,Z2749⟩⟩,⟨⟨Z300,Z3825,(R (R Z7362 u40 40) u104 104),Z300⟩,⟨Z1330,Z4720,Z1330,Z1330⟩,⟨Z2212,(R (R Z5348 u20 20) u84 84),Z2212,Z2212⟩,⟨Z2879,(R (R Z6070 u40 40) u104 104),Z2879,Z2879⟩⟩,⟨⟨(R Z563 u76 76),(R Z4134 u78 78),(R (R Z7771 u40 40) u104 104),(R Z563 u76 76)⟩,⟨(R u29 Z1477 29),(R Z4838 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z5455,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3086 124),(R (R Z6504 u40 40) u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4295 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1649 80),(R Z5109 u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2524 49),Z5602,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3335,Z6822,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,Z7116,(R u1 Z91 1)⟩,⟨Z1197,(R Z4562 u100 100),Z1197,Z1197⟩,⟨(R (R u103 Z2027 103) u104 104),Z5264,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2776,Z5816,Z2776,Z2776⟩⟩,⟨⟨Z356,Z3866,(R (R Z7541 u40 40) u104 104),Z356⟩,⟨Z1358,(R (R Z4766 u72 72) u78 78),Z1358,Z1358⟩,⟨Z2240,(R (R Z5369 u20 20) u84 84),Z2240,Z2240⟩,⟨Z2952,(R (R Z6140 u40 40) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4164 u78 78),(R (R Z7809 u40 40) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R Z4869 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z5490,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6605 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u29 Z1056 29),Z4334,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1737,(R Z5136 u78 78),Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z5636,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,Z6851,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z7235,(R u65 Z130 65)⟩,⟨(R Z1224 u20 20),Z4607,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2152,Z5308,Z2152,Z2152⟩,⟨(R Z2812 u39 39),Z5954,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u12 Z460 12),(R Z3992 u72 72),Z7690,(R u12 Z460 12)⟩,⟨Z1386,(R (R (R Z4790 u20 20) u72 72) u84 84),Z1386,Z1386⟩,⟨(R u124 Z2274 124),(R (R Z5397 u20 20) u84 84),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2986 124),Z6254,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4198,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),(R Z5064 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5520,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3209,Z6720,Z3209,Z3209⟩⟩,⟨⟨Z1116,Z4394,Z1116,Z1116⟩,⟨(R Z1815 u100 100),(R Z5161 u78 78),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2603 113),Z5701,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,Z6901,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,(R (R Z6909 u40 40) u104 104),(R u1 Z7 1)⟩,⟨Z1121,Z4415,Z1121,Z1121⟩,⟨Z1827,(R Z5174 u78 78),Z1827,Z1827⟩,⟨(R u113 Z2614 113),(R Z5711 u100 100),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3726,Z7242,(R Z164 u20 20)⟩,⟨Z1236,Z4618,Z1236,Z1236⟩,⟨Z2160,(R (R Z5315 u20 20) u84 84),Z2160,Z2160⟩,⟨(R u103 Z2819 103),Z5974,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4006 u72 72),Z7700,(R u12 Z475 12)⟩,⟨Z1396,(R (R (R Z4797 u20 20) u72 72) u84 84),Z1396,Z1396⟩,⟨(R u45 Z2300 45),(R (R Z5403 u20 20) u84 84),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2991,Z6282,Z2991,Z2991⟩⟩,⟨⟨Z776,Z4210,Z776,Z776⟩,⟨(R u29 Z1555 29),(R Z5072 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),Z5531,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3237,(R (R Z6740 u40 40) u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R (R Z6984 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z1148,Z4479,Z1148,Z1148⟩,⟨Z1931,(R (R Z5199 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u49 Z2682 49),Z5745,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z263,Z3774,(R (R Z7324 u40 40) u104 104),Z263⟩,⟨Z1307,Z4691,Z1307,Z1307⟩,⟨Z2187,(R (R Z5335 u20 20) u84 84),Z2187,Z2187⟩,⟨(R u64 Z2845 64),Z6030,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z524,(R Z4044 u72 72),(R (R Z7743 u40 40) u104 104),Z524⟩,⟨Z1440,(R Z4817 u72 72),Z1440,Z1440⟩,⟨(R u109 Z2322 109),(R Z5433 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3033 124),(R (R Z6420 u40 40) u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z883,(R (R Z4256 u20 20) u84 84),Z883,Z883⟩,⟨(R u93 Z1593 93),(R Z5090 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z5576,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R Z3285 u60 60) 64),(R (R Z6771 u40 40) u104 104),(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7056,(R u65 Z65 65)⟩,⟨Z1179,Z4534,Z1179,Z1179⟩,⟨(R Z1974 u104 104),Z5236,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2762,(R Z5788 u100 100),Z2762,Z2762⟩⟩,⟨⟨(R Z325 u39 39),Z3847,(R (R Z7373 u40 40) u104 104),(R Z325 u39 39)⟩,⟨Z1342,(R (R (R (R Z4752 u20 20) u72 72) u78 78) u84 84),Z1342,Z1342⟩,⟨Z2220,(R (R Z5354 u20 20) u84 84),Z2220,Z2220⟩,⟨(R (R Z2891 u104 104) u128 128),Z6082,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4143 u78 78),Z7777,(R u12 Z574 12)⟩,⟨(R u93 Z1487 93),(R Z4848 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R Z5469 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3094 124),(R (R Z6540 u40 40) u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4308 u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5116 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R Z5611 u100 100),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,Z6835,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3656,Z7176,(R u1 Z103 1)⟩,⟨Z1203,(R Z4575 u100 100),Z1203,Z1203⟩,⟨(R u45 Z2095 45),(R Z5271 u100 100),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2781,Z5849,Z2781,Z2781⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3878,Z7549,(R (R Z377 u16 16) u40 40)⟩,⟨Z1366,(R Z4772 u72 72),Z1366,Z1366⟩,⟨(R u12 Z2246 12),(R (R (R Z5376 u20 20) u84 84) u100 100),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2969 u60 60),Z6182,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4174 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R Z4884 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5499,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3169 64),(R (R Z6612 u40 40) u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4350,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1760 u100 100),(R Z5144 u78 78),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2576 49),Z5648,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3437,(R (R Z6860 u40 40) u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z6913,(R u65 Z19 65)⟩,⟨Z1133,Z4434,Z1133,Z1133⟩,⟨Z1834,(R Z5179 u78 78),Z1834,Z1834⟩,⟨Z2626,Z5719,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3737,Z7250,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1251 u72 72),Z4652,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2166,(R (R Z5320 u20 20) u84 84),Z2166,Z2166⟩,⟨(R u103 Z2823 103),Z5992,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4015 u72 72),(R (R Z7707 u40 40) u104 104),(R (R Z507 u76 76) u78 78)⟩,⟨Z1406,(R Z4801 u72 72),Z1406,Z1406⟩,⟨(R u45 Z2306 45),(R (R Z5408 u20 20) u84 84),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3018,Z6358,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4219,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5076 u20 20) u78 78) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),Z5541,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3261 u128 128),Z6748,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z6994,(R u1 Z36 1)⟩,⟨Z1158,Z4488,Z1158,Z1158⟩,⟨(R Z1946 u40 40),(R (R Z5204 u20 20) u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2713 113),Z5752,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3799,(R (R Z7345 u40 40) u104 104),Z292⟩,⟨Z1316,Z4704,Z1316,Z1316⟩,⟨Z2198,(R (R Z5340 u20 20) u84 84),Z2198,Z2198⟩,⟨Z2853,Z6046,Z2853,Z2853⟩⟩,⟨⟨Z555,(R Z4122 u78 78),Z7748,Z555⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4827 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2326 109),Z5438,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3041,Z6438,Z3041,Z3041⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4273 u20 20) u84 84) u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u64 Z1624 64),(R Z5095 u78 78),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2516 113),Z5586,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,Z6799,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,Z7064,(R u65 Z69 65)⟩,⟨Z1184,Z4546,Z1184,Z1184⟩,⟨(R u103 Z2016 103),Z5249,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2769,Z5800,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z342 103),Z3852,(R (R Z7493 u40 40) u104 104),(R u103 Z342 103)⟩,⟨Z1349,(R (R Z4756 u72 72) u78 78),Z1349,Z1349⟩,⟨Z2230,(R (R Z5361 u20 20) u84 84),Z2230,Z2230⟩,⟨(R u113 Z2927 113),Z6094,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4148 u78 78),(R (R Z7800 u40 40) u104 104),(R u12 Z581 12)⟩,⟨(R u93 Z1491 93),(R Z4857 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z5475,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z6570 u40 40) u104 104),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z984 u84 84),Z4314,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5122 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z5618,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3384,Z6841,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,Z7183,(R u65 Z117 65)⟩,⟨Z1210,(R Z4587 u100 100),Z1210,Z1210⟩,⟨(R u109 Z2121 109),Z5279,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z5859,Z2785,Z2785⟩⟩,⟨⟨Z429,Z3885,(R (R Z7635 u40 40) u104 104),Z429⟩,⟨Z1374,(R Z4782 u72 72),Z1374,Z1374⟩,⟨Z2253,(R (R (R Z5381 u20 20) u84 84) u100 100),Z2253,Z2253⟩,⟨(R u124 Z2975 124),(R (R Z6202 u40 40) u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4183 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1507 29),(R Z4894 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),Z5510,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3176,(R (R Z6620 u40 40) u104 104),Z3176,Z3176⟩⟩,⟨⟨Z1096,Z4364,Z1096,Z1096⟩,⟨Z1765,(R (R Z5150 u78 78) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2586 49),Z5662,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3455,Z6865,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R (R Z6924 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z1140,Z4450,Z1140,Z1140⟩,⟨Z1871,(R Z5189 u78 78),Z1871,Z1871⟩,⟨(R Z2651 u20 20),Z5732,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R (R Z7265 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z4667,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2177,(R (R Z5325 u20 20) u84 84),Z2177,Z2177⟩,⟨(R u103 Z2830 103),(R (R Z5999 u40 40) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4024 u72 72),Z7714,(R (R Z511 u76 76) u78 78)⟩,⟨Z1410,(R Z4806 u72 72),Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R (R Z5414 u20 20) u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3023 u60 60),(R (R Z6370 u40 40) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4234,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),(R (R (R Z5081 u20 20) u78 78) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2499 49),(R Z5549 u100 100),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3268 64),(R (R Z6756 u40 40) u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R (R Z7012 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z1167,Z4500,Z1167,Z1167⟩,⟨Z1956,(R Z5212 u100 100),Z1956,Z1956⟩,⟨Z2734,(R Z5760 u100 100),Z2734,Z2734⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3818,(R (R Z7354 u40 40) u104 104),(R (R Z297 u72 72) u78 78)⟩,⟨Z1327,Z4715,Z1327,Z1327⟩,⟨Z2209,(R (R Z5345 u20 20) u84 84),Z2209,Z2209⟩,⟨Z2867,Z6058,Z2867,Z2867⟩⟩,⟨⟨(R Z560 u76 76),(R Z4130 u78 78),Z7752,(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),(R Z4834 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z5448,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3080 124),Z6474,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4286 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1643,(R Z5100 u78 78),Z1643,Z1643⟩,⟨(R u113 Z2521 113),(R Z5598 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3327,Z6818,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7107,Z88⟩,⟨Z1194,Z4552,Z1194,Z1194⟩,⟨(R (R u103 Z2024 103) u104 104),Z5257,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2773,Z5806,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z346 103),Z3856,(R (R Z7531 u40 40) u104 104),(R u103 Z346 103)⟩,⟨Z1355,(R (R Z4761 u72 72) u78 78),Z1355,Z1355⟩,⟨Z2237,(R (R Z5366 u20 20) u84 84),Z2237,Z2237⟩,⟨(R u113 Z2939 113),Z6130,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4156 u78 78),(R (R Z7805 u40 40) u104 104),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z4864 u72 72) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z5480,Z2382,Z2382⟩,⟨Z3105,Z6594,Z3105,Z3105⟩⟩,⟨⟨Z1042,Z4326,Z1042,Z1042⟩,⟨Z1733,(R Z5129 u78 78),Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z5632,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3394,(R (R Z6848 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R (R Z7230 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1217,Z4596,Z1217,Z1217⟩,⟨Z2136,Z5292,Z2136,Z2136⟩,⟨(R Z2808 u39 39),Z5868,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3983 u72 72),(R (R Z7661 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1383,(R (R (R Z4786 u20 20) u72 72) u84 84),Z1383,Z1383⟩,⟨(R Z2263 u60 60),(R (R Z5386 u20 20) u84 84),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z2983 124),Z6238,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4188 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z5057 u20 20) u78 78) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),Z5516,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3206 u128 128),Z6656,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1108,Z4374,Z1108,Z1108⟩,⟨(R Z1791 u39 39),(R Z5158 u78 78),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),Z5676,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3462,Z6871,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R (R Z6951 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z1144,Z4466,Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5195 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2659 124),Z5739,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z247,Z3763,Z7274,Z247⟩,⟨(R u93 Z1292 93),Z4679,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2183,(R (R Z5329 u20 20) u84 84),Z2183,Z2183⟩,⟨Z2835,Z6014,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z518 12),(R Z4035 u72 72),Z7735,(R u12 Z518 12)⟩,⟨Z1414,(R Z4812 u72 72),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z5424,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3029 124),Z6402,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4247,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),(R (R (R Z5086 u20 20) u78 78) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z5566,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3278 64),Z6761,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z7037,(R u1 Z45 1)⟩,⟨Z1173,Z4519,Z1173,Z1173⟩,⟨Z1969,Z5220,Z1969,Z1969⟩,⟨Z2750,(R Z5775 u100 100),Z2750,Z2750⟩⟩,⟨⟨Z308,Z3829,Z7363,Z308⟩,⟨Z1332,Z4730,Z1332,Z1332⟩,⟨Z2213,(R (R Z5350 u20 20) u84 84),Z2213,Z2213⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z6072 u40 40) u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4135 u78 78),(R (R Z7772 u40 40) u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1483 29),(R Z4840 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z5458,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3087 124),Z6518,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z936,(R (R Z4296 u20 20) u84 84),Z936,Z936⟩,⟨(R Z1654 u128 128),(R Z5110 u78 78),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2525 49),Z5604,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,Z6830,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R (R Z7120 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1198,(R Z4563 u100 100),Z1198,Z1198⟩,⟨(R (R u103 Z2028 103) u104 104),Z5266,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2777,Z5839,Z2777,Z2777⟩⟩,⟨⟨Z359,Z3868,(R (R Z7542 u40 40) u104 104),Z359⟩,⟨Z1359,(R (R Z4767 u72 72) u78 78),Z1359,Z1359⟩,⟨Z2241,(R (R Z5371 u20 20) u84 84),Z2241,Z2241⟩,⟨Z2953,Z6154,Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4167 u78 78),Z7824,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),(R Z4871 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z5492,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6606 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u29 Z1057 29),Z4336,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1755,(R (R Z5138 u78 78) u100 100),Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z5637,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3401,(R (R Z6856 u40 40) u104 104),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z139,Z3719,Z7236,Z139⟩,⟨(R Z1226 u20 20),Z4608,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2156,Z5309,Z2156,Z2156⟩,⟨Z2815,Z5958,Z2815,Z2815⟩⟩,⟨⟨Z465,(R Z3999 u72 72),Z7692,Z465⟩,⟨Z1388,(R (R (R Z4792 u20 20) u72 72) u84 84),Z1388,Z1388⟩,⟨(R u124 Z2280 124),(R (R Z5398 u20 20) u84 84),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z2987 124),(R (R Z6262 u40 40) u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4202,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),(R Z5067 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2468 80),Z5521,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3211,(R (R Z6723 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z1117,Z4399,Z1117,Z1117⟩,⟨Z1820,(R Z5163 u78 78),Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z5703,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,Z6903,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30283 ok30283)

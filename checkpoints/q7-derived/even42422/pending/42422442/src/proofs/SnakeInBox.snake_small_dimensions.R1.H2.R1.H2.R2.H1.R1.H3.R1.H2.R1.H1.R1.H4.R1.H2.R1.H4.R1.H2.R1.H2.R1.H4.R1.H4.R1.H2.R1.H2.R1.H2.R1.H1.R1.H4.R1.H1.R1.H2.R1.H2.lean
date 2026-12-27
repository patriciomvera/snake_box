import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s32143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 1153055653616320532) (lf 57349)) (node (lf 1417261) (lf 954875276826345539) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7822203208151649861676) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1130500273559961622) (lf 16577798375) (lf 16577798375))) (node (node (lf 4899282953) (lf 3473755) (lf 9445615768031868780592) (lf 4899282953)) (node (lf 7583703085) (lf 8264916047727113371672) (lf 7583703085) (lf 7583703085)) (node (lf 1843405) (lf 138550143057966) (lf 1843405) (lf 1843405)) (node (lf 110621361578709332567834670) (lf 1153029265336860699) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1237015) (lf 702645109250031640) (lf 9076897090125446414440) (lf 1237015)) (node (lf 35737953558581) (lf 8855211860285916020764) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 9298167925027583557696) (lf 48934106603593) (lf 48934106603593)) (node (lf 134705544077493) (lf 9445480638052814864392) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 794649) (lf 548904) (lf 794649) (lf 794649)) (node (lf 8523358271) (lf 900814488306286632) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 1130480481410842632) (lf 8523604055) (lf 8523604055)) (node (lf 70927023841377) (lf 7231916387398939181068) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1204363) (lf 3506487) (lf 9445480653445977653284) (lf 1204363)) (node (lf 103915728511117) (lf 14227767363) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 7822320301741961707564) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040680) (lf 1130512369127571492) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1155085) (lf 3228009) (lf 9445777897618454413360) (lf 1155085)) (node (lf 12282405043) (lf 98966247473176) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 7822338320538517733428) (lf 16309215443) (lf 16309215443)) (node (lf 70926084202601) (lf 1153059507812696152) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118209782145159) (lf 1143997876692082712) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992472) (lf 98966515908636) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441666201) (lf 8855446071655795523656) (lf 119311441666201) (lf 119311441666201)) (node (lf 140204310323383) (lf 9445561702846107680776) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517413499013) (lf 11543273516) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862534705) (lf 954862082686615592) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892581) (lf 1130538755527983112) (lf 1892581) (lf 1892581)) (node (lf 141304224555201) (lf 9445624755439914237964) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 9445840941416167948324) (lf 4630814725)) (node (lf 91277957880799342247591950) (lf 16107044899) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679563) (lf 9298167914032467279916) (lf 1679563) (lf 1679563)) (node (lf 16040943787) (lf 1130537658029604902) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453707914) (lf 3482023) (lf 7969885260326791331908) (lf 918828892453707914)) (node (lf 846777897163571364) (lf 7896161310237346398232) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134705007206597) (lf 7527136373262611120182) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347177) (lf 1153059509825962102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410057) (lf 954848888547205148) (lf 3825410057) (lf 3825410057)) (node (lf 2056381) (lf 7527172387765978988572) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 9298167931624653324364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 9076770936559321677832) (lf 2072701) (lf 2072701))) (node (node (lf 1035927981531652258) (lf 864790088998453300) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 1080969471201902632) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1107962482066153484) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 7969885230639977381902) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 9076897053841562697766) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 6420169582758764707864) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480269) (lf 8855301942174068244526) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091621) (lf 1130512370469748792) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 401421) (lf 3219847) (lf 9076770970644182138950) (lf 401421)) (node (lf 93696104730989123407757334) (lf 810733698323644444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 8265042170506912530496) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 7969669054559328321544) (lf 16443662515) (lf 16443662515))) (node (node (lf 12617752716) (lf 95668450738216) (lf 12617752716) (lf 12617752716)) (node (lf 8389107757) (lf 8855401011470265925660) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 123159664394326) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 972854491231715340) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727649128485) (lf 12886237248) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 1080980466318344232) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 137998775795732) (lf 15906676901) (lf 15906676901)) (node (lf 3211543) (lf 882806686598234132) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3457325) (lf 9445525681745670045718) (lf 286739)) (node (lf 59926672416781) (lf 13691543628) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745223) (lf 7084360466799689891884) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 1130522263792844822) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370117) (lf 3408225) (lf 9002902917461288992816) (lf 110511187370117)) (node (lf 91882494649641645491191848) (lf 9371720692151699734552) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1974497) (lf 100067638165556) (lf 1974497) (lf 1974497)) (node (lf 17114734831) (lf 1130533262130511942) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268893331) (lf 864774695835664408) (lf 9076897092324469669996) (lf 10268893331)) (node (lf 35737953558553) (lf 7084333436405832597532) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106505241) (lf 139650862661696) (lf 48934106505241) (lf 48934106505241)) (node (lf 1103514964915290292) (lf 7969786148149640167432) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 303139) (lf 139646432772131) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 1080958476085461032) (lf 12953575607) (lf 12953575607)) (node (lf 12987084341976450695256) (lf 1130493675550572552) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 70927023611969) (lf 8781442889593360089100) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597587) (lf 3359035) (lf 8707655926492527198244) (lf 1597587)) (node (lf 8707709976289488486564) (lf 1008923970718318659) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 7822338316140471222316) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960214593576) (lf 1130534359360454692) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5167620109) (lf 3195245) (lf 9076897059339120836656) (lf 5167620109)) (node (lf 1482805) (lf 7527136356769936703512) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 9298077846437966217268) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695729) (lf 1130538761970434152) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13745439023113) (lf 878296495806578716) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532897432) (lf 7822239228152575868956) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709622395033) (lf 131954818023496) (lf 123709622395033) (lf 123709622395033)) (node (lf 1144050111280234678) (lf 8707745983091911983112) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1026915284114751620) (lf 1144008874291871788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744825) (lf 864791188308672552) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 1130493675819008012) (lf 1876131) (lf 1876131)) (node (lf 1157564759124213952) (lf 8707908114877520871436) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 8707655927592038826022) (lf 11074117765)) (node (lf 97318524510351) (lf 1135039058432458864) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 139649520484396) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 1130511270421233712) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1171595) (lf 3277173) (lf 9445624786226239815748) (lf 1171595)) (node (lf 1098981675319574692) (lf 9298122867041077215256) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098997070630109380) (lf 8265042165009354391606) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419347121) (lf 7969633025762309292040) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 101715094462601) (lf 1008913529384468508) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 9298059818845317169180) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 139651667968076) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658419804) (lf 9445777875628221857800) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 26940786663461) (lf 13087703092) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 918844280247222312) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1130485979371716622) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 8707836058382994440206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3473749) (lf 7969822198936891752496) (lf 10134560903)) (node (lf 26941189365801) (lf 7822122132363240767512) (lf 26941189365801) (lf 26941189365801)) (node (lf 1663175) (lf 109962840309806) (lf 1663175) (lf 1663175)) (node (lf 132507057627309) (lf 1130534360702631992) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 3441021) (lf 9445777909713082318918) (lf 14161207443)) (node (lf 105015777091751) (lf 954848888546983964) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 7896125303430559924288) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056519836713138) (lf 6789140484234552836104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12819030159) (lf 109955994943523) (lf 12819030159) (lf 12819030159)) (node (lf 12953559197) (lf 8855446047466539712540) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 139652339056726) (lf 15101305037) (lf 15101305037)) (node (lf 69826975227967) (lf 6789140486433576091660) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 31339370061833) (lf 1144019869408149568) (lf 31339370061833) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 1080987063388209192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 138001057775636) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 1098979471933243412) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 9076861016248450646038) (lf 1138821)) (node (lf 97318390292645) (lf 1135019264605519939) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166948361) (lf 98967589650476) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 1130537656955863062) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803497552822404) (lf 3514795) (lf 8707836077074692112432) (lf 900803497552822404)) (node (lf 132504104607917) (lf 7822203197156533583896) (lf 132504104607917) (lf 132504104607917)) (node (lf 16175079625) (lf 8265006135112823734324) (lf 16175079625) (lf 16175079625)) (node (lf 17114718439) (lf 1130538759688732742) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429659287) (lf 918817891968114712) (lf 9445840982098098176110) (lf 14429659287)) (node (lf 35737953443865) (lf 8264925057125391384604) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287234073) (lf 9371864833728054919240) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975260759) (lf 9002803816279254106120) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351843) (lf 864785690951942188) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 864786790262095912) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652184) (lf 1130511267736879112) (lf 140752589652184) (lf 140752589652184)) (node (lf 70926084087873) (lf 8707691942095406694412) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 8560172045895129923620) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 1080987066810892384) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906181) (lf 8265096202707324796972) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 1130500274633703462) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835723) (lf 3162479) (lf 7969885253729721565240) (lf 112711552835723)) (node (lf 64325255864341) (lf 9298023787849274884120) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 117659824472116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1130537662727225452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5972893719) (lf 819744752848519196) (lf 5972893719) (lf 5972893719)) (node (lf 499739) (lf 9371765730346996776988) (lf 499739) (lf 499739)) (node (lf 1008925627905540248) (lf 139651399532616) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056315) (lf 8560181037701221892104) (lf 2056315) (lf 2056315))) (node (node (lf 30239724199943) (lf 918829992434565166) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197728433) (lf 1080963973643681832) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892515) (lf 1130511268005314572) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 9445795892225754628108) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3342663) (lf 8560118003799113007142) (lf 1105927)) (node (lf 105015240155279) (lf 16912449603) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124496039062568972) (lf 7084369475098456277038) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722466349) (lf 1062946276330831899) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1006739465) (lf 3211639) (lf 9445705851019532632132) (lf 1006739465)) (node (lf 65424767508519) (lf 9371954879332323426328) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 9371909859828724056118) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175145137) (lf 747672307484491784) (lf 16175145137) (lf 16175145137))) (node (node (lf 118757524684936) (lf 10940022812) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362575925) (lf 8265060165114212745244) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 8855446078252865290324) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 9445795890026731372552) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31339370061863) (lf 13087719478) (lf 31339370061863) (lf 31339370061863)) (node (lf 1613893) (lf 1080973869248479272) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1130512367651176462) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 1062931982679457812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 9002839867066505691184) (lf 11208351879)) (node (lf 35737416622121) (lf 9297861658262689251352) (lf 35737416622121) (lf 35737416622121)) (node (lf 1630351) (lf 9298113871936450363438) (lf 1630351) (lf 1630351)) (node (lf 9298240007368016167084) (lf 1130512371275055172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46731190542357) (lf 3383707) (lf 9076843038133824847960) (lf 46731190542357)) (node (lf 135801968418967) (lf 1134992876326158364) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 9371864829330008408128) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781667380) (lf 9002749773083725561864) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1556622) (lf 112163272884264) (lf 1556622) (lf 1556622)) (node (lf 16980091061) (lf 131951865233436) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 138553498501216) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186097745982) (lf 6494001588452941152268) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1400875) (lf 963880282359513160) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 16107044904) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 138003205521428) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 1062958370958917652) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 8560036937906308562980) (lf 1138823)) (node (lf 130303739125925) (lf 963886874261880867) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532535098123517960) (lf 8265006130714777223212) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129454227529) (lf 1130494776941264932) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9597722763) (lf 3309923) (lf 8707908134668730171440) (lf 9597722763)) (node (lf 131954281685166) (lf 9297942723055982067736) (lf 131954281685166) (lf 131954281685166)) (node (lf 7718232147) (lf 9371810779537410097204) (lf 7718232147) (lf 7718232147)) (node (lf 1974385) (lf 1130534362850115672) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 1080947480969371672) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719541) (lf 7084360458003596869660) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 116561655005256) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798700558169410289718) (lf 7969822176946659196936) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 29140078370853) (lf 954857684640227372) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 1135002771930857512) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 1130533257969762312) (lf 827459) (lf 827459)) (node (lf 141304358904033) (lf 7969876222341210996748) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 8707908128071660404772) (lf 2483134469)) (node (lf 61026184060943) (lf 15033983072) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564270217) (lf 8265105209906579554348) (lf 14564270217) (lf 14564270217)) (node (lf 7449976939) (lf 1130522264866586662) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 3342703) (lf 9076861034940148318264) (lf 112711552966797)) (node (lf 101716973740197) (lf 7822338305145354944536) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 131953475846196) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194345) (lf 1130538762373087342) (lf 16175194345) (lf 16175194345))) (node (node (lf 5972893717) (lf 900827138327379996) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558540946620442) (lf 8265006121918684200988) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 9371900864724097204300) (lf 761883) (lf 761883)) (node (lf 2072827) (lf 8560262102494514708488) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 11677491246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 900825483422728232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 1130533258238197772) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 8707655914397899292686) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 8707836071577133973542) (lf 4764803079)) (node (lf 131403384938639) (lf 17047249022) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980237) (lf 7379562416274619760686) (lf 13758980237) (lf 13758980237)) (node (lf 110016824881924623227781164) (lf 1130537658700693552) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3288457225) (lf 3309943) (lf 9076861041537218084932) (lf 3288457225)) (node (lf 93694038668630720082395158) (lf 138548666662936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 9371954895824997842998) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896979) (lf 972852292208459784) (lf 7986896979) (lf 7986896979))) (node (node (lf 237595) (lf 1134992876326379548) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 8855392004271011168284) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 138552693194836) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131228) (lf 8707502790911056789516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57728185999399) (lf 954868679756505152) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 1008918473160097832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1130534357884059662) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 972874282441244692) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3342681) (lf 7969876242132420296752) (lf 13356032135)) (node (lf 7583703087) (lf 954846689523728408) (lf 7583703087) (lf 7583703087)) (node (lf 16040681615) (lf 123156980039726) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007367613317292) (lf 1130534361507938372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 9445831962804215513176) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 7527046286976412385308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270018969750) (lf 117660629778496) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104664576181) (lf 7969741112153366380552) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 532509) (lf 131948912074792) (lf 532509) (lf 532509)) (node (lf 9298023808193998979228) (lf 9372080982320913285148) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353181) (lf 139654083887216) (lf 16980353181) (lf 16980353181)) (node (lf 1153061709118554302) (lf 8560036924712169029644) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 11611234443) (lf 13422362691) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504384708614) (lf 17046683688) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 138005084798996) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 1098997064119549972) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 6494001593950499291158) (lf 155655)) (node (lf 59926403964965) (lf 1008918473160097859) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964805) (lf 8264925065921484406828) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 1130504671606538262) (lf 15638257863) (lf 15638257863))) (node (node (lf 40134926082057) (lf 3490139) (lf 7969885249331675054128) (lf 40134926082057)) (node (lf 4362477609) (lf 8855211858086892765208) (lf 4362477609) (lf 4362477609)) (node (lf 1974477) (lf 139649654702126) (lf 1974477) (lf 1974477)) (node (lf 13503521126143666995246) (lf 1153059506470518852) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10256632912558071889926) (lf 878287699444989976) (lf 9445831971600308535400) (lf 10256632912558071889926)) (node (lf 31339772813353) (lf 94568469331996) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603545) (lf 9371954901322555981888) (lf 48934106603545) (lf 48934106603545)) (node (lf 1135041812513980628) (lf 6789194527430081380360) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6510092313) (lf 1597480) (lf 6510092313) (lf 6510092313)) (node (lf 4228309039) (lf 918828887084204072) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1130481580922486792) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 7969786150348663422988) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335435) (lf 3178809) (lf 6789194542823244169252) (lf 1335435)) (node (lf 103915460010125) (lf 14228676692) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 8265042159511796252716) (lf 13490512009) (lf 13490512009)) (node (lf 108807456308923179341512744) (lf 1130522264732368932) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167489035) (lf 3260777) (lf 9076861030542101807152) (lf 5167489035)) (node (lf 12148170899) (lf 9297969744653746339864) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 8265060178308352278580) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 1130533264412213352) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7896026202252887867526) (lf 89620666974236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532897460) (lf 9371756723147742019612) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622493385) (lf 123158724870216) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310192311) (lf 7305793433487435923464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229502117) (lf 13087637548) (lf 125906229502117) (lf 125906229502117)) (node (lf 8657575993) (lf 1008905279020367912) (lf 8657575993) (lf 8657575993)) (node (lf 1925349) (lf 1153059502443986952) (lf 1925349) (lf 1925349)) (node (lf 141303419248833) (lf 8560262104693537964044) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 6789194543922755797030) (lf 9463472261)) (node (lf 91277957943850287122169870) (lf 16107462768) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 9371954890327439704108) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1130538757541249062) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707908) (lf 3391859) (lf 8560181070686570725444) (lf 918828892453707908)) (node (lf 9002857885867424759972) (lf 116558433779736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 8265006136212335362102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177961) (lf 6124949611188743929864) (lf 16175177961) (lf 16175177961))) (node (node (lf 5972893705) (lf 963859940924637212) (lf 5972893705) (lf 5972893705)) (node (lf 1564851) (lf 7822320292945868685340) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 9371954907919625748556) (lf 1810643) (lf 1810643)) (node (lf 70926889558125) (lf 9445705818034183798792) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1035923583015338118) (lf 954870335466537012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 12885426216) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1107962482402443276) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 8560181040999756775438) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 3375445) (lf 9445840942515679576102) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 6715317487938654404632) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 105564793733166) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 1130522266074546232) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 401417) (lf 3375485) (lf 9445705852119044259910) (lf 401417)) (node (lf 93696104730988573316399126) (lf 864776894657396764) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 8855337980866691924032) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880275) (lf 8707538817509052563464) (lf 16577880275) (lf 16577880275))) (node (node (lf 14765236364) (lf 107214061027368) (lf 14765236364) (lf 14765236364)) (node (lf 8389107741) (lf 117658213859356) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 131955757547606) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 1062926485121302540) (lf 2089087) (lf 2089087))) (node (node (lf 31338833158153) (lf 12885450816) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 14227767336) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 137999715434516) (lf 16443547845) (lf 16443547845)) (node (lf 3277079) (lf 972878680487821332) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548883) (lf 3506477) (lf 7969876227838769135638) (lf 548883)) (node (lf 59926403915789) (lf 13690830915) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964745) (lf 7527082324569524437036) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 1130531059885998102) (lf 16040911015) (lf 16040911015))) (node (node (lf 83572078723204) (lf 3440993) (lf 9076689893756261417008) (lf 83572078723204)) (node (lf 106114751783085) (lf 6715398552731947221016) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101173961) (lf 7527136372163099492404) (lf 15101173961) (lf 15101173961)) (node (lf 140203907735727) (lf 1130534361642156102) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118207768879251) (lf 878307490654584856) (lf 9445831973799331790956) (lf 118207768879251)) (node (lf 35737953542185) (lf 7379481341585722294300) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332425) (lf 9372081002112122585152) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298262528114529304756) (lf 8560081958509419560968) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 319523) (lf 139648916504616) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 11543085096) (lf 12953575599) (lf 12953575599)) (node (lf 15101305049) (lf 1130494775062216712) (lf 15101305049) (lf 15101305049)) (node (lf 70926889525345) (lf 9002803818478277361676) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 9002803831672416895012) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 1080981571400237142) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 7896125292435443646508) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 1130537657895387172) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5167751181) (lf 3244397) (lf 9445831940813982957616) (lf 5167751181)) (node (lf 29140480991253) (lf 8265006119719660945432) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 8855392017465150701620) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084186161) (lf 1153059508886437992) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 31337759301653) (lf 783715955829489692) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565532881048) (lf 8264961085922410414108) (lf 105565532881048) (lf 105565532881048)) (node (lf 1008925627905638600) (lf 9298239987019668127816) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1112522164304265398) (lf 9076680864566774104072) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1026919682161262724) (lf 1144008871808360492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744817) (lf 900819985864507432) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 1130494775330652172) (lf 1925351) (lf 1925351)) (node (lf 9482770506746634698944) (lf 8781713105571002810380) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 9002803832771928522790) (lf 13221601413)) (node (lf 105015240155303) (lf 1135039060579942512) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 7822230230848925761582) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662989) (lf 1130512369932877872) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11745222791) (lf 3309941) (lf 8560262135479863541828) (lf 11745222791)) (node (lf 1098981675520925860) (lf 8855446045267516456984) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 109963377180726) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175177905) (lf 8707502788712033533960) (lf 16175177905) (lf 16175177905))) (node (node (lf 119307280507017) (lf 1080953531236483100) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056371) (lf 9371846795140289593372) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 117661971955796) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658419772) (lf 8781713103371979554824) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31338833174565) (lf 1144013269854871604) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 954873077803057192) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1130494775464869902) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 8707908115977032499214) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 8560118009296671146032) (lf 11208302727)) (node (lf 35737416622125) (lf 8264843990133075312664) (lf 35737416622125) (lf 35737416622125)) (node (lf 1958091) (lf 7822338317239982850094) (lf 1958091) (lf 1958091)) (node (lf 139104127590605) (lf 1130537659237564472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 115460667523219) (lf 3473789) (lf 9076861042636729712710) (lf 115460667523219)) (node (lf 101717107859607) (lf 1008892084880736284) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 8265060184905422045248) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 7969732104954111623176) (lf 2007157) (lf 2007157))) (node (node (lf 12751913102) (lf 109955995164712) (lf 12751913102) (lf 12751913102)) (node (lf 16980123837) (lf 123155772080156) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 131956428636256) (lf 16980386013) (lf 16980386013)) (node (lf 115457138711704186634747998) (lf 9002749775282748817420) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 57728186064937) (lf 1144019866924638272) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412634141899923931268) (lf 15033172008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 107756703146004) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 972885277557686292) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 6494001601647080685604) (lf 1204357)) (node (lf 97318390292621) (lf 1135019269370642508) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 9297969755648862617644) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1130538756467507222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 109961364447366) (lf 3162467) (lf 8781623053369664536624) (lf 109961364447366)) (node (lf 105564995961004) (lf 8264925054926368129048) (lf 105564995961004) (lf 105564995961004)) (node (lf 131956429390024) (lf 8855301945472603127860) (lf 131956429390024) (lf 131956429390024)) (node (lf 16040911023) (lf 1153059506604736582) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879239) (lf 954846689523949592) (lf 9445840985396633059444) (lf 118207768879239)) (node (lf 11511056563710617616408) (lf 8855220867485170778140) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12691760790363645214744) (lf 7896161336625625464904) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 69826975260727) (lf 9076590792574226530312) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1368227) (lf 900827139401121836) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 900815587817930792) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 1130512367248523272) (lf 843877) (lf 843877)) (node (lf 141304359002353) (lf 9002839847275296391180) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 8560181053094384680996) (lf 2483101701)) (node (lf 1433647) (lf 1080987068958376032) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 8855392013067104190508) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108541542600) (lf 1130504672680280102) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049477) (lf 3211631) (lf 8560181064089500958776) (lf 95118293049477)) (node (lf 64324987297813) (lf 9371810764144247308312) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 8855446060660679245876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 1130538762238869612) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 31337759301641) (lf 864780749122306076) (lf 31337759301641) (lf 31337759301641)) (node (lf 1007677) (lf 7379562406379015110684) (lf 1007677) (lf 1007677)) (node (lf 1008925627771322520) (lf 8855392030659290234956) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1024123) (lf 8707754990291166740488) (lf 1024123) (lf 1024123))) (node (node (lf 56628540203047) (lf 1008901984982138926) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197695665) (lf 12214255656) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990891) (lf 1130512367516958732) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 9445831921022773657612) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3408201) (lf 8707691956389057855526) (lf 1006706695)) (node (lf 131403519221903) (lf 16913031292) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124504285601153036) (lf 7822239238048180518958) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792233005) (lf 1062946277337956400) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 122893) (lf 3228023) (lf 8707908145663846449220) (lf 122893)) (node (lf 65424767508503) (lf 131951596797976) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 8855446061760190873654) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952497) (lf 792708304429285384) (lf 17248952497) (lf 17248952497))) (node (node (lf 118759605084310) (lf 10469531676) (lf 118759605084310) (lf 118759605084310)) (node (lf 4362575917) (lf 8855355975473992138780) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 123159530176596) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 9445804897225986129928) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 26940786663433) (lf 900825483422752832) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 13422362664) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1130522263255973902) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 747687700647411732) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 9076626843361478115376) (lf 13355835527)) (node (lf 3288719401) (lf 9371648634557661675544) (lf 3288719401) (lf 3288719401)) (node (lf 1958031) (lf 9371900848231422787630) (lf 1958031) (lf 1958031)) (node (lf 8855504637150434525356) (lf 1130522266879852612) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801155093) (lf 3408255) (lf 9445777919608686968920) (lf 46732801155093)) (node (lf 135801968320663) (lf 1144000075715117084) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068102) (lf 8265096213702441074752) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13724904574675183108148) (lf 9445471630853560107016) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12751913102) (lf 123151745089571) (lf 12751913102) (lf 12751913102)) (node (lf 12684992669) (lf 9298239962830412316700) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 139653010145376) (lf 14832803997) (lf 14832803997)) (node (lf 115457101795695841518534718) (lf 7231871351402665394188) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3154485291) (lf 963880284506996808) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858498) (lf 1135039055815114792) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986864231) (lf 138004279394324) (lf 7986864231) (lf 7986864231)) (node (lf 3195173) (lf 1107994367903711252) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 8707610890496253411364) (lf 1204359)) (node (lf 103915728511141) (lf 963886881576763476) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 8855301941074556616748) (lf 13490512069) (lf 13490512069)) (node (lf 57731139051561) (lf 1130500274499485732) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11476770955) (lf 3342691) (lf 8781695110963702595632) (lf 11476770955)) (node (lf 131954281685164) (lf 9371729699350954491928) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430150867) (lf 7822320306140008218676) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 1098997064119549979) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159239) (lf 10201096216) (lf 12282159239) (lf 12282159239)) (node (lf 101717107974297) (lf 7527082315773431414812) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441764505) (lf 9298113886230101524552) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204310421719) (lf 8560117987306438590472) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414894044227608610) (lf 963864884029186092) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 2089151) (lf 1144009971319816232) (lf 2089151) (lf 2089151)) (node (lf 942183) (lf 1130534357481406472) (lf 942183) (lf 942183)) (node (lf 141304358904001) (lf 8560172032700990390284) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 9445777891021384646692) (lf 4630618117)) (node (lf 61026049777679) (lf 1135030259721961539) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012041) (lf 117659287601196) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 1130531060959739942) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 3375473) (lf 9076897063737167347768) (lf 774704907278172292)) (node (lf 103916265447589) (lf 8265060162915189489688) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 9298239976024551850036) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248952559) (lf 1153059509289091182) (lf 17248952559) (lf 17248952559))) (node (node (lf 31337759285257) (lf 918823944650850332) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 105563585773596) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 117661435084876) (lf 778315) (lf 778315)) (node (lf 2089211) (lf 8707836055084459556872) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952352403462) (lf 13087653934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151792) (lf 918839882200645672) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990819) (lf 1130534357749841932) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 7305793436785970806798) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 8707908129171172032550) (lf 1543626759)) (node (lf 7010555477762724118670) (lf 1144052856904466556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906480325) (lf 7527136368864564609070) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091627) (lf 1130538758212337712) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 401423) (lf 3342711) (lf 9445831951809099235396) (lf 401423)) (node (lf 93696104730989123407855654) (lf 139648178307096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 131953610063926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395719213236274) (lf 1044909887320129544) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1286173) (lf 1144003926019784732) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 116558702215196) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 139652204838996) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131196) (lf 792710503452540940) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727112241161) (lf 1008911880586788928) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 13690830888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1130537656418992142) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 1062946276330831892) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3359067) (lf 8560172052492199690288) (lf 1122313)) (node (lf 35737416605737) (lf 10200875032) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040648847) (lf 9298167915131978907694) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 1098986069003108379) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 8781713156148537688168) (lf 83418980732527781374738436)) (node (lf 9076626847213796245654) (lf 7822194192156302082076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 9371909865326282195008) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461525) (lf 8560036922513145774088) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 794653) (lf 131954482479144) (lf 794653) (lf 794653)) (node (lf 1564735) (lf 783720896249823272) (lf 1564735) (lf 1564735)) (node (lf 9298167940976408625308) (lf 139654889193596) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1148555360443678910) (lf 8707610877302113878028) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15772000427) (lf 13423370312) (lf 15772000427) (lf 15772000427)) (node (lf 14430052551) (lf 1144052852273938472) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 138005219033108) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 1108004263508508692) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286727) (lf 3375405) (lf 6789194535126662774806) (lf 286727)) (node (lf 26941055082509) (lf 1080976071694614604) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 8855220876281263800364) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1130511268676403222) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 8560181059691454447664) (lf 79791760605869319544422404)) (node (lf 7583703081) (lf 94568200896536) (lf 7583703081) (lf 7583703081)) (node (lf 1843401) (lf 7084369478396991160372) (lf 1843401) (lf 1843401)) (node (lf 140203907735787) (lf 1130522267014070342) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10256777027746147745798) (lf 774702703288090648) (lf 9076870070726705397868) (lf 10256777027746147745798)) (node (lf 31339772813337) (lf 9371720694350722990108) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 131954281152576) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513980596) (lf 7231916385199915925512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 794689) (lf 138546786926627) (lf 794689) (lf 794689)) (node (lf 8523341879) (lf 954857684640038952) (lf 8523341879) (lf 8523341879)) (node (lf 6510338137) (lf 137997836255240) (lf 6510338137) (lf 6510338137)) (node (lf 70927023743073) (lf 8560081960708442816524) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1597579) (lf 3211577) (lf 7969786163542802956324) (lf 1597579)) (node (lf 130303739076749) (lf 1135023662652096579) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906183) (lf 109962706092076) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282128667113555558440) (lf 1130531060825522212) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217674763) (lf 3309929) (lf 9445795912016963928112) (lf 42334217674763)) (node (lf 16308936883) (lf 100065759117336) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 8855355988668131672116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084202545) (lf 1130534363923857512) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1253401) (lf 774708756574732316) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 7084369465202851627036) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622493337) (lf 9298167929425630068808) (lf 123709622493337) (lf 123709622493337)) (node (lf 1144050111280365782) (lf 7969876220142187741192) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 810742502000967812) (lf 1135001675037114412) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 96718788228421268288241712) (lf 12080021544) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990885) (lf 1130481581190922252) (lf 1990885) (lf 1990885)) (node (lf 1157564759124345056) (lf 8707836057283482812428) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 7969786164642314584102) (lf 11074084997)) (node (lf 91277957943850287122137102) (lf 16107044931) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925323) (lf 131952938975276) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 1153059504457252902) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3178869) (lf 8707755023276515573828) (lf 1171471)) (node (lf 1098981675520925874) (lf 9298113859841822457880) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 990910679573217476) (lf 105565330604086) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507057856689) (lf 8559919828922833928200) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5973155865) (lf 963856087936163868) (lf 5973155865) (lf 5973155865)) (node (lf 1564843) (lf 7896107269240841109532) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 131955086458956) (lf 1810635) (lf 1810635)) (node (lf 68727329366109) (lf 8707908112678497615880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1035927981061849222) (lf 12080930868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 1135012667535654952) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1130538755796418572) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 9445624756539425865742) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 7231952435987167510576) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 7379400274593406222360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 9371810776238875213870) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 1130531062167699512) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1543675923) (lf 3391869) (lf 8707908146763358076998) (lf 1543675923)) (node (lf 101717107957927) (lf 900805692213231644) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 109964048269376) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 6125057697579801018376) (lf 16577880243) (lf 16577880243))) (node (node (lf 14765490333) (lf 100066497314856) (lf 14765490333) (lf 14765490333)) (node (lf 12953559221) (lf 9298122869240100470812) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 9372026971011221946454) (lf 8389369885) (lf 8389369885)) (node (lf 70927023792239) (lf 6125057699778824273932) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 57728185999397) (lf 13087801408) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 1135023662652096552) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 137999849668628) (lf 16443547813) (lf 16443547813)) (node (lf 3326231) (lf 1044936275599491092) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 7969885235038023893014) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 13691805772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259986953) (lf 8264952087519248678956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1130533258909286422) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803497552822404) (lf 3473761) (lf 9445624775231123537968) (lf 900803497552822404)) (node (lf 132503030849709) (lf 7084333434206809341976) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174915785) (lf 7822284277342989189172) (lf 16174915785) (lf 16174915785)) (node (lf 16175194287) (lf 1098987168514752539) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268893319) (lf 900803493190197272) (lf 9445840980998586548332) (lf 10268893319)) (node (lf 35737953542169) (lf 7527055294175667142684) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 7822338331533634011208) (lf 53332287332377) (lf 53332287332377)) (node (lf 1135041811574325428) (lf 8707655911099364409352) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 352291) (lf 139651063988264) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 1135001672419213352) (lf 1581247) (lf 1581247)) (node (lf 17248821469) (lf 1130500272620437512) (lf 17248821469) (lf 17248821469)) (node (lf 70926889525313) (lf 9076590794773249785868) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1089541) (lf 3440955) (lf 9445525689442251440164) (lf 1089541)) (node (lf 8707709976289488486540) (lf 14362001475) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 8265060173910305767468) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461640) (lf 1130538757407031332) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049483) (lf 3260781) (lf 9445840948013237714992) (lf 95118293049483)) (node (lf 31339638464533) (lf 8855301930079440338968) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 116560312827956) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084153393) (lf 1130534364192292972) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 48929945346069) (lf 810737553593761820) (lf 48929945346069) (lf 48929945346069)) (node (lf 516157) (lf 100066027552796) (lf 516157) (lf 516157)) (node (lf 1008925627905638552) (lf 9372026963314640552008) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1144050110474928310) (lf 9445615746041636225032) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1368103) (lf 864786796906020910) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 963870381587218472) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990887) (lf 1130500272888872972) (lf 1990887) (lf 1990887)) (node (lf 1157564758318907584) (lf 9003074034455920082956) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13221798021) (lf 3260743) (lf 9076590809066900946982) (lf 13221798021)) (node (lf 97318524477583) (lf 1144046259834699888) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285601153092) (lf 8264952088618760306734) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 1130522265537675312) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171591) (lf 3342709) (lf 8707836088069808390212) (lf 1171591)) (node (lf 1499191) (lf 123155503644696) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 8265060179407863906358) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 17248952553) (lf 675614712372822024) (lf 17248952553) (lf 17248952553))) (node (node (lf 119309428007063) (lf 1080949679992627228) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056363) (lf 7822338307344378200092) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 9298122900026426048596) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658288700) (lf 9003074032256896827400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 22542605918217) (lf 900819985864613942) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 963880277192015912) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1130500273023090702) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 9076861011850404134926) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 8707691961886615994416) (lf 13355786375)) (node (lf 3288719405) (lf 8855139800492854706200) (lf 3288719405) (lf 3288719405)) (node (lf 1663119) (lf 8265060175009817395246) (lf 1663119) (lf 1663119)) (node (lf 139104127393965) (lf 1130538758749208632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004465171) (lf 3506557) (lf 9076897071433748742214) (lf 29139004465171)) (node (lf 135802102669479) (lf 1080949679992406044) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 112163071557696) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415253) (lf 8560027915313891016712) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1228942) (lf 109964249595944) (lf 1228942) (lf 1228942)) (node (lf 12685058221) (lf 9298167905236374257692) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 9298240000213807661152) (lf 15101304989) (lf 15101304989)) (node (lf 115457138711704186634747966) (lf 9076536751577721241612) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 57727649128457) (lf 918844288233209928) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 1135030259721961512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 138001863180308) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 1062957271447273492) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 6789149506826970382372) (lf 1335429)) (node (lf 130304007577771) (lf 1144026466477916236) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745161) (lf 7084369473998944649260) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1153059503383511062) (lf 1908841) (lf 1908841))) (node (node (lf 109961364447364) (lf 3195235) (lf 9076770958549554233392) (lf 109961364447364)) (node (lf 131953275027628) (lf 8855220865286147522584) (lf 131953275027628) (lf 131953275027628)) (node (lf 1728595) (lf 105565196386356) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 1130531064315183192) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782161559) (lf 1008889885857701912) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511025036863824265240) (lf 95667980976156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210304249880) (lf 8265096218100487585864) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 69826975162423) (lf 9445525674049088651272) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1400995) (lf 918828892922937388) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 1008901980485435432) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 1130522262853320712) (lf 876645) (lf 876645)) (node (lf 141304359002337) (lf 9445561705045130936332) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 8560262117887677497380) (lf 4630585349)) (node (lf 26941189316623) (lf 15033720928) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 116559775957036) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582792) (lf 1130511269750145062) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112710479093893) (lf 3244399) (lf 8707908139066776682552) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 7822320290746845429784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 123157382692916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194349) (lf 1153059509154873452) (lf 16175194349) (lf 16175194349))) (node (node (lf 1677893641) (lf 864776894858919964) (lf 1677893641) (lf 1677893641)) (node (lf 516147) (lf 7527136358968959959068) (lf 516147) (lf 516147)) (node (lf 778333) (lf 116561923440716) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 9076689871766028861448) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120685952419553314) (lf 1080959579020197934) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 869299194305118384) (lf 1135007169977434152) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 1130522263121756172) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 9445840928222028414988) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3424585) (lf 9445561719338782097446) (lf 1543577607)) (node (lf 96218744414351) (lf 17046986878) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601103884) (lf 8264961095818015064110) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016382146554406048989228) (lf 1130533260654116912) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288457229) (lf 3252619) (lf 9076843027138708570180) (lf 3288457229)) (node (lf 65424633258023) (lf 9298239960631389061144) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 123157516910646) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445818464107210014896) (lf 828737101985120264) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972878684850667656) (lf 13087506460) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575901) (lf 112160655638556) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 9371954912317672259668) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719069) (lf 9076897037348888281096) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 57727649128487) (lf 918839888039215168) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115943860034904130) (lf 1135017065582231592) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 1130531059349127182) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 1044926379994693652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 9445561724836340236336) (lf 11208417415)) (node (lf 4362477615) (lf 810731499300388888) (lf 4362477615) (lf 4362477615)) (node (lf 16040681671) (lf 117659421818926) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368015970476) (lf 1130531062973005892) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 29139004465157) (lf 3441023) (lf 8781713147352444665944) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 6641602571436743295004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972895731106496662) (lf 116561118134336) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13724936101521842143284) (lf 6494001586253917896712) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 237593) (lf 131948911853603) (lf 237593) (lf 237593)) (node (lf 16980091053) (lf 138548935098396) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 9372081019704308629600) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 7305658327697637818380) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3154468875) (lf 1080973874818842696) (lf 3154468875) (lf 3154468875)) (node (lf 12027736542807803314182) (lf 1144046255204073512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 138004547862548) (lf 7449927751) (lf 7449927751)) (node (lf 3260709) (lf 1044953867785797652) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 9002758795676143108132) (lf 1335431)) (node (lf 97318390243469) (lf 1080980466318344259) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 105564659515436) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 1130504672546062372) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 3178857) (lf 9003056039848619868208) (lf 11476787339)) (node (lf 1466419) (lf 7379508360984463310872) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 8265042163909842763828) (lf 16309199059) (lf 16309199059)) (node (lf 70926084202605) (lf 1130537661385048152) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429642887) (lf 13087473688) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719513) (lf 7822230220953321111580) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509769) (lf 8855401035659521736776) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421687) (lf 8707691939896383438856) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274378863047984037892) (lf 1080971124496269356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 900818886352863272) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 1098953083653939208) (lf 942147) (lf 942147)) (node (lf 141304358772929) (lf 7969885229540465754124) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 9076861023945032040484) (lf 2483200005)) (node (lf 91276186993368266130636814) (lf 1135030264486920288) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906121) (lf 8855446056262632734764) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 1130533259983028262) (lf 15906726091) (lf 15906726091))) (node (node (lf 918820095354028164) (lf 3408241) (lf 9445831945212029468728) (lf 918820095354028164)) (node (lf 134702859493557) (lf 112160387203096) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007239381) (lf 138550545711156) (lf 134705007239381) (lf 134705007239381)) (node (lf 141303419363505) (lf 1130538762775740532) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 48929945329673) (lf 918820090991370268) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548467) (lf 9298023790048298139676) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 8855446073854818779212) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 8781623031379431981064) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 1135002774548742190) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231119024) (lf 954868679756480552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8929278100447367282850) (lf 1098955282677194764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 7969876223440722624526) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 9445777892120896274470) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 702645107438092312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758931085) (lf 7822284274044454305838) (lf 13758931085) (lf 13758931085)) (node (lf 132507057873069) (lf 1153059505128341552) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 106505) (lf 3449251) (lf 8560262136579375169606) (lf 106505)) (node (lf 93696104730989123407855638) (lf 9372080980121890029592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 138550679928886) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577896691) (lf 1062924286098046984) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329101) (lf 1144000075715338268) (lf 1946329101) (lf 1946329101)) (node (lf 8389107765) (lf 9298113862040845713436) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 9372081013107238862932) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 882782497342128140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31339370061861) (lf 1080969474624847936) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115943859833552900) (lf 1135019264605519912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1130538755930636302) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 1098975073886666772) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2751668233) (lf 3391835) (lf 8707746005082144538672) (lf 2751668233)) (node (lf 3288703017) (lf 6420241640352802766872) (lf 3288703017) (lf 3288703017)) (node (lf 130855441318030) (lf 9371954891426951331886) (lf 130855441318030) (lf 130855441318030)) (node (lf 69826572574827) (lf 1130537660042870852) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 83418980840614172431630340) (lf 131954482479139) (lf 9003074085033454960744) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 7895981168451274506268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 8855446067257749012544) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 8707610875103090622472) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6510092317) (lf 327715) (lf 6510092317) (lf 6510092317)) (node (lf 4362592311) (lf 810742494416699432) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 137997836312584) (lf 6510338135) (lf 6510338135)) (node (lf 2105473) (lf 9076545758776975998988) (lf 2105473) (lf 2105473))) (node (node (lf 11745452171) (lf 1135017070347386952) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 7084333445201925619756) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 140754333728788) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 1062977062656868372) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548871) (lf 3391789) (lf 9076590800270807924758) (lf 548871)) (node (lf 59926672416805) (lf 1080976073842098252) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 95669054717996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1130512368188047382) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187370119) (lf 3375457) (lf 8707755012281399296048) (lf 110511187370119)) (node (lf 7583834161) (lf 9297933715856727310360) (lf 7583834161) (lf 7583834161)) (node (lf 1974473) (lf 8264961099116549947444) (lf 1974473) (lf 1974473)) (node (lf 16175194343) (lf 1130531063107223622) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546404981246148614) (lf 810731500307120152) (lf 9445804952201567518828) (lf 84023517546404981246148614)) (node (lf 35737953558569) (lf 6715398554930970476572) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348761) (lf 138551351017536) (lf 53332287348761) (lf 53332287348761)) (node (lf 1135041812513849524) (lf 7305703361494888349704) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1297089473536032792) (lf 138551552344104) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8523341871) (lf 1008900880973791272) (lf 8523341871) (lf 8523341871)) (node (lf 8657838169) (lf 1130485978969063432) (lf 8657838169) (lf 8657838169)) (node (lf 70927023743041) (lf 8707655913298387664908) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1335443) (lf 3277113) (lf 8560081973902582349860) (lf 1335443)) (node (lf 6936768500368374268044) (lf 1135023667417153620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502125705) (lf 9371846803936382615596) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960348811304) (lf 1130533259848810532) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3020136461) (lf 3342697) (lf 9445804919216218685488) (lf 3020136461)) (node (lf 8929043885775664726162) (lf 7379562404179991855128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 112162266251316) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 1130537662458789992) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1677910037) (lf 774704902311346204) (lf 1677910037) (lf 1677910037)) (node (lf 101717040857240) (lf 7527091322972686172188) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311307448473) (lf 9371954905720602493000) (lf 119311307448473) (lf 119311307448473)) (node (lf 1144050111280365750) (lf 8560172030501967134728) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1026919682631049378) (lf 1135014320024813612) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 1135006070465789992) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 137998104690700) (lf 1876163) (lf 1876163)) (node (lf 1157564759124345024) (lf 9076770938758344933388) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 8560081975002093977638) (lf 13221568645)) (node (lf 97318524510375) (lf 16107724912) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663115) (lf 138550008840236) (lf 1663115) (lf 1663115)) (node (lf 62129722712141) (lf 1130504673351368752) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222795) (lf 3195253) (lf 9076689904751377694788) (lf 11745222795)) (node (lf 1098979476296319140) (lf 117657945423896) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098999269854716114) (lf 9298023804341949300790) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 17248952557) (lf 8707493781512778776584) (lf 17248952557) (lf 17248952557))) (node (node (lf 48932092846089) (lf 1008895937198424092) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056383) (lf 109961632350236) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 138552156323916) (lf 2056413) (lf 2056413)) (node (lf 68727329366077) (lf 9076842994153359736840) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8486322024707295297670) (lf 12080144436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 1144019866924613672) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1153059502712422412) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 8560262105793049591822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 7305739412282139934768) (lf 9597689991)) (node (lf 1450033) (lf 7526974227183351070744) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 7822320302841473335342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 1130533261190987832) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013723795) (lf 3416479) (lf 9076843028238220197958) (lf 12013723795)) (node (lf 101717107957911) (lf 918820090991149084) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 7822338327135587500096) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 6493992579054663139336) (lf 16309182643) (lf 16309182643))) (node (node (lf 120958896808076) (lf 107215269134376) (lf 120958896808076) (lf 120958896808076)) (node (lf 12953559213) (lf 9371909845535072895004) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 138552827412566) (lf 15101305045) (lf 15101305045)) (node (lf 69826975227999) (lf 6493992581253686394892) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 57727112224777) (lf 1135012667535679552) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 14362001448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 138000520839188) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 1062950674377408532) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 8560262110191096102934) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 1135019267223158860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745221) (lf 8855247897879028072492) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 1130534358420930582) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960357789828) (lf 3490145) (lf 8560262124484747264048) (lf 109960357789828)) (node (lf 132504104607919) (lf 7379481339386699038744) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079629) (lf 7896071253637961613364) (lf 16175079629) (lf 16175079629)) (node (lf 17114718443) (lf 1130537660177088582) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282175639) (lf 900827138058944536) (lf 9076897093423981297774) (lf 12282175639)) (node (lf 31339638497305) (lf 7822203199355556839452) (lf 31339638497305) (lf 31339638497305)) (node (lf 48933972287513) (lf 112163608428616) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023543) (lf 8781442887394336833544) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 864785697394393132) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 819750793317302312) (lf 17114341567) (lf 17114341567)) (node (lf 17248821465) (lf 1130504670667014152) (lf 17248821465) (lf 17248821465)) (node (lf 70926889394241) (lf 8560117989505461846028) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 872488965) (lf 3522875) (lf 8560118002699601379364) (lf 872488965)) (node (lf 8707709974640019669132) (lf 14362894422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490495625) (lf 112161729380396) (lf 13490495625) (lf 13490495625)) (node (lf 131957033582820) (lf 1153059504323035172) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112710479093899) (lf 3309933) (lf 7305793459875714990136) (lf 112710479093899)) (node (lf 64325255864357) (lf 105563317338136) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 9371900851529957670964) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132323242032) (lf 1099008059235991579) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1677910025) (lf 810733699330375708) (lf 1677910025) (lf 1677910025)) (node (lf 499755) (lf 9297978754052024352796) (lf 499755) (lf 499755)) (node (lf 977398781112287384) (lf 138551887888456) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9372058511608756486326) (lf 7969885227341442498568) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30239724216359) (lf 900827139535339566) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197728441) (lf 1008906378532012072) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 1130504670935449612) (lf 1892547) (lf 1892547)) (node (lf 1157563658807279808) (lf 9076861010750892507148) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 882795696314450053) (lf 3293511) (lf 9445525690541763067942) (lf 882795696314450053)) (node (lf 131403519221927) (lf 16912769148) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249052438445024641036) (lf 98967723868206) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930605) (lf 1130531061630828592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1433743) (lf 3162487) (lf 9076770969544670511172) (lf 1433743)) (node (lf 31339772698647) (lf 9298167903037351002136) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 112162400469046) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 738665108095533064) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 119309428007049) (lf 1080971123422527516) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004373065187498) (lf 7896125283639350624284) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 137453719142602) (lf 9371909876321398472788) (lf 137453719142602) (lf 137453719142602)) (node (lf 114852675792889672121417788) (lf 9076861008551869251592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727112241189) (lf 12214362166) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 1008916274136809512) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1130511268139532302) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 972859988789870612) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 8781478938181588418608) (lf 10134610055)) (node (lf 62125695688749) (lf 85772107743256) (lf 62125695688749) (lf 62125695688749)) (node (lf 1958087) (lf 116559910174766) (lf 1958087) (lf 1958087)) (node (lf 9298240007368016167116) (lf 1153059505665212472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 29139004497941) (lf 3359103) (lf 8707908156658962727000) (lf 29139004497941)) (node (lf 135802102669463) (lf 10469310492) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 9298077853035035983936) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 8707601867903835865096) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1556630) (lf 112161125400616) (lf 1556630) (lf 1556630)) (node (lf 12685058205) (lf 9371954881531346681884) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 9372026976508780085344) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634616894) (lf 9445471633052583362572) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57728185999369) (lf 954873085252239432) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 1144037459110920232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 138001997414420) (lf 7047274567) (lf 7047274567)) (node (lf 3293473) (lf 972886377069330452) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 7969741127546529169444) (lf 1597573)) (node (lf 95119232770189) (lf 1144026463994478659) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101460469257547055112) (lf 8264961094718503436332) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 57731273269289) (lf 747687700647411739) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1006739467) (lf 3228003) (lf 9445705840024416354352) (lf 1006739467)) (node (lf 1080969475564880044) (lf 95667712540696) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839167571) (lf 9298023803242437673012) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 1130533263338471512) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12282159251) (lf 1008913529116033048) (lf 12282159251) (lf 12282159251)) (node (lf 11511056563710483300376) (lf 9297942725255005323292) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 123709622509781) (lf 8855392028460266979400) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975031351) (lf 7231952413996934955016) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1466531) (lf 918841537910636588) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 11677319208) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 1130531058946473992) (lf 942181) (lf 942181)) (node (lf 141304359002305) (lf 7305793435686459179020) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 8707836070477622345764) (lf 1409392645)) (node (lf 61026184060967) (lf 15033172035) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638143177) (lf 9371900847131911159852) (lf 15638143177) (lf 15638143177)) (node (lf 131957033566408) (lf 1130512369261789222) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 112711552835717) (lf 3285391) (lf 9445777902016500924472) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 109961363914776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 9371954894725486215220) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363561) (lf 1130537662861443182) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410069) (lf 900805692213452828) (lf 3825410069) (lf 3825410069)) (node (lf 516139) (lf 7822284264148849655836) (lf 516139) (lf 516139)) (node (lf 761931) (lf 9298113888429124780108) (lf 761931) (lf 761931)) (node (lf 1007731) (lf 9445624753240890982408) (lf 1007731) (lf 1007731))) (node (node (lf 88859811084653856798556166) (lf 11678277678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9445602264933595545776) (lf 1144014369366392872) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925283) (lf 1130531059214909452) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 7969786151448175050766) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 8560262118987189125158) (lf 2617319431)) (node (lf 131403384971407) (lf 17046683715) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980293) (lf 100067235512366) (lf 13758980293) (lf 13758980293)) (node (lf 110016824881924623630434348) (lf 1130534360165761072) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 122889) (lf 3277175) (lf 9445777908613570691140) (lf 122889)) (node (lf 65424633159703) (lf 9372026936926361485336) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 9298167919530025418806) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 891787497707831304) (lf 7986913395) (lf 7986913395))) (node (node (lf 118759605084296) (lf 1134996726765027356) (lf 118759605084296) (lf 118759605084296)) (node (lf 8389140541) (lf 7896161312436369653788) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 131955623329876) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719037) (lf 9445831918823750402056) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31338833174537) (lf 918839882200670272) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926090784102505085681668) (lf 1144024264971190312) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 1130533258372415502) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 828759092217905172) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3293529) (lf 7305793455477668479024) (lf 13355901063)) (node (lf 62126769446959) (lf 900803493189976088) (lf 62126769446959) (lf 62126769446959)) (node (lf 13624729743) (lf 8855446057362144362542) (lf 13624729743) (lf 13624729743)) (node (lf 9298226494919463764140) (lf 1130533261996294212) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801187861) (lf 3473791) (lf 9076861052532334362712) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 6715389547731715719196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068054) (lf 8855401031261475225664) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139104664576213) (lf 6789149491433807593480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6509797401) (lf 131952334995496) (lf 6509797401) (lf 6509797401)) (node (lf 16980091037) (lf 139648446742556) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 138554572243056) (lf 14832738461) (lf 14832738461)) (node (lf 1153061709118619838) (lf 7969741114352389636108) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 11745468587) (lf 13423108168) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 16912449576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 138004682096660) (lf 7449927719) (lf 7449927719)) (node (lf 3309861) (lf 1062968266563715092) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 9076545771971115532324) (lf 1597575)) (node (lf 130304007577765) (lf 14228414548) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270279) (lf 9371810775139363586092) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960349040712) (lf 1130511269615927332) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 909820592747806859) (lf 3211625) (lf 9076843016143592292400) (lf 909820592747806859)) (node (lf 3691421747) (lf 8264952076524132401176) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 109963242962996) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 1130538760896692312) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429905047) (lf 1134990677303123992) (lf 14429905047) (lf 14429905047)) (node (lf 106115288703129) (lf 8264952078723155656732) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509721) (lf 117661166649416) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310323415) (lf 9002839845076273135624) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88255274414891845003001860) (lf 11544059948) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362543153) (lf 918833285130780712) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 1130537656016338952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224686273) (lf 8560181039900245147660) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 9076897052742051069988) (lf 4630683653)) (node (lf 91277957943850287122169894) (lf 1144037463741677664) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262138234951729288) (lf 123156845821996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 1130534359494672422) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 3457393) (lf 9445840952411284226104) (lf 918828891447050372)) (node (lf 134702591025317) (lf 9298077831044803428376) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 139650057355316) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194289) (lf 1153059509691744372) (lf 16175194289) (lf 16175194289))) (node (node (lf 48932092846101) (lf 918841536836894748) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548459) (lf 9371810766343270563868) (lf 1548459) (lf 1548459)) (node (lf 679963) (lf 123158993305676) (lf 679963) (lf 679963)) (node (lf 2056427) (lf 9002983960264349253640) (lf 2056427) (lf 2056427))) (node (node (lf 819750800901554310) (lf 1144009973803499566) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1153027620096901296) (lf 1008911876090232872) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876069) (lf 1130537656284774412) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 8560172033800502018062) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 9076861025044543668262) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 6346382606463792283672) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832738445) (lf 8265006131814288850990) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639757) (lf 1130511270958104632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3288440841) (lf 3187075) (lf 8707836089169320017990) (lf 3288440841)) (node (lf 93696104703966975552176150) (lf 774704900767809564) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 139650191573046) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 7231799291609604079624) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663780156267462668) (lf 94568939094056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 9371900838335818137628) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 8855446079352376918102) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513899808129212) (lf 891789696731086860) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 26940786647049) (lf 1080969471201927232) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 1008922871206674472) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1153059502846640142) (lf 15906676933) (lf 15906676933)) (node (lf 3162391) (lf 1153018270220419092) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4899151881) (lf 3440987) (lf 9002893910262034235440) (lf 4899151881)) (node (lf 4362477613) (lf 7084324427007554584600) (lf 4362477613) (lf 4362477613)) (node (lf 1679561) (lf 131953073193006) (lf 1679561) (lf 1679561)) (node (lf 69826572574767) (lf 1130538759554515012) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840616371656237060) (lf 734172511369134104) (lf 9076861061328427384936) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 123158187999296) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664330421) (lf 9002758780282980319240) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 532505) (lf 1335336) (lf 532505) (lf 532505)) (node (lf 4362592303) (lf 864785690750451752) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 138004279394331) (lf 8523620447) (lf 8523620447)) (node (lf 70927023841393) (lf 6789194529629104635916) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8633859947400709554314) (lf 1144024269602144328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 7379481350381815316524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1130494776001740822) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 1108015258624950292) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p32143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229c310526787860fdc0829265a4a22132931c5f909ae0fda930d24100b2229404287d1910a1f428e5c14b23950bf6306806d07fd0bee17d834305f9497e0219228a4bb175c31951c58312471292dc703054a19e2929c18b24a5496609180130119495e2dc85ad24ab139c1ff51ef8316075c0db91ef0109494e2f880610371494645b87e2859710f404942c785960cf4163524f87f613ca8b6c07922d949362b984c6a2ff0e648bf524b885a1764316524986ae0d441a98c1297f749243c7878917f549265f6878317dd1c360c8804903490c46550831119291c1e3778b5a8cf31c342d287068ceb19e42d18674a48f10e42c852458e66158405585370ca6083c921c8eb1013230440452418bde189291fc1f3048548f631d8696a477026405d52398dba1c1291bc6dd246b178c3825233867605c2918c0c90055071e1c98397038d48be2d085a30d2d449e1218735224d488e41888a6900f488c403522d8c4a48ae3d9889c833b062401c820b033948a604c80bea44f0614912c181155d1cb639d87390f511ca639485ad0e59488e47388f2a287450c2a752218c1e071a41cc83911f706040bf8cfe90732abc0c28acc905f23ec19c8839105d487e16e921d91ea207646e881ca437060490cc17b14dd485e114823103f202f28c0c39723014856393872505e613d2909c2ef09e94846906920f82ea05fc59d520d94de05e45574a6b94d6482e0c2920982f62cea903cb6b02ea2b32902c0990179480e44f88c791c2231a900c4790a9d47fe0ca81f9005547f616881b8a3f70e2c1da51f98f961ece3d9884707e947de2fe83f587860fd28fac3c300ca0fda8f9c7f5119322dc46451f18326182c2de51ef906e1f2a8f6c0e909c61292409c8d5102547ae31191e9836e479e41b889c9023237c40851e5908e237c3e551e383ee096a8f0ce6b055a37e28efc4b111d2219e46e8866a3bb0f2421991db808e0fb28ecc5bd0e7a1b8c2a751d795ca05ec5e751d58bfe18ba8e9c37f07491d262ab874887b30f041ec51d191be211a8e7c2d1175547360c4819c8e971ccc3a551cb80d202323a4c7330e914726399835d0e95471e39e86df0a9d471615685c7007a067a895c5c5081e1892411c3150ff6237c41140c387361de2060c0c10022030a3afc39322551bee39d87230eed1bde37d86f70b7914de1b086530e9d115639d838f0f3a1ddc303836b0ad61d7c31d83be88a3114429b8454a24715843269122a3871cec3ce8d6f871e1de259ccd6b0efe35ca555caab1a0633f43bf8d0095572aac6b787831ad92aae3c3878d1ae929ae59c8a6b02f22aaa59cc17502fe2ce28e0c5750ebd46fe222873f0d1e1de41a28642877f1ce43ae875f0dba17742de43bd832201142f282bf035502561df833b0779024e04a800f012546f603480928f6f128c23884f48f6b00343db87b4a32b4484443515185164542003c007000246528ddc3990ef546e62ec83e6a36f1a8c2f58626a36b171c0ce47db83261f6a3fcc3cb0ff146ce08a8ab68fb70bac0e240f98fee03e43dec7bd0fb5108636884210c6946c627283fe898312ec260854ea35f064c30281c2a35b0bcc8cc51ab8dba0bbc3955197800e00048cb48258fe620928d4c7650d4235e288dd11b16aa02ac581477b8e761dea413c8b7104d469e1e483ef08fe0fb2231c5df08c60f9a8d2c56f0a9d456e8d086248007000c000915a8faf23843eb48b191be22c2465c7bd1195468e23484ed0a9d46863f9889ea33f179c02683eaa33b2214421519b8da20a628adc0fd22b6144a3f9c8e10fe5466636e872a8ff3139c20f83fe8fbb12ac55a47c18f821fe2125c7c10fb9091e1258247069d465e2e2862522b20f6a8cac51322ba0f6a8c9c0a901562c0243ac8b710e94646238846f04c1463e39d81c70c16183c3bd518d8c1e07128c5c193038d46260678260a30f0dcc8c151858b661c128c1c57302c946060678170a2ff1cec34a8778a2fb064c30881c6a2f70da41dd517986d60eea8bbc573099945d642087d9916e1f62455c8d5115545ce36e8702a2b7456c3eb51718e721d7a8b7c8e1107945b630881c4a2d722ac46a883e90d723c4435516991ca2222437c7931a0d1f0e3e1886ea2cf15dc8b2c36902cd458e42188850fed45862ba8466a2bf144c8aec83d22b7238443947ed8aee1fb28acc83d11c2227a8abc63b0ce122fe45f86aea2ab205c46e88e8a2a707dc12e51398c0218b231bc5a10e4d18d631a85a10c6d1f1e3e388ec91df181c39348bf91de23c445d47c58f8a22fa1afc35f227145461b383b4a29f0c7c88f514d816a059a8a5c195032e0d3a8a4c1f70459451e39c83750cda1d82896c733225944be1be912e8fd3239c3f45145a26a0e928a1c0e902dd20564738814a2830f341e7854ea27f125c26d513d816e0684117513b8c9e083a89cc5650c9e1d3a89bc2a103ee0db41a7513591ca20d2899c36f02c944c60bf817914c944be14f82dca25b15943a6512b821e05ba894c7f1106f237c3fd47c991f60e943e4883691271ecc449859ea24f1dc447b880f9182203a892c24311762036478880ca2471abc3a788bd11cb239c472512191e223ba88fc365076944762cf889d11be224a3f6c0b906e6059a3e3c7c70fd9446e05380a9185d44661bb857902c9445e2d985ab02de044488ac10f0e55) (ReplayFast.packedGroup 6 0x15c8f7518f881a4982891c733224545362f891ea91ab170446a513b8be247a2897c5f1259523c62f892de9047015c41140fb827203ea2ccc0630b31239e1b0924491bf064c8c748dd86c244ea46bc3c925e5230e038808e9183010c04548b780ae4b22414c69f1051226e02b928c91330f0c931487180ca21c244bc189236914de399853688ab11548e1486f8f3621ba448c57722991d463998750833706240cd419f8312067a0afc15902bd0f561e083d487af0f041eb43dd87820f72447c301225d06ee0c581ba87ef0f0c1fb41b7831606da0dac18b03691db639a876c8ee71cd43b9476f8e6a1dba3b5c7350ed50d7e399835e8e9b1ccc3a643f987860fe23a7c7330e9d1dc639a8770910b103c934482d912220b2430c891111d20c644888608f7f20c43df47d390621f4a3ddc8850f7521de4428876909f221442747ef910a1fba42fc8c110bd215e460885690ab237442a481791ba205a36dc8e70db520ae473882a8f73239c3dc485b91ce216a43dc8f110f520664788818910722dc46b47b191be1ec236dc8c30db5167e44d859e910322642cf487f912e167a2a0c87f0a8121f6440854090f721ec2a0482d91061502415c87d0a810ce641683388f7320ac19c400d8f7200323d8c7b100191eee3dd800c8f7f1efc00652ab80be4aaa92bc07724ad0b2e0a782caa523019494852a788164a9a0e3c193038d06762e6819ca3db0f3c8f651f780ca47da8e0c739238147160f291c4a2a30e2c8a84d6f8e7635ba231c3c908c546e61e491b88fb701d43ed47f980ee1fe2374c73d0dd107fe0ca81fe8eef1cec3bb47798e761de20e1c193038507060c981c0835706440d541a78322069a0d4c191035106fe0c981be87d30f241f443ef87920fba321c73f0c851d7639c875c8eb71ce43ad47598e721d621ffc3cb07fd0a9e0cb82a6894b0f3c25241a5832206923b0c7390ec144b61b1912c87d70f241f543e787920f9a8c6c075231913c630684f0a51f01d49474249832a09228d7c071235d1bee1ca86fa81871cec061517d80f245f28cfc3c9233d451e2ba9146a5e711741f552f18326047c0df52ef805616bc0e143f38bde0f0c93983f2a5db126c27952eb821200aa970c40f25c1479e0a491bc837317c40c591e7037108c60358193049a070a115c22b067e08c28aed1db22ba1452974c69b0c3d49a601f9268a3d707548f542fd884e0f2c27282fca5cf18ec33748d98bbe236289bc391226d4b96351861ea44701ac91148039062200a46ac1eb11a94ab60ec92aca3d307540c591b7046e47a2965c1d5259549961fa926502051dd63038774a3d7062c11b86a323d54b8e0238433239548ae2f7922aa5c300fc895915924d1494e0ec9252a5bf07648fe91e7a3ce18928c6c19305e6463296ec54909f54b6e0c982ed0c1e07020e2c193038a070c1728246a447064c911486591ce2192934c3c10b8a49a296cc4d11a3d4b361e192cca5af062c11d81b687b70f041ed52d58b861892969c18b03714ab60c585f12559092631f82488eeb1dd4392522180ea064c1799220a5a317bc1fa52cf806204f404252cd89a60fda965c6ad0c4d49b60c5926ca53717142f586a30c45488e307929aa3771d0c6bb48e1a4461f4a46dc69523752356354862291a70394096810691a3200c2cf88311135109603b842489e30f2c03b84f107fd22d631c8683116a23544698718912b15bc26347e58a162b0a004c5f30c721c6446888db11c220c444a87e50b3e002408352c982760ac441148a991c222a2963c4410a9d4b162e784af0de5208e0eb82d1104647f2961c8d5116920a610485cb08964ad23f1c8f110520ce23e7c7e3116e1f3a960c38f0f360eea95fc13d095a144a946c18b03a64a3295ec6dd0e494a263a18d2e90e30b3c9484847908e237c4388512a2db01949449290899b064c8b644c98992150c2665289a512200a94fc367044d03ee01d80e50956057407d43ed87920fb241ec57302c5204641e88e100ca4a7a3fdc8110ff54a8e21a92a28fbf237c3ef52bb85de048a956c2cf037123661e4804b255916662cc85970b26135c93182d3109e236438c52b984661a0a945d28b010947f60c591fca56f08dc5cd4873907a12ac47088730a294ad631c8654a5671b9439352b18dca0d3a92ac4cf0e51109630183cb084a4952957c49f0a9d46be12691aea4ef49dc42752ad88ca0faa93fd27f108d46c61e58601084a46c2955c5f507e94aa6470883d23b509261248215013a07fa953c059250d4a9647088950b3d236644288d89197064c0e248439196210a467c8df119d4a8e2ec8632a5431d0c6bd529f909247da94ec18b00ae47f62fd91fca5370bb40e25299878200d41ed52978eca34c294ac76517f149ae935866ea52700d48ed5291831617f40dc528f8c0a1f6a946c235036d4a2e3e99289906221448fb5287878617e426883f6a50b053c0495283873605ba453c8a71005494e16782b11046494a940c00f003e178c25f83eca4ff237c3e58084a4fb0884109834ea4f745bc42452798e521cac30391c2a4ef22144005271909e49c430f47b38f6620ea93ac5c10c49138e271854ea4e749bc3125271910a2292937d1d1113949b611b81b6a4d716cc38151db8782173c25483da883b0f2c20e91daa4d312ac1ed51dd8bc612fc8ee48a79062)) (q (ReplayFast.packedGroup 6 0x49408a90d9207a40441e0818900b60394006810681f30f7487f843b01f104b610e81a881f303e403480a30fae3f3207cc3dd21fe040c87b80f91ffe404409690eb00da180c214935d07fe024c04790d9005a011402184ab09ee40f47d7849b0ba62f2c3de81cb217104b67ff810321ee04b407280f90bfa134c8f543dd820643dc07c8fff0be21efc0ec81cf217240f41de8045221212b41ee90eb0faa404409687dfa59a134c42347d580d2052404547bf8be2040c87b80f901463f347ff87bf207a011497090d90bce06a410e87d48f7f17c402e803d0b8e1efc44b82010c4a227441b81b7046608ec14a86bf22091efe2f8915a820710e408147b5808a0692081c0a30126052c0b640f98802024c3da903d01f243642e984010f7e4a1485c81cb1ffe00fc156819f0fe21f7c0518fcd00ba052c80882cf02051ed67ff80f921b200fc1e084010f7e4a1485c80a31f9a01740c58045011e472c036901121d603941678405020643fc3f085db0f6a06a404b821d1f5d03e620080a31f9a03e481e919f08ba1f5207ccfff08021efc94290b923ba4424158804701463f3402e803d0ba2072c0cf87f1106e1fd487f85d901f2235c7d747f5814a4ab403490108f7f100487b87bf21fe102420790eb21b201b4023808e8fb311bc88247bfa1ee10040518fcd0f7e436420190eb00da1f5e04780430fab034c7d747bf8da210040518fcd00ba062c7ff80470bb24d7446b863100da01a47d785e921d6404404b80370786039426987bf10a20fe222fc7f3033d0f7603693528147019c051935a81f709340df40a380ce0f7420087d5217245d482f80a30116053c0a48fff21ee40443eb88490fea21043ec80fb1f5e117c87f842921d617f496647f58faa42e403380a301163ffc0a790f7110a1fd487f47d78faa42e403380a301160524808814f21ee3ffc1ee840122de1f5c46180fb1f5d028e8ba905f07ba1004051802d008a40f47ff85d3039e43fc21e842921ee43ac255881107b545d63ea90b900ce09340df82eb05d205ba3eac3dd0146019c75987d5207a01143fa90ff03b2417c118824d0b4206fc0d481ab0542086c108834f0712121c14c47f588760f7605180670126023c0168045008640f47ff8faf0ba60f743de90b90fab07940e590ff235e417a3dec14f23ce43dc80884ab01f645d41ed43dd80ce028c0478045207a024c1ee90ff235e417c0e590b9029e43dc3d8c40326350f760f2840f2172053c87b40a5808e023409291dd0296494a051c067014a028c86c80470866023a051c0a5014600b40228043207a3ffc7d785d3087203e60499285024a052c85c9011055a057407280f9033d03fe3ec87f4814b019c87b8fff26aa43fc8d7905f26ba436401f84ab01460114021903d1f5e174c9af8093024a029485c82ad033e1fd43ec815d01fd02962e984ab007e0f040c591e72022039403080fb0faa1ef43ec87b10fee21048e680a507b94d7e200842907b6204487540a380ce023c20080a2a6bb011c21a808ea6ab4d5487b8fff00ce4b849add0d926b3011c217808ea6af10bc86c40a380ce028c87f93518876023a9a6c2ff05f60b3c5d648c3807e12ac1eb83db0892174c92f821d2079028e9a883c108be17147d7803b269a43dc0a7814b1ffe42e480880e51186417c0c58061255a1ff48b787b501460f62461d34d21ee10e446153558bd217c4118905ea69b4d34875806726a7108c047534d8bde4d329a8c06701154d3e21190eaa4a740447ff925322114d061b792698aee059222fc099008649a49a0903d043a1c3405f80bb06de117c0b2534180ce010c04581e5039e42e482f8149049a4d02934c067008649a4047531b88e243aa934c06700861004211842f21d6436498d931f20be08c412685af24d14c6e2e2931aa69b4b847ff534b88f644129a4c5f103b606da9a3c81b05b94d1602b81db259d4d0e3d787a507521dea934c1bf0326026499f934084b309649345341837e0e4c0b7533f822e00aa081c0e50256040a966c063259946b630791aca67b0c741da533b85420b0299cc60f0385220e38c888311454cde8ac8592a66b227c30f5333a4e20fd211cc2390d054cc62d5866ea65f456430f487183a221c2996c38d07754cae1c681708d6317fc2ea86b10c5d4ca62bb93108a2712ac0968512a64f08cc14a5325872a0d3a991c5c30c3d0b9e173812290e721cc44253218ace131298fd1d123ed49ce2f783f50b8a49ca98ec5c50c494c6e44e9240a633173c1ed4235846a06da98bc047262b17641f553138c0218ca988c36902c94c3e1c6816aa61b0e4c0b5530b89564bf2984c06b011d4af630092bca5934b24817901503aa408a983c57702c549ee93d83f68f6717bc3d9530580d64a32314c1630aee0fa2313c3eb07d2178c26345938c52164c3135303913a187a980c6cf0c69110e0369244813f110c04f52ff9c42153a006d25100194bf697c85c5007e227c8b783daa5f7017411a85f1036d4be62e28622a5ef49dc94852cba59647da97ac5c30c514bce2ef83eaa5e31e8c04a52df8ada058a965c851100606da964d2c9204e074480c52c983b207ac809528d849e49a630581c2a4cf0e6c0b8526382460e4c0b852618baa18b292cc61107fd491630183fea42b183c90a51ef80ea4bc28f5c06324cd47a60379258a36b) (ReplayFast.packedGroup 6 0xba47d78049207a07340ef81e320be428c85c8605038a0eb411084278da20a6a212c5db0c650f7621b863485d3003406e8f4e8447003c0068f4f03b617ac0f781ed03ce417c85c90a3207a013402490d91ffe3ebc209822321d60ba480882eb037e09341ee42e9801a3d3c02c812901ca03447e6824d037e0b349324223801a3d3c17483dc8437088c10d8fae87f31b4431a43dd81a23f32174c073001a3d3c0ed81ed20be428c12682e58c22070a10dc00d1e9e3acc0688fcd043643fc0ed81ef03da079c82f90b9214640f4038824d037e070c17282e90b4206ac0d482bb04a308441a7421b801a3d3c75983dd214646bc82f81cd03ae40f485c85db035606a410d821105720d3c12883a723350f760068f4f1d66074c0ef905f207a01c41ee4317801a3d3c20084070f7d088e0068f4f044640f40e6905f03be428c0f390ff001a3d3c8d7825581ae3f32111c00d1e9e0c5c85c822320be076c0e98254862f00347a781e903de095685190ff048f08748ba4223801a3d3c7598223214607b487f85db0c0a18bc24386328447088c10e81a90e1a16842d182b9038a091c00c81c103fe0ba41a742238576088a006c255001a42e417dc14f0872024a052c36f02c102461ec91590c450036048905f001a17f42fb87d921d500360068316807300e410291cc801b0954006903d0ba2174c219400d814a43fc00690a30122417c0e882ff04aa109c17d4317801a428c048905f03a20bfc18b82fba0220bec1678bb2862f029487f800d2146024482f81d104aa10948758065062e3f3411a87fd0fe60fe486c8427207a3ffc01f82ad033d109e21e804523950fe69718254862f029487f8255084a43ac21e800d2146024482f81d100ca01a412a814b001a428c046802d008a010c81e8faf040a47343f8883723a24a4416691e9099e0fe2030c061059e4b4a052c00d2146024482f81d104aa17c405290eb084e230c3eb8621113a20dc97d83171f9a018423d9011220a052c2738237036a0b348f447d784aa17142e18433a1b2477488443178be24bec0db8fcd046e4d2a052c09120be17c400690a303a20954032831721b2477421991090b8602943fa8067106e3f3444e86210d321ab4886858f0926117406a8fae862f024482f80650be2003485181d10b8a10149164091801a428c18b90ff03d602447ff8ba505620ab4884903d008a0e462f281aa862f024412a800d21463acc21e92530c0a40f492e8fff03ba44241598ba4812309549aa809121fe10f4302925c812309549aa91dd21b20aa403582ff001a428c0f585c50fae40f4022839121d6101492088a3104e0c5c9ab8090862f00348518125073e0c5a3ebc5c5001a428c02087e1033e43ac3f988c3113e1f5c310535585fe4d5416347e1808210143f0819e88bf117c44f5357887209529aac04500d6095421c808ea6a710e48e54391808a01ac2138611099a472c0e182a107220be29a8c10b01d54d3e03492ad82920242929c04500d60f728bac5db035121163f9889f0c451f863f9889f24811ec624d854e884301042e99323055a21143e0819e84ab43dc00690a304aa1ec4875842122ea40f4929802d008e010c86c8fff1f5e100c25582050fc1494e87b82550f6243ac8ba925321fe003485192ad0802100c86c85d911ae03847d752ada1ee09543d890eb22ea494c87f903d255a174c9a852ada4a643fc956903ca64712ac1ed52ad884201a499190d900824d3c42287c1033e022c0a492aca6a34c8c86c534f80820f6c2558ffea64701a49ae52ada1720ab47ff5253a07a10842f784090b8e494c3ea90b90c4a227c3f991c51ffd494e00690a3005a011c02190d91ffe3ebc2558205255945d63d890eb04aa43dc8ba90ff0bde01142108069011e3ffc9709356a2eb011412a806926a11086034800d21463acc8ba903d008a1f5485c81eb03a210828bac1e10392077487f905f251e42e23d8c25521ee00348519175005a011c022804321b240f47ff8faf0956081492987b103ba024c0a490b88f6308143f087b101aa3f32956c1e1081e1f82929c00d2146100421487e103c243fa8f5c827062d45d612a842322b701a404748c38d461f623ebc5eb0fb1088e11181a48f7b010c047425584aa1ef23dfd0d90bb2235a3dec7bd1f9909563df8faf0086404487b8067011e022c200812504aa417c21190eb09a617f47ff80e523d5095603387bf1f5e010c047934f00ce096488287bf1f5e010c04784010132404487b800d1d66018c26985f507ee2124427916f114a1f5c87f843507ba181486c903d0386174c02083d904aa112405f920506e608a23ebd10500ce003485186a30fae4be49ad47e18ba647348b183da8faf019c00690a303d607540f090b920be40f412c83bd220a442435193228f7f003407090a28f7b003406d90a2884343fc82f83dd8c0a176c46581c3035644dc0d441078bce06aa081c367076a03e61a2822c801b03e482f806b001a4d6486c810321ee103c20190ff01471084875400d801a3ebc05180d31f99025e3688630801b028c7e680f920be4c14882800d21d64aac424916f00d63ffc021808f087610e421790ff21ee221486c405b8bce06a2006c0f920be01ac0068faf006f010c9a9400d81f2417c26682cd00d63ffc0518fcd012e00dc2119259011e024c2678047008a))) (q (q (ReplayFast.packedGroup 6 0x49aaa1bc753286b163c3d254338566067aa18c2a90cf150be38892a4a85b11fc337542b895234620dcc2cf037150a622d866ea2c7174c8b152cb80ca4b2a8b1c04122c5509e02085d32399509633480bca2c70f648b191cca59717f496547dd827a1f72a11c449284317141ec541f8836504e22d919ea7ff0124a0945d58baa4ffaa0ed19105c9506e3a9941987661e9aa0bc47f0c69503e026940ea82b232437952c58d42355a421c843258909962388264a4c3024c08a81528d8b1b143029260a827178411281a8a82310ec31a540f843e4ea2174c5e505d1025e2ed8096a7f7178c9fd540d880e0fd2a05c6d107b9502603a82eb037d501e2e081db0c4550162b283630e9d0b9603c82e4a8071f8c44353ef8bbe011c21793eea80312a451153ff8d8218ba54ec13b055a2a729fdc42b27f546168c28670a7fb181431753fb897e0f9a8a6c06522994fe602c83f6a7ef18ec8f853f587920f2c21f53f38bda18929f8c5df08564fbe22d83eaa7db1b0c31753e980b2078c9f453eb83ae4fa60a380848f83257c05389228b3f1f042cf53e78f0632fa8eec4d123b918c63618630a7cb1a6c31053e38896104c1ec48af915e46741ec53e189ca0be29efc3cb08f94f763f9889f0c414f6e03284052299211e2688847250d4f661e783cb09e94f5e0ca819304b5047608c811d00554f5624d851909894f4e330865b0b794f4637c86fd0b794f3e1c9811f02dd4f362be857f19f54f2e1c9810f02d54f26088816ca78f04440b753c58a36131296ed2dd08f94f0e0bd8932a72715e49c9501b86a609ac9e142639dde40e40ed901a84bf098c1a2825e8a6f15549b58536a78707cc107468b89121e9a1ccc68b07314f0633c90aa87330e643bc53bf8ada44ca9dec37702c94eee1c7879d275d4e9e2b593a6900b2014406823ca773183c0e053b7814205829dac1f304da239a9d9c4a301d54ec61b59170a75f0d9418f83b8a75b01c40df4817902e0ad29d5c38f0f2e0ee29d4c5e103514e9e3d09170a74b15843a753a38dc612929d0c26f26e14e7e90e8772841b1f8c402820ca73b01d40df41a78bc2069a9a5c56726954e6e1b48160a7330e2c14783baa72f07cc137820ea72b194c2b08750a7270ddc8b853918ac214da3ddc3772305198e3dd88808cbb198c32e85bca67b0e043b748bd87124cf229dc35d0dde1d32229c8bf0d5e14ec22988bca71f19fc89152c185224b029c6c1af20a14e2e33f8770a71345143a65387874a44d43a7531fa63e11329c2c7950b210ade1ae82b70e994e0e2f183eaa703182c0e0537fa54a21229bec68d04b94dee24f80eaa6f30734823535f86ce0a2c9af5377893613d216dc1af05b54dd628f8590a6e715b40b253718cfe22fa932c5a524c94dbe407881ea6db199c8b8536b91da21842c448bf917e1dc2229c85b08a520be39a8717053e20ba8aac7171ac50ade8aa82b6a6d30d241145367868a08a29b2c38f0f3a0eea9b1c65316e520b641688f8a6c3219c258482f905e1dca9afc38b077512e625c854ea6b715b498853578e2e1dba9aac29f0fc503de07b815ea697145c2c847eb90be1faa98fc83111d94c6e2f281a6a633089c0fd866ea4db177438292658b6619ba929c3890632447a925c5db034d48b62b69164a3f3069c0d285a1001e070a8f2c389063a0ee28eec057081617f404291e507ed472e255851510ea00fc4209322a33704fc255803f22be0f6a89bc0450351110e21484428fb3088c15787d8a21b0104111916323b53d3e2fe81b6801b00342398f4ea21312bc98c51058bce10ac3eb425980e2096287fc5f10c4943de5698ad90efe2b6a875c7e3100a083a851c5ff2145436602481a887570eac1a741c58bce071285cc6b92495428e35c862ca0bf003c0d5503d869e1b8637082a6a023070c89b88ca9fff012c1f443ef8bce01341f74fcd83fe0d3a7d7c64103fd3d3e82f8fcc908b00d404240398b8e17ac3518845007120962f5862485d30afc0d541c5809a0fb207fd15907b1003600682e91f5d028e23484e10a9d003605190ff038a00347a788250802103420a841321d643dc86c804b08ba230c8cf83e90b7e16842f1903d094e1fe488480331ffe4044159812901ca03fc0cf4825a0be3f34412931aa0bf003406b8f4e9d6708ec9a448d7842e0d3a461c41b0fad2096882800d1e9e016405190ff0bd60fd40068f4f00b2071442887d3104a021409a8ffe904b00347a780311ffd028e0068f4f0146038c85147f58bb210b43ebc04b11ad11de23b854e886717dc9364223855e088a12ac5d70c59091e2e983d8844717440cf40a3801a3d3c05180dd1f5d028e0068f4f014600b401982472079028e21986d10fae0714882800d1e9e028c82f85f70fea1f2c042840104aa43ac30184710c623f342ed823b207a088c0db47f5a20a17dc3eb81c5106e47440db823b1f9a11c4875825507e9028e21986d10fae0714882800d1e9e46bc7e687f5010a1f2c8e892ab01451fd620086348fb3209418a47d7801a3d3c02b805320be46bc7e647bfa3f2021207fc0ff01f910ce368800d1e9e0f740a190f6862f4c7c3e54223801a3d3c01988010fa2021412a822321d509560068f4f062e101c02590d8844700347a7847104a908862ec84310c65086e1678baa838b44140068f4f1d66086c007822321fe) (ReplayFast.packedGroup 6 0x9845c3828117d1098613e82851879096e12d82609f5f51a467f409d813a3ebaa9cd5391ae152f62bc9393297a18ec06155399ae61e0c67f46dd8dba18dc3814657a282195a86cd53721b20b02a9bc2c10bca0b12a44c36f058e01240b0522f8cfe522491790a6a913193c33f90a522ae429a80dc2a12035198ea44866318bd54d605091668cc709d41368c18847f1df434041b3870e203411f41b1836606c43315533871e51ca61cd4d9287230e2a98c79f077154be1c382438cfe090aa94c38d2a514e561b093952486083a88fc38d223d54b63068726aa570e0c1c38cd8aa5303140b85527871e52eaa92c60f0e4d548e1c6914eaa4307948235513821e0a84a89807105f1547ea38834eaa3b3bdc77281e51df553ce2a58547098951ce3cd94baa6f317fca795027a8e605ba229c279070e19fc2295013821a05b2773cee7204e4de47854ee79dce076c0f39012aa3722ac450425b8d26232c12d54bd8e7250f40618607297951e6a3c8bbf04e6317a84dcf15209e07348164ee79dce073c77a506f871a0ee2305c60b0d2d3c3e0e0938128ea1814787906f03de426aa8cc79f01291a36346825eaa2f07a40f681d320a15456918816caa270a8417a551184e606bc77a5425a84a089aa87c16f00de05c2a86c36d2a1702cc0b0550991820582a83c8e32a0b44849ab5503839a2faaa80d23102d553fea7d8d8f03d6365aa7ec54508f953ee6c68e4703de393aa7cc44108f953de7238e3103ae3632a7ad1d50c5e53ce300877aa9e30d2411354ef80860232a66d4cd1e014c361b68251043a4c32a2fc57328bd53b67378eab03ca38baa75ce6f1d5607bc6d140718c1e01c40e154e98c021c9aa73c4a50a9d53966d181d71c89538e300872b0b4a18baa63c67f0c9a448c357832f117605c440694c690fb043ca71887ca98305bca608170a9c70be430781c300e205aaa70c36d03420b02a6fc043044d53761c783b8a51b01d494654db8026048aa6cc5812715535e0fb880b872e202aa6ac10102dd143e691850f1aa5534e2b981668e2b1c4c38a930391264c0aa68d2db270245f40df93ad25bb01d496e54cfa77245f40df807509f1533677981cf1e9151a6a348d70a993532409154cba3e61bca46fc39b11bd532615182c0a97352e466b54c7818a090a391c7230ef54626344877a90171a348c442d585aa202a32cc3430546195e91881708b2b19642ca8656a98b1e1c6b554c38222054aa2ec36d28ba0b02a60c109246152fe220846708fe07123aac75522824f42a5ed141077d52ee3448778a38319948e054b997da06bc63d54b780ce01bc0a854b5829a05baa59c3d308a152c62a1854908cd52be0cb948a90630444a2241fb8e7e07ec1a742d587a620c4228423f85aa08fa975c10d25d552b6033808ea6f704249bd5231819a48c28adc15722b6054a926c51b09364932065c0492451031e06580c6a957068416354a98dae210aa53c5732281529603a81c2a947140c6a954a18e060b128b5d16b0ca9527e08e816e91bf237ca4ec07102e1526e13a828718ed52660d783072085525e1a4833f0585031e063802aa7bf0f349ef549582de450c09146e9854a1ba2421c8432211524e09d81ef231d52465188a330b79523e3278c2ca91b10ac233548b854600aaa32c72128c9521612e948504c1522613a827f180545d60249174a90f012491d548580e2232aa41c2a5069d52062d285a10e5503f6a2e82c88017002c07e546d86da51b2a3fc07511bd51f644e91d1255509461b682b904a151ee0108122a8f30a0c13a8b94a8ef1b8c2de547580d606faa39c10105b951c604e81fea8df0a1c13f8c3ca8db08a4a35c2b9069d51a63c68d6aa8cf0e6c3bd54658e3a16f2107c653041d518e29384c4a0370e4c1a748099012406a096c049025951861b79182a8bf0db405c8166a74b19349d2545d869208baa2dc6ed2549516632790a4a8af08ac11781f70531083e055820ea8ab07dc11453a1870e4e82a27d44d289d0b8620282e0a62f105498b52778bfa49da3eec4110fb9506e364941aa80f17c4a0353eb80ae4faa9f4c40b27d11f862e987e090e7103c4395273880a49ca9c5c387271544fe2be913ea5d317ac97454338b864fcaa06c5d128654f1602c940ca68b126c9e25323882a4d1201cc1e100713ace02b8eb28e6f00fc99142e781ce0b9a11ac05d04691b6e39b86daa6af0e149ab403780da00da123c041048d3d3e0328f4e8a77157429d53ab86d64eaaa29c4112525442601f9108a72b0d849ca53858ad64e128d6c4e923594bee0ea92fa9133018c44c545186d2460a02dc04d00b54e9e1b593a6a4b301e492c544f818650f43af86070e5551361c693c6a89714942c85449a33e236411353578b024d5aa23c3950eed51161cb80cf02e513ae30684eb07fd510e1b99372a8831e6c6b7530d8a8e059a3b8cdb50a9d14f608f930c85ab44843b8876d0a7a0b543f1543f8f3e45e289fc4ff227d50f61cd877690fb043c1c982f48d031a240614335871e3392170c0350b8a463c2f785c5248200d444f889d22de47441ed850327f10b7e170833505bd0cce31c8680838f071c0b7433186660cc443e543b8066171c8c7534980ae4d2298bc5c5265e4a4a974c5c125d1110e22184290bb2107498b94398ade11043d85277a59a49dc030526b8bba)) (q (ReplayFast.packedGroup 6 0x6f4349825e95032a04acb4aff853e5662567c70d02c12b2e2f28704957715cc9a24aab85e20d3a37ac39b0e760ddc8a594bc85e30bc437a4a81a87a0da4837839b02de0bbc93380c30e761bd41a7809d24fa05824a3c94702f2276a16fc1af04824dbc16f4a33829205ba518c38f2ae122ee8a094770a9d06ce0d98773a4ce1db623980c28e472c7c0bc8c908deb039c12146e596da05e468042438dca0a9a0d9cd7303664464121817916d51b861c287170ee6487416d42dd8ae245c207bc35b01ed090e1218cfe81ef157c07b424383660dac39191e50eda4d7ca958d6b0e720e34a2683b907760bfc1338243042a0d3c14e8cd50dea05bc0b88101018a0b7440f880f18f219fc12081af17d5090e1b5838d0776099c1dc82ff23ca51349d7935f0e721d6c0b781710202042406286e1069e07c465a952b19aa0a7c37a82dd103e203c1218c788edb06cc1b5838d11751c8e0d99119240d196614a83ba84c30a54acb41b39ae246041308aab036635ac17f8a3302f20e041ab8287074a20d447293a516d61964ad1835715560bfc1c083a5106a23949d28833052e1c8ca2c8c2c8e471d7c46d9341034a30e48168c03189a06645ca465984c21c8c3f68a30836746040d982610cb21db45558c7b0cfe3404143875f19ae2fb4a5c82991e1e0c1c82a4a3384c233fa0d9d181036619641308a33150205e41438357053254fc55d87ed16720c1c62a4abb96560c1c5754a8184c22aac5198c5f2aea196433f8cc318be0a645df81af1e1e413a519c75f0ed9236e2bb95a0836746040d947c98f924d5a0d9c26128de1db432c8aab291e0a5c0bc83572a7e1d7c0d988db214a19d46af9341214e19fc92448db8c9e236cab39341181906ce57f8b2b03662c423b6c2610eda34040bf8ace8edb098432c8a330eda09e48c08a808edb098453587230fda28c455591810c9a1584540952b0cfe1db2519c65904c229ac39187ed14622aac1c99181150255d45194a8198be05fc5494a33aad6531a518cceb02fe2aea391d18104c251bc555948f052e05fc540922f152519661308cfd02f22da45658cd30e4646048c38d5106e635b45198a3119fa2aaca4d8c7711ce32cc052950d0cb20b0410e8be9060e54fa473c357060214ec89a91d28e47460461e946f1ada33f4555829718ee54fc0f9872311ce4d0469e4acb84c233f40bf875f159509861308d708edb114c89186af01a60cbc89242619ad64e3c130935f06ce0e341dd82672b5e1db43f6952b18f20e343bf956e8edb0e343bf82ff240e0c7ca2687290eda321c5d18c4d0dea06bc33f9063270244423b6cc792a561dfc66a86f5053e1db447a881d204d56be1c6831d240e1fb463c877f070e55bea638d3ea71f09841b3906e98ab1dfc5ca938f17b12ce63bf8c55271e3332130cd6b1ae230fc3278b3904c2460414a956f214956b60f9882e917756ac1dd41b38cfe1cd432781f3036622ec35755aba3020a52ad4c30b19fd569e1c6816eab4b4c6c0d3875aab471fb469f556f9abe55baad0c0b502c523460c588d103694926626830118a91c8e3918cb298730e74555867f214e448472e92491abe4294ad088db0c9e30e460655a18e6a335c62081f3036530e6327853b187230c2acfc3570e9d56760259228ab373c2478584091e0d404e91890130055476630691d8ab3307cc1ac87b8ab2f0da4996559586ba1d428abc1f3187d357e8ab863b1abd523e60c8d0119fa2aac6818c5f052e48ba6a0c8db1a8231043288d6c91b7236c326948e91b7236c61e5593a29615dc44884412286195aac8c375069d563e2398778ab1b11cc933558b8bc219baac4c47328cd4d561c19354ab0f14c426355858dce128c15355838cce55743ad481799fe205c66a42b5853e0ad29cfc385273e0b8aac0d3c70e514f5e1cb80cf27ad55fe010801301790ade377855d01e60adaabec7a526bd2ce659c8d708ee716043b9557b86ba4e92abcd51b0ca955de239816aaaeb526c13c8cfcaae7010c05e4d5f8b421a5a3b6c3870ede1db42c0867f1abd55c61b383baaadf35c463c8d6b167209e433f90a6902f0c0465a4339902e0ce2391c30119a50e561ca87228c07180c2de556d8f261a02ab5c37f070e340aa95d52b18aa0e1463e5569aa6633faab3cc170602306212bc49f093a0a9a04ec257013920be1c1867f0b0220ba90fc3850e2e487c9ab51858bba4612122c2270bc2091219bc0490bb606aa122c045035509061228337048155962eb862f0b5a1c12346d445231a1a32ab1c109054d041e0268106aac30a3c1c583b6aabf175c382555d845a08a4aadc0490721556601180150179555e02482c0aaab335437acd730e2e3582378c38b051e50fa2cbc6f50b2e1bc2a6dd55129b602faaa9c5c7033d18f631e847caaa3006400780beaa9f009400b80baaa9b0dc437f85710ec14c26021930884a7499c1cb83bb04a6030aaa5c7032911143e2878accaa9322744588682aa8f368c3538d989e03076478054f99b3e1d0c6cc48db8ca634f234ac0cf288a1a5446d874ba9f211fc278420384061d2aaa2c5db0bae0b1aaa1c4610ce9516633a94591a791a36067868ca8df51bc60c828119f955062d985ab0e5554fe55587ab20e954f61b082810c9e2374921874aaa77178433847738e2e1dcaa41c11b267d51a639e948284c3) (q (ReplayFast.packedGroup 6 0xb2402d8d3d04bf097c8498f0920f2423c7db9045082608ec0ed8b929deb0ae425e858302e244641c687a8837b06f40ff901a8043008400980be9abf06449b742b98d760ae2485c90b29f527de1b291fa857327dc15c8365071a33f636983b485730ae4a3080cf13ee12f42c187a90e5a0dc4aa689630cb61b04364947120364eb41528ae294d30dbca694a65817a06849b4955693ef0ae425e858313ee0c7c3d48a638d8e55324fbc2b9019e12f42c184870da61b1caa687a906324eb4a30818102f629745318a6119ae29924b3c7a912c7199caa6490ba9fe07a40f68e648f9f53ec3e742bb92ce09d44b142b98906432c15d8291090e12f4366847124a60db42c180cf01920e341da914f02de14cc9d682b913ee33f453488d7879e16e42d7872709e50ae62c185330572242c52e42b98b0614cc9a882b9226a060453b8f3d1abd0ae61b682b9226605842a388d694d30474a868a68854b0a9477a50cb89061b4c2c184bd0f52489c88c82bb0cce0db424380c9219614ac9e38345045a08a402480bca197033c2c18487244e1d7c9d684bd0f524464366847115c634f44855091a122432c20390dca6df0654114527d809602f2860d0911e4a3cbe2028f2ea123103420990c099cf15542a98ce68f9f392c6c68e4f0f9e3922572c5e10ced1f3e02c92728e3b128c38e41058f9e041215dc2bb090e12f436995230b061ea488c946b15c6033c3af93ad030a05ec0408b252a222c2215dc6d3057529a60c0817b14d2299215dc2bb097a2b942c1911f0f512ffe8cf83e70bc60b1a572c79f244d1a362eb85db05850aee15d83b3019e0a4a15dc487097a1a6491383a90d1a120c36386cd08e20aec90d490b921644d40e28f3c94bb06040bd8a5c9217357c784908f208a076c57242bb8b0614cc18c9091099e0d949a88bff222246046a881650a86151c27987270b5651c415d890b1dcd2ffe79e8bfea123033ca684f3d81c63cf282bc1d303da415a79ecef91e7a3cbc792927d1e712ffe8418d5f21263c24847909100b217d41fb884f2302033445281bf280e4112485c27304fa2ffa346d22706320ea43cf8583090e14cc346848308da242c2bd80c1019a52547268db501be3652485c0c9121605ba9a8d01707d14c9638b8cf89a9b2cfc0548cf095932b2456285071a992b2628684ff159148860bd8b3ea26f15642aa8553169903f602680fca04b0b445d9501786de012c0b04f1ba04a41140e68f08854b545c15281d503d63bda152d5171df6074478d42a385460d2c15294e69dd7405c77c81c91dd5405e0ef81d3202d409e91084f297d30e6c0b7839b28ce4f1c3af939717d1334e2d485b70ced21be2f091368e3b0a8c9a8468d99a6141c2888d1e897b0e6c0b8868928ce1b4c34686cd090e0e6c992871d0f361cec236886f097212f4903936f012512f606693390b0605bc2748531029a1d7c163819117d206845bf9026897312f425c486f8d12519c369868d019a1b34363848709064c9438e879b28de481c3de822b10dd51be243848328dd51ee7738ae2a8df1a24a33868d019a4ce41cd922702ae4f1c7c7946b15c63b9ca379134a8ef2d8c0bc8cf8a8d706140bd8b3295cb05ec5725459a8d65162a37c50518ea09d467c546b850609cc62c5459972609d45dc53dba8ce0e6c278816ea72f16ec2d8872a94d3142c534538f8aae15642a98b5c93ef27dc2858a1ea6df053c16353458bbe0f9a99fc34306760b221aac35506ae2dd2992d2670b061c743c984830af61a24236873b0736519c0b7854f22861b8c27784a4a4fb17149ed524980da48be022808ea40f0114a5642bb857651aa8dfc73b05424c92817d48122e52c960bd8b24a03340648df902f039e079ca8e51bfa03207bc0ec951ca05f3ba40ed9014a033406481781cb03c65472817d051039a3c6a80cd02f2032075c7765135a26a46fc0e781e71df146fe77581db202d44d681a8f39039a415a888ca7b0a222f4a07ec36d009603f2853cc55158e13fc561506386920cfc16450279dea2b8e0bd818515c53bd68139043208e07bc77a5027a04e3c2c0ec8f02a04f076c0eb906a9a03340467c45ad87fe16b42524fe58a1a144468c4b7f98722dfa7c7d19f057e1322677c5570aaa33ba787c36f2296522c1a7486f830a21ba5bfcf0f04e609b45bf4f0f97fa09f45c84d6d8b5a16843814d3d830a34f26afd08f1e1210348414d5186de16cca3894689a7b33d42858ce497ff2ffc2888a7c85b70e0c16d4d378aae15542a98d369a0313fc67a4cfd98aa334a66bc0812a21334e5638505156d31dea9b94a098ab141c2868d4a987309fc13a828316f521be3cd877d10de307463193b519d92db600c947a8e3b06143cd87930e3a499c064836f0e760e6cac9816f23021a24a33914b16da54349138be9822253042dc85af0e552db61cd816f28ce4884933836f0e76452c3c9879b0efa06045b68111014a445ca4080bf24be07fc00b804928d216f49bc86d317863b9c13e827317f92db653f8b69951a2ac49da8aa892170dbca6d81608e3b0e6c0b792670192543c8c0868928ce0dbc39d914b05421d7c38e82ef022e0d3c0c28b6903fe5384918818112152da6a3085b50b46552c99f4b398b72169c3844807a72e201c9c54b1f8ae246fc3ac91710dee0cec34887788d273e3c0ae8fe4837b) (ReplayFast.packedGroup 6 0x2112aecc4711bad4aa672c87f90b263934954889eabaf1a6c2378e56abab11bc75b548b9d4e39d47548df30dae522a69ec73f0e7a0f2c69e55d39b3e130ca1542258e7e1ce4a9d866f044a11246c095d18076508277ccef90389573e1da872ca8531cfc39c94291ca9573627495ca85e71cf439d860f05e61cbaae5c73d0e76183c39255c78e7a1cecae35337a66e514aa96c73d0e7654b2ae4c4052211571e30684e50e4957162e284132531570e73895c188de39e2adcc04d069a0d04adc55bf8b82170c758941f1d1d56ee39e87392b7549563e591d124aa22baaded2f50c26507c75655bb857e2b2aadcd10527e208b2adbcd9701c6393a461c5e72b6e230c6db55b7869a0d04050941f04594b3e06e8db6862f3a5402b8df3062e4b3aadac73d0e761c9439384cf059a4bde97b88ae8c071cfc39e83cb0c0556ce024821d245156c62068059245556be0a08844ab471cfc2a685471cfe39c41e591d8ab43051c09d8df0aaaf00bc0188da6aa7f1b2ca9f48b7a5ea0f4434c953f2b4238dc74480570b821a6c74586071d2223c42008415038a555c25f8def116e3a3aad0d2f50bce0f2439f854d0a8e06448ec86092b423ae434d800cab434bd430483d12b423ab471f85c100ae23c42008415038a555c25f8df7116e3adaad0c5e707a21a6cab3929d1186106c4008db9038a1f4401795a11d2e12fc6fa88b71d61568620a93eaaaeb103402b922aaae31afc34b53e3805e17049f1556f88960f62ab5c4bf0e05559e71a8e37283e38f2aadc05711e154fe39f87392a7d555e7428e731d32182497a554b8e7e1ce434c869b1b3254fe10f953aaa6f11bc6cd4845882621120dcc05707961cfc39e873b03224bd42de85bf0bca54dca9f81b90e5e1394aa541b98372384aaa5c73d0e76152c39384f6aa7f54dc39e873b1c163aa473a8ea702661cbc01a808509ca1f3474a916f28a554de39e873b2a6e3aa473a872f0822139474a55378e7a1cec20a84131cfe39cc272872eaa5710342098e70a7cb17049f2551d9d2a10346ca551585a25452a8bce83080e368aa8ac7390e76331466e878319bd54466d08e91080e39faa7fcd8b1c6e101c71a54fba9f6365474284071ce553eea7d8d91081639c2a7dc4030822364aa74c73d0e7653a2a73ce6308123982a70cc4518fe09ac68254d7a9ae10142048e72a9af3a142078e70a9a74fbc75854d19cc2019471952f58e7e1cf40c883c90bce16f2468c2370c7223428dbc73f069a0d1c39d91b71c66397c2f8929b25f239a434c860923221a5a8dbc3cb0e7e1cf40c892f50b7a17a4304931d236e39e2a67cead253639da97ac5e10bca533c2f88e3d1c821aa497a54cf91aa4b5475854c78bde17c471b54c5a7de3a22a5ed3ef1d2d52e6a5c8dd11b9645346ec54b9a3a220dc97d8e3f255638daa52ce871cea101c6cb54a18b8a170c73e549f838a122c1f7535186d64d42917c06b245d526e2e284052481523e25485cf0de5522e1588842a8fb4964a3dc4690f6151be1b382910775469622091a4a8d700d42e583daa8c710e43de5459809208740d485a12949512e15f955aa4ef072c93b50d1a1a2512c79b5001855a0abc800544ba192104487150d1a8963d0c20390d0a897100c2058f2c8ff7019411b84330ff60a22a1dc1cb209d50de1668837252147d610e805aa2eb08748ba48af8bfa47d2414c44b007622bc41451f3a3e6067aa06c44b0416302a699cc330ca634ca9f4d06f012a0d9c14a4ef59dea1ef29cbd4ad08f94576254915c971b19445c6536f86d61d6a9b4c38d293d4d463d0875ca2d315942c4916922594d361b587a107750a86150831b05892c7e1b388bc818f0e5c933816f0212031a335c4410e722c7c061943d0cd6197c34888baa3830dac3cf91c0a0bf0c041d247558eaa104c2069076838307040df85a120bd4bbe2b99462a3f71e24a62511f8d8e50da888c1e72875437601993e8a1970da483750938ace512a82bc03d28193c6e080934c9dd73bac78d4a1b89ce0ffa4f9ca1b13e613fc4f74a1b8a0a142c50d504583264bba797c1af20993be625f82c487ff01dc1ff4ef58032003c05d4d3d8c2216f24b3c4c7098a1c0402583ea92c74634279401b8d76006a3aad07b080e4212222d47d25d10ae6974825fa4de4f120dec0fd07d1006e15c801b097a160c24381bd2656259c82241bd8572006c25e8583037a258c77a41bd85724cac24382b90906006c3aa8bff04be1b4c36694d702ae11140de945915c7424429e47558036160c25e87a90cce0ae41b6825f08fa15143698755057e08a41a281708a7b3c947978f3884bf006c2c184bd0f52199c24382b909060db436986cd2232460429e8171068a08a41f78ae31a7a097c82b8f3903aa3be279ecf0b1e0a10147834a638b420ffa00dc2b90036298c25e85831deb4cac3d4401b8d8e1b4c00d475586e21d8229ed17d0a7a496200dc01b223e1b34243848300360ae42c1904517fe46045bf8d3d0379111688890a7054a14f4a6741bda11e41a4784907903de104c5e9401b85724cac8c082930d760ae49958ef523020ae424184bd090e1b342c190450f520dc439680c127be2dfc79e819305ca11f42a28445088e1d843aa86fd057e06f41f3804f065206fc975801b2a29411629993c90a553cf679e82bf28f53cf61b881710686))))) (q (q (q (ReplayFast.packedGroup 6 0x22d445695170c0a53fc45c8d9b1186366445b8d9f07ba56ec36882f71b1e0edca8a48c38e7e1ce4361866e916f1d9445b48b9805e1004379919f0c620ba400594fb116a545c2ed90a32626544439f8739080e39e43b288b91cfa232433788c291931b0c461c8b71ced22e601784010de6467c31882e9001653ec45a95170bb6428c989951106820d1c1ee95bb0da20edc46148b78e721cec95048ad880210941744631805e1004379919f00160ba42ed94fb2626544439f873d0e721cec0c890a3116a3a2c7498765115a18142de925d0c62296c74787431d1122b601784010de6467c00582e90bb653ec98995111b26428c74588b51d261d94a7f940b1d160d341a3873b04ba392c0e992b68de70ba420086f30c6a1fd445646f385d200bc00588b70de622e245ac58f1169231636687a68de70ba4017800b29f61bcc24783dc8de700bc174800b29f622d4a8b8347068222dc1dd84010bb6428c98995110a8e1bcc46287ed22662b3a462c3470e7652d44618d9b1b1a363c3b283a12442340a461c73b080e39e47248e5f0eca0e840f48bc69173364c0718e4a916f15342a3953f22ea119a45ac7390e761b343d248ad8a9a151c456805b0d86119a456c34d068219a4368822c85d30ba4017800b294a365c743840b2a3a441496742a186821cec28d82a1029a1ca470588ad1d510ba6017800b08020d041a3834b1106016c083919f038a1174a2f82e9116a103420a8e85097e52d416248b591060d0439d834b1b2636046c284091b2a12fc28d82a1058a1ca40a68da11b0e22b626b815d16c50ba6005802f1106016c200919f020e0714a2f845d28261ce417488ad1b2636042048d95097e163c6c28da302ba53e45ba48ad8e72103420a8e891b663a1425f858f1d1e37bc749815d026a1d0c5384883aa56364c2028d9085d310042a68341068e151c2a581910de6220c0b88483019222541dc83bb043e087423394bf079201349b482e92b0d225639c873b0f49220e379854d068e151c02d95e51106119ca43817091071cfc1a083470e7254fca9d88038d8e0eea379c3410a8e05945354619ab72016a017c02f068e185e033859d80d205ca017c0450802023a005c401001649242ce400b900657841e584010e7e15342a381910c2e39d42f38107038a34f48ec8e3b1d5200bca078ea30016172475384bf0c323a52017d5e11186016a005c6172bc2200c73a83cb0322151c39f854d0bce47647548d3d1c7610040e2919f020e002c74a8619005e3a9a30cc2a9057e37cc732824b827a208a017c54b0dd62252005c6172bc2200c73a85e708021f5c6db802f25ea1824752941f1d4618e40c88d3d1c76062c1e585470e7e15348ec8ea9038a129c2f48107055212fc6f98ea70dae1bcc46288cd1126092c03f800a8c2f200c20084150c32139430e81ed0c2e07bc0ed861b1ce6392472f8e352a7e571cadd82e5099a496473b8e7f1cfa08cc12782cd099e1b5c45a8e788c370f2c1f8873f0a9a151c0c8804d00b6179c08392f5233e07141008d3d23b20aa43048449094e559c7198e431c7e0ba495a8e41115a1b5ca0a44e5abc20f2c1f8873f0a9a0d042a3873906960644272805b0bce041c97a919f038a080469e91d9055217a43048449094e186c4418e991d7256f425f82c51d6e1b5c37988c7113e188434c86a71d7612049a14883a5ea18242f483cb0322151c39f854d0bce476469e83f10e72220c31093e50d321a8c3509429281e22dc74b8eb51cce163c9a14883a33e112402d8201113e227445488371d66220c455c6390d361952441d41f2bb1186eab38e3f0c721a6cabc93e489cb39cc30d8e7d117238d42669259059a11bc26784e51cf239fc2f588ab0dae220a45cc5f108de39e4455889d106e3acc2388dce915718849f286a3114f39dc43fd53f1c91186e1e583f10e7e15341a38547069606442f295bb1a7a4764ad182f71cbe409471a461990060f2c1f884010e7e15341a083470a8e1cec1a581910b7e186c2e08d3d23b2559c30c8e732942568c73b95bb223e54fc17b8e5f1d060edc72482d107422ea230cc3470696041c0e295bf057e12fc17b8e63204a3a7a2cec8032bc210046cb8d9100b6467c2ce861b0b8218646cc866917e1167643f859d1006364497a86091b3606442f38d3d1b1610040e284a70bd2041c154805b2bc2365c1a68341283e1f5c453822d115a22a4aa588c9113e18840ec86f31b1e0afc6cf487f8322200c6c885e71a7a362c0c592f50c12366c1e585470e7e15348ec8da10bd2041c1548401038a0134af08d97283e229c6cc88ad115618e4413887f0dae367c1748d8f097e36140ec82d1062a04fc6ca48a7a5ea18246cd919f0892016c10085e72bc2365c1a68341283e1f5c1168d992a964ad2401c1910e7a1cfc1e595e90b7a18242f485470a9a476469e95df082617141e084012492362c6d08d9b08e2360c11d805d1006363435181d5114e4bea401c18b2a9654fc6cc86390d0622cc45c92a510061b5c0db8d9f03b256ec6c755eb8da6368aaf4d5df081e104c20095e68377200c0dd55e7a49236542d0847114360d1c0b955e58682578e2a38164abbf578420095df2492365aaf0c1910bb6180aaefc47101ae3752aeec471068e05c29f0c4cd27c24962aedc05502662112470ce471c020154099859311c2) (ReplayFast.packedGroup 6 0x371c72e80d508e6377a002c2bb000a03fc351869b0d423974a9f8eb481ff00bc15d800501fe002c39d86a52b7635e46948bf10eca10e4a7546a58bf2002c39d94a11af2187c3b2889f22de172675f8e832b9237f207fc73b23523a82002c2bb000a16842fc800b0e8e39cc2e280ff0b923a5c34d861f113e45bc6f891092b763a722e4c73f0e721cec33784810f4903fe15d87471ce6171400285a10bf2002c39f854d0a8e1ce42a58e630b924ffca9f866f0ee23934224803b03d603fc98e45c98e8e0aec73985c50bf20f0c0058e970d3618e4974889d0b923a7436b8a41112517263a3800b05763a5c974889d23a24aac6e9889f22de39cc2e280050b421cf41a085470e720d2c6f894f3007e1c2c1ec8449089636d486c8099043a059453243379cce07bc6cc42bb805e3a543a3800b0e763aac3b282bb1d464ffca9f8db71c9e1a94696843901be365a15dc7650d3a1722002c02f00161cfc39e873b03220cdc00285bd002e06a447e95bb0f9e1d1c7558765057627fc4c68ea3087254fc48547cf9a3a56ec01783f1001628ac3e78dc52a7e087473b8e671bea555c2e29492945710e44fd48fd83221cf439f85bd002e06ac01788fd145537166cc953f0f9d23f60058d1d0552291c47e86a32a7e379c72494a91cb1347634d8a468f9f242c4bd86a30f9d28ae00b81ab0552002c73a8ea70dae210c6f94005866e00bc2f0800511fa1a6c34e87471d5523f60178ea30d4223363a38eb48ddb07bc01a8141231d001601785e50bc216fc2fc800b000a3a8c73b8eb10c3e227c8b795c91be9001631c802f066e17942df85f90786002c00287470e721cec6948a411aee35e428c87651aae3aac75f86ed26051d1e39c873b286900162f285bf066e00bc00587390e7600142e48765286a3aaa3a2c7450e8e500c2c445c98e7635e2002c6390bf20f0c39d861f113a474445888992556001444986d71c22376c03785c90e2234b41998bf5087208cc6cf81c3116f076c72045c99a3a4fe421c8d9e800b17e430f889d23a2001496843378bf21c3c01783f10786002c2a58e951ce613cc2e283370bc2179474b8e9d0d3618e436b861f113e290495243378b8a002c39f854d0e7a151c39c873b0a9606442de83371d2e4ffca9f866f0ee23934224803b0d460f5e99783d8866f1a6c31c88fd149a28ac388930285771d9434e8a4c805f0cdc21b802f0bb6002c2a3854b0b920aec17484c311720f5c7398e9d1be212bc884883b23a2226470488b717c50f5e15d802f001613449538849109a45bc43a83d728a64afc6f643d7805e0aec19b84370e1e176c17492a7109245bc0058e7d07ae230e2558df887af00d4a3583d722ea112446148b98a96151c26183f10e1e13cc7248e4d0de6396245bc1d303d238e49478e628577172419b8437005e176c00585470a96064417484c3116e0aec45c8e5b001a4ffc06f8dc491731cfc39e86010b7a18bc3618e9728023ac245bc3f10e7a1cec2a58e491cfe180490a88b91c690aee19b84370a96151c2ed82e90986172401783f100161cfc1a6873d06820d1c39d8191116e18043938725242a16f431793d90d721b34177825d076e0aeca008e411cb222e60e995b48577393471c81d3057522de3228337086e152c2a385db05d2130c01781911cb63a7c75e84a9119a17fc45b869f1171233639f873d144616f245bc62b0c0a2f840e98e428b930cdc21b802f0bb6151c2a5953f0da2475431793fd0c0222e417484c322ea23342e488b71cfe3af474f84a91aad17262e585c91cf922de31c83f10a96180427985e907861ce439d92211c723a740c588b70dae3a8495291050f4d48862688d62a2eb152c2a384c307e213cc7588e771d2e1bcc00648cd866e10dc2a585470bb60ba4261802f2a7e1b448ea862f0c0222e42f493fd078618e44668e7d1ce638d473f85c903164a9c36b937e919b1a7431c85db0da218bc30085e927fa0f0c39c873b0b96233474e8e9f1d4238e436b87a703164a94882c3b30ffa2ea473148cd8d3a176c368862f0c0217a456088cc9753075c94e4ac1a8a620ec8e893c4919b0fc42a584f300f61ce439d8ebd1d7e37e426887a7095604f456088c98766055a174c73d0e720ba245cc00b1cf23a647568eb90b964a9c424916f0e6e37da456c44b0ee10fd67418ea125263afa19bc02f066e0fe41fa44258eca00321fac63500162f4c36686c300f61094302860107ea22b472a94f71cb622dcadd8e58915b180430281d303d238f47218e33116e56ec72043f59c8a074c72e4337805e176c8518e79006a016400580e31cae54fc36880971d5a17a42e5918107ea0a54424821d22de55bc6dd402f8bb600bc46186c3282d00be19b802f1b310cde2ed83f10a9a10ec851920708f900be2ed83f10a8e152c6c8802f066e367c31a862f086e18042618d9509e63684379c4a909a2352a318c7651b350cde2ed873d0e720f74174d4f30e0500be6c885cb0bb6002c39f873d0a8e1ce439d81910da21ae43668d8d1b3620a46c08337005e368430085bd05d24af431993d50e050ba63668da30e7253e4529402f9b4636442a387390e76152c3b2802f057e132c6c28d9f29f212bc6ae402f9b4636341a083470e76363c1db83a11a11002e1a0834706961004005802f05d2176c379919f29f64c4ca8886312146)) (q (ReplayFast.packedGroup 6 0x227c8b7800b1be2442425ace9d05d31794174405f800a121c02f43339c9e39941a083470e721cec75583b70742097e3a28bc680bf00bc12f8005031a0ccc3188e4f1cca002c1a0834700be1aec75583b7022b0e845dc405f84be00bc002818d066625f415d8d970c62002c7528e4f0ed21b1c75185cb10961d9c31c858f0efa25f47328d7f0bf20f0c39887390e76121c4b4811527f2017c4248bab0e264a9208ac5f907861c44440884f2789017e5ea8bcf0aae1624444886512d218e42e585f907864fe45e68849022a45bc952805f14ee4a6436c813b096925f6732870f07e20d1c1a5854b1c1613ec17c88d589ae0b4c5d6484b8e762f5c21c80e31b2d1da67278e6506820d1c39d8eab076e0e843b28bc68c631cec36986bf1d564a5475243338d3200bc1eb86d30d7e0ccc75243d7868e23f44854333805e3aac73285f90eca0f5c15d8d971216075c1998e3a87af399438783f1068e1cec1a5854b1c1613ec17c84d705a63342199c02f2a7e3a8c2e5803500164f14424884b22de4b0c1ec8333089608cca2c8db684bf063400286990bf200bc00585c504be18c41eb861f113e22748b791d11162226470182bb1b1e242c01a81db2a7e1afca108e331cce39a422583331b5e08cca2c43d78d3217e4017800b0a9a0d041a385470e760f5c0f781eb0c3e22748e888b1113225cc4858d871b16229ca9f86d30d7e368c6cd83330466516423381671b020ee41d18d4c8c631da40f7897312161b4c35f86311b451da62e286990bf2002c3b48e6f0eca187c734889d0d7e474448588990576380a3b4c5c500161b4c35d8e47121639a48a68439245e38ca12fc6990bf2002c97c889d23a2226412f8e0305764f146c7425f80161cec12f848717ad097e00585f90d324be444e91d1113217141eb8973113e45bc3b4876504be1bb46d1425f8bf21a6400592f9113e45bc44e91d1113217141eb87690ece1d944b983c30d8e1b4c2c7825f11a925ce1a388fd857605ba46ac00b25f2227c2e2873d06821cc439c873b069635f46cc8d8d1052017c6c08d9f009217940d58d8518ee129c97e425f8bf21a6412f92f88ed317143b488d50d76383c15d86ed1b35235675d8e151c8a1afc15d82591cba368c06c8dde8ed3002c1a083470e721df43b48bd50f060ee45dc47698efa0d041a387390e76124421c8bfb0e8a55841db953f0d7e3ab47078e3f1b3651649f18dba8e8b2efc3c08bc4831b0014017800b06820d1c39c8e751ce6397c0c68e830e8a1da43b28e790d7e0edc72483a117722f142488781177d1da673a8e5f0e8a1cec5fc474583de07646c88e35031f10e4917418d805e39d473980050bf20f0c005873b0d8e1b4c35d8e771c9239e42e0863911aa07ac44f889d23a2226470282bb1b224fe44be942f17f1017e31c86d7254a06340c7898912e626143b48744800b017c002834702e222542c784731d311aae17b81d7239d0f5e03288f083a339cc2e285f900160ef474e861f01ff227c8b795c91be1017e002802f0e7203fc02f8e751d2a3a941eb8ea303a2393c1278e3b0d5610e46cb88fd131a56ec8dd8ea6931b38ec38783470696399417b81d705a22ec247ec4391b2e00d42e5800b11fa19343a183d91d4e20ecadd88371752399247ec4391b2e1ce439d8d7b0f0a06cc2948ad900fa2fda355cea300161ce42cc8d2f001615342a3873b0efe193c3268c271a22182e10e84668b33002c1a083470e721cec6968d2b0f061d0c6718ea72b760ee20e8c02f1cea0f5c751800b0e7e1cf439c86ab03a238ec12c8dd50b3227d469591f10e8617947534599887203646cb41d18d56099c017800b03a22f4421c95b683a31aac005873903a607446cb8e65087256ec69587431d4d0f5e005873f0e724ffc2f0953f0cde36dc224803b0b320f5c1ec45999c9e002c1a083470b9e3a9cadd8e65076e0e842cc8e0b0576242c5e143d7aa7e393c9ff8db7001620ec8e8889901be382c15d8d9680bf03fc00285f900161cfc39c805f1d3239e42e2860b1d5a4ffc2f0953f0cde36ec72b844900761ab41eb460b8b8a17e400586a70c3e22748e888991c1e0aec9e28d9a80bf17e4005847314822124427916f114a263402f86ad0c3e1704515405f88e62904424916f131a017c42788a50bf2002c352860b21fe187c47881db0d4e229c47e8e54931b002c39f873927fe1784a9f866f131a11243568dad2ba2392202fc05900c6017a520c00b11324b4402c805f80be374c6c182bb1b9128ae6eb8e7700be1714999498d80161cfc39c873b0bc219bc240847f1a5a34ac3c08d208c17002c39f87390d4a182c7248dcd00be4b44424884f22de229430f86a71caa4ffc2f0866f1b5a1124ae8460b801654fc1278dcb1c7a017c3539332849f1cfc39d824f0c1523f6a9f8e9705f6399a453cd992a7e3632352c5c50b82229a15dc04526a503fe00285f9005e002c7558ea11d763a0c2e280ff1d6a0aec72e86a90c3e22748e8847325a2017c6ef42bb81fe3ad42e2800b0e7e1cec15d85a10d2e11cc119824f1bbe391402f92cb11e2076c73782fb1b450aee2e2800b057604b46e3844b284220ec8b791d1113e22649208e150d4a23f49468e4491fb07640ed8e6f0f9f1f546d146a58e7e1cf400b804523e2368c0ed8e44857700b401d81a9043a371a07fd3ff2a7e) (ReplayFast.packedGroup 6 0x1ce4a75890b2a7e0cdc3a186a7090e35da12fcbfb04bd0aee0dd858f06820d1c39c873b0f4a33f439641d180e2001400587390e7607442c78d231a6234bc3be85ef0aae15fc2c4888711124484472876f0ed60cb41c3874f0d3618e4aa492e883a301c400081bb000a00bc0058341068e0ee40e88e6d05f605bca9f8bd32b9a0aec15241d180161ce439d8bd31a6234bc67281ef0f06074217dc7391cde4a2473341d1868e23f46d1413b83a23a0a038c005005e3aa474a873d068e1cec03885a10e4a13a40b7412b8d7e093a038c005005e3aa40dd80011cca39d4375873f0e7a0d042a3834b0a96064416284cb1be606ac15884af002e01145d085bd1b2e183c0eb8e3a800306ec002802f00161cf41a387390e760d2c0008e751d2a39947538ea90bca37cc381803f094e0f5c75185cb07b620ec8e88071025638ec0eb88af1b2e133c17d412b8e72179439e870300161cfc0c8860f2b9604ac2de851b0a3204ec48743338da61d1a038c001005e06ec74a8ea70e72179439e80051d521c0c1eb8ea3159639d4005854d0a8e01c4727812d1b6e119c2258bda80e3129c6f9803f0b960f6c41f8813107647441a0834b06663aac2c787470e5a1aec34c839d1d4a20a49558db71baa43641008289046608dc0388e3a8667099c7328341068e1df41d083b70666148c5dc43d79cca002c1a083470e7654fc88f8e4f07ae0ccc75583b70a460452000c1bb06820d1c39d80010b8a1704a5086a51ce6397c73b826703d6447c1db8e83031f0e845e14001868e063c44f889d114a45bc8e887d1096a000473e81d111fa367a0e8c5ef278900068e881bb000a002c0c885e503a2000473f8e5f1bda18c421c8d9100b200c409d80848c63474439f873d12da16f430791f71c6900062f2800b0e7a1ce438184a707b60004968418d8a9a151c2a5953f0319063e25a85ef0376002c0c7862503a317942f781bb000a002c39e873903a239b472f8de9007e1c0c25383db1076474431891ad2b96380c267806307ed18c62f783f100160d1c39d834b29a238cc1fb81db099e363c17dc72905760bd20e8c34703de076409588fd1b1504ae2f2800b0e7e1cf439c819112e636846c291ad0c1e1c0cae58d870b7a146428d812b121d063e0058e6b0c4a07bc0ec8d9f031e39020ddc005005e002c0e895bb03763a9c75e85ef29421c4c7208631113a0becada86230c0e1a6475b87470d423afa318c7131c8201942f7873b106e47441fb84cf0e520b3494882fb83b60bec6cf41bb83a256ec002802f001606ec7548e7f0bde52844b98da10c623b04398861f113e45bcae48dfa8e631a9c356800d2a7e396a318c7470da6038c72d45c98d321a9c3a38ec083770744017800b037618c438986992b76002c2f794a10b9238d43a28de48e271cf439d860f05da1c9a2e4d5bb29421a6400585c90da61aec3898731229a39e4ae48df68e633924ae48de68e270d1c39d883b23a222bc267872905de05ba2e4d5bb294217bc005873d0e76172445784cf0e4a1ca430382cd0ed24a440ed87130e624cbcae4473185f63642389c2fb1b091726a5085ef24e106ee0e8802f00161cfc39e873b0c6217bc38987250e4e133c27482cd05da1cc403285c9115e1a5c428823303751cc671a8de51bfe4424031927a8e27002c01781d10e8e151c2a595bb099618c430786070e2638d46f28e451c7e12bc96247138c0e0744add800b005e1d1c31894a10bde1cec2e482cd0e52133c4578849109e45bc45287308b930744add87470ed20194a5085ef00164a440ea92d11092213c8b788a50b921c4c30f4769a94217bc00587fd106e45bc44e87318b92187c89787138d4e1a84756953f1cad18c673a8df3221220ec8e886310c1e47dc71d46318e7a1cec3928727099e0bb44578e3a83a300140058e731d3e56ec74e8df107e21cf42a5873b242a38e4408910880bf2f545e586ef1739001601783f1000a1a6402f86310e263a540e8843e8e2718c402f80050d3217e4017800b2b7610e438987311b2e367c2e2861f113e45bcae48d848e63001402f86310e2656ec24885f9005e002c2a3854b09961cc47538df3221220ec8e8889927f2382c267814d0a591cc602c85f90016171491588648e27002cadd802f1cea52842fc86990c3e22748e888991c0a053421c8d9127f2133c24885470a96132c296463180be001434c85f9005e002c2a3854b0c6256ec3898e752942187c44e91d11132381415d8d9127f2132c398476783b62f4a398c4cf029a14ba389d5bb0bf2002c36c82bb0e26171439887671b3e219444e91d10ed1219634c884b8016187a3b4c5f927891d9e2e286990bf212bc30f889d23a24f146c247318e26171434c86d9029a0aecadd85f90016151c2a584cb0e62367c6c28745a65e4422389c02f0db2053415d95bb0016151c2a58ea71b2e1c4c2658731979601f455a4713895e37ca36cc34702dd18c600286990bf200bc0058e951ce617143188e0924e22262318ce73000a1a640178e9500be07446ca80350b8a002c36c81ed0c6239341ec953f0d7e45bc74b8e99113e4ba236cc3f10e1e152c27985f90e764be45eb8bcd113a1c5c41b929117560bac71c46318a9a151c2a581db03da38e472687db2a7e16840c6ce97025a22b202fc0050d3217e4017800b031a017c74a85c50c3e))) (q (q (ReplayFast.packedGroup 6 0x7b46c5805f8846492201bc1a3006e069472a805f22b205520d2c1a51d5a4ffc4378dbb01be366a0d2c00b2536227c8b78155001606940d485e51d6244246fa41a5808a01246cc80dd1b71055600593a902aa00b4a1141a380160d341a381911cee39e472485e11a7a38d412e823722762e4c02b84231b2100de1e5800b0e7e15342a38191006e017ca67929b0bc234f48ec91b71d7256eca198eb680bf171400588251cad00de1e5800b0e7e15342a3873b0322227c8b780371cae39549ff85e11b5a476401d8e5b2842112403886c7252a397201bc89d106e064401b8ead0bc234f471f92fb08e2376201bc89f22de171400586a3006e2f4420f842300be17840388225089200d41ec405f9d2e22146fa40378d4617ac44f916f0b8a0f2c005873f069a153439e83410a8e1ce40c881a50c1a476432e85e5034608b475880371b324c5c94c8e97094e107c02f41a58d462284409889d106e08041a683470e721cec0dd825d034a390c00682370d8e2e6c5cc82890f063b020ddc34d068e50720d2c34d06820d1c12e81a50d8e08b471e8037046e4d246cc41a580161cec0d292951c89069639d823726922e6c5c987650846368a0aac73f0e722b9209dc64d0c9e30ba07fc5c52212210c8b7859b266901c639f87392b15001639f873d17a618ac002402f807655ba002c9830b79000600084fd05d201c42f78005000200bc1f8800b294203fc73e8625113a47449668e05027639f427e854b0a8e130c005834106962f2c21f8ded034a055472f41a5829204e453c40ff800203fc25488c281ff01c4002800b0bde465c9394071800a000427e802f07e2002c2a3854b1cea03fc2618ea709522f2c21f80711cca3a9c1a0834b1be6055616282b1174103fe00084fd05d1001600084fd005e0fc4005873d0e72001421f80ff1cea365c02c81a50bca53cc6f9870b0fba04f425582bf02aa211c7328ea903ae463471d41a5805e03fc73a8005000213f41f8843f0016151c2a584c328563a9a07fc5ef000a000400580ff1b22076c0f68e351c9204aca9f8e791cee4ba444e91d1254e4b3473f918d1c0903fe07f85ef005e000427e83f1000a10fc39e8739034a06ec2f282bf29e61c2a0ddc02f0002001427e83f1087e17bc2e2800b0e7a151c2a584c3037619142f0953f0462367c4538d850952075488489ef1b1645bc9fb889f25ca366a118c1ed285639620ddc00109fa152c2a384c3005e00141f8843f001606eca158d9f03da39620ddc0010bde00140dd8eb1158236620ddc00109fa152c2a384c3005e00141f8843f0bde06ec11888b71b3d08c6005854d0a8e1ce42548d1b0e8608c4327864d1842182c686423189524c5caf58d168377000427e854b0a8e130c01783f1087e002c39c812b0376366c6cf954b0952346c68b94f92bd506ee27e854b0a8e130c2f7800b03760ae475b41bb801650aa0d2c90b1b1e54fc0ed83371c66069473593170d321a6c1278e68834b13f4005854d0a8e179409694f31bd2119c0d28dae81ff00bc00084fd07e2001421f800b0a9a151c17f81ef03d6242c6c888a72a7e03fc2f2812d29e636142338d81034b12ac2258d0c81ff364427e83f1087e151c2a595d2800b000427e82e90009000e09f84d10006211a002c045000200bc005873d06821cec1a580051cea3a9c2e780711cca0b146f9948b03561cdc09f919b0562168442091cb099e1cbc41382cd030a0c4a038c5cf001637cc39b884110ea0aec70584d30a2500160008045001617bca5080051cfa03fc9668e110faa001400094a11cfa03fc73581d903d6390472c953f260a3ac40388eb681ff002c424916f0e6e37e2002c00109fa152c2a384c307e2001408084d309ea08c2002c005000213f42a58547098601141a0834b037603fc17d8e3303d638c416281651bca0694158821d163a05746d542fb808a15341a08547069607640ea8e5f1c8e54fc73382c51bd205940d2821d08ce36bc225815d169903fe0228001001603fc15d8dff00ca37843d98884857701143ea40ff8faa3812002c001294213f42a585470986001407f81bb09a60fc427e854b09e6352a07fc3f1000213f42a585470986528400284f3008a03fc3ea8e1309a208c66a581bb895204ee2568dec81ff0fc400084fd0a96151c26194a1000a13cc005823103d606eca9f9305027645d442788a525d203fa118c3f109fa152c2798e6d0de6397a0ddc8b91cb504ee00084fd07e2152c2798547098654fc982917500e203fe75c86f31cf101c6a50804500160d041a592e90d364aac31c889f11520b140d581a50b42080410e82310caa36942258dce800b17bc000800b2446183c8c68005259a380c0f58e01260a08c470792ab1b91001600092230bde002c42788a50c3e001407f813b095201c209dce5f1cee07ac43f40ff8bde1a6c3548071095239e49828e48800b46349118e0303d60014700869b260a383a038c1310fbd0016700953f1c190006005800503760004038813b1ce6398c74f80ff03de07640f58d951c723934307953f260a08c474b8e99088a374a07fc5ef01fe4b520e8c97528b62f8209dc0710002002c0e8843905760bec1eb85ef0e721cec96a8bf917ee22748e883a102750f5e39c873b1b462fe45fb83a18f021dfc5f5849117e10bee15d81d10872000403881bb005e) (ReplayFast.packedGroup 6 0xedc08a8e9280a739847458341068e014c35f86bb1c960edc0c78e9280a7002c39c873b17a22fd45f9874707423a4a01ac035006e1704000800b0e7e1cec34c86a70d523a4c725812b1c6e531c0ed805700a639844788e910c0e1a5c11991b5028e1d1c74240538002002cadd87471d1e068c7424009806a001c01b800b0e721cec00495bb08de3adc02986990d4e1aa475d8e570e8e0ecc74c87ab0286160c8ae4053806a0f042e087390e76014c71f818b0be2076c02b9407262e227c44e8e9922de20dc20f95c728424b4c5ea8bd71d72192438a4053899a0b341768eb90bda1b5c30f9317113a3a64467841f0e32133c92c4009800e00dc2e0800908de107c30a800b068e0d2c73481ef01b21fe49f082f51c1e38fc5d582d3037100261e58007006e1704005873f0e7a151c2a58191001211bc73480d90b7a179426181ef00163a647348147006a064439e873f0796170406c85bd0bca3adc8ae858309521ce439d80530d321a9c75d81a317ca17c43278e3f0f562e1414582e481b318443068e3f2ab63ae2029ce9900161cfc39e819100a617942de8df70bd24c2a029ce99266e3ada004c3cb000e00dc005873f0e7a064400485e90b7a1794071861500f6242c01a95d725522382004c61500f6242c01b85c1001600248b7889f0c461aa4aeb400981c60f2c39f873d0322395c726860928a616f42f28e58800f00dc2e08615001618e434d85eb000e08c400481bb00a639246c68e4712160f0401a82250c4645bc45287d12bb6380406c8e4d262e22149f581a51cb1036639d841f09ce2f5c4b484f1179a4a943888e5a80a7001c0dd8009046217ac01b869b0b82002c39c873b01b208948b781d100a613f420f824f03de2f545eb8bd10da6139401a802f2842194c5c0821d0522371c3c18bb880a700dc2e080010016064414481ef0c46227445288370fa2014c73e85e51a7a568c5d48e3480a717040058035005e50840298e9d0bca0632029c00b006a508422481ef028e22149f5884500a606946df95b31bb506960c885e503490a2672f8e63110a37a20e8c037000e00240dd869b0bd608c406c822522de18e4005828903a2397ca298e6283a3170439c81ef17ee1bac2a58547098645bc3a183f50da625e40e84289806e001c00481bb0d3617ac11880d9044a45bc31c85c100161ce427e841f049e07bc2728bd512d225aca2d946a849f00dc2e0800b068e397c01a802f284236bc22495b302e108962f5869b0c721704005889f1166188ca0381ef051238ca06cc0370b82002c99a8d91006e1704322800b0a8e152c8b788c7005e360410e812d0e1a179406c82a91b3e13f4254859709860f54a7c86531b461b4c61941bb801208c42f580370d3618e4005824f113e22748b78837116256ec14481bb1b2208946cf4289a5720b920ddd5bb22de002c0dd8eb31c6a39048848de4837700dcadd85eb057206ec0c581db00ae4b4c1668288857311c46ed42898bd618e4a9685c105121b5c4c092a4851311c46ee424f806e17044254009846217ac01b869b0b8200040058e711c96364c127932f001600bc6d9944b0011093e01a85eb0d3617040058e6103de4be444f88a522de1f4401794211b661124ad98dd100a656ba118c0370002002c02f8e7101aa10e474292e901ff227c8b780fe81ab011433d854d272d001e003805f000e099c2f580370d361704005834d068e03546c881ed0c46227441b8231283a38d2118c237269103562f580370d361704005882901aa038c6c0944b1b3e4cbc0058225a212361206ccd95083e579a06ac00b04ce1854485929b113a22c400385eb006e1a6c31c80d50d0608cc11b82e51b15035600580370d364a6c00380d9113a22c42f5863901a906ee2388dca834b34f46f240d584ce0d341a3868308e2464411b82e51b95001e01b867b0b8200040058e71105236cc003929b113e22748b780d501c6364a06ac0011ce200dc2e0800b01aa518c74280ff910a37ba06ac06700d652e201dc0011ce2002c1de80099d1e44246f74007800200dc00585c11ce220a46d9804907821a6c31c85470e76152c0f581d503da398471b8d9324460ef43ea806b28c63a447478e0709f63a1426188c10dae135425481251a9e001c50c8715001100de000800b006e39c474485e12a7e392c0d28e870376364c02281ab0552089474586a3007607ac73083bd1d1e03fc6f7403ba7fe36cc01d81a51d0e54fc72582251d1606ec6c985e1008a06ac0058341068e1ce439d929b113e45bca1080d50892374403880670d8e481c0458e930922097c18f83b6844b06ec6c993ff1b6600ec0d28e872a7e392c00587390e761ad40388449284245bc44f80d51ba2096471b94c7240e075497c848b0d5a1e9474941bba7fe36cca9f80df1c950696a9f8e4b27fe36cc361941101be364a01bd5e1006e3a8c9ff953f1b6e393c06f815580be365a01bc46f00161cec01b82672a7e1a9473b8ead078217ac02f8d99006a05540d2841f17ae06ec75882252b8e0032112c73b17ae25a42f594330dae1d9444e88931d6a19f43698bd0837754fc1e5873f0a9a151c0c885e5066647642128eb4834b39dc0058e9703460ba475841a3a3b645648954155aa7e017c6cc833703b638f430887db0db100de1a68347006e50740aa8e3103b6017c453415583aa)) (q (ReplayFast.packedGroup 6 0x41c02982bf000a4bd42f3804d0016469c2f482a90e721cec253800317d62fe45fb878101aa568408a40d59b0a36646d1813f24ea1cb4451839d23d5000e0f781d91b0a364c6c580030c1e368202dc05f006e00c400380010bce016c005834d06821ce439d94130fae08b46918d3117a634bc07f81ef0f02368a02fc001009a0d1c21792070b3a023a01bc007012e001400085e700b60134005834d06821ce439d8037085e4fbc02f808f038a1f5c034822d1a4634c4697937701fe1e0468f8e930077134c70a40378062025c000810700a60afc15492f50bce0f24005873f0a9a151c0c880370076578469e91d91be6365c71d824b1d5100ee6c98e87085a00ea01bc001006e07141f7842d08ba4b3c6cb40378062025c0008107000a4bd4154800b094e00dc2168df31b2e000c754860f1c76075c18b40378062001c00092f50bce016c005834d06821ce439d94130fae348c6988bd31a5e08b43c080ff1d561814a724031812e00040838053057e4bd40058de9006e363c018813d1cca57843008605085a00ec73694d1038a129c4234037812e00040838053057e4bd42f4804d001610bc0499249011e07140928e6100d2129c3ef8e02806300040838053057e179c00581911b1e00c47308d3d08361d9c719403180a6000408382bf1bd2363c0188097027a179c1e4800b0e7e1cf402c80371cda4a9c4238851109e129c3e988a507de4c8c042845b1c660cdc8f892e91cd100de0298001020e0afc6f4809725ea002c39d8036800f025c000810700a60afc00292f50016527c2538481233e10bc216841b092201c406a8de91cce39946c78e61027a016442380071cd903562538583055203540968d851b26366409f80030a2a368443b8607114a4ba46cd412dab4207bc08ac15714f503566f98d971d0e04fc0188059108e145475488790c1e1f4c9f58e3a806f183c719932303b600da04bc0970902045204bc0530002041c04b86eb00b6002c08a945f01a9045602980051be2000408382bf1cc64bd42f4800b233e10bc216841b1b2a3a5474295a1006207bc02c87be81ab1ce439d83df01a903fe39c873b01b31b4c3d240d5968e348c6988d2f0afe1e048b440978002041c02982bf0e7a0d0439c834b18ed014e00080050bce151c2a584c7009a469a003c6070c1e39a4719957525d10016000810706820d2c002842b1df10016029800125ea001c39f83c90e7a179c8f88107057e17a4154804d00164fc430c842b0666071425380051d5a3aec75b85c10e861a9c30f92030b2d0016000842b233e112402693f100a64bd4003860f0bd2016c100800b000a00342e485c11156546c30f40058016000408382bf009a4fc421586190666467c224805300b6080439d92970009014e00092f5000e181402d80532b71001e000805b2b72000408382bf04ce503ca05805308560ccc8cf8449000e4a1400092f50bd2016c100800b1b46229c6cf95470e86170430f951b0b29001e0008107057e001ca058053066610aca0782ff09fa4bd41e880970c260fc4adf84e503b638f471f8e450d3a186a04bc0012816014c199842b281e002c39c873b0d7e025c71e8eb503b62f445ea877f17ad025e0008107057e502c02986bf066610ac00580970e72391472087430d4e34aa04bd40b00a61afc00091f508560ccc00581db17a21a9c06e8dc680a700048fa8db712e603746cb40078002041c15f92f500b60d1c30686010c0e014c8fa940f261a025c6f98e871d463a946db842b0666467c0e28eab05421a742cc848f000d025e0008053281e4bd430383330002041c15f80d5012e3ab475d87431d6d025e000842b233e041c15f805b0402002c39d80d5012e34c206ac0010856002c39c8d2e812f112404b80059d7e3ad42e18004812f1a843c08d29091e348a029c619000100de3e5943724a9001e1a68341045a29a41488a6a800b4ba4a8d88aa800300040038005006e055474340378bb657846c9843b214603547454005800e00dc000800b0e7e1cf42a387390a960644aee8e711d0e0f042e585db000a56ec6f784cb1d1e4424257883b00a616f451387431d2601ee366862e80a717a42ff86010c0a3a2c7488e370c721b5c0c58892800b00041a3834b1cc2001430086051d2238dc17b81d72049001600080531cc2176c01b800b0e7e1cf439c81910b7a01ec4c3800512f6193423f897080f7176c00081e903ae392c71b91af025a37440688db280a739842ed800b0e7e1cf40c8803b012e16f472581e912d900ee7308347069618043028e910d5638da01ac7390e7600263699418800f000400395c3000e002401d8037006a1aa435386990b82000400587390e76364c7458e931c9601144b9812b1d0a531c0298e6107661f543d58e070b0604c48e58dee80a7014c9708dee806b000400580350076364c7458e6112e63a1402980ff0b25014e0f581d9031900d601a803b80be54da01ac0370b8200040058d93007645bc44f861f0bda531c9118e908013001c30a80370002002c39c807b00123a2c01a80532b763a3c06c81150e8e3a4c3a18bf303da076c0c6ce4b025638da08ac7390d7e1aec7258e9303da1d0c5fb40d99d1e151c39c854b1d0a10fc26184a91a36345c3a186bb1d25014e0008e8b00f618540058341068e39840f78053087e2f4435f86bb1c96) (q (ReplayFast.packedGroup 6 0x1cec15d8a39132617fc0d186cd0da21b0c7178eb5040e397201fc5470e721cec15d85af007e10dc45a861f045a09540f4403f86820d1c39c85b50b4e186401f88030ce100fe30c85db0892151c1e5801f002e0f341e484670bea00fc200853c807f11240008183079200fc73c8e491c3e39d434d8207133a12344c9403f8002060c1e58091007e3a2c7108e4b0d3617ac2f340918b9600047528e251c9e1a7c1238207036900fe2e580010306007c2f7803f1c36395c020869b0122079ca318d8c807f172c00086a90bce00fc04881ed28c6362201fc001007e378a2fac00103060f2c1e48e551d123ab47138e771d461a8c0f085f50082174c20280908c33176c2a38739079a0f2430c85b50b4e1b2c338461988ce553c2f2c34102c9176e2ed8739057616d42d383cb002e0f2433b86190c36179430f8487295a14644f689930ca627f230fc341068e1b3436883ba8bcb1ce439d82bb147200e436685e51d6900e61e48e7707963a2439c873b057628e40c18ea3080a00e43698eb5090e17fa30dc017004a02fa30cc5b50e72169c33b873b045a0ae446645db83064f7a29ec08f0a310aee150858f0575144e1a6853c85770a842c582fb0912144c988818323860a842d785a7003e005c2dc82bb03d21c0c2918255011a176c49c8175121d176e1e583c90a324502289c18323860a842d385b90a4a1c0c0f482bb948e0aec529431793a2296438b8a2e83d307a418b4183830628e42448512896b077c0e481e11df510b680a902303a63ba21d0d043039e41aa0ddc31d22a1060e216818306ca12d20c1c1bb074227940c1891c874306ec2c183a1096b144c35f86bb26590e861b483a0837706ec28986bf0d6a1ae435d85af0b4e007c00b842d012a0c7446581ab0bb6005c2d381ab130612d4307d02d2076075481045db86ce4d9ca37442d830a27921e7c3c9079e0fc20ddc513095206ec4f2878914b106ee28986bf0d6a1ae435d85db0c1e121c04a93b10ae24dbc25485830b5e00a400f80170b720094822808f16720c6418f82bf0a661c9c21681bb09a625b2307c5db0de2144a305c27d03323d9a2ffc9fd0f0227fa2e4cf2d0b923cda2f3c5c50082078404845db8bb6144c2548a588bcb29642edc78114a5173e3cb91788b9310147a4459d929e194449f42b98572292c4d386511425166e0bd89548b3300a42dc88bd229e0a9a2cbc1811239165628f91e524f1164e1b393648a7b000411441b98372294a28cc88329491456000834d06820a2c11445138b6a16bcac691810d2d13961b483b489a744d49fa89f28987217c446442d880210b2254c185095110b629981a485bb0dd4216866705ba2ce225ac983139206644d144a98d1251044f2444586320ee2216c3750cce1d6a212c37526d9108e2d385b90e0a1c242b8879f0cce4ec220dc66728a90fd61bb870487e315cc26543df87364f1a1edd3a50c9a23ac42f845087b31eb40d943d7a05640740e98ef087ab0d5c9c443bd86ba451429d43a1877a0e8448143bd82f605d448b43a1830225220f4d14106960d0400082c9000238bc1e48e83079e37f426581e8866f079c3f04317879a0f3c75f854e862b46542c4431382f2255217dc56b0e724502176c2ed01ba038c7c342ed9e1a038476342e981a6035c76342c59d9603747ac418d8ada063201cc0011c4e3a8c7568db90072395215dc77f14b106e60dc8a4685730ae4503865313390ae6326864f132d0a862428289834a27ea12fc31f13ed092e1c591e2846315b42c841a5802e007c200808f034908961b392c0834b0f241e581a503a210042d385af0c650746848840b082a104486141a583a206943668225046106960d283c9079653ec125825f079a0f3c51c850b144615c42a7425f880216bc2d38633046108961e583c9044a093e20184091e4d092e0d28a3907960f2486881d114a61e3c3c089e52a4e2962118c3cb079214f2116c5b50b5e169c2dc822d292228f43bf8a3e845b08b43c28781149508b6526878b14b507a625782b3138507462d385af080207441e483cb218218b479c41d18b4e16bc20083cb03a2100c0f441d187920f2c20085af0b4e3c8c79284090c5a3c9a0ddc3cb079e13ca0d2c1a503a2100c20583c9081206ec79342259e4608762078f3083a312240d283c9079610042d785a703a23c8c0f4c40f0c5a3cc20e8c1a507920f2c20085af0b4e1054208862d218506961e483cb29f607440f481a509020f2c00b80250b2215b405e80dd1f3907a61e48017004a101c8a085690ada02f406e8f9883a30f2c1e490c11e7206ee20085af0b4e122431641b98c9a28320dac63922d506961e683cf0b1a153a0d1c5af0b4e18b20c7c565263e50120c6c73b2281055621d83f8827b16842d58672825b0b4411b81b4822b174402091f3291d03fe07980ef15d1037e5d08ae101e229d204bc055012d03562e38622812f00cc09981e3010901c61b4939880bf017c07180db1d91017e7db80d71e11016e3aa8f3c80a70d8432785570e9d01363af9580806f04fc18a4031898a4e0c263400b97d635ac30e8d22800f01041ed40038ad64d42000c00100b6001c20d8002800f017c01b8615000e00040838053057e0d041a387390e764ffca07845b00e21b1c48583b704be368c002ce5d01be371a001c05f006e00c400380970002) (ReplayFast.packedGroup 6 0xbd42788e9325221ff440087f30fa2088c86e8ebf1d4208d4274819f257a171c75540619cde000471780371b46078c01983470e760d2c03082cd00f20bcc72282f5024201dc74992910ffa1fcc1118ebf257a08d4aa98eaa85e70d1ca4e41dd9cde000471780371b46078c1a0834b0bae17643468ebf2a2e0abc5ce4079868e0d2c17b807505f1018673780011c5e00dc6d181e30a96018403c80751d2638540ee8ec109f623520eec73d0e765492030c1dd1d82018416ed52d1d2501860ee8ec11c8a39bc0008e2f006e368c0f1873f0e7617f416e88011e9e01841198e1500de377c44d823b1cba3aec303957085bb39142fe81dd1d8239bc0008e2f006e368c0f180330e7a1cec3e8919d21ba3a8416e8ebf04461fc441b8f4f00c2385403784e91bbe1cbc11d86071d750b7639c873b0dba4a04a7484a71d06571475541dd9c8a014473780011c5e00dc6d181e300660b448fe87fd10021fcc42782231d7e077403b8e9305ba45b20eece6f000238bc01b8da303c600cc722805123fa1ff43f982231d7e200442787d11c2a025c16e81dd1d250b766d192a72a2e4a0475041dd868e01cc0b940379cde00dc0fb81dc8577000439e83410e720d2c16e41f7800238bc39e873905520abcaaf8ebe83bb00dc0008e2f1cde07dc72e81dd06821cf439c834b05760b76160955e857700041a0834b05430b0c5d24235800238bc096c2ad1bf900de7558037025a0bf474985ef03ee39741508e6e825b3b040008e2f1cde07dc72e81dd068e0d2c11a812d1c8908d67558ec10bda00dc0fb8e5d1cde08d474982a1800238bc2e381dd05421fcc44f862129361aa474193ef1d690a860008e2f238a37f211ac34d068e0d2c3088a1b05f246448be403786820d1c0fb83b71cba00041a68ea1006e391411a82a1057639bc11a81931a7a000471781f71cba07741a0834b0bae1a348008ba485773aac2078e8308de46449f78ebb0daa3ad4114869f29c10a8673781f71cba0d041a383b7073e339211ac73d0e76152c11a921509e508d67508e93035a1b6417992d91d8106b600b81930e7e1cf420484031d563a0c30285d90b7900de75080011c5e39bc0fb8e5d03ba00dc70a81ad1d2621c493b87fd0fe60a820d6c347069606b417a952d1c2a06b475080011c5e39bc72e81dd0a963b0427b84d51e3500de0d680011c5e39bc0fb8e5d03ba0d1c1a5803709e23b04096c2f7204900de73781f71cba3a8409687ff104e1ff43f981ad000238bc0ee8341068e0edc1a68e93006e08d475d825d046e0a841cf8c5885430004717840908063aac74187f527de371c0ce8eb4806f3a8473780011c5e3b041688dfd055a00da11ac0011c5e39740ee86072b6a181c20484031d5642e4741412d800238bc0ee812d1d2617f403282350866377c2398eba825b000471781dd09e23b042fd812d046a3aec23d8dde83ef0d1c30b81f71cde000471783410a8e0d2c3de8dc71bfa0b040b382ad02ba2b820fbce6f000238bc1a6854d0682151c1a594ed039637f41608e45055a4c2403586c51b8e4d6475a822f08ce503474141e98c0e56d20dac34706961c3c17b91ce8357450c0c6c33b02c903fe1a4833f0581037e53d8ba5061a2f0a048c0ff01bd005e00b85af0b7207a40da81ab0542147c0c6856d277e2ce4392875f05f60c5c8a080911d7906ae51c8185035507a618981aa8373219c42e41b5a8c2169c2dc918307ea0f3a00bc01713ca05fc48e41ab802e27920c1c4d71d8100e6a5a906e802f005c15d8597147100a613c8025870e4dc200bc2bb1472166c0f481830072005c14482bb14721fb40d58a4714b226ec0da857f070e09e433f88bf223206e200fc57f2715005e01c81830b5e005c1c5828b03ee06eca4240178052007c00b802520890a261c5828b22a506ae01c82bb147216bc2d3801f002e16e414884a905120b74269852b0e4e462c1c6944d229e0c5c21181ab079602448c3859a8a570a2401c8291163d134e144803905220d9c0c185af003e0e2c8a988bd11950f2e01c82910d3208041ce8183079643b48879061207e42a40e487fa879b0e34a3743c98116006a144c3c905764f3c243853105110f2615d8a39095200e41488367079600a400f859b071a565c0b781230d8e121c46b8513294e14ca16ec0390522005c88c866723821e7c9b782dd06ce485c15f809487431e5c6b742b98f024e4201cc2bb147200e42cb422da99a07340f3905c83530b9c1a741a5a59206940ee81e1039241420d2c3a10396548201cc5af003e00e48c081c280731d7c0f485af0b72513439780170b4e06a415d8317057200e429583c9034a25b201cc0250b6a46040ff838d00720aec51c85a708fe121c3398295001a05ec116859d12510f2651c85af0b4e007c00b8633011e14ac26942b9857628e4a28859a845b0da42cc834e83d3060c00b8be8836b291c3c28a5880a74dac02941a3829e052427c409194a627243778a22807f19449d040398e721cec15d8039045a00fc0d28a39012211fc4c989fd13fe27d42bf864f274246044d740918e721cec15d8039045a16d42d386710572068a01cc487090600fc0d2873913fa264c04885b50b4e19dc30d89ed0ca600e2048c0910e720aec2da85a70c3e19c40da847f057106d639c873b045a068e3d28eb4812300fc0d280010e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaee2e382ba85bb15342a3854b29ae3a742f187d701c21dc215dc0170812001401a805104761c3ca6381f700761cfc39e899f0576535c16594bd0bc61aa42de8c450d0e184a165c73b189210241e1870f0a9613cc74e94d718761b5ca5e871711a21aa474c86bb18890aee54280050a8e152c2c7872d0a6230fc27d817700d22c0ca7791648477099c00083410696386471b8409080a38e471a814727de088471e82c91c82379410382b3182108d601a805117a607de00081e103aa386206acd93078617b40008d890b8e062444184091b2a1d1c11086bb0d8e367c6cd8d990dae4f9431c911c80a300d400281e9068e0144175816e80a3038c266805104ce364c5e988830812051c6ca87470d8e060c5c54051800207840f68d88806b001401a80511c6203546c681e983d2024a06ac7131cb617b411a81f7069a0d1c0f3823b0e8e163c34c80d5081a507472540d583ce0d1c0b780d5029a227429891d1099e139c9fc8e4a8477396c1a683470a96393420a93f3113a47449538e4b24b213dc8c882eb22f9014611a80511b1a073c11d8e4d082a2f4a11dc23500a236340e783470b1e08ec72594b5068e14c4273816e84770d1c2068bcf02de06040a68a76836f1ce439d868b0e5901460fb8235039e17c402882bb0c4a22748e8834702e247dc2388e4a80a308d40e785f103ee1d1c0a786990d761b1c3108e571caa227c44e87f3106e06746d694ef00a2019c0db823b1b990aee0e785f11c9a10242078e4b1c9211bc02393ef1cae39549f2889f0fe606746d6845d035900d601a8004846b000439c873b0012386a0fbc0010e76171c2e081f71c36506c71342218e7a1ce42f1956a83ef00042e385c31c5507a61a38a3283bb07840e48e3a835b151c2a58626830700046c482071b3104560008183022a389a0c1c207040a36e20a3c001069a0d0411388d90a2504ce2538678825b067c2539430822b08246d440638392077c6c54061800238c470d81cd1b1900ee00280378d9a18d2002c0011c5e5774749803b1d5637f40308e830ba6018c75084030e6e20ec8e880051c8a01944579287099e051c7604005806e5774749803b1d5600140318ea11bfa000471780611d06174c20187371076474408a8da30956152c2a384c5251e04b49118e150306344a08ac0011c5e07349538e450e263b02031c00500763aac0008e2f022a368c0ef806280c3001401d8eab000238bc03082210c0a39140e48063a8163972030c0172bba3a4c01d8eab000a00dc2ec93131d8217e46fe80011c5e1cfc39e854b1d4213cc268806100c627c442685bd24a2181472281cd00ca368c023934f1c2a0b5c46940619d4200ec75580052bba3a4c0008e2f081606b46d18e4503920182002cbd300763aacaee8e93006e152c002860129d2051c17784f504420772002cbd300763aacaee8e93006e152c09984f309f600140eec2cb2a2d00169718da328161fd4002413397ce00ec75584cf028e04cc76041478e7a1cec3008724826700ec75586352bba3a4c267803709a2135c7508e15029a1224298412d8a9604b2031c8af07ee3914031928f1c2904b6947871309f500eeaee8e93000238bc2e3812d1d42102401d8ec109a20fcc01d812d2bba3a4c7508ec109a210242a584f3000238bc1a08547039e079c6fe8e451b464c246e3816702ba2d1201dc037000238bc01d81cf03ce39149118da280775774749812d1d42102401b873b0e263914ada85a102661ca416682ef00764bda099d5dd1d26051c75d812d1d4210240008e2f0bde00dc2a584cf09ea22bc8f381330066368a0a3d5dd1d2604b4750873d0e76152c0a38e45242a5774749812d1d4210242a58ec109e64b620a3c409000238bc2e381cf00ca051c76093f324de4a1a0a3c0011c5e073c20481e882670004717873f0e72212442787f3114a225c06a82010d321a6c3388eb4825b577474981151b4610340008e2f025a171cad89240825b00dc0008e2f03ce4a146d141218bc634f208ad285006d01e602392ac80c3055472e40379cde00dc6d1806100f23aac08a82dd0002048471741159d8201e47558061006e368c73780011c5e045474984cd1cde00047178da303c6409472241158b8e078c019840d22224904665830508bd01e673780011c5e00dc6d181e306820d2c03c8ea1028e04cc760812d1d7e0b0c15786d7193e27144118115081639147418e930bb234f2096c01702663b0401b8da31cde01e47508147000238bc0f180330e7e1cf42eb812d0b7a180c3028e9323ba3912096c1331d8200dc6d18e6f00f23a840a380011c5e064c722812d104504ce03094e880f3018403c94e91d8101e600b8e6f03ee018401b80010e7e1cf41a0834b05760b0c64f8c89138a0b441698e451c2a181450d85bd1d261764a8b4061806e368c0308eab00f2064c0ee8e931a7a00047178e6f0066078c16681330fb23afc2f18e83082649641a391b302dd04ce03c81dd1d26184401b8da31cde04cc0a38e1514363a82030c079032607747498d3d0c22018473780011c5e00dc6d181e300660d1c1a585d70bb23afc74182230fee4674a298ea12362286c17c41dd802e01e40c9873f0e7a08d4755860503ba16f211ac0011c5e00dc6d18e6f024305048884079859a39bc0008e2f006e368c0f18033068e1cec1a58e4505ee) (ReplayFast.packedGroup 6 0x794210910d0b8e1f8492082a9113e45bc00384a726121cf439c8df91b4e1c2c01785dd1be90486000854d0a8e152c70f92ff0b8a000470e83470242386c0b781710dda09346c491bd0ebe51d2090c5ef000238740f592e11bc503560c4803500120354a6b8121082a103c0e18d908243535c7398413022b070c6ca40d5800a002401a81890242035400085c30326045471181e5025634f42ef8e970386000471181e51b2a11bc0198e99044617ac8d093e48257185474285ef2a3a52f40a387f3113e18849f286a91d3204ac72641479d0a1854a8e80011c4615342a3854b033a4c243b8411582420354375800106960d0416184150812066c71081151b2607949f78e89028e3a2c2f593e5113e1fcc0ce93091b65051e0008e2102561aec7258147040e1aa4607419b882a066c23781c31b35066e0c98d3d0bbe10540cd81c31b31066e2f5841502420354375800106960d0416185c30e721a6c31c81c31b1211c40f282af1b064f9444f889d0fe622c40ce819b047236041008d8d08ba1b4c02b4121a9ce070c0d640d58326035473194e71cd6103c69e85e31cbd035609081b703260354204840f03d2078c102821b1a7a5314a6b421b8bc6177473b4205a9a639f20f4c40f0812064c0f48d3d2b82178caea41e9802e1cfc39e94d71d1e3a2c2f191f083c7035420480010bd6078c71081e51bde4f948d091c483c704840db81c3a4b2498426640d5824206dc0c980011c463a740f281e329ae184469e846f0bba3a6474b85eb0d3618e40e188b30fe6067498480d4838701ac34182330385078e00b80011c4607942e381930e7e1cf42f191f10b7a37c4a5e8e990bd2471434d93dc8243064c20a840d08263a7474281211ce506de0c98d951b3e10242078d93024236420d6ce63082a363a0c4c009035a06220dac73d0a8e1ce42a587050cf2178c26241ad8696000439e83410e720b0491a800106960d0416085470e72152c2628678831300240c48051000238ac711834b06820b0c2a3854b098e378c2568cac831300241a58051006a06240008341054106260f281cf1c6504560968409022904b673182af1d39045674782af1cc1015e02b81151816193460741158ca6193c65240579952304c3288cba806b00d402b93010009015e01a800500120d1c1a083b50e721cec46240518002014470e8e2b0562378a028d1e1055e0acc6f4403b8002045470d8dad0416395201ac009000a00d41a08347076a06da01ac017000238940048e65000a1cfc1a6873d068e1cec1a580351b2e078c019803b1c76015c096805103123aa417b82d123fa25945db87fd0fe6088c75381ad0b7a182475286d3131a19fc1328b8e835b1ce45da80011c4a00cc2df85dd239a3a8c32786d31761062639e83470e760d2c278860d05ea1c9a096c005001200d401d8e3b000239947128d9703c60d1c1a581b51d5204b42788e0b05ea086a096c0091cca001401a803b1c7600047128d9703c6015c0198e8702824a2a01dc34702de064c0008e251b2e00cc73281e303120d041a5803b09e2496469e84e71d5216fc74a812d082239d42f185df02560b0c7538ea31d4a0abc11186d7138e17cc31c859e825b399474a80011c4a0d041a5812d1cea178c1618ea7055e327a096c0011c4a078c2108df2807700047128d97006639940f187391d0e0164028803b024a02143e6916f0fe6088c75381ad1cea174c0969298835b000439e83410e720d2c0c1c5e305821c1201dc0510076365a028ce871b2e102c1998e94807700047128e6506820d2c1608a9d1be500d6002800900020d041a586d3007611bc752874700a20b0401a40518002389473282ad1be500d674a83410a8e1cec2a58df302ca00d473a84c5095632ac657867f2302312a01dc6d30e8e3a1c0008e251cca0d042a3834b0a963a541608df302ca0ab401a8e75098a100c2558c9a806b37cc0008e25069a0d0402393ef035a3a8c22e8db7045e05741058af48013001401d8035001207a46cb40098e721cec07180091c9d00d601a80e32bba014206ac54d0a8e152c3b8840f1b6101e622e922880a3001401a8267046a0bf402881f700020d341a380d5040a102411d825d00f236847218e2d1d3e3ae40a782fb046e163c3518c03030a1fea03cc00501aa08d401a805104ce0bf4102840900761cec0c187290db213a4a8e94d700d201e20c1c00501aa08d401a805103ee099c17e8205081208ec01d834105761d1c2c786990d8e1cb41ce88bd0126362c6cd81830ff50aee133834d068e097420481f72a3a38e41658e99046e2dea11dc73d0e76152c35d87471d3e23bc9098774840b1cf439d854b1d22081435d88ef0eea1d1c9094205840a38dc133834d068e0bca06ac005006a099c11a82fd00a207dc1a6834701aa08ec15d820505ba1aec179c25d1d1608dc60342dd840a1d1ca6b93ef188a1aa474442058002388439c8207040a3a246d986c72a850aee3878035000a152c20482bb05961d1c2c7814f05f10b2e0008e23040e0bca15dc409000a00d4028823b04ce0bf4a6381f700020aec71182dd0b8e1bac16542bb800a00d4028823b04ce0bf40fb80010e8e163c0a786990d761cb415d839d0ff638a217ec3410a26051c363874729ad0bee2a5820705e61d1c2c782f98d8e14c408a84fb00d253ba179d4bd29ad)) (q (ReplayFast.packedGroup 6 0xb14219824b136a0a144b0424b858a092a219d3d7085f0b844d64423933e09d44f0826706ce357c211838d04ce200a211c27904e625da210c195032e1cec1c7834e87171ce4ac84289871614540c98289059e1acc038424b8466064c00a819503220a241c58367049614540028227240a1004224846508f60c4c0c9819108424b2c70c91631c69108671091631ce1106e14f921e87eb1e344f042f78efe2952105c9bd136a1dfc4df41e1841627820e4c19305ee072482781cf214107260e481e120b9077e0c98191085a07240ef8ef685e70bcc01d43d7872e0e6c1eb43f3928e06149e142af86ea0aba1c5c38b05e50f5e4f489ad13ba0f3e2bf80288797064c0c88f671ee2072c7bf42fb8ebe0c8a174d11905d10ac617d82b0877f12dc8f643b793ba26b433f89e8873f147ca6142e992a205e44f0873905d10d26495894b0cfe256a199c149029e13da0eecd5f0baa077218bc78126ad0c4e1b3819305120a2c1c58d5f05e61ac40ee42a18542295217dc0a701522652170c17912a10b5e3459092856f1a2c2c842658f321a0211dc70f249d08de14f82b68417293c3c68a4284131cec1cd914a838708ec51a41b78412070c0db900483870b5c0e19042841341cc0e19006840f293c1038a3483ef064c0c8902d287641d2046c77f271500ee1c6808d0e720d041dd873b03ee1e94363808d0e72267c1a083bb0e7607dc3d2877d000a0054011803b091a02fa103c78114a907de04683410776267c2d4808d0e7216dc3d1867103ee120410541f79caa0a0452141dd832606440ee8e4f1c36073c71841dd832606440fb81dd1c49023617085a90b7608dc17d899f22960d941b482090e0a00540c88023040e005400e825d011a10bc21c84c884130bec104914b06d20d944cf82370b5216ec0a787050626097413284c8862716a42dd8705002a064401182078176081a132c26505f50b0e0bd82c28413267c10483b485fb16c42d4862e8417082c5248651141d082e329864f1409082611b8369149e193c52192f112a205ec51a4207840e082c104902a840f3dac1038f8a85f708dc17d82fd06ca0c4c2d481930b76064438282dd12fd0c4e0c98191133e0c4c4bf909b040e3bcc0e9902086271d0c52742fd87760bee0ca8197069e0ebc4bf85b10b52064c0c8807b03490976527825d13890be60ea8eec85bb0f5c16e904b039a3c4217bc1930322183a17ac42d05db3c0c0e6904284bb1bbc50f4237a2960da400a80230176064c0c8823704ba0bb47c390292092034c7dc82f52132073c3e042f5802a10eca564265803a4d6212ec5b70b52097211bd14b06d2099400a8023017616dc2d4823704bb19c42418cd2846f036c0708f5908e6064c0708f7b032a09747d58237136605ec495426584ca122452142658b52005401180bb0b6e1a6433882f504ca3e1a17ac281133d0bce0ca819706ce0d3a174c38d05c30dac8a542dd83be072477f42d385a604e40a181451da90b4e1698f19026e3b62169c141026a3f8a168c2d105a604bc09a8fce85a70b4476c81271dc10b4609c814302623b32167c367002a06540c88023052250946af42cb86e602fa162c5b70b521fb41b9866f1abd0b0e4ab864f12490aee17482c485632494055893a855f0a3420d42ad802a008c05d9269017d0a863c18a4e84cb2544053899e848f278411dc78f149d08e632d877906760d148b885450c8502f61278f228033006400780bc846b0e34a8795a726561ce41b593a70f424d341dc82490351088e1cb817084370e6c93381150882450a02ac0550eed0816251811909ed07ae38f871b00a107a61fd84f483cb1e741c7877683c71a44347805083870b4c167904c836f401c1689002810f0224043802a82cf05c419d8166835b15ac9de40558c0e45c431d8054800f174c2558006833b125c2be84d883371cac8df8724818f178c3b04017802e031a0c4c0170cd5060e00b94ae828f005c7874133802e520a096c017202504ae00b92ea8243005ca80411d802e530208ac0172461041600b946481f7005c08e40e5802e4f4a06ac01727a1025e00b91fe810b005c37b406b802e115202ac017077d014600b85bc8057005c015403580aa04a40728105006900be3d281b2801344c4553817516650016002802f06660014017858f00120d041a395ce8083011c1f4402f805e0024000873d06821ce41a5818300120354000834b06820b0c0288c9e806b00cc02a8084805f03540c48193006a00240028001005e388c7318e7301f634f402087cd113e01ac2788e09012e0452035c0011c46398c0f285c727e63a7a020c0011c46010473181e50b8e1ce48b787f3048e509c0cf806b025903ee0008e231cc607942e3873d0e723a143f09241055204b444f916f0fe6001c1239427094e1c2c035c5dd1d2e081c328865302663932017c0d5031200d400480052bba04842e3802f1cbe39c40f29241113e1fcc8e28dec805f0d1c0178e61025607840f38e471b1e01ac04981710ebe03ea095c5ef25c237a2017c5c70e7a1cec2a581e5221a00bc09582e11d1e051c02085c70e7a1ce48b787f3000e091ca13819f094e0aa438585dd1d12081c32886531c9604ce3698d2a8257171c39c8d931b3e1f8492082a9113e45bc0998006805f0794017812a828f227c9f992151d2104ae2108dee805f) (ReplayFast.packedGroup 6 0x9d48e9427b839221b426c42638aca0f041e384b301e2246a12ed35b12a5063e1e083c5031d092e0ba8920848f0f1c1e1871709bd08f605780b500da005210dc64d2809063e326818e84171e742c84209a6b62562103d3610a8107aea9c81eb0f1e1e246bd41ebaa72341c3c08d0883c742dc7a481d720b9077e0ef90d7080e43a20efc413081a43220eec383035e09cc11e41c9878a0f1c41541c383860c141848c9483872a841808aae835715ac3b0419f996a354c3778d70832f03ec0b7419588b64d120c9c4410aee01ac2f281aa8323339419a9472800f0e3c1b58575000d062631d863c80ab0acca65819e800f001c02a4133800e108a043c007010d04b600381e28257001c0f54121800e086a00bc007002d04760038188822b001c3014105800e22ea07dc00702650396003812c81ab001c095408b800e0482042c007023901ee003865680d7001c08a4065800e0412028c00701f500ee00380e48057001c06a4027800e0212011c00700d500760038050802b00ac003c023003a065400a8193041225fc013800703ba00ec032808b00c20cac1c981470615019600381dd038500ee00381dd004e0ca2003c5b10b5208240c9897f0322069403d8006804f001c3be803b00ca08240c9897f032207240d28015003a16ec17480272abe065c0ef907126ba023c21e84c904b9065e01d82b112fd009e013803b06da081a013c197000e1df401d80650412064c4bf8191039206942dd82e92abe0b848c18026832f06440e48197058100ee10589e10412064c4bf819103920694003803b06ce0b143608d5e841707241058209032625fc0c881a50b6216a44f082cf0c5d082e4bf8209002a008c01d898f017624cc13e80a70795081e12382e0839307740e181c883bb001c4bf82090b6200ec1b381dd040d07260e489e0840f001c10483a905e50726003897f0412064c0c881c91dce1b3417e41f782c2078619d816e83930ba41ce8007003a07243d782e125be1ef424582ac83930524941839d000e00743d482e10ada058c24887bc80cb25fc13d824a800f0ba4003820900ca00ec1b38421040e0724003820900ca00ec1b3897f08420c4c244897f04e6082a0e4c0070412019401d836712fe357c21082630b6216a40c981910046081c0e493ed1dcd07269ad84612ae5001e104806500760804125800680cb01940e1c97f05062782032c1c9000e25fc10485b10b52064c0c881c30542078403284f70349009e12e8027205501964bf82090b6216a40c9819103ee05240328ee683ef0ca417794468393001c94182a080cb1244319402792fe08240c9904b039641c2003c2091fbe25fc0c982090322426c0fb81c9209e40b42d885a9003a009c31992a3080210f42149081212e423400380650bfa20ec8e892cd07ee4a1c80484cf215a052495d43b7870e449a1a4c65300190c2e17089e1041200ec1b38191032a08a413184612ab10bde25e868084c708240ca8191253e00ea0f3c26303ce416c0e68f4483cf079c0e78efc85db07cca9742b186162712116c22d299a40840ed903a85430a844f0420984121b4c158838d04120ba42d885bb032254cc17b817b03020bb41a489571246256c47f8781289a1d7c9d789430e5e24c44968717033241021a4c38d06d2578c8a542ed85ee05ec10482b105d20a44a99838d134a257c4d489250f020da417690ca85ef08242448a348597155c9b5853a85630ac451a818513c10b0e36982308563122410442ad8ada0054011816505964b7a104ca4304120ba4527420985ee0b0c15682e9056205e44a8837304121e9a17bc2ad04ce0fd417b83f305c224cc1b19181076e19ec1a443b781860edc1a4d1230902275217bc2e9055a0b0c1fa85b70b520dcc3f6866f05ee06cc0c281b313aa193475a83d722950bde2d485b70cde4efc17b864d14110bde2d485bb0e0a442c8c1825c85870ab414d42b193c20ab617482ad076246043b98367002a008c1b480bb05ee16a42db867105620b0c0d942b189020ac422a8fb0858716dc2d886970b5219c4161910702f60d22156c42d071a452c00285b70b624604210869705d216a4156898b12c219fc22f942d1d59117e326847f12dd0ab68c0838d229610b421080050b6e16c434b82e903260bb4156854508be193423f8a150cfe26c22a2c5b70b5250b2176c3b305d9117e22f8e3d0396399a22ac64f133d10b63bf842114a90bb60c98015229639140d8816f039a1f3a156c4551cd2072c71f424786de0ab405241c3848e070c4ed41df8326064421681df05d914f626689628a6315d43b044198c3a020420c452b8d8e1d4c9354515893a4692289c28d229113de31984910c5d135e18e872889a7004c007812283bf099c0ef42c585d20b120cec4ff0339093e205824e803f1e1400f42398f2608e2268c51725d912a62eb9238892f0d0428944658002386222fc0011c4d11560008e28889300046c4443b8002386a0d8c0011c5d062e0c581b08867543ca4a442f86b256b21b0cb6d29b506f69a281bc841f0d84107425180020942211c36b071e01563cb805507410a262ab8bf684970ba4211899f03260654133824b05120cec1b3837326fa10ba144c433051226da219c267086610ec4d6818526e626ca21dc267032a202a219cd5f0cd206540c89559044d092e211899f04ce))) (q (q (ReplayFast.packedGroup 6 0x6ee03981bb040e06140f04207840e161c11d82ad05fa295c162804b015a097217ec999135613fc1ef899a855b461ca2881851321081e2c285870786155c17e864d0e6613f41e083c7078a081c050844f10b2217c43d83310e9a1bac8bb8a5707823a041568deb095a12f450e42ad855a2882103c5850b0e0f0c2ab82fd0c9a08ec0528313055a20f44cc8a1d044a081a1e1c55704760f041e288eb10be113c05082c506270c4c4d542c5907a0e6c9e382c486270dcc0b041e193c64ca450541bb80e606ec0f042c5945a13fc51041e1945a078427f8781058a06144ec89d7230e08ec4c841e1a60e28b428384ff030a078448994511211078605780b501aa28840f0918285fb0f041e383c5089a217c47583310e9d06ee0dd82fd0617460c19d93c685fb06ec03984fd1442142ca268111278e0dec17e830b07f606144e9430b8f0215fc27c870f0ede23cc472853b030a2702184c09902a252dc021801485fb4f2408880a50e3a054404c808713f10ab629d89c684f71434510424b83e60eda11dc65307e5067611d876e80e701cc4a9819d02520ab4516818104961e042bf818512120e34995945102de244c08c827b120e4d04488853705f9092e3c0857f289a4f1c19d9183030a155c1e083c513b209ec4e080a52682028412589d6855b0bcc4a9419d80e628b452b8129033a0ab217ec9052a1a01aa156c9e3289a06ee0c0891a83731ddc3bd86890f5d0676001818502fe28a41ef891480e7254c039911903760674094857d03720f041e2818513ae0ab42c485371112264442d8373276e113a156c77d0f021e2c4f5868113bd0676094939b28a206ec0dc82fd0372282c9cd80a107820f0c1e2844f10b221ac156819c85fb15f405083c1078e0f0c1e28a01089e0bf442c4207830a27620ddca11000628ec0dd939b061506ee0018a3b0aaa15f41e083c707860f14050844f10b221ac26c8101030a569c4f341b98006155c2b08a0280e706e488c81bb28a2000c1e083c32306236c41e833d067602bc9bd80d5002a4a0c0b580730f5207ac22e90c8837704a40dd88db030a0b3c4ec41bb82520c242bb934111b6061418985570afa133c1e083c707860d7410386ef0962219c47487510c8a19e474d8e8d1cf6117422b948d037636f406e8d9c86270b3c4e0430986120c2e0c289e68613236c167c38d010909ee2ae8308840f1ccc1e083c7078a1574377820684c706144f1425d81aa4a0a0dcc1b91235091e12391a484971624261844e848f127c0354209a55e01aa0ddc06d14c610720dcc1810251063e3e1888b0b1104a651b80038802063c104800326b62512001c20900061004094935b12b904a6200935b080206ec0f2870f0046082412e848507820f1c1e183c5126e25642ae84812a6624f44a6864d089a06e442c885d0dde21ac42a8867125e137420b84b3277604a448041bb841206ec12e848509fa091c2808231126d091e10481bb031e08c44a24209800606ec200825d071a08241258481275e285c4e580a9085a1fac07b4209884610020e4c4732385000e200825d0616000c0ac855f0392140415682628393160439a81c910da100412e84852b4e040413182470a0627343af890c8007120413d800304120b3c1fa893c859f09ec185858108020c4c42c886b26b6100412e8485078e0f0c49b8501059d0c4e0dd840107820f14226844f0c9a191432980a1245a25344938367052203e4a37420984121002001c30b037615ac00184fd0b21000e20080030dd6160412e83c1078e0f0c258886305fb21ac167c4d9055b0404ad3427b84ba156c18941bb831e28b41fa895305fa160439a84010f461e843be825d02b2157c16782ad0392273c47188f314a2291413d808d06be26e40dd89a085fb0bf4200430b831e28b2156c3c7078a1cd42c0887a84bb0ab44f1825d0846295a17ec79d14ad0b16a288a2084bb0b1412e8400858b0b14200818f2b4e1d7c0808a21145a273c8498581048e1df43e188f526ad0b16200827b82b21cd40c7848513f228b418585812b4e08d40808a510aca09ea131c7350b0209ea0c7c48114160b14200818f0a3e145c27e83c1078a098c48982fd10a6216c2168941245a028422784510ac219149d38a24885b0f041e280a90ac6113a131c401031e147c27e855b087a21a49ad895304c610b221ec2c50802063c28f84fd07820f1442b885f05fa113c05080a9245a2402216c55f0802063c28f84fd07820f1c25984b101e21bac001891e885306549fd8758884311b42a7418f831e0fd69ad840087e70f041e28561263e4e420c7c2ad13c60fd424083f712a605d424483f3031e513448f418f8efe063ca26891087eb0ab42108423289a0fd2211d58d2385108649a89eb02ea0f7c4844401855a278a1fbc56b0f4216421fac24b12b90fce0ba944d123109ee1e383c304f50f5e933847b27b50f2e002854e8753236c19ac39b01090ab615683138902282a185ca2d0a12246a184c3c1078e14ec37791de85fb0f041e1807f082d0ab624482ad14890bce88c8a5085d30fa41f3800f14c506e61e083c7078a156c280844d037212c2156c179055a254a170c2e124cd0ab60d682ad14a10b3e39a83c7078a0b3a170c7950ed90b3e2c0882d26ad0b1624289f885630dcc0b242ad86ae15843c683c1078a193498f93a48543) (ReplayFast.packedGroup 6 0x3ea188d325198900fe8c0803e861f15e42da42ed98921e0462342b9997a4e44608419d8efa45fc2c184dd23f61e446bc40df81be0c3c188403f833a00fc099c181152d00fe913803f243654cc09983c7030215742de403b871e05bc995873b06d61e5c11d83a10eee027438f834f05e200ec14a403f807e06760c08abc807f00fc0ce81811535067601f84b5244e15fc1e393cf03022a545458a7d0f0a0e140bd8a6106d24464a2881651532150c15c853711c613f427b9121033900fe25a9227007e060488c932b084603141768add078e16ea176d119078e166400f88f7101e0bb41978a868b332b549da8a82807f06042df84b5030216642bf83c70b8200fc0bd8a6c8b7f05ec53945658f0a2dc225ac5bf096a44642b244b58b7e489c1e3856503022a6425a8a9b14fa15fc29b9451090e13da2b2c1810ac916fe2df9119243517060bd8a5e8b7f0f1c0c085970b7b2b649da8a848b774ed454445b982f629c22dbc65126c516d66bc878b1af515e63c287811aed0e1e1c3873515fd144605580a9160504ce2bc81328a1b19343288a8689ef13dc288850d18cd169e7f285b4865f1dfc197459f8f1a16da28ac59f0b4d0bb613782ec89bf1cf428a43cf8f0a0f3a24bc4df1f5d11561ba845487c71a641f1412b892e51b2048c125012104762b8811c80771e4c04583710b7200ac2a1875b0cc200ec09586e88b730dc4015875c8b6f1934acf45b58fca2ada2d8ccc7272230522d7c3710dfa1d6a2d4c6510b510146028816e8b5309bc35745a78b4e31841408bfc8b4f09e41368c1a8b3f0a1c13a827f180916768be859d09e91116243853287130e2422242e58a060b9496d82eb09f516768be90268b37467ca2482288b332b6c3c28ad28b2f2b643c08ada8b0b320c3c08c808aef2fe43c08bf68acb05ec53041e9821607a22afc38d03c51576569878b15b1156e39d854e8aab09e45f84545871a51349e78327076915062d28636898b011c26241e382de046403541df83c6077c79081db20a9144e2d093308a174c6411542f980fa0be2283c5570aaa2afa281d17d275a4e040df93b925b912d654d878115310be677384b505f23b920eacec503aa3b0a27bca910a162a3a274c54b2b0a0d3a1d5c00106ce08441d541e98a4207a226fc4df0f221e3c6bb44df9a0a1e2c68344dd9a121e1468244d986da44f2259c4b3287906f61f385e30379130e1be837f18ad12f667680a9167512ce274928289630f8421f4491808e4bca23dc0c3073655da230c40d21e5025e03580968163011c0a84097812e02c400a430da2321eba0e1c30d0386331222fc28704ea31fa186c1c3154a0c34644445b992a341c3778cf488af2aec9c1924c812f025c00a4401820e10fa0efc40103c5027e0ef85c8812f025c04f410b8226042a11ac0ad04691156333851280db044c27a806d02a111461489518889f0f441ed410b82160052226c10b02a5108e2118ad70f162b72211c7810f0a2b521e3c423089a0e340b7811926560f1c03543058dde2b0a11bc305046d11369138423085a03969e383432792044406493b301c9108e905944d24350fee1e0818b0f420ea41798d60878b429c6b043c1a8ee0ea688c818a85fb1d4c2644235816600520c9c6e301d2129205bc0b70469062e8c0819303150bce0bd8b62832731d41398be68317359c8c0819309020ea40c982f30f460bf40ad818b071a0f3484993af01820fec16286791f161b2c7d68c3b0ca634ea1d4cd6303260bcc99580c508460f046b48d3b065e31d217ec19305e64d6c5b142f3a3020bcc244819285e751dc1d482f305fa33dc3bf8cfa85e7064c1e2848105e50f16a21819287530ea41e28cf88753062c21e83a905e5064e226839d2302064a226cd61030a33e221ec39b010a10b61b9950a87e71324039c73b234a127c28a839b00e5064e67c81931ac10d7e1af924311b90ab633f83b6832705ec5b183f303160ab40c9816705e50ab61c6818b055a1e9414a917a855b0e34941950f02120ab420ec1bb22cd0ab615682f398ea0bcc69d44178f0219341e741218aee1cec09040eb815a150c07280d501d50b1665886ef1a95097e9d1854e83c30a2c12f4193aa660b120b3c8db0aee064c0b681e102cd10060f78f0087f70fec05580a915f90fee61580a7169d0fce1c683f303150fd61c683f3878e02121f1c77d0f1606ca1e3c0b32735062e0c58ac6878b1e346b142fd8f061e346b2418b82fe0bf2001c00303150bf656382fd02ea2d8a1e1c55d0dde5652197c67f065b193413c91230d5e0cbc1969124841f09b40f9820e8783358c3bf8d6886633ffc96f42fd85fa4d6c67c42db853e0b6a17ec2fd1ac10c4ea34819a85fb060456342f3a76a30ea162c7811ad10ab63c58d6284f71bbc9ca426387361ce41b583a10f2e513c04e92b1287909769d681bf00ea4c3a0cbc393032e02640b84247aa1a029404c80d484770e3c2e74239aa1a44cc0528543015a03540b7834301d6039211ac575228e1104336854f0dbe52c426085e3234e004c2524207871a0dac3d0823500720fda0f0c0af01a904a62f183e68007000c0bd8128804f15c4013875881171a1411c407387c60f94096824701161d2ca334003800601cc51b417380a205ca039c95300e60bca0ddc0af016a0052039c0730376098ca28827b1235)) (q (ReplayFast.packedGroup 6 0x98601a82e3025a08440c28035078e0fd464c8c8f279a09840bd8b1884ef1c5c64442618fda461c6739187191a13fc2c4875f110e54146424211806a084413b82e30efa06142c1826119260f8c88c8c9684ef00d41718211006a09dca99911902ed084601a821105c50bdea409466842308441cd873b025a00d40c291190ebe499c941810905ee0da401d834f0486562217bcc9718124ed40b38c8a842309dc10882f7006a0b8a183c6e7054d0bde2c1826122321e92108c03504220b8e0bd8b208423446413b812d006a08443af8369071a0f24567830704ba09cc20b82f705c5105e0a495a68793432c3698064860f2df45d393b5173d0bde1d986cd1dcd0b8e8bd86d104590a8e2c183e3197104861b4889102410a7665f8785197109de01a821f830a3252108c035030a4ca464a4177997e1e0465e412d806a02760c08aa080cb0e34272403ba4ce0e6ca38809d222e519a01ac03b006a0f7c032821f07364ebc941810124ce1df48a7875f11be0c7c11c93ab044a0db42c182cf034252ac10882c10dd651a40bb870129ea04b4a33870f02f60db40d082c1053a2cb45ba8aef070606bc80c82e30086206ca2e88e50c8a1d220bbd25b29021774a3384d908f205da10fc065030a00ec11c920880cb00d401d839b00ca051e8a793af0f360a52032c03500760614032817b0b060f7c59d839b22320dbc3af830680cb0bdc01a403b806a489c01d81812432499c064839b2a1e4a0c1e383650e76160ca30950d2a1214b4853814701f64e6c46f8213042e3bac53d403b806a489c01d921b24ce03241cd83650e761724ac98417063201920bbc57b0545036667c850519c900d60bb818502f600d205bc39327960c6ca894035806a006c5bb801b071a4ebca2683fb0afa1df48a7831f0b06036414887a504ee23e4430821f0b620b3c05b83c8843f1bfcaa6821f058d16c627f8b5a81b30e349d7914f01b21e7c14a43c9a26e162206cc38d275e453c2c180d880370e349d7858322324d0405282390f4a4cac92f801a806b160c01a81eb22322cea01acb3b1a1208e42bf875f22324d0467785830f520dbc8c18035078234041e48588806b02949a095510ebe0dbc8c184cf02224f24072925f202e01241498b7f037e40b478a8fdf213640248408035177a0f4c5dd43c9910e222489088e526ae16c4660417782ee06141e481810b96165a1e4c1810792172e88c8a6e87930f249124417871a13941b2932b02de543c9cd95b3267653221e7c64f079d0f260c08adb14de4d041c68ad9157a105c9da950f15a62a141e6950d07911726994803e84ef007c5b84183a87211fc002417782b605dc90c40658736543c94184d30306499c1b794611aa2019463b426b84d609da2e3c01f19b64d5c5b040b78e7202da2dfc04324750c1e0dc87af2a8212d2173c17b16e909c6138830706a50ad633d923e80cb1cec1738065069d076639d839b018650f493381d92505080e14f83832b324d1a0f6c29f06b220d41018815056907560ea81d303da3de2101c733106620d43f188e5040507be78e81351fcd076604e8aaa83af16fc0eb81d903de3bf20ebd05b03ae3d122dfd0b51e3a076c82945bd9e7643bc0ed9058878b04941e243efa68a0fba1e2d4a30789022e2b885bc804f1e4c045943d0186181c01345bba0322faa2cfcc7d19b206bc5f7426384c6499a0e4c1c9196905ce22381728b3306645d74561872621f225ad267073650f4061947109690d4e1c087c885c3067c9e041c9ab522faa0d4cacd0352122455e82e1265607248c095a70a1a0d4c569450d8e7215ac2df83f685c312241708abc89bb1f1c07b42e195a6081c9ad84dd03920b841a9935f0cea03042da850d1f610d4e170835283934cac0e48ada89bb2b4c3be859f23020d4e56c8453152d0b863bf8ad8835306a42448acc8433194c9c8880911d506a656681a9288648320d4cacd15a606a43a0821914fe0b8426e859885c32aa4933839b05c2460454642e194fe4ed43be958e84332af40d48a850432460454b42198f1a4ed20d4cad3157a06a45588a870a1a05e40558a7104322b7426e80290557460454c42198ada05941b78ab1050e499c551918115622a1c1a98675052e2a647288e531f0e0dfc0f990eb24523f6c02482ab205106a610c8a7f0ca202ac1708ab323022a340d48028843346045428219152e194414b8287035a03042da85bb1f0e19fc09e923d1f1108663ca86f5241906a63b1821915a500ee01d81a888a71584326832f01a6114a186c30d036517163d183cc8b370d142cd45358156194429a88068b8716442dfc46d09c500a601485358a6a114a2dec3750ec25534aae43ef87de08ba2ddcab302f229ca05ecae303a202f210ccaaf0f0e2b6a07fc21901fd16d605580a914bd16be33d832c8b3f1e7456d4599a3022da226ec4dd15662b5c3c68adc89bb13743bf878715611376556878315a907f62b0859e80cb13740ff40558ba20152015c73b06e2406c3cb83a1063250f4320872100ca00ac2d785e1292d03c60788b1b01e62d32078c0ef01e2328200ac1fd002915e62c181ea8acb15945bb453f8a7e136a2aecb750f022dda13bc277160113de1408c1c89bb027426e41a98736543c94192670e760dac1d093ab013a06a2108c21101fd1376aa09466896b181c18944238192) (q (ReplayFast.packedGroup 6 0x3641cd873b000e172c2b7802704c61d7c34a80730546137ca9982cf0076095ca27834f075e00d42648157230a010ca584035804e036400384df2a661a54a27839b0e76172c3af856f0546095c01d834f075e0ec446f92670192513401a857d2506098c27e83150a4e11cca339481031e44e43e182a51116016e1448588804f001c0b38183000e03642c184df004e120c1cd81b90f5e030c348911508f5009e06c80070b96009c941958d28ce04742b782a3093e1a541cd873b021e1d2c0fb875707e5009e06c8695000e009c28a82970ade0a8c039839b062a499c29394b5019a11cca3384eb25060e6c2c1810f28fe520489c82a500b6475a0fbd5410486547a0c7c70f0ade040408780d509b652041f284952472132a0a3c10f2ac5009e332802681b3001c06c814728a251341794147800e03641e0851b0222172c9e7832302a50366003818f28a207dc125818f000e51443dd81470ebe133c2be818519de096c24380d88497059c0c741f7830a30720c7c17b03ee051c00385d1071a2ddc125826b11e623940c782e6849715c4a1f879f0d964ec20fbc17b03ee482c0a3824b0aae0a9c2468b46854f15f42828589110e4484135d3570ebe2cb2125d1c116e907de0bd8b76828f001c2e5858303ee051c10fd18306761eec24980850a4e0f84044817125de1324238849d2abe12c20a3c17b2302006c3af81f70182133c5bb8735028e2d4c5808b1319b6464c1ac83830b8e07cc38b829f11e61ee43948dc0828f2ddc0fb918100361d7c0a38b0306b214d458a4147803615f457c8b0d164e0a0433f81f3028e0edca948b3483ef059c0bd81f70afa17441c691810ebe05c45988af719b62c1c0628281049507de0bd82cd000e15bc2e591810882137c2e8838d059e05c4008801307ca0a9c0fb873906d60d3c0ff85ab0c7e11fc298846708e2095425c8043017a2d1a0fbcb7716e22c0c5ba83cf1629063e5aa9391160505f618186e0828f0d44180817d04d504ce1a88300800f001c099911907be059c0a38d37075215f48c08d591a6a063c476886118de16249da83e2831f4e4461a4147800e04cc0b392830202499c062875f07360f7c88c873b0b96460400d803b075215f427f8147031e0da4a99834f05e2519c33d82cb09fe15f42a98d470b12221c446880d0f8a311c136923f0b520e0c66d418f89fe15f42a9858303721c3c0c7913e828f13fc2be801b05963202099c1f70266051c10f8d591a6a4ed461a421f83ee46040998147000e0c1c1c3821f289a0ea210fcc0118d631c49c888e30ebe448410f4387830a3172183cd5d186e34e49da8c7283ef001c183857f2302006c0a38387075251349e4811101ca004c0fb830909fa0b2c0c28d0687eb004c18481f6870f006c3af84ff0afe154c2c482cb110e44849ab8cdc860f001c0998185060e51344188cf1183e319488c93b51a150c1e00383a90afa13fc8c0801b028e0b2c6bd4147a232001a099c167000d00d61e082630315001e0bd91810266135401a8007169a2c3c2bd93b504c62d72099c17b006a0f7c1fa85d104c60e1a01ac007018200d426a817b226e2d345af857b0156513429b8b5716b2460458793b516ba1d7c3cf84d90e523ed201ac17b006a051c2e84035800e44dc01a875f071a15f40b78101026500d627f84e50ebe00d2180c30106a5051ea268b62826713fc2c4888710d644fc029c4d916ed001e2e580070a7215642a9938f163a2bec2bd944d04c647045ab8b5f028e4604099842f0ebe2ca2003c17b060e0f7c0038b570af615f41318b5d0b622bec029953316b1001e18383df07ea0f7c0038387831615f42e58b2105962dd2003c0070ba10c1e1838b5f0af651345ab85b115f651345ab838d0afe172c58e91810ebe05bc5878b2902024d5c38b88f311ea0e1c3e1853e8a6f51345ab85b1289a2d5c1719181161d0c1e2e8944d07ea0c1c3af944d2382062c1c68b772302006c0b7810109b244fc43687c311ca23d429d8537165d0c1e2e8944d16c61d7c2be85d1289a0c1c8c0801b0aea175429d88e32242171c9ab8b068bab2dcc1718b168aeb0b2c5bc43078ba251341c685cb0e7215d41b59181059e11048a1854f0022129418385b31f99174e0c28b3c8ba3061459d45cf89fe0b2a29bcb6526ae2de212dc589110e4484683853704b515ee0bd8185166d00d62be80350af5172e15484788af7061459244e582f6061459f44d98e2e2cb226ac17b15f511e68c0801a84b7096c674443d8d961b4c9c943f58b622d8a1f1cc3b09fe30d21e4c505168e11fc5aa438980964e0a02cc05924fe4f1218ac14b2505096e67893571981076e8258f1103b64272127d009212e1354856421d8aae154c56241d196e21e2c5ba40bd95c602f40e8824f0439005600a825a85c715f418a94d885730d941c442a38e764b1a130ccdf0f023372125c67f0495051e2ac855316b104ce2ac8553161d00d618a93568037061401a8133189e318c00d82390429006e0bd814700362c520a3c38d028d087e9ab8c52842b05ec58a4133806a04ca108c78b197904b615c8ca6806b08441e3812d006a0614130877d05c61cec1cd80c3287a181c1e4821f06ce1d7c518928323320bc4151834f042a4dbc65e43c9806a08440c28261047e0b8e14e877d079a3252130c211025a00d4130843d05c5) (ReplayFast.packedGroup 6 0x540c81f417d800e007c0bb81210d321d0415484cf02b6049400d836928a219e40cf875f0e5203ac88981870fde22940be82910d921af436783b304ba2b3c006910f220242ec830903f0b9a17dc0e5862082fb0194854841702f7038c7aa4177800e55a4090c007003e1d040178007003e0d743a0873305521d7c0d9811d0efa0484a288679033e05dc0388d410cea472475788e322ae4d520bbc00703661df466693b500e2305a00fc01f2232320200fc105091204140bb801f2232510c0b383511af635dc6238d470f0e14d20bbc10502ee09d494192672886031408091190ebe05ec3be876c82f733741bf80351066203440c888f0e1e519c15a8c4682ef44649ad8d06823b001c1864105800e44646b8408d800e0232075c0072aa903560038c78813b1224013408d8b32305a039c0071aa500fe00381b2803f007c88c803e80b7001c6b9403fa6b6009e0038d70803f4464683401b99fe001e0c2817b000e486c8c08027003e001c0c09329003600fc3a0818b06d205dc8c18ac2804f06045578007a30201cc0138007003e02741b38741078e062c00d819d011a0a4445e805b162a2cb406a921d062d023658a819d0ebe006c01380070e820f1c0c5808d15da336c18b871711ea2074135408d804e001c3a083c70316006c2be819d00b6023447a881d01ab014c596826b15dd01ce04e8b3a803f03545ba801f01aa0604013858301d629ac8e086f106d61e7c533810500360f3406085c10b6a2974ad2807281d7007c013800701d603663cf80d881d72cec06ad119013a060456c401f8302035402d80270b06007c07585b9167a001cabe81810b7251340c58af116e62c5c00d867f02fa1d7c59740eb830202740758ad5055607441b4932907520604013811d05c6460c564401f81aa446490d918116e2006c0138007078e2c545b18aef003e23d43af881d165a136413540d981b20c7c22840d5833a060406a41d1a89a172206ac05b004e07441c6932b223205bc0648add01aa10b400341d180b64464685419d96ee016e02d847882ef15f401385ce81d70604558409d804e01c4003405b833a446402d403f804e00fc1e3800680b706040bb835d01d60aa404e819d030a0dcc8c18027078e0f042be85571a02116c02d419d813a482a0bbc0eb15b202740bd80710ba503ae0c2809d004e001c557409da302006c04e8797071e0dac15483a1287a181c9d5823b2506499c0ec82ef05e20f1c8cc838b04924dba04ec18101d6006c04e9533004e0f1c0c5857d02ee1fb4a28811d214e095c2c4888911ca2b4cabd8ad882ef4864075c09d00e20854a99801b004e1d7c9418101289a062c2be80eb02f62dd42ab8b2d15de0a7c1c181af06060b6440d882111ca2184abd83c90b1103ae0bd8b70813b009c003801b01d61724a2883a9043a429c2be809d06ba096a075c027000e486204ec027000e2b62013c0eb013a009c0ce801a81d703ac88c817681d703ac04e82a482ef03ac2bc809d813a07440bb9119041907460bb830f013b02741b280270efa074204ec177004e0a743be809d06ce009c0e8c253003502760e88177004e0a74131809c83a305dc013821082ef05dc01386f1003505de013817700360d943be939882ef54cc013817681d7009c3be83990035009e0759119004e0744106c17b0ac903ae01381d1061d01c6216808506860dcc0b080eb02c9009e038802703a2160c88c81ea80e3009c0e8818100e244642cb4071804e446401383690efa479403881d105521614130944d079a062c3948acf05da15dc12e8359033206bc80f8e170e2e08346bd402783a20a9416582a90efa009c06c817b16050366a378291068a0362013c18102f629bc24182cb06d61df48f2817b040203042c381d105522d540558027071a51348378b630e5252d426c8fa6804f0daca268b670e52014cad280271ed90b2e0e8817b0ab90a960bd82a4854f029c30540e5a792039408883f4854b2cec3c48b768547014c5b1428984f20a041428b7a83a308fc3be858303a2125c37a817b16e21e4459d41d1847e1cec154877d071e2a04a1e80c30c0e4a0c93382f103a20dac9d5823b03b20d3c12483c723564dba0e8c17b03a109ae18182da84d31c340b14211842232e2106c269033207cc3998383053e0c0c1068743067107de0fb8d08804f009c582425b860a016a12bc1811572173c55f41e9894607a2125c1fd16e905f614f817c843f3ffc1f742098efe114a0fbc4cf062100d61a88034831f31541e241838b4e143a08ec5070351043e00d8c4c820b0aa400d40d986ea560a02ac42b085100f601e805480e706647b7405ba6d61d32027ccf507a6339201ac37d20bd009e591819915e5001e2e58583000e0364013803528a254cc16780c1009e00d406c953300e500d601380d907361cec00385cb006a55b48c4870f021e0c2c2b983a90ebe460493392832a1e20f40429339222e15f4a40810124be0124025923907e2132424a854909fa52d426d81050f864de4445901900b5043e06c839b006a4624ab685cb06f2499c067839b278e0e6c39d92830ebe04240fb40358b06172c0038027043e160c2e5800701b2009c0398035021e1ebc3b6410f81821cec2c1857108da0824027c4930112013a039c0270b06001c2938492809f0f84264931b009d00d693380d8804f))))) (q (q (q (ReplayFast.packedGroup 6 0x9d613a817904910d7619e94f086b30d5c9c34315827e0c521a9c40f22be2212003c0070b3d06a600381a8833f001c0cf4351800e0f62005c00700150ce60038d408663001c40b4317800e51e218ac00710e50c4e0038c02861f001c549430d800e31ea185c0071a7d0c1e0038c86860b001c6664301800e3362179c00719e50bb60038d5485cf001c67542e3800e3032170c007153d0b760038c9085b7001c56842d7800e2b32166c007182d0b2e0038c40856f001c61642b5800e3062155c00718790a960038c308543001c5d1429d800e2e5213fc007170d09de0038bae84eb001c5df4261800e2fb212dc00716dd095e0038b5084a7001c5ef4249800e2baa123c00717b108fe0038bce847b001c636423b800e2c4211cc0071ad508760038d028433001c6a14215800e35d2108c00718f908360038c42840f081cad3850d2655026604c957283db00643de41d18ada44cc085401d8e7a1cfc00e41c983922b7c0558ae68393029c0548b8281f30cec07c41b989ba0f0a0dac00718be05e458841a3800e2cac0bc8cc2833b001c3914181800e2dac0bc8cfe82fb001c372412d800e2daa089c8e32a0a2c1a071c01f01c60ea2085c01f075201642b680e3831a4f1a057c12d09ee341202cc01f075201640579119033a042c0f580e3000e4f3c40b83230391038e926851b157606d425484350886068c08940af80b201c400f83a9223206040ce80af000e00fc33c819f037207ac7ab80e30da205f20dcc007007e1bec1cc881703720c8c003819f0cf21b44838419da232016436687ae8303083400f83a90a42446402c87af0f521adc1ca818080b3007c1d49119033a07b402c8149029e07442b9924d0936460c41e8abb098a0cf42f1923707d64ecc11e84f883a3001c0ce8059029e07b417f911900e219e40cf81d1021607ac88190f9003608446118c9d1a4a3454693827f07020ef2108c40f21b60734023862880b307b400f83a900b202be926883d0a362aec057838880b3001c0e881ed033a0bfc88c8071003e0ea433c819f021607ac7ab9103279e4f1c1bd80dd1f66073486d841300b23382085c01f07be0ea2057c8db02a24c1c057810a83db07b4106c487007d07b688c84870f5d044e2b9849b107a146c2628457089a054c08981ba833b074488c801f075206741ef830b03d607220e8d119003e0ea41ef87a8839b11747ff4059800e308c64e8d2500b233220e4c0070cf2067c85e41b9800e198a0cec0070391061e0038d22830b121c017c007005d05f600382e082ef12240b3c16702ee1e343c18d7882ef34143bf8d0882cf35dc6bd87871a0d016613f8058825b0a1c13f8c44820b001c5f5405986ba0e9402c83d480f7001c66a40598a7207b200fd181003d00ee0038c3e805b1ebc01f401f80764d6c01d93bf003e1d7c01680590e8204149f38cbf0b0209dc99e944311e623940b3812c80b300ec00f93bf223232f2016c75f0ada4efc092873b22324a0c933839b04ca237c03881090a2a0a5c03d8167090a00b433a805707ae4b7c824908724be012c02485fd1e1a41f481481cd00b1041601d801f277e325201dc00718f2001c00f875f020a1d0401d8177071a04849a080a5229e4ebc18f87a504724cac36793ad24be56cc2dd4177800e007c3af803b020a1d040f58177268201c461f93b51a7d05de003874103d6321c65b8817192209d41ab83528077041400f928324ce0e6c01d953302ee453c123829482ef54cca28807115021df40bb403b800e1d7c46f839b24ce4a0c0828741099e05f41b79341014a5184123925f245200ec0dc901700920c4c88b8d6d0c02183425a94890f5e52d45bf8293090e02f47738bce82fb001c00f8cb482ef001c3a08c0d033e32cc0f993b52a7a54d46514121800e32d200fc17702fa04842b6935b003e1d040c282b70a4a31ba0c2c75f26b601c4154926702ce4b7c92f818518dd05de26781210ebe129c00f86ef00e20aa43a0867902ee1ca40be935b030e122414b8515215207dc3c68c7e830f0484253801f0dde01c415487410cf205dc0be875f030d05de9ad875f024a4a0c93388df04ca042414b851502ce121403583d7066200b496f925f009205da0c3c53b11c6320ca828c5682fb007c090817d033a07440c3807126b6059c10641878efa424c0c3420d89121d043d382970a2a19d484990a51a66193c3268c2883a3007c0ce8071024205f49ad81d10f1a1e0c2448d7883a3129c15487410cf21bbc24487a7052e1454855419d803e04840be819d26b61d0416b8cf4833b04843af935b099e007c0be81f70e5201c40ce41b3831a05ba0cec2a90e82129c33c86ef26b6067485484890a2906769ad8489052d061e3c18d5a82fb4d6c3af82a9024a499c1cd88df04ca01c414b851502ce121404283d7005a4b7c050925f0092012c0be818519ea34d46ab8c350f1a08620c2c52503030c8c0ab417d8e820aa425386ef0cf205de788904b21120b7483f85fd00b3101c02c4121800e31e4003801f0e820aa42678177073a04840f587a90ebe1ca40758817064642fa090c1770242007c11f8007250604041ce82a90ebe205c1cd835d0e820a84419881903721c3c4478cd482ef001c090801f0e820aa4267817702fa1df40f583cd21960da4a2884d7063a105c33c819f01d609745678f5520c2) (ReplayFast.packedGroup 6 0x5bc08f8029069a027c24081a9012618d40678329064e4cac017820723020974236822d0196028405e81bd0257159c3d840cb818a18d4a3880c1052a16cc2d185ab0e4e13441f38703017a08ec06580e103a9032e0ed807d02ea032c5a140cf816205bc014834d090202c4242809f012606a40b8846d045a0b4a014c0b1090200a42a6847d01621214002877d019e12242a387390e76027c0d4816f02ce4d2c2c8937307760ee48f3940b052a087c28c80a0805302c424081ad02e205bc242823726e607a4014818e814305d45a34029816217140b881e302de4f3c8c0809f035211b4116823f04b2153c3d884e9043e068404985030c6a02f4014901917a500a63be83b3044e04ac0cc80a10c8a2f5c5e88b9300522f2211fc5c502e203140b793cf069e150c2b3858d09e6167410f83bb07720bc48f382510c6a02f40cc823b97ae2f445ea8b93065e2f220c7c0b126e607a48c0818f0b1a122432c418f816212040b8816f26e607a42429181013e06a411f848904b20ecc1298d450476163c04980370512063a129c0b1090205c40b7937303d206b411f82590efa094a12cc5c30161094e0589373091203048c0809f035205d458185110cea16dc7d883b31f0e09b41408b12847f02c48c083b9076a1e8c14a423d82ea2d5211dc175168108de0589467018613bc236858d0ab507a60f480b0845b162c27141ad816206b410381e9813e12040e3d20f0351070e5b881791a0903c606081a903860c947eb8f7f0a2203c208bc23b02ea0c3a058c0b1013e0392088c25b02ea0b6a072c11702ea0b5a058c839013f02c4035c51f0a42061ca2680b10a3e0164a2688310162147c1ef93cf06a2027c9e3833b06864f2438e82c900d601140d080490526140c0528275036a335c0d1409f813e02c428f944d019b44640c0409f890602c49fd93c908e24f1c19d8343019a4f3c1ef85210a36147c088944d03d61ea436e86791ada13ec0e384a118ee1c0c0a782bf0bae027a058c0b1090a07a2058c1e901ca4f2424080b11062044424487b7061218d4a26829927924f1c1a2833b022204942678151240e089c5bf911b1f0a3d6c7c18f8109560d4a10accc5178612f46318ce5035e3dcc7bb840308e23dd2102cf5d1ec2100c2388f5e83d351340f4805980b206020f4c1e9022205420f4d3c90e3a51340358043014a0602058c3df022202c408893c9019201ac25181e909ea0ff49e78205256608149bd854107d9083e173823d29320c12106c35b02b207cc05387e30fce03da0f7c0ab0ca60b5410741d7a31a09643bd41cf8e76059c0024199833244d20d3cfd502ba3de20ccc13902863b4476d81cf1d9d063eacd818f21061054842418f881610348474185862207dc67d418384be519a0bdd18101a9058603d8303024104fe01d81990241048e0ba8116823700bc1244117805e04b2073d1f9034e492c3da81d68173479418e833d0ac102b67b18f91027e3e92032c28f076600fa028c34b00020b02017c051005e019499580c522324ca49e7838d26b60da4056803f077654cc9cc826704320c0410682150422001c1c181f3100a083a056d329005e44649ad877d0172039ca9983390cea045c032944d265206a41c6932b03c603ec05640e7843208349da8214815b02b41d980e6822f09e413682aa81cf3f6c09a8f0c81734cac9ad80cf01a900be032932b005e03ec2af402f805e0194a26932903520e3488c93cf26b60da402880b901ce0ee408b83390cea02b208bc28f0d9e1b2411e830d0626097414e865303ad039e1d9803f27320352065ced3095e3c1205cc06500a2032c0738763017251349ad94510889032e995932901964e6a073d5970ec602e4366836900ca4ca40b28543289a06a41c6816f279e4d6c29e82f9020902e60739596805f01441c680652656078c07d944d265206a4a289119279e4d6c05c82cd05960a9408b95970efa08dc171802f04e609fa08bc065071a4cac0f180fb01724d6c9949451054a4f3c1668233289a06a40b78267005e47bc13f82e300fa06bc0798ed081f7010c9cd40b980ca4d6c136802f289a4ca40d49451223202e40cf86791e2204d47ee40e7a2324d6c3d240b980ca4d6c136802f01ce07cc1b49329071a08cc0b7945122320ecc05c91ef052a2b3c367901881cf0194a2693cf064e432a05cc24704c2094c13d82a0805f0da40329329265605942a1838d03c608cc3b1944d28a24d6c052901724be0124017803f0776432c17286d108e2121c2998183017a44d411f409f845a027c11f402f80ca4d6ca2693290352514488c80b9005e121c29981831fb204d478440b980ca513499481a928a244649ad83b305a6061429940658752007c03295a700a20da4994836102c101469ad8051273502ce0cf867902f642a2032c38d02de0ea400f81170236498c1d4801f022e046c20e81a926b64464a28939b046a497c03240ad83de050409b8edc80cb14b40c782d30632067c33c8f3f026a3fe2028c0b9015a0e3405980510752007c0d493112b4e15cc07d932b2a1e048c0738213042e565c032879b0a5a063c07587291ff604d47a0848723d10196995911900ca045c1b49183007e0fec00f838d005e11cc3bd948122e6418c19340e7871a0da40b780e7069e151c98840258b0200921b9c39b297600fa1b7c1790259)) (q (ReplayFast.packedGroup 6 0x6041198741002a1a6404382952a4503261e98022816f001c09f81048047008c05b8ce48047008c6948489030d008e0c38023040e34ba011c0231a62061c3bf802f168e05d455b875f289a332c68f935711e6239410d84811a1d008e0c380b719ca1e7401182671462309414080cd1a51008e0c380b719ca4d6c5a380231a5e1e740648c25014e0334694864f02ea2adc84993bb1a3206e464f40cd816e0642064c187016e339499580c52b4e04048e1867b03ca1c3c3ce839b06ce4d7c1dc8c6905fe0bbc5e982df199502de0c3839d02fe05e455b81d1168d02ce16881a8801700bc00d4007820a1d7c8c080b3016e002c066944d07f60e3403880870efa0d9c167801302de05c408080c500f60a7c181847f243e0864108825b000e02a41c182d91036207c3f4880f01ee077417681f10a4e0f8426494f3207902ce8c09267018a03343cd823925061e5c005838d010e1df423f80c901661c3c3bd802701aa16bc18540c98212090c239877a8167002c1678089019a1e6c11c8285071a4a0c93381d70f2e1ceca26808706ce0d3c06482170426012c1da8ee7296a538cab284c9016503261c6836703f60b3c044847f2506499c0eb87970f36513423984710ef65204a7a866f01920ed411594b5080103261d983ab203102de0438120812f4604087400b810e0484066944d0ebe460412e80d504e6002c11c8291044a1ca40758f2f00f5002e13986990c6a002c03d81af012e0ecc823409786064e32043c087001e0b3a043c1e1016e021c066944d07f6548c0bd80970efa0a4411c94d900b5021e0f081bf00f60c7c038838d2a460a4493380d9250604240bd8105025a06bca918291063e0b3c06481a12032021c021800b034d0366aa294f4812f078405b88f311ca01c418f80cd0efa03643cd8797047204b40139283225a086c08486eb061652ac04b40d980b623dc407952304ce05ec14882390cfe01ec08281af2a520902066c3cd007d02361b59530811715b496f816529de019c91940498092116c0458aa1021605e4590408b82fe116a024c049154200bc0ba8b20809346040cf8c4f009212046534049809200bc590819f197a51341628cad0152121464f83d30a0207bc60885c501e232e420c864d10a6216ca5940498092042c590404982f2116a00ccf951ed24c6c07387431f25005609182d7004e08e40ea808d01b208e401381d5011a01c40458267062e115415780192afe012490283970029022e11c802703aa023403881c703aa08e401380cd011a01c40ce8239004e0754046807104ea022c14681a3025a02a40388179036a55b404f821d07821c5c135881b103a1fa447a80f726ae0bcc3be8571084902ae04f83c0811708e401381d5019a0cc404680710cce022c11584550156041c0e0832320da4194225820e81170cc433383750032022c1578229037e07e4ab9832305e9022e1988667020e012410b839101160c8c7eb906520e212bc03940ab86463dfa046c0cd00b202343cf836b26590236066808d054201643cf817b0156056c08d40ab84fe0dac12380ab04ee0304124815920de51341c6826305fe03ac3948dc329aa080a046c43d019a0304048808d00b1074e0e982b4811b1e7c1b586f102f65694837944d04ba076426b80eb1efa3db40d7808d060d0336066879f071a4eba0eac4830471074e0bc8b02839f0354136803a838f0b9c0bc82568247048c47d41bd80ba20dc01440918a22024415b406d80da08d20d6c2d3035105ce6bc915519b505a60788bf6825f1c1c5ba411f825e3b72079c4650876074c22440f197c61bbc5d240cf8352120416b40cb8ad24b1a056c0ad01962e345ee40cb8c9e19345c140ad9a8a2e243298bf28143029408540918156029c12b40578e72073a014c5f725ad0026058848100120cec01494fd02ca0e3404f81c6805300241c6833b0162120401480b1013e06a42c58165241d00a6058800902d20e3419d809f090213d42a18165038d002600481e3001205cc23e4009a79e46040ea8029067e0cf40588481013e1224004820706e20ddc1c58515052e03c2004d181016200a41a0816f02e211b41168489046e121404f848100ae024400487a7046100260588485013e0022048c1a9005e032a02bd3cf001e460402b918b016200a41a0816f02e211b4116848503aa027c24081a9015a00bc1b283670142467c8dc8047033201fc04881bc8143122431a80a0815b003c0588485013e120405694ef25be071a056c0b100520d040b7817108da08b42448237090a075404f84810352033c0b380ac819f02c40b78171091208dc3d340ada1a246e408f8f43035a3cda02bc0b100520d040b7817108da08b411b84852302075404f81db04b2120424481a900ae081c1bb920e80af16841f391810352144c3d3802f06ca0d9c1d780c1019e081488d80ad00ae03be07780f316b50816060911b0409076e24284810b420f9c24481a90a8615b42b584f30c02071c1b380cb014303040d4911b014107560148341016204ac2368170831f063c7a586a11ea1063e34d86a71ea500a60c78028837b3b6476b81ad8272102476d418f82de08dc0b8411f823e438c20a90e8823f102c23040c787ce4d1406340cf8352032e0ba8b0b02ea2d245b88b4104122d2a050c20502723e8c7cc84051f3900a60588489090a) (q (ReplayFast.packedGroup 6 0x4b40ba875f019d01c6010818080df1e74a6e406d8a5214945ff402180161204010800b0ada038a010c00b277e01c4005856d04d206a40178137011a0084132911924ce0e6c14d86750656037c0eb918116fe02b2010c071005e00848c08b7e8043002c09b81a9005e01bc88c8021016a0cac038800b0ada09a4017806d0216148c149867901be093405d901902d102d60058137005e0cac21b806c8043002c0378137035200bc010832b00e200bc213810a80df002c2b6923302c90086038800b011a04dc0d4802f00de0784ace80b500420cac78b81351fc102d60d4802f01bd02362b681b280db002c0388145028100860f0800b026e01c4017806d004202349e78321099a4e740ee824d044502361b0925907260bac0b881dd049a0a4a036c56d016a06ec22c819702320634046402180e2078401081a907a2002c09b856d04d200bc0f1829b1dce0324036832b028101b62c785172232498c0b3847100d9078e244800a83c34b7c00540c983c203240bf8bba83c305fc5de41dda0ce3c0c0c3906a828b00bc161829a8283050483481431e0505060a081451e1104de09b806911824b7a09bc16d02de019c19d9508815b0bd4056906c8217042c0a081371da5042e78181351fad002e0058071005e042c0bf80ce80e3510c3f6802f00e223ec0d441db82ea05fc59a41d9a3460ffa087c09f0ebe043c93341d5a656499c91981ab0f4d074e3be858d0795073e6828c1d0ca233b20e3c1c7039e05ac0c38f3a839f3ccc08b90de83973cd40ce90c6838f3d14877817d21c907060118f3b1e52064c7a240238046433408b90d28047067401190ee837f439c86a815b1e8d06e605c8be6823f047c09a81271dc5047e08f8fd0836b04d479441af8b1e04e479c40f397ee2fe43c18bc2814f00ac013406da10242340ad8f1480c7029c036406181e6018c030406d83e609bc1af406580da019408e8193210506b639480eb1f19046e08d8fbd1f8204747e3411b82363eec0c98fc28237046c0b58fbe834703ec021915a830b06147d18f9f02363e6a0c2c1851f3204747ce418582d6064c7cb401f803e0ea20b0c04b08ba4812085c10b01634d04058413f84ce2dfca56920729bd0416082816b02364352082d0f1023a433a05fc105091202fc8c080a0821f0e6c9bc848508e60bdc31640a188be028205fd181017e0414ad38101040e51340c5838d04ce548c3af918106ce164c1da83bb05fe1df409f810f050a31fa09fc27304f232e45d8841b17e904168c08105000e0c5a082d181039d02e65d9871717f102760c28179054500661ce817f02f206a40e88b02802b120c09f81a309120a44017851101820a3c0b0944d002a027405c8019075a076426b80eb00761b2c1a4409d802a068c244817b0522041200ac16109120a3c34c8015013a1e7c05c41618912039209fc489052206b2082c77d276a00ea00cc105027e058400c41ad816203920d3c17515dd067e2b6819e83471224185419f803e4dd41d4415d834e072c349414f87660a620a4c58f2b1d044694180c3287a499c0889200820f358c0d08be681f7105c02c40e7868a091407c40bf8512043c13e8c448063159c01840bda06a40cc08d9030816f427c84a816b211501b683d90850236423a032d07902d641da02cc05903a2052402c816d00da0192050c0a1020e09e45c840a1820e2f02036c14f029201643af816f072e51d40b680470112010c24080a100da0852050c489053101b60a7814900b205bc1cb816d013e0f04021804500261d7c1a3834506760d0c941822718720bec164872900da1be407386ff01371294210406d8912059c3d3824e80cb1214a56405980ca0c6c18e805880cb0194036801a80cb041400380bd063e001c3da80b70136028403280bf000e1ed47b384830121019618f80070f6a02dc04d80a100f60414032817b28ea06bc7e980bf1eca057409640bf9dea1234060409b863e001c1b4939b01f6514488c9311003e4ca433c819f0a86151c1d48021017e40ac199824301360e9c1a740b7863e02da050c007007600fc1d9831f000e1ed40828149025a0484153804324764c3a036c14f06de0e74050805d003e44cc9a083c10a8602c438e806c8047104401141a18c3a008a0cec4130045064e20780228103020401141918a12008a0c3c40d004505f6205802282d71024011415b880e008a08ec4050045046e2018022822f105401140e581ca20e2066c4310199037e09280de80bb0e74085402980ba00a2088c4ef032501461a08050819b06a429291b880ff01fc01140b1819a00ac00f80b10315033608881d302220334015811102fa071c9da877d00560dcc0f54111863e00ec0889523264e05ea088c699022e044418541178ebe0052088c36520de1df49da817a820f0a0c083410f8aaa2e5a083c28504e6318207bc157035903c607480b382a202ca073c56b005503663be803e817b09f401d40bb9fd204d478f408d82de10cc2f28b6d09a602ea041c0830045021e05e802280571d04043802b002a1a64072811d14d500ae015823302f500ae043802b06324464535402b8e720dc480d81f107264f3c04380d90026003c88c8a6b022e00ac92982b9011a0444133877d07f608e42c082ad018a498c0b540d9872605c4211816e810f1d7c043817a819b46040da4087a232) (ReplayFast.packedGroup 6 0x29c03582e880471854011811d025a04c6238816c825b018492b8469007600040d480a723d904760da8fec81ff03fc8698f29030e431207fc0ff033a04747994123820a4382086c1cb023a061c79540bb81763cd40b58f46817705f408b90e68037006c05d4107811a12dc00040ffa1ca056c7a2401b81fe05f400d40ff9e0e05ac78540f781ee43a4864819d1e6d001e00380f781ee04740c38f2c8003048c2a780730682000207bcf4902b6435a074c01f0ebe0272073c0e901fd017e363805e8177423c7848187210502e67a090f1030e438205bcb7702f2342202fc0bb00e2460407b814f0efa0014031805f230202ec07380710166041c07b940911b2177c0ca94130ebe027c31a810d08da048c260849d025a04f433a872b017201f428a8ee7037202da096c12d075e0db4191412d86ba142c164807d064504362ef8189246605c42cd8672820f11c40ec932b246605c409e82990b35039e04f863500e200441eb847108d205b49958123021204343d382fd0b59017e05d806300e21df400281a901ce041c03f805e820f02ec0389413016603dc01081a90c6a4604a048199034d03fe23891a324c5017e31a801101fe11c48c0932b0532017a07fc1910262064c08391a31dbd039e0d480bb0c6a01c4073812d1db5039e0d48143026a3fd205ed00d2016047480740bb8922018c038877d000a024c07d813900d2456c00980bb017a13b40ec85ad05fa144a05ec0bb0a9201c404980fb0272456c02280130346124431a9181013e1d7c9ce83fb017a1324252926500fa0a640508064817b18d403881e100c617743a991c724da19d428992e706da03fc160819b06861dec02980bd02e606840dc40bd820a04dc7f990e1062a431a029c0bd00a60414873405380a605740dc40bb817611b409140bb892201c4073809301f6456c03184c50a564cac05d40e788d2048a05dc09301f6456c02282c7034618d48c081710532039c05d4139812603ec038815281cf0cec0734137a16642bc0c990b081ab03ec06a412f805618d205acfef1fd604747fa4007816a001a096c1af000d01be0378006825705dc003412383a6001a090c1d5000d043e087800680db01b400340198032001a08cc149000d00c6018800682174c8400340f38416001a066c0cd000d03be09580068197032c003408b8116001a075c207000d03969ba800681c7074400340df8462001a06ec3f7000d03660d5800681ab0e7c00340c9a77e001a05cd385000d02c69238006815b470c00340a78a4a001a04bc523000d024628e8006811b159c00340878a52001a041c795000d01f63d0800680f71e7400340738b22001a038c58f000d018e2c6800680c3162c003405b8ada001a028c56b000d01262b48006807f35ec38b8cdc807712040034039827204d479d402d800e152c2a3854d005a000600395e3000201242c78347007e0eec1dc9285000a00e439d8739015a43dca05817500762bba01fd5e30002012401f403980a2578c0008049068e00e4a5a80070e72149433c800500b6367c6c783a308b5016e1a3814b02dd00e6003858f068e00e2028c0072bc60004024858f0e7a151c02893750a4a00ac02b859523ca020439c86790e7605a40dc8ebc80a3001caf180010092001439c873b00a206a424790f680a3578c000807f0093001c39c85290872148c24586790352014409a8df902ea04bc02440518e7219e46cf8d8501de0122000c0072bc6163c39e873b000214a428e8439083e121c21b848b085606a402882b924f2016c6d081750545016e39c818b0e76016c03e80b880b704d46fd405185521ce439d816700b606c201dc0831b2e068400ec17516e100060038051000a163c00083470e721cec1a582c90076502c2eb83bb003a181403080f28077001c1a580010592088402880050b1e0d1c39c873b0056015c9d790f700ae01fc01d805d88e24caa028d28500a1016e6d18e931d560cdc741403f800e122402b403b9b26365c08e8d90805b164424281d2805712240034027a6e6001a00ac485000d004621f8086801749140079314800f00440388015001604b40ba82d7000e02fc046944d071a00ac0758729004e0214241804301223e32015c0112a6601c2013c12d02ea0b5c038944d011a001c05f8011002a03ac3948f1301ba3e3424180c08037045c8424011803600bc046801b007e009c3cb836b01ca001c00880c1012202fc01682a9019215140d640278036039400380110182024405f8675067203247c34011804e0044016812d00360394003803b011a01cc02d807b0e6a0a7c1c2820d02f5009e096801b01ca001c01f80d9004e08e2008c03f01ca0364096801b000e00b415482390022009e3cb8027005600ea008c441000e22543d2836b071a4604167817102de137c00883e5028e0d3c0ff85ab0cbe14c48b0847f08e212e412a85bf010d00ae8c0806301a9006e015801a805b01743a0802d0246033c04b8007016204b40bd80d900ba08e4031803a812f0174015812301b208e416e82e1000e0b8c053812d00c6025a053c02b005e0b7202ec0a7024100ae01f839d0f5e048c16b802b00ba0dba064c17b002a4c9a05dc51500c900262398471001102d60cf8f37017e035c06e908d1f8a3e840b090c9033a0fe487440ad802a0eea046c08d11f61d7c16b408d805e)))) (q (q (ReplayFast.packedGroup 6 0x1cc02187a7001a11b42349233007a04bc009400d806200b42a7800d094a042400d80f0801b00ac018807300be16948e383e70c6a00fc238800c808700b4933928308da11cc08481828017002c06f400f8056003a020c02b021d00fe0158120807b014406340398036054201bc00700e500ce075920e8063001c297400f8122003a017c3c100230004067400f800e022c0178071223212cc0b3800f005e015c02d80a30c6a03da006c00d0022007c01883c0803f00cc0678013003e004406d80e10236061401d8098806700440098125032202d409380bd00d253bc0708184802700cc009802b23020a62019c00d002200c60008092805301c43b940278056059c88c80072421004e032800d800e0032004c0092655001e038803b005200c4003911900a2021c015800100ae009c053806b024a01543af8111025a02743948012800f01c4043802b0002015c0538061000e04440b340078ebe00ac043803b0002038c03080330062053402b8027014e01ac0928037000e033409483e700da077ca408169022202748894007804e021c0158006806f00c40138087014e00ac01b80078c6a001a01bc07507ce168446540338062021c092812c8063021c097800100d6009c043875f250605b4a22816f01d21ca4238833b068a004c0388061010e029c000802b038a06540e6822f22e20a5c28a81672159009e0a5801b807605bc19d8027288a05b40b792830ebe006c00080150156017c00084cf01d21ca404c8345067600040158059053218d4a3a9207027e03e47c681a50391006ea22800100560a6402c80d50ebe4a0c0b7816d28ea0cec1a2801b016218d409f92070e5206dc0d28bb28037000402c806102a5000600080710056460400d93e88053021c097401b80020534ad34017962a2d545ba832f16ed000606e8015002e00ec000401787f2006a000d44d0316005c995802900020e340264001805600042388067289a007c00d81ed002e03ec88d828b26b2481c01e875f04ba00c2014c001265611c4033944d003e07b49ac8184802f006ca268001003e03ec05680f300de11bc0aa808d00920d9c0608017008206142398028802f00ac04480170529006e01d801b289a000400f80992655006ea26800101f602541fd801500be040c019875f003500cea26801f2235006e03e802b0cea01eca268729017e3e347c38173027600fa000c0370002017400a80bf0035000600a805d289a01dc06e803b006e00ac0088043011a018c23183e70002055c18e9481287a00e40b9803f0c9a00ca021c8c900e500de015804a8067333c38b8d48800b0054002403182e606e40d08052800b00ec053808d005601cc02f954d00f21e9c0218059006e00141eb8010800b00ac05380790086016400280311f1e12ec99f8084800b3e3c0468073006e017caa687a70efa001402284c712ce042c15e9457053602bc019801a808b15248c083d70532006c00880af098203f2021c02b011a029c039805f2a9a01e43d3815700fe011c02280430c6a517414d80af07ae019203fc0a700560234039805f2a9a01e419a87a680f3029c046807300be0c7c0ab815300d2023c18f802b008a010ca2e95ab2a4501de1e080dd0315003e02d800f004e0ac40b18079246500b61a0802c8097005431a403d820a048c863819321cd00e605d80b88053034c08d402396aa05e46764013821a06fa007c04b03c1003629780a7019e0034010920e801b002c1c781192655002e00780a7001a025c00580930042033c0ba920f01d62dd4015863516e206843bf80711e91003e0538adb02ea00845bb400d94f605d40108aee801701fc0408a7a8003002c006812f038e03fc030800f007606a403580a7039a0f9c1f485a500261294000846d0575003e09a8ffd030e3fc2006c00b001a04bc0e3400d801a3d1401583dc801b00ec00681a9005601c46cc800b0c2a03fc8cf93fb023e3b747778f4d0566003c223846b08da063c65c82bb019249f2007c0610a9e041c1df85a507cd00360978f45014e018403880e500763664005861501fe07341f483e70576004c2d2809a8017002c09783d1038200346cc813100c201dc0968117024a039a006c19d01ae11c47e5400b807600340058ea31cee176408a400b801e003423484710052002c07781cd23723ea40688fca801700e48cf847108de496400581e7004500a6015800d0c6a434a011d0391f9643ec82d90fd1ffa00a48949056801f00347948f451b32176401d83e707d60234007947b248900360118f291b3200347a6803b007304a4019c469098100360198039001a00ec27880b280731b5c01d8d990c2a467c7778039094e0234a3e81e7007a3b7201cd19f1dde00cc79d8d990c2a07341f483e71d8e003c76e85a1095a0acc01e802b0342079c6a28cb92022029428840338066139c01c811f023900e601984e11b32032a019c6150076496477e8d99233e0ba477781e71dba023425f84b708ee3d342a78ecb20ae11d43f881bd1e95008e0118039006600ec174808d096e045e2348000806700cc273811e8073008c019811700723fda019c1170c2a04dc09c92590b7a4164238803b08de3f240d4919f21ea007c81b8eb30ffa1fcc019889701a208040608fa48273045c09b8e9702720234a3d4139839a3e9423880d11f9104de01d811d8352) (ReplayFast.packedGroup 4 0x740d440078056001c001805b0385001e0018049001a05fc0d4828702f2001c046855100b601441aa8b55016e2d6c5ba91810736027c3af91230c9a2c542618085165a19ec9da835911ce519c00c82ff164240bca55400d8006023402d80510092003425e8b3b1a0e0d8c1ed8015009d00360248cec800f000c024800d02fe06a40bc805b2302027c3af83c100360d5c0098007164e09c4573401b8006016c0288b74802705e40fe82090225003600180510092460400d81a919da027c3af801307820034683401b80b601240ed81750027016c0288b3d04122c22006c2090436541c6284007a3022c340bc8c5a800700ec00180010352008411e803b000600040d48175005600ec0018001035200845b8803316ea46049958005962a031419680170cf602b2001c02b007600848c080a1001a00540098125013e00dc3af8005005e070c011800316762cb45908035026620d45bb88e50106092a001c02b00be027c092802f0ebe001c8c080a1015205e46318c9506b6000c04183d70082341c227801e800700ac662829f06b602a42b18159000e34240fb87a729b219fc0128581105e23cc0e786470c9607d43f4837502be036407a80ed0dd600e4080939f0006126436d401380424842006c03b004200540f4802b23020284908802b0062)) (q (ReplayFast.packedGroup 2 0xc3be8007001656346b7400b800e0044005800d02ea0012005c0030efa002a006c0072302004499580eb018a05d400b400780061df404680730052009a002c02b16e1000e8c080030092001c00081a900b608f400680030092001c00081a900b601440ba932b000a2dd2006c02b000e000c02d80490002) (q (ReplayFast.packedGroup 1 0x1df40038009002a00c4039805b2302014401d80cf242205d49958005018a11cc06180168013002c00780088017000c3be80df001300240f440078076) (ReplayFast.packedGroup 0 0x9000e000c3be8015006201cc028800500021dcc09540058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32143 : (runProg 6 (evenMask 217) (s32143,get4 s32143 0) p32143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h74 h79 h80 h84 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s32143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z7291 u74 74),(R u1 Z3 1)⟩,⟨Z1095,Z4595,Z1095,Z1095⟩,⟨Z1818,Z5424,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6248,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3738,Z7651,(R u8 Z160 8)⟩,⟨(R u8 Z1217 8),Z4961,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5584 u60 60) u124 124),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2809,Z6565,Z2809,Z2809⟩⟩,⟨⟨Z512,Z4051,Z7840,Z512⟩,⟨Z1414,Z5098,Z1414,Z1414⟩,⟨Z2244,Z5745,Z2244,Z2244⟩,⟨Z2992,Z6817,Z2992,Z2992⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R (R Z4303 u60 60) u84 84) u124 124),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1557 29),(R Z5317 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z5956,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3267,Z6972,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,Z7500,(R u65 Z28 65)⟩,⟨Z1135,(R (R Z4663 u60 60) u124 124),Z1135,Z1135⟩,⟨(R u104 Z1850 104),Z5466,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2650 u60 60),Z6368,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z247,Z3795,Z7677,Z247⟩,⟨(R u93 Z1281 93),(R (R Z4988 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z5618,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2845,Z6652,Z2845,Z2845⟩⟩,⟨⟨Z558,Z4119,Z558,Z558⟩,⟨(R Z1460 u84 84),(R (R Z5124 u60 60) u124 124),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2277,Z5779,Z2277,Z2277⟩,⟨Z3043,Z6838,Z3043,Z3043⟩⟩,⟨⟨Z926,(R (R Z4359 u60 60) u124 124),Z926,Z926⟩,⟨Z1624,(R Z5345 u84 84),Z1624,Z1624⟩,⟨(R u113 Z2506 113),Z6024,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3306,Z7008,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,Z7566,(R u1 Z45 1)⟩,⟨Z1171,(R (R Z4709 u60 60) u124 124),Z1171,Z1171⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5501,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2720 113),Z6440,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3830,Z7734,(R Z297 u72 72)⟩,⟨(R Z1354 u74 74),Z5036,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2179,Z5654,Z2179,Z2179⟩,⟨Z2877,Z6712,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z582 16),Z4163,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1488 93),Z5148,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),Z5809,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,Z6867,Z3158,Z3158⟩⟩,⟨⟨(R Z984 u84 84),Z4427,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5369 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6093,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,Z7138,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,Z7630,(R u1 Z102 1)⟩,⟨Z1198,Z4907,Z1198,Z1198⟩,⟨(R u104 Z1966 104),Z5538,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2771,Z6500,Z2771,Z2771⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3868,Z7780,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1385,(R Z5075 u84 84),Z1385,Z1385⟩,⟨Z2217,Z5712,Z2217,Z2217⟩,⟨(R u113 Z2928 113),Z6772,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z718 u74 74) u77 77) u80 80),(R Z4258 u84 84),(R (R (R Z718 u74 74) u77 77) u80 80),(R (R (R Z718 u74 74) u77 77) u80 80)⟩,⟨(R u29 Z1509 29),Z5179,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,(R Z6910 u74 74),Z3209,Z3209⟩⟩,⟨⟨Z1002,(R (R Z4542 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1753,(R Z5399 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2555 113),(R Z6172 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3424,(R Z7238 u74 74),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,Z7342,(R u1 Z15 1)⟩,⟨Z1111,(R (R Z4610 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1826,Z5432,Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z6268,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z182,Z3759,Z7657,Z182⟩,⟨Z1223,Z4965,Z1223,Z1223⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5595 u60 60) u124 124),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u103 Z2821 103),Z6584,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u79 Z539 79),Z4079,Z7846,(R u79 Z539 79)⟩,⟨Z1419,Z5104,Z1419,Z1419⟩,⟨Z2251,(R (R Z5751 u60 60) u124 124),Z2251,Z2251⟩,⟨(R Z2996 u124 124),Z6822,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4309 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5323 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2456 u40 40),Z5976,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3274,Z6978,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7507,(R u65 Z32 65)⟩,⟨Z1143,Z4675,Z1143,Z1143⟩,⟨Z1854,Z5474,Z1854,Z1854⟩,⟨(R Z2654 u60 60),Z6388,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u8 Z262 8),Z3811,Z7685,(R u8 Z262 8)⟩,⟨Z1307,Z5003,Z1307,Z1307⟩,⟨Z2150,Z5623,Z2150,Z2150⟩,⟨Z2853,Z6668,Z2853,Z2853⟩⟩,⟨⟨Z567,Z4132,Z567,Z567⟩,⟨(R (R Z1464 u84 84) u124 124),Z5131,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2286,(R (R Z5783 u60 60) u124 124),Z2286,Z2286⟩,⟨(R Z3048 u124 124),Z6843,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4366,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1639,(R Z5352 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2510 113),Z6048,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3313 u124 124),Z7022,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,Z7573,(R u65 Z67 65)⟩,⟨Z1177,Z4714,Z1177,Z1177⟩,⟨Z1924,(R (R Z5507 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2742,Z6456,Z2742,Z2742⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3847,Z7740,(R u103 (R u79 Z341 79) 103)⟩,⟨(R Z1358 u74 74),Z5045,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2186 u74 74),Z5667,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2881,Z6741,Z2881,Z2881⟩⟩,⟨⟨Z599,Z4172,Z599,Z599⟩,⟨(R u93 Z1493 93),Z5155,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3179,Z6873,Z3179,Z3179⟩⟩,⟨⟨Z990,(R (R Z4460 u60 60) u124 124),Z990,Z990⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z6108,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,Z7153,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,Z7636,(R u65 Z116 65)⟩,⟨Z1202,Z4914,Z1202,Z1202⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5548 u60 60) u124 124),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2776,Z6520,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),Z3876,Z7786,(R u65 Z447 65)⟩,⟨Z1391,(R Z5081 u84 84),Z1391,Z1391⟩,⟨Z2225,Z5719,Z2225,Z2225⟩,⟨Z2942,Z6795,Z2942,Z2942⟩⟩,⟨⟨(R u79 Z767 79),(R Z4273 u84 84),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1529 93),Z5183,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3229,Z6948,Z3229,Z3229⟩⟩,⟨⟨Z1006,Z4550,Z1006,Z1006⟩,⟨Z1760,(R Z5408 u84 84),Z1760,Z1760⟩,⟨Z2575,(R Z6192 u74 74),Z2575,Z2575⟩,⟨Z3452,(R Z7245 u74 74),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z7390,(R u65 Z20 65)⟩,⟨Z1122,Z4615,Z1122,Z1122⟩,⟨Z1833,(R (R Z5440 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6284,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3763,Z7668,(R Z191 u84 84)⟩,⟨Z1242,Z4972,Z1242,Z1242⟩,⟨(R u104 Z2073 104),Z5603,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u103 Z2830 103),Z6596,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u79 Z545 79),Z4087,Z7851,(R u79 Z545 79)⟩,⟨Z1430,Z5110,Z1430,Z1430⟩,⟨Z2260,Z5760,Z2260,Z2260⟩,⟨Z3011,Z6826,Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4327,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5329 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z5992,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3284,Z6987,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7525,(R u1 Z37 1)⟩,⟨Z1147,Z4694,Z1147,Z1147⟩,⟨Z1858,Z5489,Z1858,Z1858⟩,⟨(R Z2677 u84 84),Z6404,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z283,Z3818,Z7698,Z283⟩,⟨Z1323,Z5010,Z1323,Z1323⟩,⟨Z2157,(R (R Z5640 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2867,Z6680,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z572 16),Z4142,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1471 29),Z5137,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2293 u124 124),(R (R Z5787 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3105,Z6850,Z3105,Z3105⟩⟩,⟨⟨Z953,Z4386,Z953,Z953⟩,⟨Z1647,(R Z5359 u84 84),Z1647,Z1647⟩,⟨(R u113 Z2514 113),Z6064,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3317,Z7030,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7582,Z88⟩,⟨Z1182,(R (R Z4723 u60 60) u124 124),Z1182,Z1182⟩,⟨(R Z1947 u40 40),Z5521,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2750,Z6473,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z354 8),Z3852,Z7753,(R u8 Z354 8)⟩,⟨Z1369,Z5050,Z1369,Z1369⟩,⟨Z2197,Z5697,Z2197,Z2197⟩,⟨(R u104 Z2885 104),(R Z6751 u74 74),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R Z4178 u60 60) u124 124),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u29 Z1501 29),Z5160,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z5843,Z2329,Z2329⟩,⟨Z3183,Z6877,Z3183,Z3183⟩⟩,⟨⟨Z994,(R (R Z4504 u60 60) u124 124),Z994,Z994⟩,⟨Z1712,(R Z5378 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6136,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,(R Z7183 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,Z7640,(R u65 Z126 65)⟩,⟨Z1206,Z4919,Z1206,Z1206⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5570,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2782,Z6536,Z2782,Z2782⟩⟩,⟨⟨Z472,Z3881,Z7821,Z472⟩,⟨Z1402,(R Z5086 u84 84),Z1402,Z1402⟩,⟨Z2235,Z5724,Z2235,Z2235⟩,⟨(R Z2969 u60 60),Z6803,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R Z4280 u84 84),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1533 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3235,Z6959,Z3235,Z3235⟩⟩,⟨⟨Z1042,Z4566,Z1042,Z1042⟩,⟨Z1765,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R Z6208 u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3488,(R Z7260 u74 74),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z7495,(R u65 Z24 65)⟩,⟨Z1128,Z4649,Z1128,Z1128⟩,⟨(R Z1844 u40 40),Z5459,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2640,Z6352,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z221 65),Z3773,Z7673,(R u65 Z221 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4977,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u45 Z2095 45),Z5607,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2840,Z6640,Z2840,Z2840⟩⟩,⟨⟨(R u79 Z551 79),Z4107,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1440,Z5116,Z1440,Z1440⟩,⟨Z2270,(R (R Z5771 u60 60) u124 124),Z2270,Z2270⟩,⟨(R Z3023 u60 60),Z6832,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z894,Z4343,Z894,Z894⟩,⟨(R u93 Z1594 93),(R Z5338 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),Z6012,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3298,Z6994,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7552,(R u1 Z41 1)⟩,⟨Z1158,(R (R Z4700 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u104 Z1862 104),Z5494,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2682 49),Z6424,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,Z3825,Z7725,Z293⟩,⟨Z1335,Z5022,Z1335,Z1335⟩,⟨Z2165,(R (R Z5647 u60 60) u124 124),Z2165,Z2165⟩,⟨(R u104 Z2872 104),Z6696,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u16 Z578 16),Z4152,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1483 29),Z5143,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),Z5801,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6863,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z960,(R (R Z4411 u60 60) u124 124),Z960,Z960⟩,⟨(R Z1655 u80 80),(R Z5363 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),Z6084,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3323,Z7113,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,Z7613,(R u1 Z92 1)⟩,⟨Z1193,(R (R Z4728 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u104 Z1954 104),Z5532,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2760,Z6484,Z2760,Z2760⟩⟩,⟨⟨(R u8 Z359 8),Z3856,Z7761,(R u8 Z359 8)⟩,⟨Z1381,(R (R Z5054 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2211,Z5701,Z2211,Z2211⟩,⟨(R u49 Z2907 49),(R Z6757 u74 74),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4183,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5174,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3205,Z6896,Z3205,Z3205⟩⟩,⟨⟨Z998,Z4527,Z998,Z998⟩,⟨Z1735,(R Z5385 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z6156,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,(R Z7231 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3732,Z7645,(R u65 Z130 65)⟩,⟨(R u8 Z1211 8),(R Z4945 u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u103 Z2019 103),(R (R Z5578 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2786,Z6556,Z2786,Z2786⟩⟩,⟨⟨Z480,Z3885,Z7831,Z480⟩,⟨Z1409,Z5093,Z1409,Z1409⟩,⟨(R Z2240 u111 111),(R (R Z5740 u60 60) u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2979,Z6811,Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4299 u84 84),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1552,Z5192,Z1552,Z1552⟩,⟨(R u109 Z2365 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3261 u111 111),Z6965,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4579 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1791 u39 39),(R (R (R Z5416 u60 60) u84 84) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),(R Z6224 u74 74),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3496,(R Z7275 u74 74),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z7320,(R u1 Z9 1)⟩,⟨Z1102,Z4603,Z1102,Z1102⟩,⟨Z1820,Z5426,Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z6252,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z161,Z3739,Z7653,Z161⟩,⟨(R u8 Z1218 8),Z4962,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5585 u60 60) u124 124),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R Z2810 u39 39),Z6568,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z533 u15 15),Z4052,Z7841,(R Z533 u15 15)⟩,⟨Z1415,(R (R Z5099 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2246,Z5746,Z2246,Z2246⟩,⟨(R Z2993 u124 124),Z6818,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1564 29),(R Z5318 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z5960,Z2435,Z2435⟩,⟨Z3268,Z6975,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,Z7501,(R u65 Z29 65)⟩,⟨Z1138,(R (R Z4664 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u104 Z1851 104),Z5468,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2651,Z6376,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z251 8),Z3797,Z7680,(R u8 Z251 8)⟩,⟨(R u93 Z1286 93),Z4989,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5620,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,Z6656,Z2847,Z2847⟩⟩,⟨⟨Z562,(R Z4126 u84 84),Z562,Z562⟩,⟨(R (R Z1461 u84 84) u124 124),Z5126,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2279,(R (R Z5780 u60 60) u124 124),Z2279,Z2279⟩,⟨Z3044,Z6839,Z3044,Z3044⟩⟩,⟨⟨Z927,(R (R Z4360 u60 60) u124 124),Z927,Z927⟩,⟨(R u16 Z1625 16),(R Z5347 u84 84),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2507 113),Z6028,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3310,Z7016,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,Z7567,(R u65 Z62 65)⟩,⟨Z1172,(R (R Z4710 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z5502,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6444,Z2731,Z2731⟩⟩,⟨⟨(R Z299 u72 72),Z3835,Z7735,(R Z299 u72 72)⟩,⟨Z1355,(R (R Z5039 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2183,Z5658,Z2183,Z2183⟩,⟨(R u104 Z2878 104),Z6718,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u16 Z583 16),Z4166,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1489 93),Z5150,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z5810,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3169,Z6868,Z3169,Z3169⟩⟩,⟨⟨(R Z985 u84 84),Z4444,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6095,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,Z7139,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3707,Z7632,(R u1 Z103 1)⟩,⟨Z1199,Z4909,Z1199,Z1199⟩,⟨Z1967,(R (R Z5539 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2773,Z6508,Z2773,Z2773⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3873,Z7781,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1386,(R Z5077 u84 84),Z1386,Z1386⟩,⟨Z2219,Z5713,Z2219,Z2219⟩,⟨(R u113 Z2933 113),Z6774,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z719 u74 74) u77 77) u80 80),(R Z4260 u84 84),(R (R (R Z719 u74 74) u77 77) u80 80),(R (R (R Z719 u74 74) u77 77) u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),(R (R Z5857 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,(R Z6912 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1003,(R (R Z4543 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1755,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z6180 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3427,(R Z7241 u74 74),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3533,Z7355,(R u1 Z16 1)⟩,⟨Z1114,(R (R Z4611 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1827,Z5434,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z6272,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3760,Z7658,(R (R Z188 u72 72) u84 84)⟩,⟨Z1229,Z4967,Z1229,Z1229⟩,⟨(R u104 Z2067 104),Z5599,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2822,Z6588,Z2822,Z2822⟩⟩,⟨⟨Z542,Z4080,Z7847,Z542⟩,⟨Z1424,Z5105,Z1424,Z1424⟩,⟨Z2253,Z5752,Z2253,Z2253⟩,⟨Z2997,Z6823,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4310 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u104 Z2472 104),Z5980,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3278,Z6979,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7509,(R u65 Z34 65)⟩,⟨Z1144,Z4680,Z1144,Z1144⟩,⟨(R u104 Z1855 104),Z5475,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2660,Z6392,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z263 8),Z3813,Z7686,(R u8 Z263 8)⟩,⟨Z1315,Z5007,Z1315,Z1315⟩,⟨Z2151,Z5634,Z2151,Z2151⟩,⟨Z2855,Z6672,Z2855,Z2855⟩⟩,⟨⟨Z568,Z4134,Z568,Z568⟩,⟨(R (R Z1465 u84 84) u124 124),Z5133,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2289 u124 124),Z5784,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3049 u124 124),Z6846,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4367,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1641,(R Z5353 u84 84),Z1641,Z1641⟩,⟨(R u113 Z2511 113),Z6052,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3314,Z7027,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,Z7575,(R u65 Z68 65)⟩,⟨Z1179,Z4716,Z1179,Z1179⟩,⟨Z1943,Z5514,Z1943,Z1943⟩,⟨Z2746,Z6460,Z2746,Z2746⟩⟩,⟨⟨(R u79 Z343 79),Z3848,Z7748,(R u79 Z343 79)⟩,⟨(R Z1359 u74 74),Z5047,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2187 u74 74),(R (R Z5669 u60 60) u124 124),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u104 Z2882 104),Z6743,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z600,Z4174,Z600,Z600⟩,⟨(R u93 Z1495 93),Z5156,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3180,Z6874,Z3180,Z3180⟩⟩,⟨⟨Z991,Z4467,Z991,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5375 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6120,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,Z7158,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z7637,(R u65 Z117 65)⟩,⟨Z1203,Z4916,Z1203,Z1203⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5552,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2777,Z6524,Z2777,Z2777⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3877,Z7789,(R (R Z455 u74 74) u77 77)⟩,⟨Z1394,(R Z5083 u84 84),Z1394,Z1394⟩,⟨Z2229,Z5720,Z2229,Z2229⟩,⟨Z2946,Z6799,Z2946,Z2946⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4275 u84 84),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3232,Z6956,Z3232,Z3232⟩⟩,⟨⟨Z1007,Z4551,Z1007,Z1007⟩,⟨Z1761,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2576 49),(R Z6193 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3455,(R Z7250 u74 74),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,Z7489,(R u65 Z21 65)⟩,⟨Z1124,Z4616,Z1124,Z1124⟩,⟨Z1834,Z5441,Z1834,Z1834⟩,⟨Z2626,Z6288,Z2626,Z2626⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3765,Z7669,(R (R Z192 u72 72) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4974,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5604,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u103 Z2832 103),Z6600,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z547,Z4095,Z7852,Z547⟩,⟨(R Z1436 u60 60),Z5111,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2266 u60 60),Z5768,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3012,Z6827,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4332,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5330 u84 84),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2490 49),Z5996,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3292,Z6989,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7533,(R u1 Z38 1)⟩,⟨Z1148,Z4696,Z1148,Z1148⟩,⟨Z1859,Z5490,Z1859,Z1859⟩,⟨(R (R Z2678 u84 84) u124 124),Z6408,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z290,Z3820,Z7699,Z290⟩,⟨Z1327,Z5011,Z1327,Z1327⟩,⟨Z2158,Z5643,Z2158,Z2158⟩,⟨Z2868,Z6684,Z2868,Z2868⟩⟩,⟨⟨Z573,Z4146,Z573,Z573⟩,⟨(R u29 Z1472 29),Z5138,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2294 u124 124),Z5798,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6851,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z954,Z4402,Z954,Z954⟩,⟨Z1650,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1650,Z1650⟩,⟨(R u113 Z2515 113),Z6068,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3318,Z7035,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3653,Z7583,(R u1 Z89 1)⟩,⟨Z1184,(R (R Z4724 u60 60) u124 124),Z1184,Z1184⟩,⟨(R Z1948 u40 40),Z5525,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2754,Z6475,Z2754,Z2754⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3853,Z7754,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1370,(R (R Z5051 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2198,Z5698,Z2198,Z2198⟩,⟨(R u104 Z2886 104),(R Z6752 u74 74),(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z4179 u60 60) u124 124),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u29 Z1502 29),Z5161,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,Z6880,Z3195,Z3195⟩⟩,⟨⟨Z995,Z4515,Z995,Z995⟩,⟨Z1723,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6144,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,(R Z7202 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,Z7641,(R u65 Z127 65)⟩,⟨(R u8 Z1207 8),Z4920,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5571,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2783,Z6544,Z2783,Z2783⟩⟩,⟨⟨Z475,Z3882,Z7822,Z475⟩,⟨Z1406,(R Z5087 u84 84),Z1406,Z1406⟩,⟨(R Z2236 u111 111),Z5733,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z2970 u60 60),Z6805,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4293 u84 84),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1534 93),Z5188,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3237,Z6961,Z3237,Z3237⟩⟩,⟨⟨(R u29 Z1044 29),Z4568,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1786 u39 39),(R Z5413 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6212 u74 74),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3489,(R Z7263 u74 74),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,Z7496,(R u65 Z25 65)⟩,⟨Z1132,Z4652,Z1132,Z1132⟩,⟨(R u104 Z1845 104),Z5460,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2644,Z6356,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z226 65),Z3774,Z7674,(R u65 Z226 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4978,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),Z5610,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z6641,Z2841,Z2841⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4111 u60 60) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1442,Z5118,Z1442,Z1442⟩,⟨Z2272,Z5772,Z2272,Z2272⟩,⟨Z3037,Z6833,Z3037,Z3037⟩⟩,⟨⟨Z905,Z4347,Z905,Z905⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5339 u84 84),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2496 49),Z6016,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3299,Z6995,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7556,(R u1 Z42 1)⟩,⟨Z1167,Z4703,Z1167,Z1167⟩,⟨(R u104 Z1863 104),(R (R Z5496 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2708 113),Z6428,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3826,Z7730,(R Z294 u72 72)⟩,⟨Z1344,Z5024,Z1344,Z1344⟩,⟨Z2170,Z5648,Z2170,Z2170⟩,⟨(R u104 Z2874 104),Z6700,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z579,Z4154,Z579,Z579⟩,⟨(R u93 Z1484 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6864,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z962,(R (R Z4412 u60 60) u124 124),Z962,Z962⟩,⟨(R Z1656 u80 80),(R Z5364 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2519 113),Z6088,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,Z7128,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,Z7618,(R u1 Z99 1)⟩,⟨Z1195,Z4732,Z1195,Z1195⟩,⟨(R u104 Z1962 104),Z5533,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2762,Z6488,Z2762,Z2762⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3857,Z7767,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1382,(R (R Z5055 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2212,(R (R Z5702 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2916,(R Z6758 u74 74),Z2916,Z2916⟩⟩,⟨⟨Z671,Z4186,Z671,Z671⟩,⟨(R u29 Z1506 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R (R Z5851 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3206,(R Z6905 u74 74),Z3206,Z3206⟩⟩,⟨⟨Z999,Z4534,Z999,Z999⟩,⟨Z1736,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z6160,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3418,(R Z7233 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z7646,Z141⟩,⟨Z1212,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1212,Z1212⟩,⟨(R u103 Z2022 103),Z5579,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,Z6557,Z2787,Z2787⟩⟩,⟨⟨Z481,Z3886,Z7833,Z481⟩,⟨Z1410,Z5095,Z1410,Z1410⟩,⟨(R Z2241 u111 111),Z5742,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2989,Z6812,Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4300 u84 84),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1553,(R Z5313 u84 84),Z1553,Z1553⟩,⟨Z2381,(R (R Z5872 u60 60) u124 124),Z2381,Z2381⟩,⟨(R Z3263 u111 111),Z6966,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4580 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1796 103),(R Z5417 u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),(R Z6228 u74 74),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3498,(R Z7276 u74 74),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3527,Z7332,(R u1 Z10 1)⟩,⟨Z1107,Z4606,Z1107,Z1107⟩,⟨Z1821,Z5427,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6256,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z165,Z3756,Z7654,Z165⟩,⟨(R u8 Z1220 8),(R (R Z4963 u60 60) u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5587,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2815,Z6576,Z2815,Z2815⟩⟩,⟨⟨(R Z534 u15 15),Z4063,Z7844,(R Z534 u15 15)⟩,⟨Z1416,Z5101,Z1416,Z1416⟩,⟨Z2247,(R (R Z5747 u60 60) u124 124),Z2247,Z2247⟩,⟨(R Z2994 u124 124),Z6819,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4305 u84 84),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1566 29),(R Z5320 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2442 16),(R Z5964 u74 74),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3272,Z6976,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,Z7505,(R u65 Z30 65)⟩,⟨Z1140,Z4667,Z1140,Z1140⟩,⟨Z1852,(R (R Z5470 u60 60) u124 124),Z1852,Z1852⟩,⟨(R Z2652 u60 60),Z6380,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z257,Z3799,Z7681,Z257⟩,⟨(R u93 Z1287 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z5621,Z2133,Z2133⟩,⟨Z2849,Z6660,Z2849,Z2849⟩⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,⟨(R Z1462 u124 124),Z5127,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2281,Z5781,Z2281,Z2281⟩,⟨(R Z3046 u124 124),Z6841,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4362,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1628,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1628,Z1628⟩,⟨(R u113 Z2508 113),Z6032,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3311 u124 124),Z7017,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7571,(R u65 Z64 65)⟩,⟨Z1173,(R (R Z4711 u60 60) u124 124),Z1173,Z1173⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5503 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6448,Z2734,Z2734⟩⟩,⟨⟨Z300,Z3842,Z7736,Z300⟩,⟨(R Z1356 u74 74),Z5040,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2184 u74 74),(R (R Z5660 u60 60) u124 124),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2879,Z6725,Z2879,Z2879⟩⟩,⟨⟨(R u16 Z584 16),Z4167,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1490 93),Z5151,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3175,Z6869,Z3175,Z3175⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4458 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5371 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6096,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3335,Z7144,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,Z7633,(R u1 Z104 1)⟩,⟨Z1200,Z4911,Z1200,Z1200⟩,⟨Z1969,Z5541,Z1969,Z1969⟩,⟨Z2774,Z6512,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z408 1),Z3874,Z7782,(R u1 Z408 1)⟩,⟨Z1388,(R Z5078 u84 84),Z1388,Z1388⟩,⟨Z2223,(R (R Z5714 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u113 Z2934 113),Z6793,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z720 u74 74) u77 77) u80 80),(R Z4266 u84 84),(R (R (R Z720 u74 74) u77 77) u80 80),(R (R (R Z720 u74 74) u77 77) u80 80)⟩,⟨(R u93 Z1527 93),Z5181,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z5859,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3216,Z6946,Z3216,Z3216⟩⟩,⟨⟨Z1004,(R (R Z4544 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1756,(R Z5401 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R Z6184 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3430,(R Z7242 u74 74),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z7363,(R u1 Z18 1)⟩,⟨Z1117,(R (R Z4612 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1828,Z5438,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6276,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3761,Z7659,(R Z189 u72 72)⟩,⟨Z1231,Z4968,Z1231,Z1231⟩,⟨(R u104 Z2068 104),Z5601,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u103 Z2823 103),Z6589,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 Z543 79),Z4083,Z7848,(R u79 Z543 79)⟩,⟨Z1425,Z5106,Z1425,Z1425⟩,⟨Z2255,Z5754,Z2255,Z2255⟩,⟨(R Z2998 u124 124),Z6824,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4312 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5325 u84 84),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u104 Z2475 104),Z5984,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3279,Z6980,Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z7511,Z35⟩,⟨Z1145,(R (R Z4683 u60 60) u124 124),Z1145,Z1145⟩,⟨(R u104 Z1856 104),Z5476,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2675 u124 124),Z6396,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z281,Z3814,Z7687,Z281⟩,⟨Z1321,Z5008,Z1321,Z1321⟩,⟨Z2152,(R (R Z5635 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2858,Z6676,Z2858,Z2858⟩⟩,⟨⟨Z569,Z4138,Z569,Z569⟩,⟨(R u29 Z1468 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2291 u124 124),Z5785,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3050 u124 124),Z6847,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z936,Z4378,Z936,Z936⟩,⟨Z1643,(R Z5357 u84 84),Z1643,Z1643⟩,⟨(R u113 Z2512 113),Z6056,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3315 u124 124),Z7028,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,Z7576,(R u65 Z71 65)⟩,⟨Z1180,Z4720,Z1180,Z1180⟩,⟨(R Z1945 u40 40),Z5516,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2748,Z6468,Z2748,Z2748⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3849,Z7749,(R u103 (R u79 Z344 79) 103)⟩,⟨Z1360,(R (R Z5048 u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2188 u74 74),Z5675,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u104 Z2883 104),(R Z6748 u74 74),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z601,Z4175,Z601,Z601⟩,⟨(R u93 Z1497 93),Z5158,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z5841,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3181,Z6875,Z3181,Z3181⟩⟩,⟨⟨Z992,Z4475,Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5376 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6124,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,Z7165,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,Z7638,(R u65 Z118 65)⟩,⟨(R u8 Z1204 8),Z4917,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5554,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2780,Z6528,Z2780,Z2780⟩⟩,⟨⟨Z465,Z3878,Z7794,Z465⟩,⟨Z1395,(R Z5084 u84 84),Z1395,Z1395⟩,⟨Z2230,(R (R Z5722 u60 60) u124 124),Z2230,Z2230⟩,⟨Z2952,Z6800,Z2952,Z2952⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R Z4276 u84 84),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1531 93),Z5185,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z5864,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3233,Z6957,Z3233,Z3233⟩⟩,⟨⟨Z1008,Z4556,Z1008,Z1008⟩,⟨Z1762,(R Z5410 u84 84),Z1762,Z1762⟩,⟨(R u49 Z2577 49),(R Z6196 u74 74),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3456,(R Z7252 u74 74),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7490,(R u65 Z22 65)⟩,⟨Z1125,Z4618,Z1125,Z1125⟩,⟨Z1838,Z5443,Z1838,Z1838⟩,⟨Z2628,Z6292,Z2628,Z2628⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3767,Z7671,(R (R Z193 u72 72) u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4975,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2083,(R (R Z5605 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u103 Z2833 103),Z6632,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z548,Z4103,Z548,Z548⟩,⟨(R Z1437 u60 60),(R (R Z5112 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2268 u60 60),Z5769,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3017,Z6828,Z3017,Z3017⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4334,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5335 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2491 49),Z6004,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3293,Z6991,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7546,(R u1 Z39 1)⟩,⟨Z1154,(R (R Z4698 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1860,(R (R Z5491 u60 60) u124 124),Z1860,Z1860⟩,⟨(R (R Z2679 u84 84) u124 124),Z6412,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z291,Z3821,Z7718,Z291⟩,⟨Z1329,Z5014,Z1329,Z1329⟩,⟨Z2159,(R (R Z5644 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u104 Z2869 104),Z6688,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u16 Z576 16),Z4147,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1473 29),Z5139,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),(R (R Z5799 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6854,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z958,Z4406,Z958,Z958⟩,⟨(R Z1653 u80 80),(R Z5361 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2516 113),Z6076,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3319,Z7036,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3654,Z7587,(R u1 Z90 1)⟩,⟨Z1186,(R (R Z4726 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z1950 u40 40),Z5527,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2757,Z6476,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z356 8),Z3854,Z7757,(R u8 Z356 8)⟩,⟨Z1375,Z5052,Z1375,Z1375⟩,⟨Z2199,(R (R Z5699 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2888,(R Z6753 u74 74),Z2888,Z2888⟩⟩,⟨⟨(R Z615 u74 74),(R (R Z4180 u60 60) u124 124),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u29 Z1503 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z5846,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3196,Z6881,Z3196,Z3196⟩⟩,⟨⟨Z996,Z4518,Z996,Z996⟩,⟨Z1733,(R Z5380 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2549 113),Z6148,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3412,(R Z7221 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,Z7642,(R u65 Z128 65)⟩,⟨(R u8 Z1209 8),(R Z4939 u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2015 103),(R (R Z5574 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2784,Z6548,Z2784,Z2784⟩⟩,⟨⟨Z476,Z3883,Z7823,Z476⟩,⟨Z1407,Z5089,Z1407,Z1407⟩,⟨(R Z2237 u111 111),(R (R Z5735 u60 60) u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z2972 u60 60),Z6806,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4297 u84 84),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1535 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z5868,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,Z6962,Z3242,Z3242⟩⟩,⟨⟨(R u29 Z1056 29),Z4576,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1788 u39 39),(R Z5414 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6216 u74 74),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3493,(R Z7272 u74 74),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z7498,(R u65 Z26 65)⟩,⟨Z1133,Z4659,Z1133,Z1133⟩,⟨Z1848,(R (R Z5461 u60 60) u124 124),Z1848,Z1848⟩,⟨Z2647,Z6360,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3793,Z7675,(R u65 Z232 65)⟩,⟨Z1254,Z4981,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z5612,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2842,Z6644,Z2842,Z2842⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4112 u60 60) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1445,Z5120,Z1445,Z1445⟩,⟨Z2273,Z5775,Z2273,Z2273⟩,⟨Z3038,Z6834,Z3038,Z3038⟩⟩,⟨⟨Z906,Z4356,Z906,Z906⟩,⟨Z1606,(R Z5342 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2502 49),Z6017,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3300,Z7002,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z7559,(R u1 Z43 1)⟩,⟨Z1169,Z4704,Z1169,Z1169⟩,⟨Z1864,Z5499,Z1864,Z1864⟩,⟨(R u113 Z2713 113),Z6432,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3827,Z7731,(R Z295 u72 72)⟩,⟨Z1346,(R (R Z5026 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2174,(R (R Z5650 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2875,Z6704,Z2875,Z2875⟩⟩,⟨⟨Z580,Z4155,Z580,Z580⟩,⟨(R u93 Z1485 93),Z5146,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),Z5807,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6865,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,Z4414,Z980,Z980⟩,⟨(R Z1657 u80 80),(R Z5366 u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2521 113),Z6089,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3326,Z7130,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,Z7622,(R u1 Z100 1)⟩,⟨Z1196,(R Z4905 u84 84),Z1196,Z1196⟩,⟨(R u104 Z1963 104),Z5535,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2764,Z6492,Z2764,Z2764⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3861,Z7776,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1383,Z5056,Z1383,Z1383⟩,⟨Z2213,(R (R Z5705 u60 60) u124 124),Z2213,Z2213⟩,⟨(R u113 Z2921 113),(R Z6759 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4187,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1507 29),Z5176,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z5852,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3207,(R Z6907 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z1000,Z4538,Z1000,Z1000⟩,⟨Z1737,(R Z5388 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z6164,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3420,(R Z7235 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3735,Z7647,(R u8 Z158 8)⟩,⟨(R u8 Z1213 8),Z4952,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5580,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2789,Z6560,Z2789,Z2789⟩⟩,⟨⟨Z483,Z3958,Z7834,Z483⟩,⟨Z1411,Z5096,Z1411,Z1411⟩,⟨Z2242,Z5743,Z2242,Z2242⟩,⟨Z2990,Z6813,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4301 u60 60) u84 84) u124 124),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1554 29),(R Z5314 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z5874,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3264,Z6969,Z3264,Z3264⟩⟩,⟨⟨(R u93 Z1082 93),Z4584,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),Z5420,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),(R Z6232 u74 74),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3500,(R Z7278 u74 74),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3528,Z7341,(R u1 Z11 1)⟩,⟨Z1108,Z4608,Z1108,Z1108⟩,⟨Z1822,(R (R Z5428 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6260,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z176,Z3758,Z7655,Z176⟩,⟨(R u8 Z1221 8),Z4964,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5593,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u103 Z2819 103),Z6580,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z536,Z4071,Z7845,Z536⟩,⟨Z1418,Z5103,Z1418,Z1418⟩,⟨Z2249,(R (R Z5750 u60 60) u124 124),Z2249,Z2249⟩,⟨(R Z2995 u124 124),Z6820,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 (R Z800 u15 15) 16),(R Z4308 u84 84),(R u16 (R Z800 u15 15) 16),(R u16 (R Z800 u15 15) 16)⟩,⟨(R u29 Z1568 29),(R Z5322 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2454 16),Z5968,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3273,Z6977,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7506,(R u65 Z31 65)⟩,⟨Z1142,Z4668,Z1142,Z1142⟩,⟨Z1853,Z5472,Z1853,Z1853⟩,⟨(R Z2653 u60 60),Z6384,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u8 Z261 8),Z3800,Z7684,(R u8 Z261 8)⟩,⟨Z1304,Z5002,Z1304,Z1304⟩,⟨Z2136,(R (R Z5622 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2851,Z6664,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z566 16),Z4131,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5129,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2283,Z5782,Z2283,Z2283⟩,⟨(R Z3047 u124 124),Z6842,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4364,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1637,(R Z5350 u84 84),Z1637,Z1637⟩,⟨(R u113 Z2509 113),(R Z6036 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3312 u124 124),Z7020,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z7572,(R u65 Z65 65)⟩,⟨Z1175,(R (R Z4712 u60 60) u124 124),Z1175,Z1175⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5506 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2737,Z6452,Z2737,Z2737⟩⟩,⟨⟨(R u79 Z340 79),Z3843,Z7739,(R u79 Z340 79)⟩,⟨(R Z1357 u74 74),(R (R Z5044 u60 60) u124 124),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2185 u74 74),Z5661,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u104 Z2880 104),Z6726,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z585,Z4170,Z585,Z585⟩,⟨(R u93 Z1492 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3176,Z6872,Z3176,Z3176⟩⟩,⟨⟨Z988,(R (R Z4459 u60 60) u124 124),Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5372 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6100,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,Z7152,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,Z7634,(R u65 Z115 65)⟩,⟨Z1201,Z4912,Z1201,Z1201⟩,⟨Z1975,Z5544,Z1975,Z1975⟩,⟨Z2775,Z6516,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7785,(R u65 Z446 65)⟩,⟨Z1389,(R Z5079 u84 84),Z1389,Z1389⟩,⟨Z2224,Z5718,Z2224,Z2224⟩,⟨(R u113 Z2939 113),Z6794,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4272 u84 84),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1528 93),Z5182,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3228,Z6947,Z3228,Z3228⟩⟩,⟨⟨Z1005,Z4547,Z1005,Z1005⟩,⟨Z1759,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2558 113),(R Z6188 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3451,(R Z7243 u74 74),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,Z7377,(R u65 Z19 65)⟩,⟨Z1119,Z4614,Z1119,Z1119⟩,⟨Z1832,Z5439,Z1832,Z1832⟩,⟨(R u113 Z2616 113),Z6280,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3762,Z7667,(R (R Z190 u72 72) u84 84)⟩,⟨Z1236,Z4969,Z1236,Z1236⟩,⟨(R u104 Z2070 104),Z5602,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u103 Z2827 103),Z6592,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u79 Z544 79),Z4084,Z7849,(R u79 Z544 79)⟩,⟨Z1427,Z5108,Z1427,Z1427⟩,⟨Z2257,(R (R Z5758 u60 60) u124 124),Z2257,Z2257⟩,⟨Z2999,Z6825,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4326,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5328 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u104 Z2478 104),Z5988,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3280,Z6986,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7516,(R u1 Z36 1)⟩,⟨Z1146,(R (R Z4684 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u104 Z1857 104),(R (R Z5478 u60 60) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6400,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z282,Z3816,Z7688,Z282⟩,⟨Z1322,(R (R Z5009 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2156,Z5637,Z2156,Z2156⟩,⟨(R Z2864 u40 40),Z6677,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u16 Z570 16),Z4139,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1470 29),Z5136,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2292 u124 124),(R (R Z5786 u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3051,Z6849,Z3051,Z3051⟩⟩,⟨⟨Z941,Z4384,Z941,Z941⟩,⟨Z1645,(R Z5358 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2513 113),Z6060,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3316 u124 124),Z7029,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3649,Z7577,(R Z87 u74 74)⟩,⟨Z1181,(R (R Z4722 u60 60) u124 124),Z1181,Z1181⟩,⟨(R Z1946 u40 40),(R (R Z5518 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2749,Z6472,Z2749,Z2749⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3850,Z7752,(R u103 (R u79 Z346 79) 103)⟩,⟨Z1368,Z5049,Z1368,Z1368⟩,⟨Z2189,(R (R Z5677 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2884,(R Z6750 u74 74),Z2884,Z2884⟩⟩,⟨⟨Z611,Z4176,Z611,Z611⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5159,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5842,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3182,Z6876,Z3182,Z3182⟩⟩,⟨⟨Z993,(R (R Z4503 u60 60) u124 124),Z993,Z993⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5377 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6132,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3355,(R Z7181 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,Z7639,(R u65 Z125 65)⟩,⟨Z1205,(R (R Z4918 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5569 u60 60) u124 124),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2781,Z6532,Z2781,Z2781⟩⟩,⟨⟨Z471,Z3880,Z7818,Z471⟩,⟨Z1396,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1396,Z1396⟩,⟨Z2231,Z5723,Z2231,Z2231⟩,⟨Z2965,Z6801,Z2965,Z2965⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z4278 u84 84),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1532 93),Z5186,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z5865,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3234,Z6958,Z3234,Z3234⟩⟩,⟨⟨Z1009,Z4564,Z1009,Z1009⟩,⟨Z1763,(R Z5411 u84 84),Z1763,Z1763⟩,⟨(R u49 Z2578 49),(R Z6200 u74 74),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3473,(R Z7258 u74 74),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7494,(R u65 Z23 65)⟩,⟨Z1127,Z4619,Z1127,Z1127⟩,⟨(R Z1840 u40 40),Z5449,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2638,Z6349,Z2638,Z2638⟩⟩,⟨⟨(R u1 Z195 1),Z3769,Z7672,(R u1 Z195 1)⟩,⟨(R Z1251 u72 72),(R (R Z4976 u60 60) u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2084 45),Z5606,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,Z6636,Z2835,Z2835⟩⟩,⟨⟨(R u79 Z550 79),Z4104,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1439 u60 60),Z5113,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2269,Z5770,Z2269,Z2269⟩,⟨Z3018,Z6829,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4336,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2492 49),Z6008,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3294,Z6992,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7547,(R u1 Z40 1)⟩,⟨Z1155,(R (R Z4699 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u104 Z1861 104),Z5493,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6416,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z292,Z3823,Z7722,Z292⟩,⟨Z1330,(R (R Z5018 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2164,Z5646,Z2164,Z2164⟩,⟨Z2871,Z6692,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z577 16),Z4151,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1474 29),Z5141,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z5800,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6855,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z959,(R (R Z4410 u60 60) u124 124),Z959,Z959⟩,⟨Z1654,(R Z5362 u84 84),Z1654,Z1654⟩,⟨(R u113 Z2517 113),Z6080,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,Z7111,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,Z7612,(R u1 Z91 1)⟩,⟨Z1190,(R (R Z4727 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u104 Z1951 104),(R (R Z5529 u60 60) u124 124),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2758,Z6480,Z2758,Z2758⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3855,Z7758,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1380,Z5053,Z1380,Z1380⟩,⟨Z2209,Z5700,Z2209,Z2209⟩,⟨(R u49 Z2895 49),(R Z6755 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4182,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u29 Z1504 29),Z5172,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3197,Z6882,Z3197,Z3197⟩⟩,⟨⟨Z997,Z4519,Z997,Z997⟩,⟨Z1734,(R Z5381 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2550 113),Z6152,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3413,(R Z7227 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3730,Z7643,(R u65 Z129 65)⟩,⟨Z1210,(R Z4942 u84 84),Z1210,Z1210⟩,⟨(R u103 Z2016 103),Z5577,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2785,Z6552,Z2785,Z2785⟩⟩,⟨⟨Z478,Z3884,Z7825,Z478⟩,⟨Z1408,Z5090,Z1408,Z1408⟩,⟨(R Z2238 u111 111),Z5739,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2978,Z6807,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z790 16),(R Z4298 u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1536 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3260 u111 111),Z6964,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4578 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R Z6220 u74 74),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3495,(R Z7273 u74 74),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,Z7499,(R u65 Z27 65)⟩,⟨Z1134,(R (R Z4662 u60 60) u124 124),Z1134,Z1134⟩,⟨(R u104 Z1849 104),Z5463,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2649 u60 60),Z6364,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z244 u77 77),Z3794,Z7676,(R Z244 u77 77)⟩,⟨(R u29 Z1255 29),Z4986,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,Z6648,Z2844,Z2844⟩⟩,⟨⟨(R u79 Z557 79),Z4115,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1451,Z5122,Z1451,Z1451⟩,⟨Z2275,(R (R Z5776 u60 60) u124 124),Z2275,Z2275⟩,⟨Z3042,Z6836,Z3042,Z3042⟩⟩,⟨⟨Z907,(R (R Z4358 u60 60) u124 124),Z907,Z907⟩,⟨(R u16 Z1623 16),(R Z5343 u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2505 49),Z6020,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3305,Z7003,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7564,(R u1 Z44 1)⟩,⟨Z1170,Z4708,Z1170,Z1170⟩,⟨Z1868,(R (R Z5500 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u113 Z2714 113),Z6436,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3829,Z7732,(R Z296 u72 72)⟩,⟨Z1348,Z5027,Z1348,Z1348⟩,⟨Z2176,(R (R Z5651 u60 60) u124 124),Z2176,Z2176⟩,⟨(R u104 Z2876 104),Z6708,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z581,Z4156,Z581,Z581⟩,⟨(R u93 Z1486 93),Z5147,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2308 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6866,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z983 u84 84),Z4418,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1658 u80 80),(R Z5368 u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2522,Z6092,Z2522,Z2522⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z7625,(R u1 Z101 1)⟩,⟨Z1197,Z4906,Z1197,Z1197⟩,⟨(R u104 Z1965 104),Z5537,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2768,Z6496,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z365 8),Z3866,Z7777,(R u8 Z365 8)⟩,⟨Z1384,(R Z5073 u84 84),Z1384,Z1384⟩,⟨Z2215,(R (R Z5706 u60 60) u124 124),Z2215,Z2215⟩,⟨(R u113 Z2927 113),Z6769,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z696,(R Z4254 u84 84),Z696,Z696⟩,⟨(R u29 Z1508 29),Z5177,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z5853,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3208,(R Z6908 u74 74),Z3208,Z3208⟩⟩,⟨⟨Z1001,Z4539,Z1001,Z1001⟩,⟨Z1749,(R Z5398 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z6168,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3422,(R Z7237 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3737,Z7649,(R u8 Z159 8)⟩,⟨(R u8 Z1215 8),Z4955,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5581 u60 60) u124 124),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2796,Z6564,Z2796,Z2796⟩⟩,⟨⟨Z485,Z4050,Z7835,Z485⟩,⟨Z1413,Z5097,Z1413,Z1413⟩,⟨Z2243,(R (R Z5744 u60 60) u124 124),Z2243,Z2243⟩,⟨Z2991,Z6815,Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1555 29),(R Z5316 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z5930,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3266,Z6971,Z3266,Z3266⟩⟩,⟨⟨Z1091,Z4588,Z1091,Z1091⟩,⟨Z1815,Z5421,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6244,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3503,(R Z7285 u74 74),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32143 ok32143)

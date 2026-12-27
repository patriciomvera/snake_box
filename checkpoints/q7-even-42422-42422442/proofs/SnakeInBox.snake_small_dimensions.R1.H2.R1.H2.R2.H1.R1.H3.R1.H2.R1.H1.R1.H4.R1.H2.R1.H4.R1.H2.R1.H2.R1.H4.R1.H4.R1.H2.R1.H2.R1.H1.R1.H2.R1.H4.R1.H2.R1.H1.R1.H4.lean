import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s27950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955829489692) (lf 108857020432416) (lf 57349)) (node (lf 417827) (lf 123155771932700) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 891797948303196180) (lf 1630279) (lf 1630279)) (node (lf 130307900154029) (lf 666609712812425228) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268778631) (lf 819754099167117364) (lf 1107975676206120996) (lf 10268778631)) (node (lf 90673421238059478307651620) (lf 918839888643194924) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16309199059) (lf 972868789379727398) (lf 16309199059) (lf 16309199059)) (node (lf 135805928259798) (lf 8707601871202370748430) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 83418980840616371656237060) (lf 138552827994198) (lf 8560181064089500958776) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 131953609785398) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 1130534361642156102) (lf 14564384921) (lf 14564384921)) (node (lf 3359007) (lf 81369229557780) (lf 3359007) (lf 3359007))) (node (node (lf 18143619751945) (lf 123158188458008) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564843) (lf 1130512367248523272) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 891787497707929608) (lf 1892547) (lf 1892547)) (node (lf 3424597) (lf 8781478923887937257494) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 138549405122588) (lf 1108019656671526944) (lf 1597579)) (node (lf 3691372583) (lf 1135001674700914718) (lf 3691372583) (lf 3691372583)) (node (lf 14564237449) (lf 972862741730230294) (lf 14564237449) (lf 14564237449)) (node (lf 9298240007367613317292) (lf 738667310071709708) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11610988683) (lf 131953610481718) (lf 1044926379994775590) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 123158188638254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726246480931749908) (lf 10402529328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958521) (lf 9076842997451894620174) (lf 958521) (lf 958521))) (node (node (lf 7822122132367603810436) (lf 1080949682676662296) (lf 8707755023276515573828) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 16107700302) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056415) (lf 1130537661385048152) (lf 2056415) (lf 2056415)) (node (lf 3506477) (lf 972858889278717972) (lf 3506477) (lf 3506477))) (node (node (lf 101715094462601) (lf 1008923974476415000) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 85221546655756) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 8781388844198808289288) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 9076861016248450646038) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 123158389833758) (lf 972867685371478052) (lf 13221568645)) (node (lf 3288653833) (lf 1008906382692761630) (lf 3288653833) (lf 3288653833)) (node (lf 59928820162573) (lf 10402529312) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507124990184) (lf 8560117989505461846028) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9961593105864873598982) (lf 16913006659) (lf 9076861025044543668262) (lf 9961593105864873598982)) (node (lf 131403384938639) (lf 1135024765519183918) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 101165472284728) (lf 65426915254343) (lf 65426915254343)) (node (lf 1139548160517701820) (lf 9002686729286012026900) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 87421443301523) (lf 774702704026288152) (lf 9076861042636729712710) (lf 87421443301523)) (node (lf 1515577) (lf 1080981572004003916) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 1108016358136594459) (lf 14832804045) (lf 14832804045)) (node (lf 3506487) (lf 1044917583901622294) (lf 3506487) (lf 3506487))) (node (node (lf 1286173) (lf 7822194192156302082076) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 1130533258238197772) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 74772159791112) (lf 7986798663) (lf 7986798663)) (node (lf 3359103) (lf 891803990382395424) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4765048839) (lf 123158389948460) (lf 882795692287361060) (lf 4765048839)) (node (lf 1400875) (lf 123155906150430) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 1130512369127571492) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104664330421) (lf 8559964868217642598414) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1204243) (lf 16913031246) (lf 1071965570347876400) (lf 1204243)) (node (lf 8929043885775664726162) (lf 1008922876843819060) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 1130522266879852612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 6789140490831622602772) (lf 3211535) (lf 3211535))) (node (node (lf 6715326495144419672198) (lf 7896017195049270280216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897460) (lf 1135024768069320788) (lf 105565532897460) (lf 105565532897460)) (node (lf 123160269340830) (lf 9002677715489687502856) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227975) (lf 747680006884605974) (lf 3227975) (lf 3227975))) (node (node (lf 86441664369572614550798358) (lf 1080963976596471836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 1044920335231418382) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 8707745983091911983112) (lf 7449976939) (lf 7449976939)) (node (lf 918841536568459288) (lf 882806686598234144) (lf 918841536568459288) (lf 918841536568459288))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105563585798172) (lf 1107994367903711264) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1008922875233206300) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 1130531059751780372) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091597) (lf 747674506507845644) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1253513) (lf 123157382455348) (lf 9002983975657512042532) (lf 1253513)) (node (lf 90673421238059478307602444) (lf 123156845674540) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8929188018558074372242) (lf 1062940781927301158) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135805122822326) (lf 8560036925811680657422) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 99516339626131) (lf 16913268899) (lf 1044936275599687736) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 1080981570527608886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272217) (lf 127553751547984) (lf 15101272217) (lf 15101272217)) (node (lf 3522847) (lf 1098959680723877908) (lf 3522847) (lf 3522847))) (node (node (lf 48929945329673) (lf 7896125281440327368728) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466523) (lf 1044920334828765192) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 1062924286098145288) (lf 1925283) (lf 1925283)) (node (lf 3424599) (lf 9076680872263355498518) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 810737553727979550) (lf 7305658340891777351716) (lf 1089541)) (node (lf 127005338427527) (lf 1008901984646184990) (lf 127005338427527) (lf 127005338427527)) (node (lf 118760544960648) (lf 1071941933532561430) (lf 118760544960648) (lf 118760544960648)) (node (lf 7449731119) (lf 8781388846397831544844) (lf 7449731119) (lf 7449731119))) (node (node (lf 11610988677) (lf 13087801422) (lf 7305739406784581795878) (lf 11610988677)) (node (lf 61026184060967) (lf 7896125293534955274286) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771141) (lf 127553751547952) (lf 134704738771141) (lf 134704738771141)) (node (lf 860249) (lf 675621310113693716) (lf 860249) (lf 860249))) (node (node (lf 7822230220957885309060) (lf 6641539518842936737816) (lf 1098986069003206724) (lf 7822230220957885309060)) (node (lf 135802505339063) (lf 138552693751892) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728667) (lf 1130533264412213352) (lf 1728667) (lf 1728667)) (node (lf 3506479) (lf 9003056024455457079316) (lf 3506479) (lf 3506479))) (node (node (lf 119309428007061) (lf 138553498730520) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091061) (lf 85221546786828) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 6789149491433807593480) (lf 16443613413) (lf 16443613413)) (node (lf 3195245) (lf 828752495148040224) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074183301) (lf 138549068849182) (lf 1098968476816900132) (lf 11074183301)) (node (lf 7046750217) (lf 105563720106014) (lf 7046750217) (lf 7046750217)) (node (lf 100344827939107644646129676) (lf 138004279394336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986913395) (lf 9002893890470824935436) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 954875284275494988) (lf 101160438923312) (lf 11745222791)) (node (lf 1071952929991475342) (lf 864791196093300788) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151174) (lf 1130531062167699512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 828743699054985236) (lf 3187075) (lf 3187075))) (node (node (lf 100615985504407) (lf 1080958478769815576) (lf 1071984262045827152) (lf 100615985504407)) (node (lf 3825655833) (lf 138554572898380) (lf 3825655833) (lf 3825655833)) (node (lf 14832738461) (lf 639585917098639368) (lf 14832738461) (lf 14832738461)) (node (lf 3473723) (lf 6125057705276382412822) (lf 3473723) (lf 3473723))) (node (node (lf 85837127663781805736280084) (lf 1135001674566696988) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819226783) (lf 1130538755796418572) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 1071931485487235080) (lf 15638257863) (lf 15638257863)) (node (lf 3473791) (lf 1071947978161569824) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13355786375) (lf 819750800632234030) (lf 9002893903664964468772) (lf 13355786375)) (node (lf 15772000427) (lf 1008922875367424030) (lf 15772000427) (lf 15772000427)) (node (lf 61028197523471) (lf 1062939682415673380) (lf 61028197523471) (lf 61028197523471)) (node (lf 1103514964915290292) (lf 78068547059726) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12013707411) (lf 123159530987604) (lf 134148203872304) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 131956429193268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 1130533261996294212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 8707601874500905631764) (lf 3195157) (lf 3195157))) (node (node (lf 7896026205551489900678) (lf 864791194214252568) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105565532881048) (lf 138553499238486) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101313244) (lf 7305586267904576503816) (lf 15101313244) (lf 15101313244)) (node (lf 3375437) (lf 891795194289455126) (lf 3375437) (lf 3375437))) (node (node (lf 855771350710796430) (lf 954868684588482588) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 1071941932995690510) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 9076689871766028861448) (lf 16040943819) (lf 16040943819)) (node (lf 954846689523949592) (lf 1044936275599491104) (lf 954846689523949592) (lf 954846689523949592))))) (node (node (node (node (lf 1335429) (lf 89620667285532) (lf 135247849717792) (lf 1335429)) (node (lf 99517413499013) (lf 1135024764311224348) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 85222217744406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590573) (lf 1044912086343483404) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 100066497511478) (lf 9076861023945032040484) (lf 13624254603)) (node (lf 103915460010125) (lf 1080981569856520236) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327403610181) (lf 1130537658029604902) (lf 64327403610181) (lf 64327403610181)) (node (lf 974953) (lf 828740402130911246) (lf 974953) (lf 974953))) (node (node (lf 117108525703317) (lf 16913400003) (lf 1107986671322398776) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 138554572718134) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765570287955020955674) (lf 138004682096720) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3162407) (lf 7969822183543728963604) (lf 3162407) (lf 3162407))) (node (node (lf 48932092911641) (lf 954846689524039704) (lf 48932092911641) (lf 48932092911641)) (node (lf 2056347) (lf 1071941932593037320) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 6125057697579801018376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277145) (lf 9076689879462610255894) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 105563720015902) (lf 8707610890496253411364) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1008905283181117470) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 90170355646496) (lf 5302231115) (lf 5302231115)) (node (lf 131957436268774) (lf 828739301008605196) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13758734477) (lf 117660831973462) (lf 9076626837863919976486) (lf 13758734477)) (node (lf 91277957943850287122169894) (lf 963865983540903982) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470204565) (lf 130852286480432) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872483031964266987576) (lf 6789077440436839301140) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 47830836387863) (lf 711652309242986520) (lf 9003074065242245660740) (lf 47830836387863)) (node (lf 100617327796375) (lf 16107962560) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1108013062084804712) (lf 1810525) (lf 1810525)) (node (lf 3424565) (lf 9076897043945958047764) (lf 3424565) (lf 3424565))) (node (node (lf 972878684850667656) (lf 1008893188418813980) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 891797947766325260) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 8560036922513145774088) (lf 16443547813) (lf 16443547813)) (node (lf 3309935) (lf 972867685371379744) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1006706695) (lf 105564660326444) (lf 828752496758816804) (lf 1006706695)) (node (lf 3825508361) (lf 131954281529374) (lf 3825508361) (lf 3825508361)) (node (lf 130306960629957) (lf 138005219033120) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 8707908114877520871436) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206178758790) (lf 123158994116684) (lf 1107986671322202160) (lf 783713206178758790)) (node (lf 1466419) (lf 963875885453852724) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 1130538758749208632) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3547567) (lf 972858889278324756) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 783709903281045528) (lf 8781695132953935151192) (lf 118209782161559)) (node (lf 466997) (lf 123159664312398) (lf 466997) (lf 466997)) (node (lf 778327) (lf 6051198663690790535176) (lf 778327) (lf 778327)) (node (lf 3178821) (lf 738672807629848598) (lf 3178821) (lf 3178821))) (node (node (lf 846763051944411276) (lf 864790094971043868) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304824) (lf 747682759824424974) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 7305739390291907379208) (lf 16040911015) (lf 16040911015)) (node (lf 711652308504789016) (lf 108856349163552) (lf 711652308504789016) (lf 711652308504789016)))) (node (node (node (lf 11208417415) (lf 107214061289518) (lf 8707755005684329529380) (lf 11208417415)) (node (lf 1417261) (lf 1135024764445442078) (lf 1417261) (lf 1417261)) (node (lf 184723389923404) (lf 137999849750566) (lf 184723389923404) (lf 184723389923404)) (node (lf 7986896983) (lf 6125057700878335901710) (lf 7986896983) (lf 7986896983))) (node (node (lf 1220629) (lf 138552693776468) (lf 1108015258624950320) (lf 1220629)) (node (lf 101716973740197) (lf 123158188703798) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401625) (lf 1130537660042870852) (lf 5973401625) (lf 5973401625)) (node (lf 3408153) (lf 7231871355800711905300) (lf 3408153) (lf 3408153))) (node (node (lf 13745439023113) (lf 7896026202248525037592) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 747682759421771784) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 8781325793804024987656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408207) (lf 1071939182068629526) (lf 3408207) (lf 3408207))) (node (node (lf 8191210140077751713934) (lf 138551351279644) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953868503918561476612) (lf 85222083526676) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 59930162339885) (lf 1071931485487497224) (lf 59930162339885) (lf 59930162339885)) (node (lf 123158389784600) (lf 1107986671322202144) (lf 123158389784600) (lf 123158389784600))))) (node (node (node (node (lf 1335431) (lf 123158389817372) (lf 1108013059601661984) (lf 1335431)) (node (lf 1026915284114751620) (lf 864785697058684958) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143175) (lf 882790749182656534) (lf 15638143175) (lf 15638143175)) (node (lf 9298240007368016167084) (lf 738667307924226060) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 123157516566563) (lf 882796790993518630) (lf 1155085)) (node (lf 846771849111306380) (lf 1008905284254859310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632900) (lf 107762541953072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986815033) (lf 8560181040999756775438) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516339626117) (lf 864776900562878488) (lf 9076861034940148318264) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 138552156880972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 1044953871208480856) (lf 2056413) (lf 2056413)) (node (lf 3375405) (lf 8560172037099036901396) (lf 3375405) (lf 3375405))) (node (node (lf 84628054252200188107210760) (lf 138548666286104) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 1130538755527983112) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 738665111048454152) (lf 7852630117) (lf 7852630117)) (node (lf 3440987) (lf 1107967979624726550) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 954849988058832926) (lf 828752495148138532) (lf 4630814725)) (node (lf 3825524773) (lf 7527091324072197799966) (lf 3825524773) (lf 3825524773)) (node (lf 1679437) (lf 107756703186971) (lf 1679437) (lf 1679437)) (node (lf 131957436235950) (lf 1062926485121531916) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 43432789794827) (lf 15033983168) (lf 9076689888258703278118) (lf 43432789794827)) (node (lf 131403384971431) (lf 1080980470479093806) (lf 131403384971431) (lf 131403384971431)) (node (lf 9002984002601856041108) (lf 138005219033136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664527037) (lf 7969669061156398088212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 47832447049751) (lf 1080950782188306456) (lf 8707836089169320017990) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 138552155947084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 1130537662727225452) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 828744798566613014) (lf 3359031) (lf 3359031))) (node (node (lf 1286299) (lf 6715389547731715719196) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 1130522263121756172) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 9076545756577952743432) (lf 7449944167) (lf 7449944167)) (node (lf 3449251) (lf 1107975676205760544) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 94568939372588) (lf 8781478931584518651940) (lf 1543626759)) (node (lf 7046897713) (lf 1080976071358775326) (lf 7046897713) (lf 7046897713)) (node (lf 990904631520952460) (lf 137999715532836) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104664576213) (lf 9076870017950147264524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9530605704) (lf 117653516173379) (lf 1098986069003108400) (lf 9530605704)) (node (lf 12148170899) (lf 7822338320538517733428) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 107762542051396) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 1098959680723746836) (lf 3326217) (lf 3326217))) (node (node (lf 100615985488007) (lf 1080959578281459736) (lf 9076861061328427384936) (lf 100615985488007)) (node (lf 101717107974297) (lf 16913268814) (lf 101717107974297) (lf 101717107974297)) (node (lf 778271) (lf 666607517010395144) (lf 778271) (lf 778271)) (node (lf 3293509) (lf 9002749780780306956310) (lf 3293509) (lf 3293509))) (node (node (lf 8117414155484147122316) (lf 1135006072613273628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 882790748645785614) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 8707691939896383438856) (lf 1908841) (lf 1908841)) (node (lf 819744752580083736) (lf 129749620228128) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 1122313) (lf 123156979802158) (lf 1044925280483409956) (lf 1122313)) (node (lf 59926672416805) (lf 783720898397323308) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 891803996086911014) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 7305649321597894688782) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801155093) (lf 131955757965398) (lf 8707746009480191049784) (lf 46732801155093)) (node (lf 103916265447589) (lf 1008918478931460150) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384981) (lf 1044943975603830854) (lf 14564384981) (lf 14564384981)) (node (lf 3440925) (lf 9002758786880050085908) (lf 3440925) (lf 3440925))) (node (node (lf 48930482233367) (lf 918839887301017624) (lf 48930482233367) (lf 48930482233367)) (node (lf 1548459) (lf 828747552714588168) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 747672307484590088) (lf 1876163) (lf 1876163)) (node (lf 3260753) (lf 7305739397988488773654) (lf 3260753) (lf 3260753))) (node (node (lf 158331889238044) (lf 1080976071224557596) (lf 158331889238044) (lf 158331889238044)) (node (lf 15369609413) (lf 137998641790996) (lf 15369609413) (lf 15369609413)) (node (lf 132507057873101) (lf 8781623031379431981064) (lf 132507057873101) (lf 132507057873101)) (node (lf 138548666195992) (lf 1044942872669356064) (lf 138548666195992) (lf 138548666195992)))))) (node (node (node (node (node (lf 155653) (lf 878300893853155356) (lf 1044943972181000224) (lf 155653)) (node (lf 1351843) (lf 131951864954908) (lf 1351843) (lf 1351843)) (node (lf 12027736550504854511682) (lf 85222083919892) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091621) (lf 6789068428839538032652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1122439) (lf 98966985883700) (lf 8560262117887677497380) (lf 1122439)) (node (lf 90673421184014633310388236) (lf 123158188621868) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14295916691) (lf 1130522264866586662) (lf 14295916691) (lf 14295916691)) (node (lf 135805928259766) (lf 8781388847497343172622) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 86321931657363) (lf 16107962531) (lf 8707755016679445807160) (lf 86321931657363)) (node (lf 134702859460757) (lf 138550679552054) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272277) (lf 1130537660177088582) (lf 15101272277) (lf 15101272277)) (node (lf 3408159) (lf 1044916484390125588) (lf 3408159) (lf 3408159))) (node (node (lf 31338296188949) (lf 131954281480216) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564827) (lf 85221278613512) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 74772159660040) (lf 1892515) (lf 1892515)) (node (lf 3539285) (lf 9002839852772854530070) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 138548934631452) (lf 747687701318516772) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 864786796570329118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637979273) (lf 1044920335768289302) (lf 15637979273) (lf 15637979273)) (node (lf 1957999) (lf 7969732107153134878732) (lf 1957999) (lf 1957999))) (node (node (lf 13758472331) (lf 138550680248374) (lf 1071947978161651750) (lf 13758472331)) (node (lf 1062952877763625100) (lf 131954281660462) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400518164) (lf 16844980272) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852597337) (lf 9003074035555431710734) (lf 7852597337) (lf 7852597337))) (node (node (lf 7822230220957885309074) (lf 1134992878205108248) (lf 9076689904751377694788) (lf 7822230220957885309074)) (node (lf 135802102669491) (lf 16913006670) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 1108004263508508699) (lf 1826971) (lf 1826971)) (node (lf 3359023) (lf 1044916484390387732) (lf 3359023) (lf 3359023))) (node (node (lf 119309428007063) (lf 1080981568514342936) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980123837) (lf 738675560435449868) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 9002749773083725561864) (lf 16443580645) (lf 16443580645)) (node (lf 3162467) (lf 9076897045045469675542) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000375941) (lf 131952335372318) (lf 1044925280483147812) (lf 10000375941)) (node (lf 7046832167) (lf 1080963976730689566) (lf 7046832167) (lf 7046832167)) (node (lf 59928551661581) (lf 118753161642011) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175186156) (lf 8707691942095406694412) (lf 16175186156) (lf 16175186156))) (node (node (lf 10671480971) (lf 16913031360) (lf 9076870032243798425638) (lf 10671480971)) (node (lf 131404458745999) (lf 131956429144110) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106488855) (lf 138001057972280) (lf 48934106488855) (lf 48934106488855)) (node (lf 9335178535360133824700) (lf 738671705165398036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100615582834835) (lf 7822194189957278826520) (lf 1044953867785797712) (lf 100615582834835)) (node (lf 3825655861) (lf 1135024767532449868) (lf 3825655861) (lf 3825655861)) (node (lf 16980353237) (lf 1130538762373087342) (lf 16980353237) (lf 16980353237)) (node (lf 3359035) (lf 1062931982679539734) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 7895981168451274506268) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 1071941932861472780) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 972852292208689160) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 91264834125856) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 138550009159724) (lf 7969876235535350530084) (lf 9597689991)) (node (lf 3154485291) (lf 131951999172638) (lf 3154485291) (lf 3154485291)) (node (lf 61028331806791) (lf 90170356006948) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135041812513980628) (lf 9076473702282449567758) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1543675923) (lf 963886874261880899) (lf 127550328799280) (lf 1543675923)) (node (lf 1482805) (lf 1135023666410192948) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1044942876092203076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 7895918115861830975622) (lf 1008905282778464280) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 138553499222100) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709958095064) (lf 675614713043927048) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260743) (lf 8560036930209727168534) (lf 3260743) (lf 3260743))) (node (node (lf 86441664369572614550798350) (lf 1135007172124917788) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 1130531059349127182) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 891787498379329544) (lf 16040960235) (lf 16040960235)) (node (lf 89620398850072) (lf 891813885987192864) (lf 89620398850072) (lf 89620398850072))))) (node (node (node (node (lf 1106053) (lf 107215269888028) (lf 127550328799264) (lf 1106053)) (node (lf 1351717) (lf 1080980469271134236) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 1062934734143586324) (lf 15503909063) (lf 15503909063)) (node (lf 139104396091565) (lf 828739301008474124) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1006739467) (lf 123158390014004) (lf 9076770951952484466724) (lf 1006739467)) (node (lf 95119232770189) (lf 138550008463404) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1130533259983028262) (lf 1744981) (lf 1744981)) (node (lf 974965) (lf 828740400520232974) (lf 974965) (lf 974965))) (node (node (lf 117108525670547) (lf 16913268803) (lf 1062950674377605176) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 1135024766056054838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008925627905638552) (lf 138004279394384) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178785) (lf 1107966880112836628) (lf 3178785) (lf 3178785))) (node (node (lf 48932092846101) (lf 1008918476918194200) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056371) (lf 1130531058946473992) (lf 2056371) (lf 2056371)) (node (lf 1990851) (lf 1071931485487104008) (lf 1990851) (lf 1990851)) (node (lf 3490135) (lf 891795194960723990) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 819744752982736926) (lf 747687703466000420) (lf 872488965)) (node (lf 127005875298439) (lf 1080959578684112926) (lf 127005875298439) (lf 127005875298439)) (node (lf 127556637982856) (lf 1130534358420930582) (lf 127556637982856) (lf 127556637982856)) (node (lf 13503516619794991923246) (lf 9076536751577721241612) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13758472325) (lf 116561118781524) (lf 828753596270444582) (lf 13758472325)) (node (lf 61026184060943) (lf 1008918478394589230) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307415701) (lf 138004279394352) (lf 119311307415701) (lf 119311307415701)) (node (lf 860217) (lf 6051207677487115059220) (lf 860217) (lf 860217))) (node (node (lf 1237015) (lf 6715326495137909162008) (lf 9076770969544670511172) (lf 1237015)) (node (lf 101717107859607) (lf 123159665180758) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 1071984265065775208) (lf 2056395) (lf 2056395)) (node (lf 3309875) (lf 9076843000750429503508) (lf 3309875) (lf 3309875))) (node (node (lf 119309428007049) (lf 138554572472344) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 137998104920076) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 7305658325498614562824) (lf 15906676933) (lf 15906676933)) (node (lf 3244397) (lf 882795691481792544) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221666949) (lf 783720904101576748) (lf 1107975676205858852) (lf 13221666949)) (node (lf 3825606693) (lf 954868684722700318) (lf 3825606693) (lf 3825606693)) (node (lf 130305886871749) (lf 129752774836256) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 8560181039900245147660) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745353871) (lf 963882476215304259) (lf 1044936275599491120) (lf 11745353871)) (node (lf 1071961176664260750) (lf 1008906384169156660) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103366625961301253300994070) (lf 1130533261190987832) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3293443) (lf 882786895388737556) (lf 3293443) (lf 3293443))) (node (node (lf 118208171548823) (lf 1135001674298261528) (lf 1108013059601662032) (lf 118208171548823)) (node (lf 466999) (lf 963886874261880910) (lf 466999) (lf 466999)) (node (lf 16980353181) (lf 6789041405042750504968) (lf 16980353181) (lf 16980353181)) (node (lf 3522875) (lf 738672805482364950) (lf 3522875) (lf 3522875))) (node (node (lf 85837127663781805736280076) (lf 783712102304301084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 864796144030826654) (lf 698140415144149006) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638257831) (lf 1098953083654111240) (lf 15638257831) (lf 15638257831)) (node (lf 3506559) (lf 1098969576328445984) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10134610055) (lf 105564794544174) (lf 891802891542118436) (lf 10134610055)) (node (lf 11745452171) (lf 1080980469405351966) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644899552838074382) (lf 1071946881670430756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135041811574325428) (lf 1044913185855111182) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14161191059) (lf 131955623100483) (lf 135247849717808) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 138553498959924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 1071964473856475204) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 8781388850795878055956) (lf 3277077) (lf 3277077))) (node (node (lf 7896026205551422750854) (lf 7527091320773662916632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 16913400032) (lf 516157) (lf 516157)) (node (lf 15101313240) (lf 675614716265152520) (lf 15101313240) (lf 15101313240)) (node (lf 3391821) (lf 82468741185558) (lf 3391821) (lf 3391821))) (node (node (lf 999886538786652302) (lf 963875883843239964) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 55531042086981) (lf 1130534357884059662) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040943787) (lf 972852292208951304) (lf 16040943787) (lf 16040943787)) (node (lf 954870333587488792) (lf 1062950674377408544) (lf 954870333587488792) (lf 954870333587488792))))) (node (node (node (node (lf 1597573) (lf 954870333855924252) (lf 1062968266563715104) (lf 1597573)) (node (lf 125906229502117) (lf 131956428996636) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564253893) (lf 738675561106538518) (lf 14564253893) (lf 14564253893)) (node (lf 130307497500845) (lf 1062926485121400844) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 954863187500105782) (lf 9076870031144286797860) (lf 11476787339)) (node (lf 130304812884133) (lf 1135024765384966188) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933972254741) (lf 1130538757541249062) (lf 48933972254741) (lf 48933972254741)) (node (lf 974937) (lf 8560117990604973473806) (lf 974937) (lf 974937))) (node (node (lf 99516071190661) (lf 5829873772398985314328) (lf 9076770962947600744504) (lf 99516071190661)) (node (lf 1499191) (lf 112163071574092) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 134150821412944) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 8707691946493453205524) (lf 3309863) (lf 3309863))) (node (node (lf 48932092846089) (lf 963853888912998424) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150015983770) (lf 1130534357481406472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 738665108900970504) (lf 1876069) (lf 1876069)) (node (lf 3342681) (lf 972859988790345750) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483134469) (lf 107215269904414) (lf 8781397866791225835556) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1080962877219045406) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772262603) (lf 91269867290656) (lf 15772262603) (lf 15772262603)) (node (lf 1080995317913796782) (lf 882782497342357516) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479093893) (lf 15033958435) (lf 8560172046994641551398) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 131953072914478) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834406084) (lf 138004682096688) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072827) (lf 7231799298206673846292) (lf 2072827) (lf 2072827))) (node (node (lf 47832447000599) (lf 7822131139562495524888) (lf 9076861041537218084932) (lf 47832447000599)) (node (lf 135801968320663) (lf 16913268928) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 1130538761970434152) (lf 6241820749) (lf 6241820749)) (node (lf 3473717) (lf 738672804677025814) (lf 3473717) (lf 3473717))) (node (node (lf 972878684850651272) (lf 1080950782456741916) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309039) (lf 1130512367516958732) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 8707610875103090622472) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 1044925280483049504) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 107215270019116) (lf 7969822192339821985828) (lf 1543577607)) (node (lf 7046897701) (lf 138551351296030) (lf 7046897701) (lf 7046897701)) (node (lf 121509793800333) (lf 747687708499165220) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 9076842996352382992396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722761) (lf 131955087138892) (lf 107757508788272) (lf 9597722761)) (node (lf 3691421747) (lf 123158188687412) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 891820483057057819) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 1044916484389994516) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 7822203197156533583896) (lf 9003056061838852423768) (lf 100615985488019)) (node (lf 3825639449) (lf 131955757334606) (lf 3825639449) (lf 3825639449)) (node (lf 6376054815) (lf 666607514862911496) (lf 6376054815) (lf 6376054815)) (node (lf 3195205) (lf 7969732112650693017622) (lf 3195205) (lf 3195205))) (node (node (lf 990878240020267148) (lf 7527082315773431414812) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953567420) (lf 1130494775464869902) (lf 12953567420) (lf 12953567420)) (node (lf 16577781959) (lf 828737103596027912) (lf 16577781959) (lf 16577781959)) (node (lf 774708756306296856) (lf 5369102368) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 13355901063) (lf 954870335063883822) (lf 8781541981979301953572) (lf 13355901063)) (node (lf 26941055131685) (lf 131956429013022) (lf 26941055131685) (lf 26941055131685)) (node (lf 184723389923404) (lf 1130504672680280102) (lf 184723389923404) (lf 184723389923404)) (node (lf 974935) (lf 738668407435853838) (lf 974935) (lf 974935))) (node (node (lf 29139004497941) (lf 123159664943190) (lf 1108016358136594480) (lf 29139004497941)) (node (lf 101716973740181) (lf 131954281726006) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385241) (lf 1130538759554515012) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 7969741118750436147220) (lf 3424537) (lf 3424537))) (node (node (lf 48929945346069) (lf 1008906382290108440) (lf 48929945346069) (lf 48929945346069)) (node (lf 11584834534455200006170) (lf 1130494775062216712) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892581) (lf 9002686722688942260232) (lf 1892581) (lf 1892581)) (node (lf 3178833) (lf 1098960780235505686) (lf 3178833) (lf 3178833))) (node (node (lf 18144022470681) (lf 918820091125661724) (lf 18144022470681) (lf 18144022470681)) (node (lf 11953940561512599404548) (lf 747682760227078164) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1639370194860933196) (lf 1107960283043332104) (lf 1639370194860933196) (lf 1639370194860933196)) (node (lf 131952335323160) (lf 891820483057057824) (lf 131952335323160) (lf 131952335323160))))) (node (node (node (node (lf 1597575) (lf 131952335355932) (lf 1071986461069115424) (lf 1597575)) (node (lf 1026919682161262724) (lf 7822194193255813709854) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564253833) (lf 891797948437413910) (lf 14564253833) (lf 14564253833)) (node (lf 8855504637150434525356) (lf 6789140486433576091660) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42334217805837) (lf 123157517459510) (lf 891803990382477350) (lf 42334217805837)) (node (lf 1062952877763674276) (lf 1080962878292787246) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762089264516544363790356) (lf 138001863180336) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986683961) (lf 972855590743834638) (lf 7986683961) (lf 7986683961))) (node (node (lf 117108525670533) (lf 702645109988229144) (lf 9076870042139403075640) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 116561118134350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 1130531064315183192) (lf 1810587) (lf 1810587)) (node (lf 3391789) (lf 9002893894868871446548) (lf 3391789) (lf 3391789))) (node (node (lf 84628054252200188107194376) (lf 7896161310237346398232) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 698136016963354636) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 7969732104954111623176) (lf 7315693637) (lf 7315693637)) (node (lf 3490139) (lf 8781623039076013375510) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 963857187447791646) (lf 882795691481890852) (lf 9463472261)) (node (lf 2617548809) (lf 819741998834958366) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921925) (lf 107762541953056) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877742) (lf 1098955282677366796) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 43433863667727) (lf 16107700387) (lf 1044926379995037734) (lf 43433863667727)) (node (lf 131403384971407) (lf 1135023666007539758) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002017000365523092) (lf 882806692436803640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1139548161054703836) (lf 8559964871516177481748) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84022336846697872777953286) (lf 1134993977716752408) (lf 8707908146763358076998) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 1008922878454431820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 1108015261108060268) (lf 15101305037) (lf 15101305037)) (node (lf 3408183) (lf 891795194289324054) (lf 3408183) (lf 3408183))) (node (node (lf 1302683) (lf 864785696924467228) (lf 1302683) (lf 1302683)) (node (lf 516143) (lf 1044920335097200652) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 828737101985349640) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 91262686642208) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 963864889196724268) (lf 9002839860469435924516) (lf 2617368583)) (node (lf 7046832137) (lf 1135019266887221278) (lf 7046832137) (lf 7046832137)) (node (lf 1062962225558880396) (lf 828752501791981604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104664576181) (lf 6051198666989325418510) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1163404) (lf 15033024579) (lf 108857020432432) (lf 1163404)) (node (lf 16308936883) (lf 1008918478797242420) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068439) (lf 138001863278660) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 1107966880112705556) (lf 3195149) (lf 3195149))) (node (node (lf 118208171532423) (lf 1135002773809905688) (lf 9076870070726705397868) (lf 118208171532423)) (node (lf 106115288719513) (lf 16913399886) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321431) (lf 7969660047360073564168) (lf 15101321431) (lf 15101321431)) (node (lf 3342661) (lf 9076536757075279380502) (lf 3342661) (lf 3342661))) (node (node (lf 1302559) (lf 864791194482688028) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 1130511268139532302) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 8781478916191355863048) (lf 16175145191) (lf 16175145191)) (node (lf 105564056256536) (lf 130849266073632) (lf 105564056256536) (lf 105564056256536)))) (node (node (node (lf 1677795335) (lf 123158389964846) (lf 1062939679261327396) (lf 1677795335)) (node (lf 59926672416781) (lf 1008901985585709100) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 1130512369261789222) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 738668409583337486) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 131955757334595) (lf 9002893914660080746552) (lf 46732801187861)) (node (lf 103916265447573) (lf 1080976072969388086) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441764505) (lf 1130531063107223622) (lf 119311441764505) (lf 119311441764505)) (node (lf 3473693) (lf 9076545763175022510100) (lf 3473693) (lf 3473693))) (node (node (lf 31337759301641) (lf 105563317452824) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 1130504670667014152) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 74770012176392) (lf 1876131) (lf 1876131)) (node (lf 3342673) (lf 828744800177422358) (lf 3342673) (lf 3342673))) (node (node (lf 158331889238040) (lf 1135019266753003548) (lf 158331889238040) (lf 158331889238040)) (node (lf 13758931077) (lf 828747553519894548) (lf 13758931077) (lf 13758931077)) (node (lf 132507057873069) (lf 9076842994153359736840) (lf 132507057873069) (lf 132507057873069)) (node (lf 138551552573464) (lf 1062957271447273504) (lf 138551552573464) (lf 138551552573464)))))) (node (node (node (node (node (lf 90119) (lf 819744752848519196) (lf 1062958370958917664) (lf 90119)) (node (lf 1368227) (lf 138548934721564) (lf 1368227) (lf 1368227)) (node (lf 12027664488512300269574) (lf 137998642053140) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057823949) (lf 8559964867118130970636) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268778629) (lf 963869287243235380) (lf 8707836070477622345764) (lf 10268778629)) (node (lf 90673421238059478307651596) (lf 138551351410732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309215443) (lf 1044926383417786406) (lf 16309215443) (lf 16309215443)) (node (lf 135805928128694) (lf 9076536752677232869390) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 99516071190675) (lf 16107962435) (lf 9076689898154307928120) (lf 99516071190675)) (node (lf 134702322458773) (lf 1008922876978036790) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622493337) (lf 1130538759688732742) (lf 123709622493337) (lf 123709622493337)) (node (lf 3440927) (lf 1062930883168043028) (lf 3440927) (lf 3440927))) (node (node (lf 48930482233365) (lf 138551351246872) (lf 48930482233365) (lf 48930482233365)) (node (lf 2056383) (lf 137997836746760) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 972852292208558088) (lf 1990891) (lf 1990891)) (node (lf 3359063) (lf 9076626829067826954262) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 774708756708950046) (lf 6789149506826970382372) (lf 1597587)) (node (lf 100617059360903) (lf 783713201815928862) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143113) (lf 1130531059885998102) (lf 15638143113) (lf 15638143113)) (node (lf 7449960527) (lf 8560027917512914272268) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479093899) (lf 112163071557699) (lf 1098969576328527910) (lf 112710479093899)) (node (lf 1433647) (lf 138551351427118) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 118757658394672) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852597305) (lf 9076861011850404134926) (lf 7852597305) (lf 7852597305))) (node (node (lf 7822230218758660702340) (lf 6346391613663047041048) (lf 1044942872669454404) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 123159530963028) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 1130538760896692312) (lf 1728715) (lf 1728715)) (node (lf 3408175) (lf 1071938082557263892) (lf 3408175) (lf 3408175))) (node (node (lf 101715094446217) (lf 1135024764042788888) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 747682759690207244) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 9076536749378697986056) (lf 15638241477) (lf 15638241477)) (node (lf 3195235) (lf 747687700647411744) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074117765) (lf 131954482855966) (lf 1062939679261065252) (lf 11074117765)) (node (lf 3825524745) (lf 1135007172259135518) (lf 3825524745) (lf 3825524745)) (node (lf 100344237589254090412032012) (lf 118757658394656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175186152) (lf 9076626823570268815372) (lf 16175186152) (lf 16175186152))) (node (node (lf 11745222795) (lf 112161125417036) (lf 882806686598234160) (lf 11745222795)) (node (lf 855780147877691534) (lf 138553498910766) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254295) (lf 1130522266074546232) (lf 65426915254295) (lf 65426915254295)) (node (lf 974959) (lf 747678904554356756) (lf 974959) (lf 974959))) (node (node (lf 118207768879251) (lf 7895981166252251250712) (lf 1108004263508508752) (lf 118207768879251)) (node (lf 31339772813337) (lf 131956429389900) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803997) (lf 1130538762775740532) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 1071939182068498454) (lf 3391803) (lf 3391803))) (node (node (lf 85835946946058649289785356) (lf 1008900885000323100) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819292335) (lf 1130534357749841932) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 1044909887320358920) (lf 16040927463) (lf 16040927463)) (node (lf 3408255) (lf 1044926379994693664) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10134560903) (lf 138551552737324) (lf 8560172045895129923620) (lf 10134560903)) (node (lf 11745468587) (lf 138549068939294) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 972867689868099620) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135041812513980596) (lf 738668406630514702) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422740499) (lf 123159530725460) (lf 129749620490288) (lf 3422740499)) (node (lf 64324987297813) (lf 1080981570393391156) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 1130531062973005892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 738671708118220820) (lf 3260687) (lf 3260687))) (node (node (lf 7896026205551489900690) (lf 1080962876816392216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717040857240) (lf 138554572963924) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709958095064) (lf 675614714117668872) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293511) (lf 8781397859094644441110) (lf 3293511) (lf 3293511))) (node (node (lf 86441664369572064459407374) (lf 918839887569453084) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 1062934733740933134) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 7969885227341442498568) (lf 15906726091) (lf 15906726091)) (node (lf 107212584894488) (lf 101160438923296) (lf 107212584894488) (lf 107212584894488))))) (node (node (node (node (lf 1138821) (lf 918820090991370268) (lf 129749620490272) (lf 1138821)) (node (lf 3557138469) (lf 1135023664799580188) (lf 3557138469) (lf 3557138469)) (node (lf 14430036103) (lf 1130533258775068692) (lf 14430036103) (lf 14430036103)) (node (lf 132507057627309) (lf 882782497342226444) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597722763) (lf 138550546030644) (lf 8781695104366632828964) (lf 9597722763)) (node (lf 130303739125925) (lf 1008922876306948140) (lf 130303739125925) (lf 130303739125925)) (node (lf 46734814781461) (lf 1071947981182058534) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913385) (lf 1044913185855242254) (lf 7986913385) (lf 7986913385))) (node (node (lf 117110136283283) (lf 16913268931) (lf 1071957873766563896) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 131956429209654) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 129752774836304) (lf 778333) (lf 778333)) (node (lf 3277089) (lf 7231952420594004721684) (lf 3277089) (lf 3277089))) (node (node (lf 31338296188937) (lf 1080976070956122136) (lf 31338296188937) (lf 31338296188937)) (node (lf 1400987) (lf 1062934733338279944) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 1098953083653980168) (lf 1990819) (lf 1990819)) (node (lf 3539287) (lf 7969885235038023893014) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409359877) (lf 878301993499017246) (lf 7969741127546529169444) (lf 1409359877)) (node (lf 819750800901554310) (lf 1135002774212558878) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127557845958792) (lf 1098963531296833558) (lf 127557845958792) (lf 127557845958792)) (node (lf 132507192090799) (lf 747674507178983436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11611119757) (lf 117660630409302) (lf 8560118003799113007142) (lf 11611119757)) (node (lf 61026049777679) (lf 1080976072432517166) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771093) (lf 129752774836272) (lf 134704738771093) (lf 134704738771093)) (node (lf 729145) (lf 6124994653782087483412) (lf 729145) (lf 729145))) (node (node (lf 17044108140563) (lf 864778000074522648) (lf 8707908145663846449220) (lf 17044108140563)) (node (lf 135802102669479) (lf 131955758202966) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 1130534363923857512) (lf 1663131) (lf 1663131)) (node (lf 3375413) (lf 9003074038853966594068) (lf 3375413) (lf 3375413))) (node (node (lf 828746454143238280) (lf 6346391615862070296604) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091053) (lf 882790748511567884) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 747672310303211528) (lf 15906676901) (lf 15906676901)) (node (lf 3309933) (lf 891802890870751264) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221798021) (lf 810742501865848876) (lf 7231952429390097743908) (lf 13221798021)) (node (lf 3288637449) (lf 963875883977457694) (lf 3288637449) (lf 3288637449)) (node (lf 112713566560397) (lf 138005084799008) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 1044912086343876620) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911371) (lf 963882483530252364) (lf 1062950674377408560) (lf 96217938911371)) (node (lf 1071961176664227982) (lf 1080963978207084596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151126) (lf 1130534360702631992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 891794094777696276) (lf 3449251) (lf 3449251))) (node (node (lf 100615582834823) (lf 864786796167675928) (lf 1099008059235991632) (lf 100615582834823)) (node (lf 3825655833) (lf 131955623100494) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 6789140491931134230550) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 1008901984511967260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115624304824) (lf 738675560569667598) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 1107960283043069960) (lf 16577847527) (lf 16577847527)) (node (lf 3539327) (lf 1107976775717404704) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11208351879) (lf 918829992434565166) (lf 7969885242734605287460) (lf 11208351879)) (node (lf 15772016811) (lf 1135023664933797918) (lf 15772016811) (lf 15772016811)) (node (lf 184723389923404) (lf 1107975678689460260) (lf 184723389923404) (lf 184723389923404)) (node (lf 2023543) (lf 1071934784021987342) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 138552693514324) (lf 1071984262045827120) (lf 14161207443)) (node (lf 93091568007182266614972436) (lf 138554572701748) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5973401685) (lf 1130534361507938372) (lf 5973401685) (lf 5973401685)) (node (lf 3162391) (lf 9002749779680795328532) (lf 3162391) (lf 3162391))) (node (node (lf 1253401) (lf 819738700300075032) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 738675560167014408) (lf 499755) (lf 499755)) (node (lf 15101296856) (lf 7969669054559328321544) (lf 15101296856) (lf 15101296856)) (node (lf 3457357) (lf 1044917583901753366) (lf 3457357) (lf 3457357))) (node (node (lf 999903581552459926) (lf 123158188490780) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412128261) (lf 1130537656418992142) (lf 46734412128261) (lf 46734412128261)) (node (lf 9224444023324234301610) (lf 1044909887320621064) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 963853888912908312) (lf 1071957873766367264) (lf 963853888912908312) (lf 963853888912908312))))) (node (node (node (node (lf 1138823) (lf 963856087936163868) (lf 1071975465952673824) (lf 1138823)) (node (lf 810742502000967812) (lf 138553498763292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15637995717) (lf 747682760361295894) (lf 15637995717) (lf 15637995717)) (node (lf 139104127393965) (lf 1107962482066194444) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 963870386754863158) (lf 9076897052742051069988) (lf 13624270987)) (node (lf 130303739076749) (lf 131956429127724) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610133) (lf 101165472088112) (lf 64327403610133) (lf 64327403610133)) (node (lf 974905) (lf 8707691943194918322190) (lf 974905) (lf 974905))) (node (node (lf 117108257235077) (lf 6420169582758764707864) (lf 8707908139066776682552) (lf 117108257235077)) (node (lf 65424633258023) (lf 123158994092108) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810643) (lf 138005084799056) (lf 1810643) (lf 1810643)) (node (lf 3326247) (lf 9002839851673342902292) (lf 3326247) (lf 3326247))) (node (node (lf 84628054252200188107210772) (lf 123155503497240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 1130537656016338952) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 6789140484234552836104) (lf 7315726437) (lf 7315726437)) (node (lf 3359067) (lf 1044917583902015510) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 918841536971112478) (lf 9002758795676143108132) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1135006072747491358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 10402267168) (lf 13758980235) (lf 13758980235)) (node (lf 1080995317913796782) (lf 76971183046668) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7527046286980775231620) (lf 15033958563) (lf 8560181054193896308774) (lf 7527046286980775231620)) (node (lf 91277957943849737030778894) (lf 138550142681134) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8117540287063797563540) (lf 138005084799024) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056435) (lf 7305586274501646270484) (lf 2056435) (lf 2056435))) (node (node (lf 30238650327059) (lf 7895918115857467949080) (lf 1062958370958999622) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 16913400000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 1071986464089030764) (lf 6241820701) (lf 6241820701)) (node (lf 3506485) (lf 747680004065984534) (lf 3506485) (lf 3506485))) (node (node (lf 237595) (lf 1134993977985187868) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 85221547048972) (lf 4228309023) (lf 4228309023)) (node (lf 9003074085041038983332) (lf 8781397851398063046664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3252619) (lf 1062939679260966944) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 918828892922937388) (lf 8560118002699601379364) (lf 2617319431)) (node (lf 7046733833) (lf 7896125284738862252062) (lf 7046733833) (lf 7046733833)) (node (lf 130305886822541) (lf 1130494776941264932) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 9003074034455920082956) (lf 2007157) (lf 2007157))) (node (node (lf 9530605704) (lf 138552155930691) (lf 1044942872669356080) (lf 9530605704)) (node (lf 92487031301390908245950482) (lf 131954281709620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415303) (lf 891820488761327684) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 1062930883167911956) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532435) (lf 7895990173451506008088) (lf 9076861052532334362712) (lf 118208171532435)) (node (lf 466969) (lf 138552827101262) (lf 466969) (lf 466969)) (node (lf 778319) (lf 6789068426640514777096) (lf 778319) (lf 778319)) (node (lf 3227973) (lf 8560027923010472411158) (lf 3227973) (lf 3227973))) (node (node (lf 990895282651873428) (lf 1008905283046899740) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953567416) (lf 85221681004558) (lf 12953567416) (lf 12953567416)) (node (lf 16577781927) (lf 7969822176946659196936) (lf 16577781927) (lf 16577781927)) (node (lf 783715955561054232) (lf 118753161773088) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 13356032135) (lf 963865988708352046) (lf 9076689887159191650340) (lf 13356032135)) (node (lf 59926672416811) (lf 138553498779678) (lf 59926672416811) (lf 59926672416811)) (node (lf 22549241934) (lf 882796796832153638) (lf 22549241934) (lf 22549241934)) (node (lf 974903) (lf 6789140487533087719438) (lf 974903) (lf 974903))) (node (node (lf 46731190542357) (lf 123159664312387) (lf 882806687403638840) (lf 46731190542357)) (node (lf 134702322573477) (lf 138551351492662) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549287205854937112) (lf 138001997496390) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3375389) (lf 8560036929110215540756) (lf 3375389) (lf 3375389))) (node (node (lf 18143619768329) (lf 1080963976328036376) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564861) (lf 85221278351368) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 9076473698983914684424) (lf 1925349) (lf 1925349)) (node (lf 3211601) (lf 1107967979624464406) (lf 3211601) (lf 3211601))) (node (node (lf 1297054836638056472) (lf 7822338307344378200092) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 11953940565910645915652) (lf 1130494775867523092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429720636300764741676) (lf 8560262102494514708488) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 131954482806808) (lf 107757508788256) (lf 131954482806808) (lf 131954482806808))))) (node (node (node (node (lf 1204363) (lf 131951864864796) (lf 1108015258624950304) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1008900885134540830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15637995657) (lf 1130512368188047382) (lf 15637995657) (lf 15637995657)) (node (lf 9298240007368015970476) (lf 7231862344203410636812) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9887797121270128132100) (lf 123157516673078) (lf 91264834207782) (lf 9887797121270128132100)) (node (lf 1062944631225090188) (lf 819750794927980590) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 108862053597232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958569) (lf 1044913185855504398) (lf 958569) (lf 958569))) (node (node (lf 117110136348821) (lf 7822122132363240767512) (lf 7969885260326791331908) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 117660629778510) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827027) (lf 1130533263338471512) (lf 1827027) (lf 1827027)) (node (lf 3440941) (lf 891794095449096212) (lf 3440941) (lf 3440941))) (node (node (lf 84122774184073) (lf 1008922874964770840) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 1130481581190922252) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 8560027915313891016712) (lf 7852564549) (lf 7852564549)) (node (lf 3539291) (lf 9003056025554968707094) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 963877533244899358) (lf 891802890870849572) (lf 10000343173)) (node (lf 7046750245) (lf 7822239229252087496734) (lf 7046750245) (lf 7046750245)) (node (lf 59928820162629) (lf 108856349032475) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192107241) (lf 7231952416195958210572) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961448981879698046982) (lf 16107724992) (lf 8560262118987189125158) (lf 9961448981879698046982)) (node (lf 105015105872015) (lf 1008923975952810030) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002018649834291348) (lf 1130511270958104632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1139548161054703804) (lf 8707538824106122330132) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 84023517438318590189256710) (lf 864785696656031768) (lf 9076843028238220197958) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 1080980472492359756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 1130538762238869612) (lf 16980386013) (lf 16980386013)) (node (lf 3424567) (lf 82468741054486) (lf 3424567) (lf 3424567))) (node (node (lf 1269907) (lf 7527046286976412385308) (lf 1269907) (lf 1269907)) (node (lf 516127) (lf 1130531059214909452) (lf 516127) (lf 516127)) (node (lf 7047274567) (lf 882780298319101960) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 828753594659684384) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 123156846370860) (lf 9076626836764408348708) (lf 4764852231)) (node (lf 7046897673) (lf 954849988058923038) (lf 7046897673) (lf 7046897673)) (node (lf 1062970472097464460) (lf 882795697320525860) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104664461525) (lf 6051207674188580175886) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1163400) (lf 16106766371) (lf 1044943972181000240) (lf 1163400)) (node (lf 12282388627) (lf 131953475567668) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 972885277557686299) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 6125057704176870785044) (lf 3244301) (lf 3244301))) (node (node (lf 118209782210711) (lf 864790094702608408) (lf 9076897092324469669996) (lf 118209782210711)) (node (lf 106115288703129) (lf 1008923978502946900) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321375) (lf 8707529810309797806088) (lf 15101321375) (lf 15101321375)) (node (lf 3162439) (lf 6789149499130388987926) (lf 3162439) (lf 3162439))) (node (node (lf 18144022421519) (lf 7896026204447548293148) (lf 18144022421519) (lf 18144022421519)) (node (lf 614467) (lf 1130512367651176462) (lf 614467) (lf 614467)) (node (lf 16175145189) (lf 9002839845076273135624) (lf 16175145189) (lf 16175145189)) (node (lf 107215269855256) (lf 134148203610144) (lf 107215269855256) (lf 107215269855256)))) (node (node (node (lf 1677795333) (lf 131953073610798) (lf 1071946878650286116) (lf 1677795333)) (node (lf 59926403915789) (lf 1008905284120641580) (lf 59926403915789) (lf 59926403915789)) (node (lf 7718215763) (lf 91269867634726) (lf 7718215763) (lf 7718215763)) (node (lf 135805995245751) (lf 7969732108252646506510) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 83418980732527781374738436) (lf 138552827732054) (lf 9076680890955053170744) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 963870381587415094) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272279) (lf 1062958374113345606) (lf 15101272279) (lf 15101272279)) (node (lf 3490077) (lf 882786895388868628) (lf 3490077) (lf 3490077))) (node (node (lf 48929945346057) (lf 954868684320047128) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056381) (lf 882780298318929928) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 828737101985218568) (lf 1925351) (lf 1925351)) (node (lf 3375445) (lf 7969822184643240591382) (lf 3375445) (lf 3375445))) (node (node (lf 303139) (lf 954848888547295260) (lf 303139) (lf 303139)) (node (lf 14295801989) (lf 1130504671472320532) (lf 14295801989) (lf 14295801989)) (node (lf 139104127639757) (lf 9076861008551869251592) (lf 139104127639757) (lf 139104127639757)) (node (lf 711654507528044572) (lf 1071964470836232224) (lf 711654507528044572) (lf 711654507528044572)))))) (node (node (node (node (node (lf 155659) (lf 105564056289308) (lf 1071965570347876384) (lf 155659)) (node (lf 1400995) (lf 7896161312436369653788) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 1044920335634071572) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507057823917) (lf 9076473701182937939980) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1122437) (lf 123157383241780) (lf 8781623046772594769956) (lf 1122437)) (node (lf 90673421238057828838834188) (lf 1080976072298299436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 1130531060959739942) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 747675606690611214) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117108257235091) (lf 16107962563) (lf 972878680488017976) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 1008923976489680950) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564368537) (lf 138003205521488) (lf 14564368537) (lf 14564368537)) (node (lf 3490079) (lf 1071938082557001748) (lf 3490079) (lf 3490079))) (node (node (lf 31337759285257) (lf 918817892102406168) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 1130522262853320712) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 1044909887320227848) (lf 1925315) (lf 1925315)) (node (lf 3408215) (lf 9002893895968383074326) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 783715955963707422) (lf 7231871364596804927524) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 7822203200455068467230) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557845958852) (lf 1062934734277804054) (lf 127557845958852) (lf 127557845958852)) (node (lf 7449927759) (lf 8707601870102859120652) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537246853) (lf 112163273834572) (lf 1107976775717486630) (lf 10537246853)) (node (lf 26941189316623) (lf 7822338317239982850094) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237781) (lf 138003205521456) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852466233) (lf 9076870019049658892302) (lf 7852466233) (lf 7852466233))) (node (node (lf 7822230220957683957892) (lf 6420178589958019465240) (lf 1062957271447371844) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 131955623985236) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056403) (lf 1062977065811017832) (lf 2056403) (lf 2056403)) (node (lf 3457327) (lf 1098959680724140052) (lf 3457327) (lf 3457327))) (node (node (lf 119307280490633) (lf 131956428963864) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 1130494775330652172) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 747672308155727880) (lf 15638241445) (lf 15638241445)) (node (lf 3309923) (lf 90163174998048) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221601413) (lf 138549405138974) (lf 1071946878650023972) (lf 13221601413)) (node (lf 7046897703) (lf 918839887703670814) (lf 7046897703) (lf 7046897703)) (node (lf 100344827939109294114947084) (lf 127553751547936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175169768) (lf 8560172032700990390284) (lf 16175169768) (lf 16175169768))) (node (node (lf 10671480967) (lf 112163272900684) (lf 891813885987192880) (lf 10671480967)) (node (lf 1071961176664260774) (lf 138554572652590) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426780905495) (lf 1044936279022436408) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720439936224313406) (lf 81367081943060) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 87421443301511) (lf 1008900884731887640) (lf 1062977062656868432) (lf 87421443301511)) (node (lf 3825655861) (lf 138553499156556) (lf 3825655861) (lf 3825655861)) (node (lf 16980353229) (lf 6051162634893771505672) (lf 16980353229) (lf 16980353229)) (node (lf 3440955) (lf 1107967979624333334) (lf 3440955) (lf 3440955))) (node (node (lf 85837127537679366701088780) (lf 1080958479038251036) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819292319) (lf 1130537656284774412) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 1062924286098276360) (lf 16577798375) (lf 16577798375)) (node (lf 3441023) (lf 1062940778772611104) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11208302727) (lf 810743601377476654) (lf 8707745998485074772004) (lf 11208302727)) (node (lf 11611234443) (lf 7896161313535881281566) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 1044925283906158628) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135041812513849524) (lf 747675606019473422) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10134659219) (lf 123159530078275) (lf 130849266335792) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 1135024765921837108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061472918) (lf 1062957274601717828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326223) (lf 8560027921910960783380) (lf 3326223) (lf 3326223))) (node (node (lf 7896026202252887867526) (lf 1135006072344838168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532897432) (lf 131956429471830) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709958095064) (lf 6789077433839769534472) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342663) (lf 9076545764274534137878) (lf 3342663) (lf 3342663))) (node (node (lf 105014031999119) (lf 105563585888284) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 1130533258372415502) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 8707754990291166740488) (lf 15906726059) (lf 15906726059)) (node (lf 954852741401444376) (lf 972878680487821344) (lf 954852741401444376) (lf 954852741401444376))))) (node (node (node (node (lf 1204357) (lf 918841536836894748) (lf 130849266335776) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 1080981568782778396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503777927) (lf 1130534358286712852) (lf 15503777927) (lf 15503777927)) (node (lf 139104127590605) (lf 76971182915596) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 138551552802868) (lf 9076843009546522525732) (lf 11476770955)) (node (lf 130303739125901) (lf 1080980470344876076) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158293) (lf 1130534359494672422) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913369) (lf 1071934784022118414) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516339658901) (lf 16913399971) (lf 1098979471933440056) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 138553498976310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 138004547862608) (lf 761939) (lf 761939)) (node (lf 3309861) (lf 828743700665794580) (lf 3309861) (lf 3309861))) (node (node (lf 48930482233353) (lf 1135019266484568088) (lf 48930482233353) (lf 48930482233353)) (node (lf 2056363) (lf 1130533257969762312) (lf 2056363) (lf 2056363)) (node (lf 1597603) (lf 1107960283042938888) (lf 1597603) (lf 1597603)) (node (lf 3178841) (lf 8781541974282720559126) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483101701) (lf 105564056305694) (lf 8560036937906308562980) (lf 2483101701)) (node (lf 1035927981531652258) (lf 7822230222052832739358) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127557845942408) (lf 1130537656955863062) (lf 127557845942408) (lf 127557845942408)) (node (lf 132507192058031) (lf 8560036924712169029644) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758603405) (lf 117660629778499) (lf 8781478932684030279718) (lf 13758603405)) (node (lf 91276186993368266130636814) (lf 954858784151945262) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134705007206549) (lf 138004547862576) (lf 134705007206549) (lf 134705007206549)) (node (lf 7047159865) (lf 675621311187435540) (lf 7047159865) (lf 7047159865))) (node (node (lf 30238650343447) (lf 7526983234382605828120) (lf 9076843027138708570180) (lf 30238650343447)) (node (lf 135802102669463) (lf 138552827969622) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956932425629850) (lf 1130537662458789992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391797) (lf 9076861015148939018260) (lf 3391797) (lf 3391797))) (node (node (lf 972861642219094152) (lf 711654508266242076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091037) (lf 1130511268005314572) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 7969741112153366380552) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 90165322481696) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 819749701120606252) (lf 7305739405685070168100) (lf 1105927)) (node (lf 7046832165) (lf 123158188507166) (lf 7046832165) (lf 7046832165)) (node (lf 130305886871693) (lf 135250333057056) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662515) (lf 1098955282677628940) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 123158993141827) (lf 1071957873766367280) (lf 96217938911367)) (node (lf 3288719405) (lf 954868686199095348) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215052822) (lf 1130537659237564472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3514795) (lf 81369229426708) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879239) (lf 7527055291976643887128) (lf 1108015258624950352) (lf 118207768879239)) (node (lf 3825639449) (lf 138552692867150) (lf 3825639449) (lf 3825639449)) (node (lf 6376054863) (lf 666607513789169672) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 7305649325995941199894) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 1080959578549895196) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304824) (lf 1130493675953225742) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 7231952413996934955016) (lf 16040911047) (lf 16040911047)) (node (lf 702645109250031640) (lf 107756703318048) (lf 702645109250031640) (lf 702645109250031640)))) (node (node (node (lf 13355835527) (lf 918841538044854318) (lf 8560181053094384680996) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 1080981568916996126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 184723389923404) (lf 91269867372582) (lf 184723389923404) (lf 184723389923404)) (node (lf 974963) (lf 1107963581577822222) (lf 974963) (lf 974963))) (node (node (lf 7748434236364146507923) (lf 138552692867139) (lf 1099005860212703280) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 963875885588070454) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106603545) (lf 1098986071620747332) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 6789149498030877360148) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 7822239225953552613400) (lf 18143619768341) (lf 18143619768341)) (node (lf 516147) (lf 1130493675550572552) (lf 516147) (lf 516147)) (node (lf 843877) (lf 8707538817509052563464) (lf 843877) (lf 843877)) (node (lf 3490125) (lf 1062931982679670806) (lf 3490125) (lf 3490125))) (node (node (lf 999903581552459918) (lf 131954281512988) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940565911115702338) (lf 698140415546802196) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1941613) (lf 1062924286098538504) (lf 1941613) (lf 1941613)) (node (lf 123155503407128) (lf 1098979471933243424) (lf 123155503407128) (lf 123155503407128))))) (node (node (node (node (lf 1204359) (lf 123155771842588) (lf 1108004263508508704) (lf 1204359)) (node (lf 1026919682631049378) (lf 138554572505116) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13356277897) (lf 85222217875478) (lf 13356277897) (lf 13356277897)) (node (lf 9298240007368016167116) (lf 6125057699778824273932) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7453250302387237781643) (lf 963877534855512118) (lf 828753594659766310) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 138553498894380) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135043605) (lf 138001057775664) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815065) (lf 8781478919489890746382) (lf 7986815065) (lf 7986815065))) (node (node (lf 117110136316053) (lf 6715317487938654404632) (lf 8781695115361749106744) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 131955087114316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 138005219033168) (lf 1810635) (lf 1810635)) (node (lf 3457321) (lf 9076626827968315326484) (lf 3457321) (lf 3457321))) (node (node (lf 84628054252196339615170568) (lf 131951596519448) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4094074925) (lf 1107970729612066824) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 7305649318299359805448) (lf 7047258181) (lf 7047258181)) (node (lf 3391835) (lf 1098960780235767830) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 86866653634590) (lf 9076545771971115532324) (lf 4630683653)) (node (lf 3288653861) (lf 864791194616905758) (lf 3288653861) (lf 3288653861)) (node (lf 1053954476615417994) (lf 101165472088096) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131957436268718) (lf 1044912086343614476) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1171471) (lf 15033958467) (lf 8707755006783841157158) (lf 1171471)) (node (lf 96218744414351) (lf 1008922876441165870) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834406036) (lf 135250333057072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056427) (lf 675621313334919188) (lf 2056427) (lf 2056427))) (node (node (lf 30238650327047) (lf 1008893188150378520) (lf 8560262136579375169606) (lf 30238650327047)) (node (lf 9076653869361651925158) (lf 131955086180428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 1130534364192292972) (lf 6241755165) (lf 6241755165)) (node (lf 3522869) (lf 82466593570838) (lf 3522869) (lf 3522869))) (node (node (lf 253979) (lf 6420241642551826022428) (lf 253979) (lf 253979)) (node (lf 516151) (lf 137998105182220) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 9002758780282980319240) (lf 1892455) (lf 1892455)) (node (lf 3424633) (lf 1098968476816801824) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4764803079) (lf 918841537910636588) (lf 8707691955289546227748) (lf 4764803079)) (node (lf 3825606665) (lf 1008918477320847390) (lf 3825606665) (lf 3825606665)) (node (lf 1062970472097464516) (lf 90170355744804) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852433461) (lf 9076861010750892507148) (lf 7852433461) (lf 7852433461))) (node (node (lf 9530605704) (lf 138552156905548) (lf 1062957271447273520) (lf 9530605704)) (node (lf 12282405043) (lf 138551351476276) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 1130512371275055172) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 1071938082556870676) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 1008901984243531800) (lf 9003074085033454960744) (lf 118209782145171)) (node (lf 106115288719541) (lf 16107962446) (lf 106115288719541) (lf 106115288719541)) (node (lf 6375989279) (lf 7231790284410349322248) (lf 6375989279) (lf 6375989279)) (node (lf 3260741) (lf 8781388851895389683734) (lf 3260741) (lf 3260741))) (node (node (lf 990895282651873420) (lf 1080962877084827676) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953551032) (lf 137998239137806) (lf 12953551032) (lf 12953551032)) (node (lf 15503777959) (lf 8560117987306438590472) (lf 15503777959) (lf 15503777959)) (node (lf 810731500307120152) (lf 127550328537120) (lf 810731500307120152) (lf 810731500307120152)))) (node (node (node (lf 7305658333200028598407) (lf 123156980588590) (lf 972867685371740196) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 138554572521502) (lf 26941055082509) (lf 26941055082509)) (node (lf 22549241932) (lf 1130511269750145062) (lf 22549241932) (lf 22549241932)) (node (lf 7986798679) (lf 7231862345302922264590) (lf 7986798679) (lf 7986798679))) (node (node (lf 46730922074117) (lf 123159665205334) (lf 8560172056890246201400) (lf 46730922074117)) (node (lf 134702322573461) (lf 7896125297933001785398) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509781) (lf 1130522267014070342) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391773) (lf 8781397857995132813332) (lf 3391773) (lf 3391773))) (node (node (lf 31338296188951) (lf 1135007171856482328) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548467) (lf 137997836484616) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 738665108095631368) (lf 1990885) (lf 1990885)) (node (lf 3244369) (lf 7231952421693516349462) (lf 3244369) (lf 3244369))) (node (node (lf 1297054836638056472) (lf 1008918477186629660) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 14295867589) (lf 85222083657748) (lf 14295867589) (lf 14295867589)) (node (lf 139104396091627) (lf 8707836055084459556872) (lf 139104396091627) (lf 139104396091627)) (node (lf 138549405089816) (lf 972885277557686304) (lf 138549405089816) (lf 138549405089816))))) (node (node (node (node (lf 1335435) (lf 131954482839580) (lf 1108016358136594464) (lf 1335435)) (node (lf 1368103) (lf 1080958479172468766) (lf 1368103) (lf 1368103)) (node (lf 15638143173) (lf 85222218137622) (lf 15638143173) (lf 15638143173)) (node (lf 9298226494919463764140) (lf 7305649320498383061004) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537246859) (lf 123158390030390) (lf 972868784883105830) (lf 10537246859)) (node (lf 1062952877763674252) (lf 1008906383766503470) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974708232082422267924) (lf 138001997414448) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958553) (lf 8781695092272004923406) (lf 958553) (lf 958553))) (node (node (lf 6641530511650192507012) (lf 1008892088638734360) (lf 8560181070686570725444) (lf 6641530511650192507012)) (node (lf 93696104730989123407757334) (lf 15033958478) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827019) (lf 1130534362850115672) (lf 1827019) (lf 1827019)) (node (lf 3457325) (lf 9076689878363098628116) (lf 3457325) (lf 3457325))) (node (node (lf 101715094462613) (lf 1135023664531144728) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 1130484879725854732) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 8707601867903835865096) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 9076843001849941131286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 123155906060318) (lf 90165322580004) (lf 11074084997)) (node (lf 3825606695) (lf 7896026205547059920926) (lf 3825606695) (lf 3825606695)) (node (lf 44535388872717) (lf 108862053597216) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124990184) (lf 828739302619283468) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9961593105863866925062) (lf 16913006755) (lf 9076843010646034153510) (lf 9961593105863866925062)) (node (lf 131404458746023) (lf 1080981569990737966) (lf 131404458746023) (lf 131404458746023)) (node (lf 1761367) (lf 1130512370469748792) (lf 1761367) (lf 1761367)) (node (lf 1139548161054572732) (lf 8781325800401094754324) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 84023517546404981246148614) (lf 7527046284777389129752) (lf 9003074066341757288518) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 1008923977966075980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1130537662861443182) (lf 15101304989) (lf 15101304989)) (node (lf 3473719) (lf 972859988789952534) (lf 3473719) (lf 3473719))) (node (node (lf 1269899) (lf 774704903049543708) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 1062934733606715404) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 891787497708060680) (lf 7449927751) (lf 7449927751)) (node (lf 3416479) (lf 882796790993436704) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 123156845584428) (lf 7305793448880598712356) (lf 4764917767)) (node (lf 10920940896786177097736) (lf 963857187447881758) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 8707854107422429315212) (lf 891802896575283236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664461493) (lf 675618012652552206) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1147016) (lf 16107462734) (lf 1062958370958917680) (lf 1147016)) (node (lf 16308953267) (lf 138550545334324) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 972885282054144068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 738671705970737172) (lf 3162383) (lf 3162383))) (node (node (lf 118209782145159) (lf 810731501045317656) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992472) (lf 1080981572540874836) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14967038111) (lf 8781316786604770230280) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 7305658333195195957270) (lf 3211591) (lf 3211591))) (node (node (lf 86441664234464075638292494) (lf 1008906382558543900) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 680003) (lf 137998239399950) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 9076626821371245559816) (lf 131957033582820) (lf 131957033582820)) (node (lf 918817891968114712) (lf 135247849455648) (lf 918817891968114712) (lf 918817891968114712)))) (node (node (node (lf 1188963496369373188) (lf 138550143377454) (lf 1098968476817162276) (lf 1188963496369373188)) (node (lf 90671650296583557193433100) (lf 1008906383632285740) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430150867) (lf 137999850012710) (lf 14430150867) (lf 14430150867)) (node (lf 135805189939383) (lf 8560027918612425900046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 83418980840614172431630340) (lf 138552827101251) (lf 7969885253729721565240) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 123157516763190) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509721) (lf 1130533262130511942) (lf 123709622509721) (lf 123709622509721)) (node (lf 3522845) (lf 891794094777827348) (lf 3522845) (lf 3522845))) (node (node (lf 48932092846103) (lf 963875883574804504) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564851) (lf 1130511267736879112) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 882780298318970888) (lf 1990887) (lf 1990887)) (node (lf 3391829) (lf 8707691947592964833302) (lf 3391829) (lf 3391829))) (node (node (lf 319523) (lf 963856087936253980) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 882790749048438804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639725) (lf 9076870015751124008968) (lf 139104127639725) (lf 139104127639725)) (node (lf 878296495806578716) (lf 1107993268392067104) (lf 878296495806578716) (lf 878296495806578716)))))))
set_option maxRecDepth 524288 in
private def p27950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x774204813d0ec2001c3da86e301794a0673d8faf20ee41ac63182050b9647841198f51065a0c9426181dd09ca07a449a527f817e48e43b0527d8a8a074a93dc5a324ef171c2ef5257a0a2109492b5275806e124c07183f5027e1d44376c7bb0dd9136626c832f02c949a618084ad0cd10bce17d82f3072517d62f085f4a47f0c04091507d8b02160c013445388a61134297507b89b2059a344d0790d1249cc2c982050b9608cc2ef831324ea4204934905123c23d4491f90610b3641f483d523f883e105483b923f20d549d62e5820504660cb49349050a4bb193c1c952538a3e15a2344c68920f148fe0be85c124a51e963de87a50ae141f631e86c520f948ee10282328d1348ec93a907724ba1054830803120ee49dc8158055048a414434487530f7a1b5491f807ea4ef17241028233065a49da93cc4e723fb47f403f5277a4ae414293ac419247518ae3b2862b0f3e1ec291dd06b24d2414491d9273a05649c6120903ea4df0cbc92e525380ae0f6c26184090eba1d8c3dd87af0da61bbc929526d811e009a91dc05707b608142e591e104663d44189832d21020cf4263875d0ec61eec3d786d30dde48ec83b817d24a701fc001813ea477015c929923b00fd49ae00e80b4a4d3095c81f5267855218aa932c32d0465498e25f84c31ea2473e0cf91cea4c318f42e28634a4bf18f48e2468987b200c41fa84e709261a2483f83011dc949763499080a3fb47f43a9525b839e049a92cc03109cd1a2601883f509ce122c83f85a30d11495e3569076a4ab172c8f052538062107c830525187b617042608408a49f468c3af524d8e9a1d9a925c00b002e492625683010249491e3489080a48b147c22b52438b0a18ea920c32f210148fe0c78faea47b161433144e787b2167424883f489cb139428e84e6a47705d47d7413d87b6102409e83110ec50cf62e084c708110cee19d837f067948e63da86e2a46f003c0058160a46b002c0b143118f5e1bba186c31106ee0c32919c5392463156c2b251a180ea4682917c14b0abe138a916c1691d9206247f34169830e064c768416582d2005c0b242e59a9e36341728d76a457080c0228214a4530d544ae522781ce047a335c5390a061592333c66b0aee199a310c01d014a45ba30ec6210aea1872912c53d0ad11c7e3d9871ea447195c59452218b66087290fc64b0cc948761948323072508d61e383c90469486e1e28334a433039c0b146338ae615d4319521781ce0492344c64b0cd11a16342857f0d1148361e183d28217042c9065215878246ea909c3e10a7214ec1ff456d86f20e041e9456b8ada144c2b552118f9a1d2e1b9874f0e95483e3e3873d8f721cf2906c54522c1075e0dc81d6a41715742b250e9a1d2438a904c20704ce009a903c3c10799481600c8590a407170c203c3db080d48061ed80610811134e10285d10b21122607684d3091147fe2e88067046147f63de86d4a3f747e43b950eb996a1a3465c47818f721e02874d0e90d1a43aa328c5910d6a194429747b78b8a177a366c6cd0f6d0fce1ec83f288070f6c20151f98f761d728fbd1f723f23f1411b8fb2a3f3093c1218fa4a3ef3e9c7eb823d1f7547d628d852d08b13ac60c08175031a3ac28f7c6b523dd47ce1ec859707e524760e1891ca3e30614249899ca3df193429751ed8cc21afa8f5c0e702411c461e38710a3d306dc1da812f03c1479e0db83b90176078a8f2c65d0cb216420f6c1bb03d9478e26686f3a33e1c12360c5470d8104a635986bf0d82192c2d485908247048c007812887af080c01f85b105fe086a1eac3d706ea0f52208c073082113763dc86f288230f8c26e85d30821477e26e91dea3c308141958232a3bf0ccc8e451dd8b46177a8edc5d323b3192c1978686a3af0b7c1c951d585ae0cda8e9c01d02c547461d483ad0439473e0738166a39b0f84101804d004d2fa65f58be90a5d472e3cf8758a393192c34350f381d20e4a04bc1bf012d1e463d787908b7716e42dd90f2a38f173c2eb82c6a38b178c31851c38baa08ca8e0c205046946fe07381608237046c0858026a37b041c08a8026a377099416541118a8a04428dcc5d3236f0f8c20851b587c6175c208519b8372466a8d9c3a107a546c63aa86dd8f6a1b728d7c3a307a546b60dc9198a3571ebc37547ab8f6a1eaa8d4c64b0cc51cde29d84588da31b4439b51a78a7a0ea48d2c6b30d81468e3de8752a343175c11947858f861e1238dc7bf0e351e2e3d0878aa33f1b343c4519d8f161e843a051938372464a8cdc54923330e840eb470f8eb21e7c38751978a8e117a8cac7310f721be28c9c54b075e075a8c8c265058d463e2bf85850c6146362b985750c61462e2e68682a3130e7c1e6518786ba1bf28c2c0b303ad460e103820907254606132829e8def1efc37b472f8f7e1cba8bfc3e507ce14ba8bec2d305d545ee276847b093945e623d84cca2ef0bc48b9517585ae45ce13283a5072545c61d3810f22c145be0eb81d3074e04923d1c2d306351c460dd814903d918e63dd87108c6f18dc2be86388d931b243d18570a2db0acc8b5c7c90e4f1ecc39347238f861c8a8b4c0e7004d459e0dd81eea2cb11fc25b47018f861c028b1c7cb0e0f1e8438347c18f861f0237ec39d07991b3e1d2829a83ab1b3c37e4111837204440ea5161837207528afc43308ad) (q (ReplayFast.packedGroup 6 0x39f2944c6ad209d4a1e3569038a50b14ec22b508d88ce46dc2e7908ca50747ec238410d821a03ba3e1c0350f854a062ce83f48ef74104262904a8dcf0304239c4730dce1dea93ec3c903d149d60f483c7079208b2939c3a122c149c61e181e8a4df3d4c2608f5aa4cb0b640774a9d956204e454e52638b8e13923cfc79f20aa40941219038a4af00d42de87c3249f493c20452558a761164926c51f0ac9492e26184c520e949263bb8754a0e7119c23290728f7b1ef482e869720a9318662f8c610a5d491e7aa81dd1f6549067a681dd1f5148ce21f83f2a4430fcc2b78406a3e740a4827823f207947b68379029048640f28c7ce83234146163bb8474a2df16f481fc4071d0747ec23a47c3887e47ca3dfc30309651ef634d86af211d1ee604f80268f6b463c34047b381ce48640b383c70f5f15748b347a78a7e0e9c0eb47a188ca118c741479f8f3e410c11f902e8f3f091c12c90228f3b1744118479b82e649d23ccc071207d1e5e0dc916e846b06ec11a476f8352492219ec3db067905a60c681688e9f1acc8f641c9836a07220f1c1b703c5083e2a4918483fb07f410741cb836a072a0e6c1b5039907160da81c4838f06d40e343ef87b20fba1f8c3d907e107960db81e483c306dc0f041df836e077a111c1ff044510261ed8408880b0f6c20247098e9e1c2237fc74f0dfd1d1e3d087468e9b1e843b746e78e9a1b9a36cc74d0db100263cf80088ecb1e7c3b2476d8f661db2398c7b90e611d163df87448d971efc365476b8f7e1daa3a4c7c30e911ce63e187388e1b1ebc38647778f6a1dda36dc7bd0db515c63d385708a231e7428847958f3214423a4c7950a211d1e3cd85108e8b1e5c28843738e8e0dca395c74906e51b2e3a2837285ab1cac16a40098d960022901c5c300c2119420351ff837249f2257c05d095d479e0d4924aa3a313dc91951c9840648828e1c20523fd12261f38488a343018490146c18d661b028ccc55723cd45d610191d081df06f407746538d6a194a137c20704dd08c61028230845f0814117443787ca10da0e8c1b903a1074e0dc81d283b306e40ec421d8406087210dc2030435085e10182168433080c10c422d840a08b21ffc3e107fd17b635b85ec8d7f1acc35f46bd8d661af235dc6b30d750b8610482e0842b080c10a41eb837607aa0f8c1bb03e107a60dd81e88d871acc36147bb80e21eea840c07124a941fe02e80611ce141e61c38381066d41461b2839d06cd40fe1028165019608b2815c141004d0bde061802685470bdc1c9429d853a0de4151475980d246da399c5e30c2d039681f80e50e66090c81547338eb20394399905120d6491a83bc3c522e908ce033820523fe174415c82bf046541ae0338742846708cc830c32107251eee1028333238508d6102823503d11d763ae87bb0da605c403f4faf854a05940ed80c09ea30cb41b34ee5840a0cb42ea822e8c4315243104e7b8eba1eec369807e8e8708143a1477f8f7e1dfa631c3db18c5388603a91b487eb0f641fa4d9987520e4a3acc759207d245e102891698c7130c204496189921e2628887890f721e6248bc32b2341245606e87a980de46da3accd9904b603923a9c39d07a51d0e2ea92648e671aac072471787ee142a38ac0e302e604fa252c4a50a5d1c4e2a084b68ddf1ef43d446df8f761b7a375c27b0b36110c2fa44d983461362374c01d01a11b8e003813a85db1f0c3a1837281cb039417680691b3201d493942ed81ca41e483582ed00ce40ac0318e7b207e0a9c2e180651ea23ebc2129077027b05e409e40ff892600dc07f42ed85da0392344c3a5061d1396325868085db0bb481592711b3112f62d084b98bc618f430d44af8b7e11a420342ed80da0372072c6891b3241e420e80e483df08148d041018972145425e40fd873e0a62072d06b0d12366483c925701ca04047a8925520561094211907720c2170c030816d07b6318c0438faf030a3b9407380fd08121d7c3de875303de388401a84e720fe0c049138369024a15148cc41ef80c2318c069903f1cf60a9c389836703de058212fc55d0ad10406212907702f23eba07ec4bf098249040b340e5a0f21a246cc906b24ae108c830842520ee022437180e524aa40ac2e180611c4200d41ed80db24de0d941b382e3073a03f4180926320fe102492784e681fb3ebc2e180611c4200d41ed8c631dca074424981c30202245c37582210f5e24543b180cb081212fc0b240e5a0f21a246cc906b24ae108c83086e31c4200d40438089084a41dc1ed8c631ea2017c26180e50b8610243af87630f7a1ebc3a986e90dde139c83f8faf01fa3b94180836506d20c4c09f80e1024a047c257919881fb00d40718493038603f2072d06b20ee3d44261805f20f21a241a083db205608142e5823306260cb484084e5067a1d8c12f868f0f5e1c5c83f86ef0f6604fc39980e501c60bb4772830112c11b8e83592570112108c830842520ee318c069903f1f5e39ec02e92812056170c153813d1ea21b8c38983670e2a3b9407391bf03df059c2af83c303dd1c5602e83db006e124c273907f0e2a10243ae87bb0f1e13d238ac4bf098242042e391c88e27170c0ff8313065e088c8408715249a4942371c5c303fe39ec02e83db0eb21d443cf87bb0e261d74111840924a20c4c25f8685210104f602e83db0986) (ReplayFast.packedGroup 6 0x45740d2923e817b016436f86ed0dc602f259fc51d0ac924fe899820b21e2395c14e845b04ee10fc49f47a18f4243c23dec49307e91e86127823704964564860908122310a4614882148ee7172c2d38763a47608c410d907704311c562d9821a8dcf16cc10c46e5807e0852370c6ab22b119de08783a70a9245822b7d155047a091c848911907ae1186351915c88b7116c28b8460894f00dc94f44a58c1a1902188c2c10ba2470217bc0e705ee486209fc2c10f39038625384a480b7017c63140038006016c0728b3f1cf202242b78e5d00be19dc73e84c30dc241ac742833d0ec60c4407087a1132605e473240e1979e2f3403385d1046648ec18987151cb600f417d8e6501b605e40e7813f01c2047a370c003251619de02d8003084a39fc33b8e7520d61a447424677800610943558e7e8adf000c59f8e7900b6019c07287bb1d0a15bc73e84251cfe19dc2e8923b06561a6473a46778006039402d8b3f1cf215bc73e84251cfe108473b85970f763a1403387a10d3239d419591cf1cb600dc839456f8f763a142b78e7f21021a6c73a456f8f763a1426085c100ce15bc2e8923b1ce60cac12c8e748adf1e84741840288e70d6c1e6428f851e179c813426d806a10fc11ac4710eea1dcc8d191f9244107ee02e84af055649fa0fac2d7060d04ee2ea8230818309b42c8400380b6039411a800320d603047dc813b084a04f63498fb08277119402e916f1f65030602d800320d608d402e80e508ca03042129081230a1d8420384050cee49bc261908a8183039402d800320d608d402e846500ce03040d5813b0ba2470c91d82a5065604f420384050b7a19dc847413d80ba11943b092391c3e04f209dc0e500ba11940fa904b212612bc1558761247204ec70f8f5a83eb017423285c1080e1d8491c813b24ea038c09ed16f1ea904ee1958faf045903060728003046a0174232805b0276420c82085bd080e1d8491c80c1054a0aac8e190868183387c0608f5303b6068419581648277039402d800320d608d402e846522de4ab2071c1dd098e297a001c0031f52038c21286ad1f61038e7d486ab1f65000e072823508ca016c0338003084a172c211823124760a941e2813b0f7649d4071925f027a418c7a990851c3e10f4239413d80ba1194356904d20ae490421e86e681c7039423282cb06f20f340718f5303ba292209dc2350006109421180e500ba119409d925f027a418c84590850b8210f40d3d283080d04f692f86ad20ba413482b9251087a4a5c3b0413b80b608d4001842500ce172c91d8231078a039402e846505960de41e6813b211619cc58e413b82764174741925082770644044897a81c71194741805d095e10142618f568007039411a805d08ca016c033813d084207ec82a90650d2a423c2ea87bb046248ec7aa9247054a0c4c0bb80c10dc21b9491c91a306221c343b0813b03ea101c070800301c607042b78ee707ea00f40d3929c83f708d482f80e4827b039423292a70f7a17543dd8231054a04f40fd9054827b16f4357813d1e9941d682186ab207141b68fd840683f73d54923817703f6387a740c4b107fd39c62be8616846b016c11a8e811ce241b4835869120e941ce0d58067065608b40b3816506ce41441e0801d001e459c90a85130aba036c8b0850b016a122c21c92ab07e941b6355904ea04f023c1374e7180b6106c355905320d61a44845423580b639c459f906f01124a242e58fad00ce42048358f4f046a07740bc924b1269387e02c8e1e9d033a04837842520d93a0620d841d210539c62ec84eb167e4a8c2134b3f80b6019c8da405b80b639c47408e7d1ce6109459f4e8181ca016c73890271cf2170c83f918f0f421aa473f84231cee497c740843d0b3611dc3ba8773234647e41f784ed08111ed62e687b4a04f39cc20e8b3f848639fa02dc05b00ba03942328b3f20be40bc2128423205a409c23a87750ee6468c8fc8407095e10142b7903309da497c1f7843d2061417e02e8ee388ca45ba59fc05b01ca480c47bc7610eee119423a48f3a4921f0a3d9c59b011600d413d809d23620fca02dc05b20524aa420e92a480b7022402d8425083a3eb4836903d054e1ecc7a7817903ba15ac8c647b38112016c212841d23e640f4153906d1f5a108c032905f09e20614771803d167e1ecc90c80e711e623dc55e83c92119417e82f906d01ca476c839925f20e210f42cd84770eea468c1f784ed092626843d98ee2a3b74a6c82f906d1dc6124c4ca89910a7219ac28e84b4a31b24dc93e8956a11b49b41624b51a31a1eda02dc05b23da106c82082432105016e02d80e509d62d44951842700d242348fb91db20863d5492382a702f203040fdc6e50e1a07ea8edc2430d2e46e48254b518f3e4a840728089211a476c957816506ce0f0c8b3855d16a213c44ca52af865e4ab6349908ea3b7090c34b86a32096476c824525f8b8a497a70fc1dd01812cfe072905f1c3e10fc90c87b3239e0c9c197916720ea144c28f84590ce62cfa846c06921194aae9248470a55340a420d902ca54f420c3559052a11b119c84691b70d2e174c2e79092a54b1aa481752a3882e4a86354906ea53f124c1f8529d8916048294dc7b313294a662d085dea52f1ddc23b52958a7a1aea949c37903ad4a460329218a51f0c04259528d8b9e46da945ce750d5a))) (q (q (ReplayFast.packedGroup 6 0x6f428d81bf040a009c1f0857908be4c1c5df9309043231a2984c3e119ce09dc42b843f1a194c1e28d852d07c2117c983851b0a5a0f8422f827910ae4c245d6843d17694c261f09308a60f15e41f0930704f6215c984c44308823362983c2191745077e09881de862b1b1c18a82b08e9f150c1d4874ea60b175c03a8e76a6070bfc10b53018136072a97fc5f90c0a164297ed19300864b420adc15502b6009a97dc47f09f212d297cc26b05954bde1f083e508ad4bd630185f70b214bce32d865f0b2105761e3855f02ba07b2978c57f0ae619a2977c42f085217248db52ed878e05240f4414b8abe052c0f552eb8abe052c0f6436d878e05640f442898a4a147c271428385120db414152e98afe16042c186690216009a973c27705dd4b9623d84ef09394b8e06480dca5a3152c96852ab8a960ebc35f42cd8a964aaa087c54b021d0b26166838105914b86167826305094b7e3048456a5bb11ec3a452db8a7e15a283cd079058d4b662d3821ca5af19cc95252d58a7e45c2087c10f25a14b4e0579192a5a30ebc8b042b3817618a415952cf815e074a966c1391ee94b2e0e1827ea5931ce4396516d8c5245b436352c7a5764a9c13f52c586b60f52961c48701dd4b061d18472a57f0e8c8d251638ab20ef433d9162a57b01b411652bb872e08341a882eea57316b410c51878782461a752c6bf234a16a4752861a84e709cc173516382721b1c8b181e4a56f1ca415952b5872e0b4c1a1820d05ce4a9c14452b38b5a085a394c7070e514ac61a083d4a55f16c42d686c2a33702bc8cd52ad8bee04a2955c3af23494aa61d78110a54f1cc438e52a588f613b426652a38ab615a2950c22524354a7e30385fb0b214a761cf83d2a5370d741ea51db875a476a94bc53b0ac94a2e05480a1004d1e0e28f845c8da31b443c152898162037a941c73d0e094a062e8822ea4ff14fc8b0527d80da0b2a93ac7a50ebd492e1d5924aa4e7120c077526f84764282936c7830da20bba92dc6ff0f05492e29f9084a48f155c05d81e4a48316b410d523f873e4552919c60b053e0a6c35e80a903ed48860569192a42b088418c5211a49a11728f9c117061547b60368026a0e715dc83951e180c6034239fc7270e7d476e29e91cf8c1646928dac3010ccd1cae16982210e5646c639382b0a2b319ec1699158a35b0e8c8aa50f1879243c28c7c5cd0d0146362f78446a30b19d4363516f81e607228b4c30f070e0a6a8b2c11d22c1457684686c6a2b71d1c3e55159a4221b1a8aac3c107a5453e29f9272a28304cc18d5133872e14cc04d911981f60732878c0cb0f5d430629c8566a127032c16550918b9608ba846c78b0f95422e2d88216a10f10dc2975085815a075a841c6f70de141fe14c82690c2d41ce2c28616a0c70efc37ec3570df9409e0248214a03b169c10b4fb18a7e46b27d7c53f03ad11ce1df84729f43014c02a80571ebd3d4e0ce92189e5f169c771c03f043139f603591689b3319a433182d71b3137f63be84a08dd301ac374816a8adf011406f4311892e4a0205ece7d062204fc05e90c0827f01b409f40bd817a15bc6fe4ea58b0a19a25e7c049179d3a162af91669d07169c3db4e7d817a037273cc04324b539de2d9804d0ec5399603891e09cbb01242d883050435396e2d9804d07fd395e13783929c3f17ac1374d3d8b0a15d43344d3b81ce0bf40924c63809a1dca5e7c5a7127f0bf410d491d8b3e0fca370c59f246512be16b8338894f14f48d24311a2b602f46fe8311094e395c02284ae894f1b848ac8029017a37f4878824104ae093486091192122420402680491f4244cc797805302e201fc36a91a3229e02f46fe86df2282453c20c843f094e4552370c0bd0dc237f23cac5d704611b8612d90f08dbf16fc02b802b08c639ec2034311817a37f418884afa12209348784311817a37f42579119062243042b7c24121e112be05e8dfd04ae43c2188d15b21e202f46fe8d3d1a76096c8ac85a70ee6420410d804f00ea01b47d082fd22823a94797802d02e239ec257429185f20a4205ec0bd08364504188842522b2034c752805d1dc6453a188d14f017a108472b83111f4244cc01a843f017a43c420d84252282456402f8243046a4304231846500ce456c09f8ea48623395c2b79119017a43c403284212266106c2129141229e456421f87c30eaa1ddc12184712182118c232832b22b60c44752456f817a109437044618f021e520fbc5b1043507be16b83c5067102f669e8d3b22aa02f4848803f03ee01a448e91590ade43040f784610bae08c483b86de88c324748ac80bd212200fc8aa8461043515be48e856f22b1247620e81f68f7b02c422d47a1822e4592385c14501dd1bb601f80670ee51b8e2d3821883ef07dc8a746df843211862d8846083ef45040fb8083017a424401f90f11a7a34ec21387730b4e430410d8219074a1b7c11f91188dbf07dc8998089017a42448aa83d705fa45747978101092e167401b87bd0ea247e49018ea501a640740e88e57030a24720fbc42322b202f484891550d46457435783d7223102f687880bd0846093c8ac40bd8f423e848aa9133203a05e487882372182019c12791590b9648ec1898231054a092c88c80390b3e453c05e8ea501a6022449f40bda2aa05e40ee80bd0e161d440fb87bd07ea139c0e08f2f0916) (ReplayFast.packedGroup 6 0x9c91d857910de1ffc12c82991982086c1ab880a90df31040de81b90a46070c6018121023e19ac83188b884db037c22f82050db609f40de81bf10de16b401f821b20fa009c91d83e320c62324438843f04da22a2438c3e310e222a2464c52d0a361164453486f81be117c436852d0a36081436d845904fa0e341bd8299010e21ba438ccd508c633aa437c1bd037e009c2bc85870c8a186a3f0c27110ae1f844384857807e215a3f0c2050a4614a443787e10bae23cc13b8c6704b2316c48b8743236e106c271486f8db621bc46488f39746093c5dd48c984ee10fc6338c6b11e64a3a438cbb504ee0392437c8c9175921b622f80df0a3608140de8523037e021c21280270aca39ec45c485588c6001621f8004900330c41258c3688bf21c422f47e18a5a148c28d8529176209dc630445f871a1f8402d827d07060b1422f8bd1261611c62f1926088bf016c42a8383071a0b1422f837b0fc20a6406f81b908e2212c40082770136317c436841723e911c606f84710db706f40df83e10082009a238c47108be037c29681bd0a3606fc22c86db010e009a42ac7e110de016a22fc7e100b621bc1c1838d10e20b14296845f06f61f8414c847101be016c28d8c5308b229e421f8087037a06fc0138855118a09dc2328bcc94f331745ec8c7504ee11941538a7890e31f8402d8871261609f41bd838d0fc20a6406f84bd084647d2438c38d07064942437cba5046e2e8a22fc86f06f60e343f0829904fa14b428d83e108b2016c1c1845f10e20b1a464c27718b921be1bd838d0fc20a6413e852d0a360f8422c847100b60e0c16288c910de2f44438c4bd261521be4378871087e11945ec48c9974a2e6c41ac465054e21c23f0c471037e06f48e6852d0a36116410180df007e009c02d827d0fc22e940448835084a090c5dd4835974206e4291851b03761594407c7f1103207cc42047e1837e06f4101803f004e47342d687e118ea00fc0dc851b0a5230ec40783d719de086c17e8bff0976070c4098243092a338c2128cde901f08fc65d47e18372146c29481bb087e203c41a80890fc207cc6198243047e311c61b8425179e12d46228bf10926232236dc3e301be0dec0dc838303762ec466a843f101e20d461f81c303e630043f088a7034a0f32238cc7d176a037c02d81bd0372146c29481bf048608dc11f8d0901ca330410191cd007e2f3c1eb802719b2300c68984bb092e204c0e18c4084db2f0c5d84005806a11c41368775000a1b6c04e4bc388c62f0a947c46308e1331e12b8cc6a4a30b1c22f51fd8b96177a73dc37b07060f4a64cc24d04ae316a3f5c5850c3d07ee045846903f51f9e2f184d28ebb13ac0de851b0a5206fc64c833d17ee12d424981730fd61f9c013433d837a06e428d852902424a3c08f405b867a016c3548ca8867b016c6548ba90376329492891fd193a16f419e8b75008200fc64c8c5704a608f464a8c6f194206ac83587c3260e32dc3a88c1723f2017c2638408867b00a412a825d0492015c62b8c9518de01243a18bf7196e1d740b681a3182e39ec19e475d80ae00a40dd9307182e1d7419e51fda4a200a402d8ca917524c5c5ba825523fa315c0248bf6a62f106c65251fd837a06fc12a825d0492315c64a8c6f239a245c9898c99182e05c465091fd0f854c561088298a627015c02a8053193a31bc48b8c16a61f097412a8c95127e315a928c05b195206f40df9251004e080c10292ad98ae08f463752519942016c6548ba907c2326425cc7c30eaa1ddc21f847680b72ea429681bd0a3606fc25c805b004e0f8464c8ca108b210fc9288ca5084a037a928c4eb0a46146c2b188d080b7016c652837b071a080c14c8589040a09f42d08ba90a5a0e0c28d8ca1083e326422c843f0c3618f465882c710da18a4462405ba55a2dd402d841d1939016e9568b751752080c62b803300b61d442118c990dc2328202dc20518de01842e1820318ae06f40dd91f900b649442048c17196e12fc0b5832f04723252956c20318ae081411d8c6ea0fb06f40df907c897312e464c93130022004c13e8ba9194247d421f930f24be16842ef8cb106f6148c28d85630d8a32dc9568b46a61f021c98780d8a627021c5ba84b919322ea413e8ca10832327402b931124be32c2988c46304d94c3e1c68383037e06ec2e285cb058e0342986c57d0c3d12e613e8ba9071a0dec0268299083e012c5fb804116ea32940c4804116ea16841fd84151942327436f84b9196109f613e808701bd4c2603c80de8f67110c3d95307865648da646c44307e52fa62e582308dd71bac3d691cb07e52f465e882ab054e32325e8c52d0a46146c2948bd105522fa222fc1bf0376034213ec37b071a0a7c296851b08be32b45d4930708ba315c13e885508823282983c37b071a0a7c42bc1bd037e215a22fd30906f60e3414f81bd037e117c13c827b10ae2e8a22fd30906f60e3414f852d0a364c1c22f930d10a9215e10c82030af2009a42ac1bd037e215442b8026a61b4c34220843d17594c365da844319b14c1e1bd838d053e4c1c0de81bf239a314e985842316e3314c11b824d16e1314e629824116d94c2e985824f0486314a985cc67046e3212984c37b071a0a7c98381bd037e3224984802704064c2a984c37b071a0a7c9838c8926124c2e11b8c68a61315e410c53078a5a)) (q (ReplayFast.packedGroup 6 0x460c0608392982301143714c0b80da1d0a603c06d2475300e16d839297b30e945ec421384260a72600c04707fd1d662178759084d2ffe033822c97e709941d2802b22ee0a625f8c37105612fbe1fb845684df024c1374be584220a725f0c50702012f6614d8bd585e20e4a5e8c11d03b12f361e383928bdb09a42f64ba5874e2e925e5c1390aa607825e1c52508ad2efe3738219007e10ba2dac3f90b692eee1d39160976b099414d462d8c5a18bc2c84621801a1882370c057080d077e2a981de85ab0e648b7403380661b82100c20105a92dc61cd8b70923b00e448e4bb18b624c0a188c03706212eb60328f5297530eac8424ba58a8a4592148c04505212e861e187ae841f06e41074b97874204423b3c5af0ecd20461f188108dcf013437344a78746129a5c8c04d23912e361e192ea96e314dc98045678aba14142b34b6da3c60782558c55302620782557c4310a66144254ec149078e0cd2512c2c7059602348f644518a92075a225c6150d810dbe3118642863f112c228852e863b0c7c1b7831c91e7010c0e7926b1cf123162d6829304311d9e0258e8088bf0194073819d02cd022e0de81bf01150e2603580d0817f006c902408b84060114013407780f20372015c07710ae022c22f80bf0eba016c03a8857011602fc3ae805b13e6117c0368071071a148c1c185290712096c67c8c2317c21d9c01588c5059634ac2748d31055623ca3b3ccf908ca34221c4c8570116117c05f875d00b601b40388c9d17aa1d9c2328ca0817f02fc654825518ad02fe12d824d18cd022e42b80e301be2dd45c4875d049e2db2015c5e310ae0e24294845f0ba227cc732876704b6093467c8be11846319c02b85ad0eba016c5dd801b001600ac04584d304360bf417f8c070ca605c477282a5017e48e436b807e8ecf215c4f98c17193a32a498982550b7a315c20385ad0eba1d9c02d8ba90db2002c015807f261e05c45fb49f393e6097412d8c9493e7331c654499b8eba037a42bc8570eba038c06f475d808a1d7242bc0e3106a215c5ba8b6d04962de492f8b91118a1b145cb485781c620d442b8c571932497c4628c6b0d8a31b242bc251049a325492f8857118b0e341c18ee524fa1d0a42bccb70b9616842ef863d0d8a32c241acb7118de315c11d8b7481af01b406b48018086035a3ffc1f31401038e04180e28ebb16b414a821881c71d741c180e306f60f34291851b0ad222e43ff475d906a30cc03380e3186a016c3ae8800906b038c61b823f18690a861508c6481c70224071433d855a11a454e8a2481c70e341c1851b0a52038c19e806300ce01a403282c5182a305c5e58c1b048608dc1538c231826497c5e783d71852108c5f78c2d097611a460c86db892e2aba19ec0e3037a06ec02d803b20fa1d7441a8423084a0cf442b816302c20cbc36d48578a52146c25a85230aca304460c8c2123e22fba41ac8351cca304c60b824f18451d7614a88568db7148c294841d0927109426f40e381c6002c01d805a8543346411e8c8081c7020c36d84930256148c294805b01a6038c41a841d084a138419e82a1000608dc3ae8ca481c741f4095838d037a148c1c18529037e08143a18231004e0b2c1f184e90006038c127925f1189038e291812b0a5213a40dd8ca117aa327465b80e318692316291812b0a5213a40dd8d0919f22f846238d3101c7119407146db8926266c36d82051189266e03388c491e7131c5584835a61620d2462c42318a620d69568ca8892716b410c82950106016a150c5290a3612d4291812b09c2320463c8c7517e6130c2498173133501de03b8d0c84fb12a43344077854209f403b8c69195a108c1278d2685430a8406e4811837a06fc1028075004d09f603b851b0a5a115c150827d177e03741c6837b037206fc01d829b01690a86656807718d209f45df80d3049a2e3203bc27d177e0a846448cad00ee034c462407784fa2efc0df8045037a01dc6568203004e0f8c67e82a119120e341c18be5058a20d203bc077184e23cc656407790220a8409589f300ee2f924f9ccad00c62e341508241191123ce1508c8900ca23161208b8c80ef02dc0418076902301a45c682a1118a3222150c2a100da019c06e42a1902206fc0de820304fa2efc022802707c633f45f284650af241f410d82a12475204613e8bbf037e01140de8203004e0f8c67e857920fa04fc10d8d352476118c150d063115109f604c827d17ca20441508b8d118b09046564811991201b402d42a184fa2f9404c88f284fb06f40df8ba1171a09f464482a108ca33f41f18069083a349c0438027040608f463442a197422e340418ba1171a14b428d809908ba06f40dc81bf0542339c21f88c513e50a8604c838d037a0dec0dc81bf0db6473440888c50542026c42c427d97422e3404c806704f927ce46389f3004e312c01e81c318152e8e038832b04592e8603c80b70132035a5cdca4903e625ea53cc55903c523ce031827c9193002c0684871a4920fca437c06d01a121b603780d0900f018c06f47ff837a06fc0438089004e06e40dd88070fb607cc417479580ea1e52271c74309c51f8661a8c47048630ca22fc45f18de096c642445f84820924654426d849e039202dc45f00b604fc06d405b90da09b468480df08be08145da805b0fc20e340de837b037206fc043808920fa) (ReplayFast.packedGroup 6 0x37d41218daea6cb0ea4361536386fe0dd41844e0f8886383a075c0eb02414d8611b824d1b594d561019354a6bf152c361535d88560f841fc8590991332b417c8cab16ee09246384b7b96f632229adc39d240d3c8e1c382d718292f4679181c31c99120e1d38bd0821b120c08653599af63f5c1248fbaa6af09340724bcd83762f32616c60b22c92dee5bd825704b633225bccc2d22c109765bc825c8c0b0e94108860505ea0c1a9aac207053543962d6861e8e17121c3854e359c6a43929a9c15119394d466e08245213948f62d4923d0c3d4d3e2d185a7061142f6120825b2179331e1d48cc693bb19d44ee42f5874a0bd29a6c3a925e61b0a6e1c38103d936c6820909f0476370a5bccb791b62090c12c8da89b632de46d8823f1bad1fae2bb87eaa05b180c30483fe9b3740b46d782371b3540b6126824120594d2e0558026821b0b6408653498af6162430f4ee38b5a3b8a385c2d90e154c362b9930c861b0c3418583a5043130ee61d910a83971bdc0e55347816a036a8b4c0b501bd42861d29168980316ac6004bd586fe0dd418742f985f22f5212ed347212e428412e8da6a68f4d1c6e282471b754d1e1248245219538d671a844321a54d16035806d1939309e8c18c2707254d0e15582a71f91288e2bf85730cc5114605784509433288c1678a1884df0e9c0dc858504de300a693c3b3242930c66938c30a68315145d4533f802e002c093533d8aa604e40f2533b8b1615e433442b1859e0ac2920c29f00924902158c26305614ce650e81f3128d47962a191e50d7d4cde2788131182e2ac299ac2d326414cce0888668a66316c43325227a44e2baa997c5ad04394ab69568ad285c3086c00b857705c14cb607a8ae0a657422c95986ba8d5341043549042a3db0ed48f6532984560cea88cc3990a6a44625f8c22106962fc490a5327836a06dc4d853258aa211ec5578b1e9cf70edc73d530381e64c0a328c5d30ca14c062b99300a0fb1b1c53c907d06314c8e62e87050e7a19d462f532184c60e5c365531f8742483262fc2d3068a317a98ec57f24854c6e006801d02494c6696892fd02494c5e1d68392a62716bc334530f8b5a185a91bc34506351a1e2408686a44f195c5b1517993da26048bc80f31e723b2491b9226a6170b4c174444b875a112a73dc5511cf54c1e0ae8b2aa60703e450453018aea18ea8cac0fb23294ade16e8338a55b0d4c4c0528f8a861afa941c0fb0cae0baa93ec5c90b2131be32592f10d0519de0219226857719dc37c40938576024a1e6c37907992a76976814918de2a72937c225058949ae16e8392a4c30a6c928c0450b4e086a91cc2552195301e2e58c06a40b0e6429a80fb03912f2e1da8bcaa3eb15cc3324715809a1c528f6c1390aa60c6c94181e0a3d32bc41a18ad2a32b465417551e3853e0a6c8e6c04503ed47260228043060d0f461d48cd507a145e65278981025e2bc28bbc3a9188945be0058120a2db15641de81e0a2cb0ea433085430d8529e61de8a7898cf319c57851419d0200fc18346fd878a1bf287ac57f0bbd4216205842ca107169c2d1830ca0fb087c31180b7059140ae03882c89ea7081c10282c69dcb0894950806b05913a061838d27043139ee33d86c69cf30adc90d4e1f8afa18620acc15902a6009a6a4cd3500e20b12601c6b5180534d616582c50ba248ea049c0931c3d2d762798b5c9a6319e48a04d2b890e14ba60bc7050cef13740ca420f974a0e9c0dc85490cee083c3108c171775349e18385b106152f3616b8bcc96eb154c2778b749a3315548b64d138f961b1a686c5470c121b0a619cc3305093426131827e95131b1c3148a8899fb14d407a84f3094533e633c847b09da04e42664cef986609fa675c253214131be637833899cf352474582511ce5338e29385190969066e279819a99bf155458f4b6d8aa62db266cd083033532ee29a8cba99ab4b4418092aa998f152c96883010d8532b6656904324de3712656ccad049209548114cc18bb6190265dc0f503910bd61c382f5053532de1aa898099630a540ec4bd98d660e945ec829b0a360bfc3614c99874a0bc464c4cad9b2608f46d34ca981ea4b92652c5810b0e18c2635c3a50cbe184435e4b898b8e31ac3414b7984ae096c12090ac96eb11ec5b649f393e62e245ba825916f1327616b833499330a341c94c959f7639a41568fda96f732245bd8259171532265bb8c9704ba32aa642c06502c1320664b8c71048a2dda63cc387053131d6331830e98df1754036823098db31b412882451f4931b66bc82391aed31ae2bb85de98d31b1c3148b1e98cf0d344c046f18efe1bc2632c06724753186277917898bf04bc18d4bd18a8a2f4262ec55923d1316e099867b0639312e13283a90c161b0c17f829a988f188c3634c458c121b02620c047096930fe1048c269877110c87a47838a261e0a61bc147205530d60de82d922e5033e28081b0819b033c06646058422044c18645b58c0a16d2619c71f0df50abe1b882ae9863198c1854c2d821204640134bef8a822fba060c38706f20e340604c29870e0de418440cd819a009a483c3090616012410c49039206241c2c84c2785b2009a611c3a522e6460c16d8590984346641dc92b6983710c458f4c198eba0c3a60bc109004d30561638c0705951c5e21587170859304e023842e8183)))) (q (q (ReplayFast.packedGroup 6 0x88e00986e3000a0f3c3b2838f06fa14643598527053e234c1118cc291a7328c00d838f070a095c11f8b8518fe034c1658be8879f169c35b838f0d6a0df41c286b3040617142c880130dc60a7c46983cf1185234e00287650a321acc2938223979e473460284bb1a2a125c47840058eca4efc35b86b50406001411185a70b8a164400986e309260e3c1be86b3053e234c21e88d691a732bc469813f191609040698b8e91a71acc5f3846511c1124e35b86b30c7a185a111c765044610f421f84931a521d745de4493800a1d94111843f0926234c3ae905f1739234e3b28223087a32bc9e282590486332c645906b07ae02f43468d3884474efc35982231691233635b838f070a18c431b85d10589124e09f8493119a31c412d80d316e52336124824301a62dda249cbab04862e9a111c647277e16b4002849311a6088c12493b68447234c466824304462e2a469cc870d3a1aac648933118e5088e121823f19920f5c49f8d2f275e30241118d32919b32ac6388b77048e1a7464b83d719691ec65f18bd704862f4a249c6b50d66235c3f340058eca4efc35b86b304061ec424988d31a6e1d742d6861f178a09c4659843f000a11945f588cd17262e7c69682590486333464783d720d64ed25cfc6b50d66235c2ed929e919b100435a85210a4e096c12b82411a5a333464790810b96302c2748c2b253e350c26388cc91a71ec43b288d3172623de018938e91a71d9421e85ef09261ec49df86410d6e0e3c35a837d0406169c79788c708ca2e7c5f544938f6210043b293bf0d6e1ad42908527040633a469b843d11ee34b42d38cb311a616442e385cb1a86323c12086731726124c5a048f78eca1ec49df8ce91a6e10f420085d9166e11942158beb007e23dc2b98219071e0df45cfc0d3053d23de2ec8401277e10ac2908527196609641218ccd191e399483584e91856350c2638b408f634efc2318cdb166e4efc3b28401197a118c66d88f719d234a4215843f17822e7c2b9838f070a1ec4033823101a60b2a5cfc765087e4efc6748bc10a32149c6578259199624fc8e684bb173e34e424b8b4c99d31adc359930e99b74efc3b28645197b118c35b86b50d66080c2d38cf30b4e118c35b86b30b96176c30b88f70f630e3c1c282c70f6123de21e8b368f63322c65782a915651d969df86b70d6a1acc1018cdb197a33942d3876519d2185c31e8ced08c623845ed476599b64f3c6768463279e33b42df88f7197a33942d38cdb277e1adc35a8203118e499c22087b1175e1d94203805727994f3e47b85ef197a33942d386b7071e1ad41be82030b8a16440098219053e04fc63b8c9b04824f360698b7ea4cf32f467285a70406326c9e685b70b8a172c6768c770bc2499a9e6c6b70d6a1acc679c8e10b21231e59b88c717b7176c2c848f799b62f6c23288f700ba1ad420384050b6e170425f868119e532f664d825904b6090c65e8b7f18ee019c3a1869919e54f2e2128b84a7931adc35a86b30406169c2c885c70bb6185c05e4c8d806a32329e3c6a11985303623d846125c92e7e21e843f181a1d745cf4c938d46324a9e2cb8f04b632ba649c6af199d18e62608c92844733949e38c8700c2170c18887510c7247e49e2937d2342173425f8d2d0d0a0c4c3148222a78f1ad42ea832d0d054f1635a86810d0612fc196937d190d4f062d893c0927f012449f53c38d1a4f0469053af8d224eba9e0c6b50d6639746718662a77f14ac28c84590eba115a9dec1c318914eee93e82030b6637d49dccc87276f09046554cf18d3a351234cc6990d1a32f49988cf0a76b350c3468d3ea7671a345ca53b196e6090c5bb527d8406169c93e53af8d1634ba6fac6b70d6a0f8c6fa46ef8dde17ca9d6c53308f61274218854f08c134ee0248d3a89ab1ad42e984d50d01338667886a319c14eae681868d1a094cc635a86b326614ea665c864919694cc617f9330a4fb1adc35a83e324f94e9e35b852b0722148428c8cf319ae0f8c32853a58d6a1acc33146a58d4a34529d1c5b30d6a1acc9d0c4a90cc54e7e3398896a73b345c34c8cc2a73726049ccca4f03e627b29c8d39119894e5e2b98680a72b1adc35a820307c216cc2c853938b32124421e83ee99a31abc34b8cd0a7231a64692538f887a166c9c6c87108ed4e2e1d186bea7131a7472a5387874207429c2c43d0b36101c00083f2900300f440053838ab20eec8cc86291a271c1c68942bb81ea0aec65d53818aba0f0c0f651cd85fe47329bfc0af08b54df62e192008dd7110c01a86eaa6f737540bc8d669f7b3ea47de823b1af907f601c81fca6f308341a79038a6ef26344a4809b12414dd612b825120894dce0338230a2df005c8b7537187461af2769cec31da23b1c769824d084a353a8f9c2d706b247ca9b7c3a318894db60368be8a6d70ef40f244cf8ce6133a658c1b9193214646584cf98aa633e2310c1b90c414cf61da933c8acf14e42b352e9873e48328acc5a323f90e361c6802b0bde0dec14f4f538ae64ba2395c3b30e553a9629e8ea4944b3d4c512479b876e456217bc06b05ed0ff61ec879a821b0ff40868026a6d3093c11b90ba8397072c3814d9d84b2095c1258d9c950b0e6c5424015802a002c05a470b820a1c2a9b3cdc10476427285ec5af07fd37d62eb8590980311546004cb1874a0bf46584dafa17a) (q (ReplayFast.packedGroup 6 0x13be0ff8d291a5a3024624875d03021b7c5de449784b60f3e0ff899b171d088e0ff8005272a088c24b83cf195e32ac3ae85c5175632cc36f8c81179e2fe40c4841f194d0f3e00293950446125c27785c5079d13be0ff80050482321c6458c8f0eba095c5d38c730dbe2f3c5fa8189083e320a24bc38f070a2ddc5b98b8b0b8a0b1c5c984630552176c5594223a762176400283910e2907fe0ff849704462e2c5bb84ef092e07fc1118b8b000a1b9c2f7838f06fa0a7c9ca85d517322dec8e693b28447001411186e70bde0e3c1be829f092e034c32388cc8447001437385ef071e0df414f84970c82001437385210162396c335822289c7105c00244d5892a2d3224bc00503fe4e542db927d0b8a172c2118b8116ee2e4c5b985e108c60aa431591a083ff17bc0ff8005272a176c32341ff83fe148428c85650445124e49f84b683ff124c00293950e2a107c0ff85d10721124e002939503fe174420f93b8872301e41c78391070a2dec12d8c88854b148428c856884471acc5b541ff800a104c20f80790bde4e542db86e7071e0df414f864103fe096c1208c870baa2dec8e68cfb1a5e34b469983db00ae166423185e10c92101c46e927483ff001420f85ef0c821b9c1c7837d053e104c03c93950b6e1c541c88385193e32cc65583db00ae118c2f08595080e23745bd8c890ebe47342ea93a90f4900161018005092637d42c980750bae07fc93e82a500f2088c24b8ce5006210f41f9875b0db246dc21784d7184a014c03f81751891125e1018005092637d42d8927d054a01e412d8cb50d1a10bc26a8cb889270a94002927d2772092412d8c70879f090464341ff83fe001493e82a5040632ac65782490b5a37d463841ff800a49f41f182a5277e1ad4101825b048234a46438ce9079e175c94f4005854a01e421582a5000a335c0188223277e080c2d3849319fe166c21e83f30eaa1eac0ff82710bea125c68041ff800a335c111849319fe10f415280310b360fcc3a885a707b21adc35a8203203a1b8c00985910b9607fc63d8d03048a0bfc65f42a584464efc00286b7071e1ad41be8203054a169c93e8cd717023cbc2498cff053e10f424b8d01118e034c27144978d6e1ad42e285910d66235a249c00524fa335c2d38223277e1adc35a86b304061d746748bb3087e235c5ed42a5800a0a945c0800519f6327c24b849289c7119c5ee4497800a33ec64f849704b232fa24bc005092d124e1218c7a854b080c152849309c62e3c2d68df5276113be1218b7289c7106c1f193bf0d6a080c9e084e30d461a5c69c8d4519d20f3c2e9929e89c70f8c35b852b0722148428c82031a3a34842d6868d0ca23492249c2a507c6088c9df86b7071e1ad41c285190a4e080c6948ce517161d742d68bbd1bea1644655843f190e173c69682c70552106c2058089047e346c554894f199213bc99884b3154d0a961f18223277e1adc35a85190a4e080c152849309c63394696843d0b9e16442d88d2f0836346c25984910a4214642b28b3a89c7138c676841b04061ad435b83e30b9e16442d88ce089c7106c10186991bea16c4111843d09c632d469f813f040637d42d88bed277e14841c285190aca31348b38a5704b207746678917185d138e34c80690bae46dc27186a3194e096466244e38a42149c48b84e28d330f8c35b86b504061a642e785910b621b24648841b0d46320a364c243196a1a8c20d8ca68d33323c1218cb289270a941f186b70d6a080c5c58b930b9e16442d88b950d1a1a8c5cc84d5170d0a962498b770446124c5bf843d1716188c2f793bf071e0e141528641155a1d941638b7b00de1d0c99893b31731124e11186230bde4efc34c85950d92190436d843d0dd6106c3b280d309262ee42d886a3178d1d96311838f070a0b2c3ca8aad05561ec236dc623071e0e1436d80d305961e541218c768db717bc1c7837d053e2ebc220827b150d1b2636d85b104464efc31185ef0a32149c64d8641196a10f420d86c9194d1b6e01f82230c4617bc9df8385040637d410c8c9b0c82464421e8aad0c522cda249c0050406124c01f821904e214841f182030a321adc29583910ca21654111843d0bea1eb48e587c317921a5c20d93c28d33088c2f78ce5087a32ac6728623277e146429386410836346c34c85b11a5e1b26259849116791a669df8623070a080c6fa8bbf190e46441548aac83ff16dc2e285c70b9634046828c7b0bc219240ff86c88ce34cc42ec93ae854b0a94154879516e5125e83583d72755124e34c93a68447001467a927d1a16088c0028cf524fa342c1f186b70a560e442908519040616c4328933127390f3e35b86b321c9088e68a868d0d46345c26a8d06800b00141118d0b079e1a7468a43cf9946096c12c8b8507ae330a111c0050b4e328c1118e5d274a338c9988cc304ae4f2a111c005277e169c11184931a22328c3ae8bb703f62f7c68a83cf278e302c3458d16879f001468a93bf0b4e088c2498d11194617bc3b2838f070a14642938c7f058e0aa411f8cc3179e301425d849710e61b149e442238b4e00143b286b7071e1ad41c285190a4e080c68783cf1a2216fc2f082230b22171c2e58d1718fe19c45db8ca3058e0aa4120823f170a330c06983d7179e2f7c68a8c05097611a436d467183fe166c1ed8c8d0ea247e4364867126f9) (ReplayFast.packedGroup 6 0xe749064845892e18ea277c0cb09dd207e21f843d1c251fd640f884503e61fd2429c5090be9202e405885316e2229a430d2ab095a4b42420cff51c1e4032416c675273d2066002829a8a43148444b813110591e660988f3c848f32ec07a8cd88447091c11144bb8c120b321f3c3e107ce150425d44d5a55615e42c592d1235e0f541df8cd524d213541b2468d921a22e4346881910822e5c0878798908322e43468819074224341ea83d319aa20f61df83648ec700143b148118a6a203e32b917a90070eb430586bc8f4b0eb48e74799a6764aaa315c5470c551276902925b09391b7e13180bb184115261f283e10a9202bc22c469986a23ea2346c58b0af216042c3890307aa1a640e0802500261a3408f81a909a91a363d286df0d32222c34685810af2006c009821b04621e644018f091df208dc77648038af2162c33286690fe3150c3d8c60b257d1e961ea86df0d3207043d2479987c20f9c32a8657121a1e6447447a58af2004c10e886110f6222c3468581004a006c118820d059e408c76f8221023e0d6c44f46dfa35a243236dc60b17691a6636f88e903821a342c080250036004c3d287f1024213cc34c8357113e48ec36d887b04423bcc2858581003648ec3468ec5101e0f0c2af81ed0f62200c77d46db804a006c1e086db019607a42d881668db7160400d923b113e23a43f884f30d1a00944208161025e3ab47578eb90486090475d84251a991a663d287f106aa0e74346858100361a6444f923b1dde0884903887a8d331a345fd83e11e1a2ff41ce85790026162c16b83bf0d32366461883071d020a2c14686db1c063c4c22188d08f4b0e74239801b0b02461c118887b06ba162c44f82210d060d2c33a90b08dbf1d3c486468d9022206407886df0d1a1e943f8481181e220423d2c0f311161e9448641d9875e0762408d2d11219200e33a889e8f63009400d832f20f51b7e36f88b88f5b152496747a587c20f9c33087998a8612ea3b2c2d3068e19e48f646df8dbe24323a1d049206a09046d146df89aa16042bc801b0026162c1d191ad08e621ec44f91c125360f5410d86830356088433a90a7206e09346dc46db87ca0f8430a80b1232d1b262a184b48d4b1acc0dc854b22fd1a6616b8357061517d62fa88328d1b23a407a87f08ce319cc480465198da3ef2324c3a1073a200a26ac3e307c2135231cc6ff155d18ae1f283e125bd17d63ee81f31015165629e86b307ca0f9c0dd85948bab0e048d745b187863a122ccc381053116562ae852e8a4f0f249754521825e04cc41e451991e2195c44744ef8792459a271c53b25ed137e1ac935289ab022421444d388823fea01dc03b182513161929060894b15cc2be861a892f0e848aa44958cc247ca249c59b19190f3e1e78f3b098a40221e7c4c309823d1a123c24f048d0e4605886e6848f088c12990c88447442412590e283ff14f49c5404d809a00144089304800b088c0ff8d07000a4e5438a839119860bfc68a86a30d1e091a1c8c69b0d5e091e68b85c71a15088e12381ff0446342a123c41f0009088e11181ff19861a949d180048447001412393950446175438a82ff19e219c4123c005272a088c2e581ff1a15088e0ff80050446107c6854223844607fc0028d170e2a0bfc3468d14844700149ca85c703fe328c63f82431a1507fe002822308420e44002939503fe0f3c2ea84ef18e2091c64b43cf872207fc6688391272207fe0ff8223000a16cc28c852707ae124a0ffc521000a16cc11184170842149c9ca81ff0baa137c37383910bb2396c35b83e10d6a134c2528497079e2d7c26a8cb31a3e096466683d7127e34fc24a8c0e89ab0014111841708424e540ff85d50722125c2318cf70d2e34121e7c5210a4e137c1e7825909aa118c2338cbf19ee34145ee84c5183a0cac0d0879889ab34046a184c11a3d125e1c880050b66088c20b84211cb64e540ff85d50d6e0f8435a84d30a42149c26f86e70bb212945a98b4d0e2a125c1138b010cf613b4692449797fe418c59043cf993e32e42608ca683ff001472d85b30446108420b83910bb21b9c0ff84a5079e327c6388cb3194e091c2318c97169a0f5c49f8cb5092a2fe21e7c0050dce0e442ec8e5b03fe12942d98223082e108412184ef18f6320c64783d7127e118c64884d517e907fe002822308420e440ff8ca70486320a0ffc0050b660e440ff849709c6397449f8c9283ff148400285b30446105c2108527272a173426f8e5b072207fc37386b50d66198c1e74497800a16cc1c886b50d661254331849689df090c12c8c7289c72fe41218bf4892f32d41218c90879f1a8c69c8cb50c1a2d7c121863918f50e4611181ff000a4e5438a85b30dce0f8429083850a32149c2718423084234a467d8d1b0eba2ef41c883d7127e32c469784b71812396c24a860d079e125c2e68d3309be13049de8a06892f321c655838f070a0b1c69682a915710f3e68d8cfb0d6e1ad4290852709a617546968d3309be118c2608b4a8723088c00284231956108468d9395199208fc64385d50d3634ca111c00504460f3c1c893bb000a4e5467d85cb193e090463d4391879e088c1c8825b193d0e460028715079e080c2d98df50bb20e42111c005272a088c2e58b7b000a16cc49f871505fe0f3c35b83e10d6a088c26993950baa172c277849721d5))) (q (q (ReplayFast.packedGroup 6 0x2e744314b9f9df23c241218f28973b02240088023023e1fdc1068b9d01e620825cec20504063b7c76e82431dcd2e661ce888c972b07cc4848b11108d225e1ce88969727227c5c7cdbb0476425a44bc5830af60814103858d040647dc33285df171e2e2c42688971f6a3e9c31e82cf058e219a44bc84d040608148fb8011040e008c5c9823704ee0b3c7e38e0910ce18f444b4b93840608148fb8fbb047635ec34f84251fa92e3e101820523ee160c2bd82070bbe218c1068fb51f4e18f416782c710fd2e2e10282031f963f7411b8fb6970f0f0c1d191828323093411b8db682d305a40c2818f032235520b4c1691baa060c6ad416982d206047884b85970a2e1c0ba81811d712e1e5c28d5b02de35b25c2c185031e05e46a64b81831a05d47be4b7f8a7648425bdc67b16e92de60dc86b3075e460a5bbc88d0cae23b25bac2d3246d1e8633087a096e717243d44b4b85961f9c1624b37878646ba3d1c139068e19e41da87a296231574469491192221bd2559c3c9019607a2553caa715e52ab62d191a8954f2c445538aa999aa0f52553cb0d16220e848cd92210ad621847524a87874214fc7d79161144b4e044708ba092034b944808ab087cb09941f24a0784ca46ec1f2c2c523020f9414c499b982e078248bc3a90d7d24463809198893b14d407d849c921b04c45ba49018f021c12478c32b17fd0a4e1468293072523a642d820d110923860468043002523768b388d786ea075a469c53b0ad123460238c0107fe16bc36148cd8bca024421b4013802639f2086c0130219231e0098b789187004c9a648bd802630fa45cc013184d22c600991e482b3004c0ac48a9802630da107c013041d033600980cc914f004c61140c18026030244bc0131449022e009808a8fcf004c3f3462d802618b20adc01302b5223e00991bc9117004c97a486580264bfa429c01325e5046e009811a908b004c94542f780260bda416c013241104a600981288b23004c2c840278026009a40cc03f0435204e430856a9017172c6324801a67227123f2c6b50d6616bc9d047b9904e0b3c412468d846e09345b9462b800a31c462c823b16ed17d65a98629157d165623f84f70965071e07a81c68b17004c1e2826505ae41dc61a81bf071a4724013934524dd0a0e10682828b03004c051934a8af3004c05387b88a47148c79c8d7d02e23b22291ceb11aaa05bc6b344ef80262004013809f023d0f9600985ad0fcd0f8e007923487c34d640f78d8704823f120f7c25b048635e20b5c35903dd004e34684e30025009606592ec80430f24849401b8abe13ba009c3e500261a342b584250c8a006a009c0130d19006e0b588bc802716042c5856b09fa204c3408025003616540b183e307ca140c315802100264aac9689319060a037406881ef105a48ec405852107c244146f4824521710f86231911b218609146ff40138a7a15a429185810b1615ac27e8681004a006c2ca81630d660f8c1f0842b0a06004c09085f50af21afc99d87e5105a0cec16b8773060d1f961f283e32012407c6c790111fe23b6c23181870fc915e62c0858b0d0215e4009837706ea45d419c882d1b1e3ee41288ff08beb05ac40c85f4901705ac454462b82d60da4405868d1026004c01091db0c5633548b448198b2a204e0b588c2901716042bc83e307c2177c21547dd816e1f723fdc4c71fa119c61df86708feb0d5c8ea47dda68632523cfc0ad05311bae1df929c82d705ac34646a5873632ea338c357095d1926324904520ae095c6cf46498c92376412690cc8c934dd41258dc68c3f1e7c30f824b049e08dc856461f912e08e4675458f9b1e161e7ef851984823f3226ac59b0dd50f9e1c7881882d715ac00d802102d614f41f3923f25d203442c7891087cf05ac29e857907ca14ec2c3861f0c8624420b5c3e70b2a006c0b5856b09aa008428491ad01a2163c3fa416b8ad2156c1f3859502d60cf61df91ae82d716042c58681105a46b4012801b02d616048e0802101a20f941f18f472012407c737833d1f990f9e2b58509122215ac2c785690ab60f94488825f09aa161c2c08579004a006c009858b0042034491f91550c86187c1ce811f07ce199434086490ce2146479846498ff61a9440980f90c911a9644588f08b1f0f942a4c0dd084a191222cc0b108b1135626a919b2496161c2bc861b094e244226ac3e50b0e15e426a924b0a92187c321452181ca4d849b343e58b0e16041f288451186163c34683e50a7e15ac2c385810af2009400d858b0b2a1a941d7855b22c21afc31d81630d0249a4256933b03de1f7445886730a420d547c2458f8d1a0f942b5850525aa4cec95588c287cb0f94652880b0c56230a271c5090ad50f96346880b194a18ac271860d07c20f9429d84590b02161c31d9155073a004c2bc821d0ad2156c31e858f07c6162c9ae80d30006223c106886487cf15e42c5866507cd20ce1be83d29017202c2c3858110a620ca445c0f50ff520ce41985870af2004c01080b50c3e3294346856b1116037a429d23f0c7520ce40585870b020e8c8aa863a90171a342b588a710a6229c419880b0dea1c0453c80b71171202e3468ca51016476c46148b98d1a329400980211186476c9a348a78d1a161c2c090f10c75227e81290390482365244bd097047a432a445c4250c8d21ee21f8e5090e7) (ReplayFast.packedGroup 6 0x1bbe35190208b7316e46c746af827e407a2f9c519049e40622dcc51904b640622c7c6af202d14662dc90110a3239bc02e8fdf1db611942008c4f0846107c6c79017005a09040c48fcd00fe1b4c8fc8405079e01c484088291fe2092c7dc45198a32018c036858e8a333f7c2f98fb90846363c62788290a3117ce7ef8423049a363a2f0c2371fbd16e620a90088b2f10f42f085b90b2e118c2f993850dde1d7a3d5ce5d204117ce2f087550f5617ca357c6af1fe1211e1d7935e908707ac0f4851311ad07de17f81f690670cac19080ee871b06f4422838c8447088c072482b878a099416282250d660eb44158845037a49aa415c3ad0d660f14132838d23ae281a267c551099d0a4e00282928f4313ec3d041c78a6a071a408c0fb102120a60028c628ee700143b947f5877e1fd224ac3a90929067e0cf8d3a83fb167c0fe48278b46487a412c55926d503061c080c08ddb00143764821954e278240dc44f119920662d3881887cf0df41f34805800a31523fbc00516dd1fce0028c588fc70ecc5f847e18b4e47f23eec3a31d491e6e2a8879a8c0b044c30247d9874e231a3eac37f1e451f4e1da93228f9b0d3469847b9800a32623cfc3bb1a311d2e9ca8e7685f3001417c438f876a317a060c38f01810b7e16f86528d130eb434447438d664c5a1d5c3ab0f3d0aa63ee8c951cda0aa473346db840a080c31ac89f046e09346d443858b12160c2bd80190b1a007c45d8903235a0e1429e863510fa034442188df0ad202ec2ad862911f21a043e646898c164d52341c3ad0db514161d785052555165618083628a0b15ec2c692d5266509f61d4827c89ff0f1419f438583761acc5c342e989fe15aa104c20904061a22150c55d03d9076627e856a82c3152c0ec411f8b1a047c1df85830d060ba415083c10786006401183d506ba05841c287b9040a080c33a85050faa04bc7ad82371ecd141610282cf04421f4c0978f66870b19d410290a71eea0884413812f0fa90ba6150811f077e213c1df83c110d20b3c1c282e9113607fc4514385877e16342c186830406412c101889b0d221b1445184a71142410c18fc63d208d0ba61df858d0b061a0c1e08869059e081444d88a305d2429c3398693112a13f484f42e9847608e41ea83bf0cc2224c1e1882b06ba0c043ec92d109e620141cd81f3048d0a8608f83c1077e0f0c1508825105220ac413820504060b3c110820d20450a86150811f07820efc18f884b10ce21a41cb82d3041a0d0c174872d0e720e143d18874870b21a42c1857b0b1a080c3418675212a21dc8e88668863f06dc08f83bf07620e1418f859511450c7e1c2831f023e0f041df83c307621414440874b113514162c6811f077e160c34183c107860ec4282884d0cea0b3c7ef4505836e0b4c3a585048b2b218c99a888c870b047c1d88559063e1c0c0f183c10b12160c102863b0fb90c7e18f81b7023e0f041df83c3076216543a183850e9716342c186830b1215ec00c801f03fe19a48e8863b01a21d2c44888950c5202ec3e6c6731d4d1d2e0db82d326422164360885a8e8715ec2c6888d110207fc33491d111062214360c6290176458a2cac887036e047c1df83b111360b4c282d32110b90e16431933511450c7e2ac811f077e0ec43e2831f110219d4363862911050c7e08f83bf076215ec2c6831f070a141445187d903fe07cc33488131009141639d87c50ab219d43638c5f0c521f8a1c2c58d023e0efc2c18683070a0b4c39d87c50ab2047c1d882030f4619d41a386c706320aa42b5904b09fe23a21c2c57b0b1a228c0ff8669070714142b5431f8e76226c33a834705a64852150c2a1023e19540ff83750caa221c32b928f11c90a8632a811f07820efc1e183b110c62ddc1509349111a211c451887f05a606dc990873b0f46242447e8541070a0e0c23f85950ab60c7a150c90f07860efc1e083b105410dbe31d86428543223442388a310fe0e5c0db855905a619d4131874b0f9a09e61b786c6823f20cc00882070032082400f811f07462de41c9802b00b617bc36080b4823f15ec2c688970e860f5443182a1073a0e843f08665023e09e43f98423084a20842b58b8b110e080c1068eed211247c483447f38bde081432387f3173e2234079881a84f3047c3fb827916ed20862118425020109e6101888d10422424079853904f207cc12f88468fc302243a142a187aa1d0c44b85ef0022081c00c8209003e0e4c28d81b90a5a016c05a845711da02240dc85ef0a5a006402d851b0022007c05a84570372047c3fb82050406108c21087e118a60a840c28bf691db15ec00880230b1a0824101835d07ee048463a411f8022008c0d2811e8e870f4c1ea83a1073a1d0c5ca8ba710c62e6444686570a0e23b25d3c88d104203cc3fb4b958022008c4318b95023e06a45ccc2050406223434f820d1b3641025cac205040622341068edf1dba09046a842799d8e09e476148978056460c5cc839d112e22341ea835b0e86218c1068583040a081c2c682030cae228c4768b95059e243c43f82c7174e1a0c33a8da4974f0814101824104b640bc31e9030972b080c34f850720811d0e2bd858d0cca081410181918e860644852823b1b95225e1d08821112e0e84008801f0fee2e548b44b9d81960b125cccb99084a15ac4844b998056460c1ce83a11732)) (q (ReplayFast.packedGroup 6 0x153c24fc6730a1e127a332c579166e208a316c4991062157491288c08b231e1c3bf849a8acb23fc2a88789099d1526281856a8a1f13243c2877c89a30f7c1ed867309a1143629f8564894702240d744998ad613ac27e85030a12126428184fd09d614343bf850f0b2215242a984a30f1a1c24098877f036e0f7c1ee916d0e8a07cc299862d114a4b4c404462d87b207fc32a849f01e2453c406936f1039152627e85030a1a1dfc28784eb0aa6128c3c68709233e1f1c09883bd0ce6209436380b70c46152447545fd884a03722c8c4fd0a0614343bf850f0b2223bc2998535118223548cd88228b23154c0db85968a1f238c47f850f0a6617f4465450d8a0613f427587870b22143425188e30a66232c47f85fd915e4dbc47d45918a0613f42c885570aa623622c8c78709d606dc1ef83dd0946238c47f84610a1f13ac1ec83df093603c407a92d11029128e1ef83db0262132a24cc3df07b61fb43f4855309321e1c2c844998ff2126429985350fbe4b4c3e7449987be1fe429e877f07b2126432a8657122e1f5a24fc49f0a1e128a2f0c28b05f116e606681f08b3f45943308c188b2f0f741ef87448b2319cc264458f8bfa03f22c6c34d068e25722c5c53d0d850fd62829293012d0f3e1e783f48b13040c28245878aba05640f645838482093481b41a383460cbc1b24011802220aa1c6c0110719160600888e08af70044512457980222a1a28cc0110b151416008857889cf00442c040138022004a086c0110219115e00887d8870b004446142f7802222c20acc01102b109f600888a8841f004410740cd8022033212cc0110c59056e008815a8413004444742078022222a102c01110c9080e00888528237004408d41ab80222112094c01105ed047e008812881fb00442c840278022009a071c2930431008e92e86be803f0ddc35c8652802300441c28022803318a436f401180461a24008856b01f900460118689023e082421282050406187c0d58367040e0da41d4864701c619142c4858300221acc00c801f11720f1431d42098412008c3448205040620d408f80230d6600441038019003e21443ed835504b20da41b3874f075222e45e688ab243a0f14193882f09e621ac167827d116a13f422b88ad02623dd213ec205040636c2104c0230412008c34480fc84131a24008801f04fa14148b440fd823e22d2011c57b040a163410188bf00460f541ae89090cca139c0c8838316ed008e48488bf023e03f405688bf023e0e7c28c856b07a60efc1b285030af60044011858d041114661ea88be89df08fc1258d9089cf06ac2b544d58aba4b6a22bc67311590826090820884fb14f42bd858d244a15ac3048c450a3e1aec13e845689a7157491240fd840e080c07e811e892719d43cf43fd874e11421fac81f1c190f3e420881f09a50cc633a80068413198c10443118ce6001a146c3c90e8509661028203113e1b6c5c742338dce012408041fb8a8e1b0a07fc6450bc6191a04ec2111179019e2e4803380e646da003c0070066363a003c0070b724062019c00720321eac04e80bd00663f3403380ff203e001c80c8c4f18a21d742d6803f1dc63f7c70a821b0ec6231414682590bae3fc480487b9098a07ec5ff82bd1cdd00ce0038033203103fe7ef80072032313c628825b0486093c12c8d8f1f9a3ee47f8803f118a08ca04ec007203214647ff8fdf04b6090c12782591b1e3f347dc8ff1013a38543d984d50d5e39ba04ec3d72042001c80c8c4f18a20a44119901f013a402420d858e813b404400390190a32165c7ff403384863f7a003c0331f9a17841988d8f07ea0cc46c7841d201220641718f2f04e200cc7e685191ffe40441e78bcf07ae3b6c810803706221d443aa875723f21b748d5937d240639bc0698e15087e027400384f101fd0f3e3568ff0866300cc2c3419d8db201fa019c3311b1e313c80880331fe209447dc819d00da15bc3b9419d86620372019c3311b1e42047a380530a323ffc1e7819d1db600dc03f86d523460c448109159006638548e6884e806714647ff843f0066124c1f88fb9017a122c17f8bb10c16199a1e7c3311b1e067476d818702e23fc48408f4686630cc406d83311c2a313c3768fb9027e3f7c80f901104ee14647ff885507f90cc60698e6f06620f3c1fec41d20110f3e7a380590a323ffc62786ed1f72167c2e58c650626067476d8401079e0fd62129016879f0f3c1fe4331989e1bb47dc9081109506762e582050a32313c62883f5097e21646c7842500ce319401e841d202e2fa41e283cf01ce06745d68331004e0bdc8b3826b0a3a144c28f8393012e073c27787bf23d50fd63778bcf1f720fd45f480670d46363a1fad0110a323ffc3778bcf1f72167c01c90811e8e21646c78425034a405c20e900900be216c7378465080a1d7c8d183f509ce122c810830106d2125c091485b8a323ffc09f80d3203e4c4470a48598dde2f3c427c6a31f71213605b80dc8ddf21343778d8e909b313c3768fb910973fc41258fde8a33146480c884b0846363a28cc5190f573ee41278fde8a3314643d5884b1b1e10842c7484b8a3216e480c86a31f722f3c377cff104ae3f7a351c24d1fbd17ce9448b908bc317847dc45b984b63f7a2c7c6a3202d14667ef85b90842146480c85b9202e17cc7dc858f07ae1bba2c7c58f2031) (ReplayFast.packedGroup 6 0x1216242867d05bd1dc6930829e8c031dc49a882570f690f9e35a860107cd062e9168d4f1afa062c6c247d18ae639c23e7c1bd21e51efe83f829c8f73191407f863a8f6b08fc6d647b39e4237ac0b88f928f43150c3d045478a2a2f0a1c2c54707091eae1d68515090a1afc3a391a4851b09941464773837a34aa3b8cdd32156090486447679a7a211a04ac5e9012a10da2c6c58d0ecd055e0af8157004d1d9e4b4835315911d7e9118ad68c270b5c19f46018c26180407e40bf8cfe19f405f45b9879216e2330c517012d121e00e8487210d05ae0a8816a829f053c33047478c2219a2377c60b230113860a784e100d206ba0aac2dd0e8503362af83c922ce07b40aa80cc8dbb19d43f146658696349a330c145004d193620684288b63005c00581248b2f00740748e568b232d744d0457184b2190a27fc22709fd15161fb85030851144616e833e89a318442ff80fc89431ed4163449b8cea2bba24cc6751611029600480a488d70d347c243df8d6a475a1eec0ef004d029605285708013029400443db8cea2bf21e7c3cf10810f661698d268217042c585438f8cea28fa198c2d715390c2605d879e85d714fc7d7916100860f1c2c3808d0f5d08ce2a587b083f717bc184820b050d06c610a908b0465042e34283308207177432340a5893222dc24c80a507b212640fd889d014a06d41ee83df071e1fbc0d88b8d107e15643a387410216239c33a890b0746150c3d09155020622220fdc499071e1fbc960890a83630f6c0fd872d093223d41c787ef0216239c05281b50dba1344275812b011206bc0d880f1022e0d041ad8889113a0e64169869f05d50f6e24c83d901490e3e24c80a5036a0f7c1ee88db0aaa0f6c467853703f6144437a870908d623d41c7883f03e6466462e82d510f2227437e888888d7029424c83db119e14dc0da84f10db90f6e24c877087b314dc4858767119d042e052849902161fbc07a853507b20f7c0fd877d09e6126a1c7c499014a06d41ed83dd0b62006c05b88db10f21554314846a83f7126405281b507be0f74330410b8932042c94d88888217029429a8499036a195c07d810b0a8a1df441f86ef171a23d2088c49f22cd042e05283d907be03ec250410385a60d1c6938878816703cc1a9917c814b126440b81fb014a20fc2c883af016604443f784f111ea165c45b40b38932205c2c892ab059a16a4052883f03f613ac47384f309da1fbc47a810f02ba19a4637864d245d029624c890b0932205c9558655059a0ebc2a580b30fde07ec1ec83db116e2e5c8b888e723264b4423984ed180203c4081889d18de23d42a286750ebe448c20680a48167126445b84991216126440b83a103f613c447a84f311ce0f6c3a788892682464c085885f0a0a0e3c2068083113a057c059454587b20f7c6fe81b707be0f7433240b3816605e40be8d8081673cec0c78d68814b029405980268963022406f4461893e07aa0fdc499096207ec47a84991216126445b919301324b44078854b0932165c41f81b70ab22ea48cd885f08c2151444483970ee61cc496880f12556195495d477389321c7495f91ad0bde4b8443c438f877a06dc24c82d30cea0e3c39d932122aa21e2230c49907b20f7c1ee88e70ebe11823b8c90b09321d9e9b789048cc31d242aa88da8b2f157c2d883c323264b442c081ec8a8b152c23f8661023a13e425b446b8b2e1dc423544cb890e0554084926483f707ec258c499102d07ee0fd84b125521642258c1fb099615142c8875f25a2040c07892fd09320f641ef83db11ce20fc24d84b10efa22743c285510cf613223afc49911ce14cc4674689893e210a2c8c499121515162658553036e12641ec83df07ba242c47388cf25a214cc0788460899712642c8449f818e127a258d2ed06da127e061802683f707ec24c87ee87eb0db41e3854503d2459c0a9851f0a0a0fd4258436d818e0db20fdc1fb0932205c24f88e68963046c8ff449f8932242c33992d1075e151424c83d907b6218495591a5120a19642588207223a174c89541fb8932205c26584991216154424583d907be0f6c2a583af009645848c980f1180207ec32a849e80970ebc2a588d102c2012c3b383ff0b56211a265c499102e132c3b987ab0ebe15441ec83df0dde1a243be849b02de3fda3d5c4bf09161eaa3b9c3d907b63374669841b16f9132e24c881709961d7e299875e8b234b4c48544cb8aa21ecc3b983d907be0f6c0ba81810b22132a3d9c55107b20f7c37786890efa05c424d47ab8932142a3b9c3d907b6310c61e841318711d8e110831c8ebf22dc8cd88ce8eab02bc7d846ef87be0f742a887488ddb18a436346df877a07cc55844d187be0f742a8878909a11b761ef83db07ba154433989608db7156c96d46b98a764a8a357c55b24491a261ef83db0d111a8e29d920a8ccb15643a4450f8626143a316c685000d1186230849a8acb1954955449d8cae1272287c6850cf6001a24cc66509321574316866b270204ac59b850f03b21a8c0da83df07b60f742b246a38a6a23ba344c5970f0e132a332c4eb0ad5126624c8849093218b428783d907be0f6c29e81ff254615a42b586551076153433984eb0a06142426488390fa21e1c3bf8cfc8a1f18b424c866510921ff496880f1093220dc1ec83df07b615ac0ec92ab09d6140c41d86551072))))) (q (q (q (ReplayFast.packedGroup 6 0x342119c9ab10262aa43ee411f823e11144c189790dba24644c284d3244a15ac5cd854d0ab625fc8ed893d09a624b41de84eb0a7a19cc119850312f908ce04d84310a6e06d423d85e704661d143b4895d0f8a1e1c1d486c709924694231918c8dbb25e44c284d3244a204c2b592d1255624b42ad897d09d625ec0788655036e4eb44bf46398a6645ea2f3c54f25b911164d4898105532cdc15442af869608843b1866503ba0aba154c981134e26a48d783d5070220c44d48947130246b44ab82cf130246bc1df89730cea24dc2ac83b1235a255c15481e383c61b1a154c981235a255c3148994846706d4899847b0c71078e3e487270f8e1cf436e411f8bce08cc08f81e3247e0aa21cac96d0cf6264a188c37105690aa68ed92e9253a0efc49d895b133211144bb41e3823e08cc2f382a9235a263c15490f1235a24ec1548497235a248c0f186f510c5078e15491ad22aa0ef42ac83790ad60f0438087c103c602dc16586230d8e13f41ca42a98552263c91291af0ab60efc1888988888b19d49c142a987aa0aa4222876520a20f4c1e1893a8ecb134c912892b0ab6143c49a4445855215ac2ac83bd088a1d9449186070bfa02dc0f187030dee218e5b8894a8ecb0f541b284a703fe17dc1018bb10bb6191494091f6888b0aa41ea83650a7e33542b4855b0d0a001c1cac67313490aa61df9063235e0f4c8d9839512b6252c4b3892304c60b3c432411f8466179c08f91db1309047e11985e7023e0aa217bc65b040d047e4bc893d130a14f4878892d023e24645b886f50df21c043e0878114f202dc222895d05ee4a8c4bf42f78ab20ef4339876510221b1c4b4897d0c460f1432182c9059617dc11382f6823f14f41d782cd244a17dc2ad897f0c5e19cc08f8006888b0ea435f91a50cbe196c12c82070c8a172c16442f786f20bda0ebc3a71776042428281d6855308cc15484d313090aa611985e712f22614222853d10260b3415492d12326012c2fb83ed021214142ed8083081e10aa222c92d129a24f448c8b710dea1c048cc897a8553204c1d782cd25563ebc96892f10bee027c2d8863b129a03443dc8be9055108ce4c084451352255c4c085e710ce2cdc49b88690fe22674119891f240a218c37a48679302219c222d1ad13510fae312862708ce11f41f5844490cf219c4d44865841a2192433c867126e2cdc4c04867928e255c4c0898b10ce21a64b1906312e619d49c1899490cf255c1dc81b710ce25cc1a382d30cea156440c87c50e061cec3638a79055a0c62433c39704c60efc167820d10ca46cc48f4865813633bc5b848638e0246644ca45e78bce269a420c2d7061d179e4d589830bce48fc4ac92e9235e24e44cb83bf10c64e0a2f3c1ff094e16a42f783a30d66186c2c285e7131a25248d6895904c60eec4328921108206d41cd86f50e020bb4168802b07260f0c4cb9199127121968a7856b24d20f52431c67512e91b0e17a91e28c230eb430885a30d85055613283c502a9218648c897d01f6257242fc42f0b9210a242ec3512451216e86290c9087e38c242cc73d06911cfe1a4873f0561215609981311471214e42989d301f227d2429c0f301ea2b62428c26b004d213e5b88a8e909704cc0988a3690930b3c6844847826619ec630443b88763032241c3812465062e16b811d0316120a28dc6b320ee146428d8c4a8f2f485c95b81248ce319c43fa807102c513360998679099900f6065803c82371acc8c992fd0236027c0ac8ab2807b0f1c8b381e90a2600f23b3c2cf15150fd60658d49156500f61b683f502a614143cb80d5007a074a2cbd2fd242e4b4222bc08301b1046e8c9809f25a20ebc2a581b9078e0db4282811b08ae165c2fb876686231a14188483ba5a2464c04f883a908b080c187484383561bba41dc83b255521064a48b711241203606e880b0c8918be317880c845308a4164483f818a032401340ad815a1bba41dc11b0cba1964064822504b20b2241cc65b0ae120de1a79228906b30d45ec85ef0c2200ac5f98c03035603245a542b18766088415847738ee6009a418c3a31006182c14f91cd053520be1ea8cd5102d20ae097834d1335208e37c87312575207e1df91b286df34f41b7481d96e2026c61946078c0e191a25ac6e7204e12d21d5c3a1015a0eac920938686930d243b1481987764cd240bd1b3077e20561b283d48c0f4c343dc42138c0e084a406c5db0c891eae5018629139d167e23f87aa83170ea42cf40e38b5a038a0b4c169031502ce1cc80b28b0f0f1c2c3450f897e143a344c3b70d111bbe1d686ee8d1304cc5bd4519874a1462330c3ad0c161b0a265c0a901bd0fb61d482030d7d0fae1f683eb014907ae1d4865f0d79074607a8ace82c30ea410186bc8233157c2658119014e027c24f815b03d504662af84cb02321a240ad849f02c104661d3811903a105868b383810cc22372024c21d009201140b042e185c234d2404c56d01c90f9e132822707ce13123fec22f2502172c31f47f987f610aa2b6d3690ad91fbe8c585cd24850a661cf82988fdb39cc746823d1d0d15b684e823d21c50a662b682988fd30efc1ef47e3a34a1af42a192f08cff089c33f47df8cae29b23edc2411e691b2623f86c88fb3144c92247d7870e03bc41647b5885a10a42d287b68cff19fc19d4339870e09a419c867d01f9) (q (ReplayFast.packedGroup 6 0x1242a1803d162a14dc04d828326560d441068b150136078c2a1855f03c6180c2bc801f090218bc103401f903617bc01583c50a864aa4359852f0ac213ec104826b018a2d2c1ef867d003d082600a82088af3386c2bc8e2b065a385c12080891a8d15e634886c51c4a18f47144209816a082462044e9818a4be2141cb15007a293c10681e30ab2150c95484e918ae3864141855f8d76197432c857085072c7c21883970a861acc2f7881b05061c64390874903aa1d3423c8889089214bc07883e90ac213ec36444e99722422c8138be0803302cc1678a4f04c60e5c1068b1f01760acc00c879f0e4a1a2c38d872f25964aea07dc2dd020e49ca059c049007a4aa44f64049807a078c02480fb166e0e8c1ea936f235e45542398341076202cc56589d514622b6c54c867504420b3c22f85ef26e21ff463790a688bf0b3c131809b07360a1440e88850e3102ce993827301662aac54f8ab701360bbe1698578816702cc16988190cea1cec69340b395f202cc5824273a64e277c44389cc81f72b4c024803d164a27b432b80fb25761cd40ea9119013212c2117c33f0f2a13a2059c657226603ec4114049807a152c1d7804925a2464c07885890132020405992bf22aa11cc95585ef0caa4bc4637822f04e62b2c54c867504420b3c853427384e62a7c33a820d256a160c6d24273872e4aec95392e0816700f4569919325a21b7404c80f1072e2a84131820d06a20b3c13f871d0e621594177403d816600f440a40cda3322bfa059ca8315a6260406689ed01e606d401e8af108be078c1b180b31542006c13940b38cea0edc4f680f3036a0b4c1a2839704c62064176873b0dea1cb43e6831b111202cc595812b162a19542af81ed06ea3432139caf10cea0edc16983450d0a2cac86886890e760e5c39782730d95117e066939b007a319c1b1917888a3048c9818ec8819b2a0c01e92d125fa1cac22880cd01962acc22f80dc88a300f402483af08a2047c1b1867715a51cae1d78451023e4b4401e836318ce01245698a4f15e204bc1068f4d237e039c6428071113d19de55082cf26f100f619e888b15062b4c4c0834f041a1cac01e89ed273603cc0658ab310ea035458a839506d23b8433b8e1a807b1cac5418ad3041a26041a7888b078a078c35983af007a012441d92d125fa0da45279319242e0b743e78f4d24360adc0ee8e748e571d8c5418ad3041a26041a780490e55222e5418ad313022a84167820d111627b4079888d273605745958b1f0a9e0f1c5418263072e0eec31486730f3e1b1c05b87c522ce1bdc38d888904fe0a0458a80990bde1e0a446c88b0ec727b45418ad313020d3c1b4876291172a0c569820d15420b3c131839725564b448c9865501e20264963427b84f6380243ac3c706da07a443a80da911327b41ca85370399071600c938323321a2c38186f70e5e4b9c0e248858e461ce415742b387760aca0f1ca951662221444482cf161a0edc33a8b570aaa18a40f14889a35a2b0a443c3b70c0f0d441cb82cf04c6181a442c33d1661035691586e501a906ce04481b2910729040f989de910322040c681771ae122066ed81751f011fd61ab82d7269e177c8fe85c70fe921961a2886490fb21f44b1487f939a07cc514487d946207cc4ea487994ae07cc4fb48778f6e411a408c0fb0cae49b4408487582a6139a434c65701f6208c9024867953e1f4c54c486586a62b2a352c6a516e22cea39fc9df139a04bc39f459189e21642431d1b10f910c562aa86290f821c8c18a82ec8ec703cc10687631d911b4640886d10bf91d8e8138fa88e570da47d446f387260ae419f43858c1e0e12024c3af0a964abc024433186b20f1c198437199f21bcc99e40cf8112033a168c4e504620cfa0fdc2d106e20ea40fd86bc8a0f1cec39e86cb0f8e09843638623004106ce28381b28dbb152c1d791612326162404092e28c0f0b4c39583730d8a1cf4693411384ca044a09cc679069604e467c919d0ec517f61cc92828af30e6488c86572329124e88c925b1021111697891dc822700941e483f4820b04140898026872b2a0c04d89ec846710c43148874840711142b584fd023e1114101857907864ba4269825f07a614e41ce8395131d080e08f8233088a080c4c78445023e08cc10185fd253a48fc24945fd888a08cc08f82030a9215ac4318395073a455430384250bfa1b7406f4863892e46cc249c3bf10c90e564b389a51296248c434899e840746b48d783bf04062624431892e840720bc8d783bf0762219c8ed91ad0406244c4988935124e249449581b50a6e0e6c218862904c621ac3cd89330e9e24a2101d1af077e0ec425385f703fe476c2b58503036e1a140b28867235a0f541b282030bb6191431183950862124c33986c70f921c9c43a894312a60ac44b748758a6621aa249c955128a25c405d8263059e124a435c67308f6456c3634395932625044a8896d072a0b3c96648699022496c8994769859e3dd2119c23303b21112119c11f04664ba43b448678aa215544c948659332269449d895b0d8225da431c987129e1b044b54769935646b48d783bf134624e44cb89590ecb1b044ba4233823e08cc30dcb37135508ce08f8445046626ac8d684a703fe12942d4861b0b0a1a0431b89a312724ddc4cb89590ce618a405d8e591d4e1b7600a84c9811a) (ReplayFast.packedGroup 6 0x4884004c1e300320ea46228019001200f40b680490e9e2cdc5468a1d20c62aa453f89c5100203d409783b509e60d3402cc559133501260048a82807b002400c820325362a0a00dc551108d002600c801b2536080c8318b370e9e00f41cd800916762c145348537013607cc0e58c5c801300f41cd801b166e006455493272536080c831853501ea0024441887903e646b41db809b10fe073416782630dea0c54530400983c6006400d929b040613cc01e839b0e9e2cdc83186a50dea1bec38087c10e3e00241a683b70cea31741238a57013601241e08a610aaa18bc36386230c8630542f78261050a09341434049876e1f0400d8b37145202fc5304009807a006400d874f2536080c35286f50f821c0437f84f307362cdc8318aa9264e0ea4171889914822be41de8a7922da02dc02c812d009219bc0488a9f0782481c1a0824715fe01e403e80b90012080406c82ed002a098469a40918e020332024c01920c62cdc52083bd0ab222641cd8aa9264e0ea43638049153e481c1a08aff048e0f7c55786270c4a02e403e85f108fa0292024d38315fd00f600c801b0e9e2cdc94d906304062aa499389b113ee277c5048675007a46b439f887f0c521ffa01ec4f320c6277c33a812f069a0ef42ac916d13361c1438484dd0e7a1b340cc831d14022abc124848f0d61006e00c803d162a01243a78b2501222bc41db8675016604644f6839b01ea222437a87c100362a8458f80bf8aaa1bb2059caf10cea2c94279853302da1a14595850b0aa204cc23d8d2301664a92048c0190e9e2c940f1811b13da06d41cd80f511121bfc9929306809300f400c83a90406012457886750e9e2c94048852702962a8405b8b1f04c60b3c3cf409180320ea4101804915e219d466f8b15021e27b429b81b5165611ec0488aa115662c7c09584310f124a92048cb2b0032080c1d4804915e20edc66f810f13da06d458a807784662c7a024c2d725da05241b6835901860414024403d8032078c03b8aa1012200f49cc854b25560b340eb865f0cb603241038259045100f658a80190e9e2c9429981e300ee2a8401e8af1149e19d42ac83b5036e0ea4101810f13da0e541cd8b1f086202fc36387c50dee1dac3a281cd091a11242f781eb10721af205fcaf10032080c58a80bf16561c2c31180cf018a03240828027010a078c00c86450c86037c60885f70bb60ea43ea8844819f078c40682c8817f00643a78b250a6615640db847b19f202ce3c38c1b0e89024601e8af1149e19d458a80190122047c633812f18ba1c0c38286f709ba1cf4366874f16e20c7459289ed09e64aac0cc865504921ac2048c559076a06dc4598019021e27b41ca853716e21bd437d86ff0e021f043b68bcb03c229e43638b2b026e04d43d08b25163e10c405c83eb155d01de527803d15e219d403b8559076a31a43e487270f8e1cf41da82cf055d01de9c18b1e807b2c545278019007a27b41cd809102da4e645b886f50e0229e405b8cb70e9e2c942798077048d024658a803d13da14dc0f18019077a156416b81b70752080c24a8359164a024455083c5163e10c40598b2b02d6054433f867d00924a84103810503d6096427440b3878a0d6416b867308f621ac3a286230f0e3b9427492a5020a04ac0244091962a00f4101801906b202445958151019d02461318019092a2c941ac89ed07360e541de855905ae06dc1d48673012203c40fa8049041604ac96b878b0f1a1f2c39087090d8e09fc1558824812327b429b839b072a222437a86fb0df20bb438f878103f619548bd4049a28206b201ec019162a043c08f92d101e2152c00c81d703162c9429981e3007a2cac0af92ab059a335432f865b0bee02fc9948206807b15640988673254a1e1c3bf856522f5007e1de86731219006601e801914fa007c59b83a307aa46bc8aa8473143a0d041d88a7b14fe08842ac82d30cea0c6439e87c71511007e5418019807a078c02492a90a8600644ea801f166e0e8c9b791af22aa4afc2398a3115b60ec454c85ef159619d422f401f95a600660248543007a4aa40f18019166e0e8c1ea936f235e455423986bf06820ec41398655003e0b4c9549327072e19d43038a29155614dc04d820d26161cb439a873903aa1e8c18d81cd157a04ac07884fb0945007e2a192bf0bde2cdc1cb8a41153e098c10682cf05021c6439182b315fd006601e8049255200648f4809113da2bc40da82d3072e0edc66f8675003e2a84559812b0a0e0c6a00fc67519be0edc00f4091803200f402492a903c64c9c5278af1076a02443048559041202cc55042098cea20643e282788123006457882d3149e0ed401e8049255227b499391e9072e150c58a809b05060d8410680910cea082434284fb08fe12d48299057207209d41b987310d3e4c2a104d05d24563912048c361007a012495489ed162a026c57891e90a861acc2f792b30056386c33a844720ba1a1427d847f041203140488e750a5e077426d8f4c888f15641da8b710dea1c043e0873920f90f7e2188559013614dc5b886f50df61c043e0876d14f21b1c2338446850700f402492a90032293c9938aa115e20ed42ac8675003f20643e28c68803300f400c802525da057405b8aa1059e2c7c59582630ce61e7a00cc0190092078c550801f0c1202ce2a1855e803f006455080b3036a))) (q (q (ReplayFast.packedGroup 6 0x75c90c875f0cce3e5c7c380df015e2c6413ac533087509ce26a8b3284d7168439942678f16099c5948249130a04c40e342678a922cca130c4390aa22ccc1308a530aba43c41248aa504060eec314803d15ea0f1c0f6812b0ce64574952426188f614cc2188551036e1d143c38439166619cc952813109c6080a124c4e31665091e35a86b701f908ae29f8bba8453138c048421380de4a32108c53b08b1082e3ef8a34841303c431c40bf817e2a8a103c67313b908061a183d883a748ac81381d283f73d2c7a482431ea9074643081eb03a107d6120902883e315cc3d441eb81e603e44f441e9939208344ec40c78c2a1ef205cc0af100e02e2032c0c724e2019406e410f821e28aa0f1c4f1099901265c2804883c30e6440841d5878a41e20e6c39d0fe9072e29a8ca8838f154496b4119815204620aac1bd02a906960de848680471ad4011418b90be177c217416b9f4a09047d3415f81ba160406f415d88622c8a0a6c397041a05320acc24f049a37b20a8c20d146905361a1930a8287451c89284431c9903ee0a180fa8297022406e414785a60d1c3684117822e06ca09dc097027505062a582cd0bee0fb208fc06b2055009655981470282009406583c9010a047a0a4c3030545025e13580c5086a028c04b413b8022037406f80c909cd04de2b98575070904d68af8630825b471c3d441038c5e08140818570823f214469a411b9fa6093c805411984ca0e9498a411380de10aa087c62914c5041639482b081b3036c8f080de819f15fc8fa40cd8c3e1b9412e40bf8c522c8205dc673093502e605780da81670ee492340ad86f20fd204cc21726020262052c085034a0f7204cd2b3203a18fa048c009166502066ec8feb03023c4a03ed0131b12062476a405980d6474c1c440499da23aa40be8d4e804301cc0b14019801a2322008c0870106009a004c009089600241d686b3009200440dd801904ca008406583c9051a300c1f282c5186a02a40d585d100e213442dc86c30a264d9200cc01100124ba400c403d8036423473d4019801200449108049007a05b41d686b3196e1d3c598860b10061e9417a85150a26024400c836700fa01640408381053e02840ad80ef08c102060dd87430132099c0ad405982da1a14285808100b22c1c3399112813303bc24f81f080fb39748f58dc3053500660488bcd04ce006403e409181522f9203ec267078e144c28a81590fae031c0f84019878e397414e80a902b2006202cc16d0d0a19d428580812225006616b8301024212bc02c83348023012400483ad0d660064008826526b60f0441a4011802200640049221007a0294539807d03e6284a03eca73161a04bc62e86750e0a216456140198012012400c8b3118d6182c41c880280ef173407e40118092002400890630031016600b813a80231acc008907701920e3200cc049007a05b43a7801927362cc44f68059013201dc527405980b22c5203bcaa1164a2c7c48881c680b301240048c2d0c160a7472d83ce80930164004923f009101660048049244200f40b6807701661fc459b807d15322b2c4ea8ae1146221f41dd834d09e603d4097805880fb002440187f1007a05b4637922102462cdc43280ad017200f400487f1166e488498187b100fa14c4520888305aa024437a40b9807a002491087f12606277c03ec67500fa3c5a059cae900ee00240249221007a4ba45098b0d14e607cc3e940ad945221fc433408182da164203bc00900920efc1d683d28093002403b803d02da2cc405680cf255a0d8c02486ef0d06011406782650376032c1e482e1051901263d2939b0a86012203bcb310012182c1d688030f4a1f8c2a1836e809305b409184511d924cb44ea403d8012112c00480b3075a080c01e929b09060f4a01ec009040648840598049185a00f4341851b0226396c99389ed162a2c945788a4f163e14dc2ac843101022cac38580771085020623d878919f101de04085010c9900f600480b3040601246169221154227b458a8b25077606d403b8af10cea088405c80a9163e155431482330d8e2cac3e387c9007a1cf43938a4f0cca02ec18840b9801202cc11086750776182c1d6829f017e09845278559163e18a405d86c722d60ad203bc2031542012458a8331149e01dc00480b90ab202cc30583590c0a48844f681b5077630b459283ad100631ac58f823316561c2c06681ab0536020418281ac80ef0024059804904060cc452785590c160d64302922113da06d455083bb185a2c9458a83ad053e084c0668077165503361c0835902a21c2c26f8339045620b205fc29d053e08441c0826704fa07b40f4851d018e04143eb4049801202cc05f8009019a02cc06786ef01320122067c0110192210c1c68154819b02cc00480bf019a47a4004922115422b4c4f68af1164a19d41698d27259217f2066c009016602fc0048203244202cc0668ad313da2c940678099014202e42498b2b0112140406e81af267e0342067c4b10405033630583ad02921c440ae836d0a26198497891e3070e0e041684049a442012205fc5430f4902e60a68143035502ce004844b00122cc41d6820308e64ba491f83d307aa0ec41a0835d14e62d5c5618b0d15d21564314867505a61b1c9078d26814b0f5403ec5d5106101264f68af1164a47a41778ad2807b052c385849e8033) (ReplayFast.packedGroup 6 0x28d449d80f3253a00fc510856b02a207848e886670246082c77641e194e207842818a6c85bf1bf41ea835b078246bc1c982df03e6001c1ca81f3078246bc94e856b0ce6140c549886916c10e563398ae685bf1bf41ea835b078246bc4d5820305be15aa1c9c1c10ab6474433381230726234c101439383e6001c1ca8ae301ea0e4a1cac0f307271a2c76c438b92460e168cd8202870714f40044373842a0de48aa4215878a032c938832b173900fe10a922b007e037a16fc8d30a3a040c281866705bd0dbe125824f21ed0db686590c720be3a2a0f5c5e3261a18ea0e8c1d103d62742176c26101e60bb20c9cf1f030237a20bfc17f1f1a43fc0bd8de482ff05fc7bc817d1ba105fe0bf81931ad1008e35f91a500461d1a1b0c08f004d0d66307858e86870d0c11d8f6502e23bda1a1cf5702e23baa19cc5e908b90146028846520da0a1213cc279148d092612489ee866b40546c5817d1e890cc628a8b3e863b0da441b8522862b0e9442043119dea070c71743039e860c0c6c44307895242f2181c1711da90bd67a281711dad076e0ed89ee85df43e4885843f1c850ba60f989da85c321540978a5485070d9c183427fa222391421f90fc84f307cc4f24049970a0122133c1931e7d0126024826702e2062479f42679b0a05cc6b1422f8a2e494a0a3c517249904e6220843d1c8d041609c81f3020a284c507855b244a285a082c1f30272051c8318821025e0e748aa822f16ce2afc9258b530bea2a4408280b2845f08bc2a5853f16d508be95182ea828f27bc59886db165904e609881f3022e08bc0a382eb02722cd44f792ab0caa0a0c133413985d608bc0a3839d20c64554410856b027214fc0e38b5b0d822b1a117cba513de0e7483191551406208436089ce828f2c9c1ce906322aa09fc5a641398272273a08bc147168208bc58b81170a1e418c57d411785d229640a3822f162e045c1018b4503e627e45d28b4903fe15ac32a8278828f2d240a382e1168908be58b811704062d14177812b27022964098812f16822bec2ad83bf169214f40ff92bf0b520bd427b87dd0cd248fc2cf864b0c9e08ba17acb45162e0bbc095811704064e0452c813116820b845a442ef84c2045c1018b4505d229641de8b4905de27e4079839903e645b438186f719762cf48e88b4106a64cda177cb17168a453c0ff856b244212b43ee42e9962e2cdc5a4414789fa2d1208bcb17028e045c1304147968a0ba458b814715f64b045a4414796820bd452c931f13f2051c1778b3c85eb2d143d187410f1633e41c18b3c85df159c5a24117968a045c5a4853d038e15aa08bc35d022d0bb613080f914150bae0048b6a85c314f491842d58a7a245a168c67307b50ad63a98814856715743354145938a0acc4d6855d244a2722083c145020e4b0a159c9bb138e0acc4e189c9074646b41e989b7137e0efc36089b8856727148e882b3139226dc4e0936f137a15644e283b9036e26fc91282330ab6270a159c3c1235e2722158c759055f15cc70f4135a38a04d2151c1310266290a14fc38b000a0c1a14ecf051fb206046e3428d800e37340ba8f74850f22047f6408181020a1c6c481831ab90a1e0c3818d1da90a16232846e834316942d58646813b0e941c988b9013a02a40d04281816e052a0f1d14b1ca610fc89741a186ee31e2052c1a10149071e1d486bf0caa13f41408b21164e2c5c5968533086211ec2a785090406099c3c281e315e6071c2f38131036a294417589ee84cf14cc3be92e50396099a141c785038d0a0613c8509040509e659b816d04f20a045318b530ce604c400f81f320c6280c41081650d0a33542354281966e13ac14081b50a6a03d414181f30aae03d429a83bd120220ac8318b08850729bc52c854f08623032140cb37050229bc4d983d107820efc087803d14850a0659b82811552283a140c3bd0aae05b40988673038e1e348cf90630e121f1c41081650d0a4cf436384671f3109e659b8a6b169a2d7c339827914160f441e083bf04ff2ae4360882084f32cf40f986df27061c0c55c86f7247e213a133c9ef01e208aa130c26114662bb459b8ad484c309844eb826703e625942718ae884cf2b545768ae9235a489456e8a9b0ab64e0c3398ae484c32ba456a853f074215a48aa8add0ab62a6c57286c1103e2b3208cc42d023210aa124c20303b707cc52841198a06396a006c00d00160464068415d966a0574124898482bb0984599815d04be294a0aec1db02ba2cba0edc26125462cca0aec3bd1646155c59981db0ce607cc13389f10f96057436386230ad6107c32241db966609840ed92a3165d09d612c827381820b2a0edcb3304e62ca428183bd02da2c8c2ab81db04c212fc2788131156219cc382870727062db48cf87cb154a11e426786c70c5e118c2348f93228a3a6c035921909ca12da139c26116664a8c00f8b2e84c32c8c599826103b22cba130cb330a762c6429c826116510576599856b166614fc9518b2f04e6294c2848503130a04c413a815d01062eb40eb83550ebe199c1b48f8284eb2ca41398a530aa62ccc0db822b0f5a2b5c3af8667163203e479382751e350576599853f25462cbc2818b2908f609cc5298509130a04c42a981b704f216c41fe8b190a6605743a28787038d09e6078827314a62cbc4c281311652154c59981b70a7e)) (q (ReplayFast.packedGroup 6 0xbfc16240138142055414080c504ca009413d80c70012476c1d685750afa17fc2c5829b0bda0ab40b285df036d00360118281014203241c680c504ca009413d80c70012492c1c183ad0d6606ac091800d117a009c00980eb0a5e10dc2f2858b055a0a6a0d5c5090011008e14080a101920e3400483ad01c20994012827b018e492c8ed83830a3a156c8d286bf01be06ac14a815500461d0c15e82d901de1424101859503b6194216cc50902c9008e1d6837f05b2008a140c5030011028600485030141049e08781310be902861c183ad0d7e0e0c13d82d305020284068806f0856184443783890012476c16f8019018e492c8d782e5024e19a4325864f067e14241b181ac85cb10ac925850909fa092493180070c2602ea140c2810143028406f428185a60b7c00c827b018e00248ed838307120344437806f05020f541df8509038e0d92140c3cb050209ec21580090a1200248ed85d909d609ec063924b04060484124927b067607dc76982e1964e03d44f742df803a005c06842d389a600220d6c1ad0406163429142c58196148a156c525086e03bc1828d3c84f709ec140c383075a1afa13dc383075a08a4254928911a2037a114c56b0011087e7908eb702fa356210bca5102622cb20e4c11713de14dc0e4820194a22cb41b5933683d3110461d41e19be2403c0c08f2483bb3f6c6e481811e0d074621e8116836f135c21541b19c421ea4162415182da07420a6cf151fde06046ee4115a51a33048db40cb86aa0d2c4b44025804a032c06e4025829a04541e4802505690536878809082970bbc71e843d1c7d041e083868b0d3a3caa083cf290d223cc2080ca4d03e627aa059c3bb10c61b1a056c1dd04c102761c6809c814b002405280b3045226a2052c009161e02cc4d48151152e4a6c57580a516d202b439d87410e5e1c1c0a69227172e040453a82812679040650a81b5161e0b4c0a88a97078648341bc83f5158a0ecc99040ad961e19e43d1820114ea2b141e180ad2419029600480b313524a6c05287c70e3a2c3c33a8aeb161e054454b820d171a29d41a382d3072e052c39d872f029a0b9c32a922701e213ec23f8101036212dc3898513168e13840838b9701362852083c4fb161e054454b8849158a0f048aa837706f2041c69a869f107e011c711414b961e0ed41a382d304020c64562821f078245541bc8559188e0b1a052c009016626a4587929b15d6054454b83d5041a2e3453a83b5068e0b4c1cb87310e7a05341738655244e03c427d847f096e144c270868b02960d1c169820106362b140959155018a06bc1bb80a482a34a6c575839f02a2455456241518cea0edc5ac85550c521b1c3e3873d040102ce00480b28037006c8ce8c5a81672ccc059800914ea2c3c4398aeb263e28540da83c325d22a5c9068b5906f205441fa8ac482a315541db862910321f148c240b3812206dc0048b0f076a04bc0598aeb05a60d140a881f3142a125c8d98ac50702078418b873b10320eac54b41e18ab22b14587812f076a19d45ba87410e7a1c1c3e381e5055a1b1a0a8c009161e0544059c009073a2c3c0979155158a19d41a487410e0e02ca0a8c7d315d502ce0598b58827b0e1c73c413b83e61e62085c6730215038627180cf878200a415a4095812a05d40b88ecc812b3cec0c08eb4810b04c40998a3a80930b8442a8af680530f0437e813d010a46bc0a892c5236648fc1ea83d3065a0cbc191837906f60df416280290a3a156c06781e10ad6012428181228093085c06290f101de140c09d820300220ccc02482e51d8a08ec7614049809200441a74029858a031416388d3012a038401485690a2a03bc0084049841607cc32b8a0c80530b1c16288d3012a038410185cd009200a43f584fd0d0100a616382c511a60254070820300920314878827b0c8e00fc2b480df104e107c29c80b500520ccc16f81d9069e082c0f981e9142204c4755434f9d8205d46b042df85be0c0a199c0f301f2283216fcecf271e3b2a13dc4fd094108560ba8d5c81c3048c07090c083c315dc9cb40cf819e13920eec65716c905460a883c1235e1bf48d989d882a302141e091af21e21bf451a813d07aa0d6c19683c1235e19b437e83d306f20b1c1628623016e15641de86c70f961c1c53c81f312cd045609e83c106e60f3455987bb1739035640287f304821fda042c6fd00122bac09e866d078245541bc839f152e083406a808516b2155434c832d042a0b141638a75016e188c1de8d1314f1021606a86fd00122bac8aa839f152e083424b8a15027a0784199832d156629d40f989a9010a0d4482a903904b602246ca408580120ccc5598a75065a2bac413835120b63d3491381dd01f639d441f8085022a05420f0d15506f2002424b8a1507822e7453a81f3258a26a206ad155073e002424b8a150dfa2bac09e901d204e1b9406a80cb14ea054412e83e106b607cc4d4415186660cb40d689a9069e148a09ec15107aa00241ad89a90dfa125c1b98a1514ea07cc003923f03e6002457580f3152e21a45b1813d2566409c9158ed504f63b1a09ec009041a0ef41a0933716d213e409e415187aa0f048d7815106b60e2c37e90f1253a125c01f81e90ad607644da8a11026219cc7ad904b065640dc2c182431b4a1094847415183820f048d790f107aa0d6c1a086fd05be) (ReplayFast.packedGroup 6 0x364c028904100a6015402b8f4b204640f401990392102410c34b81a08067019c6c980552046015c81e85d700a63d2c02890410d4e1a6c82491df209500c6028904105b20144820928705c2410c2e380671b26014482087f318ae00c481e817304061a7c82485a30c9649ec07e82050866190c5f780890bd60ca46cc403185c2410c01980671b2601448208415207600c4824925909221d5c3c884f480630b8482184150062067455686af24c5067629c926325f61abc180882680630b8482185a300ce364c20a903b006200cc028904105ce122c27a819d0f250b8602885d90d510686208904a8113192c8c5406780ce108c17a406780a2019c20e86a880cf40f4033803301ca0224823846308061d843bb847501c9022681e8051084e019c81d803301ca410492f904501124124353868f272640e4825875120d647e49009022811340ec0728051084e497c822843d0b3640f403380332082168c2b586ad0d2640e4825906b05ce408c2458061249e0fba033c051208217042e1904b204641ac943403380a21aa4028904109e213b425f81a100661074211903d0982130c8258f4b0b8e02244ce82030a820b82019c2f500a2410427884ed097e00cc4ce820307ee150403385c705fe3d2c170c2e1250d0bfe0198051208213c4101843909da26741fb903b1b2600c41f8875b0db2014c03f42e1a3b20cbc34384b280cf014482084bf20961dec2608f4b00ce40f2019c2f51b26014425f8173207a1724170877b00663d2a170c2f51b2612fc17042e5831e3e9a170c173207a0b8420a903a85c30b947a5805302da0144820803124c649e4824417380a24104170817309863d2c172c7bb2046091481c832f09c602920b9c173034301442b5417385c205cc81d805702da014482080e50342122c17284f485eb014435441a185d6014482081a105ce1a7c82442e58f1e47e4204840505ca119473942e7801246a2170d04b00a21a4c82042d98d26412a0b9c051080201e41f4842880a30b9c0b984fd01ca014482182d91ce6417c81e8e2100a232b216cc2d905ea40f216cc05120860b9c656813f05c2302c2dd90471b260b6407242f585ce0144656817309fa3882173c051208605cc27e8003084240ec07280d309723862170d03900a21aac82141a9883603720b9c1a9207a106c0288cad01ba04fc0b941a9835240ec0728051080210ac170800305ce034c70c42e780a212e482142e183520144200842b2076039482182f5097e014482185bd01a638643e192570ea201848fc9023080604fc231904683531084209903d00a2410c0d482e105fe014417342ff81ca0bd682f8e7285c310846c98413207a015c02890430b7a12fc20487610eee0394823846308e906a60d484211b26104c028850b0e2e12ac10182e11dbd06a62108d93082640f402b8051208616f4072816d20ea06a476f802d00fe037436991f9080e118c82382e7827e32b2028c051084a364a028c05101c90b860c08fa680a301e406f8fa7083240f417385030a120b8420f903b05ea05d40c681811e9640e476f80e7210216040219217204639cc3b785c300a210e421e9045253209943e842f58062015c03f82030daa1b5c21c91a30eee0fcc237859308c621da173c2eb05c3106481e841f05c240ea172c5bf0b86411c09f902285c323dc17090450b7e0c7a170c8f7208a18f482382d988c611d48fd86e085ab0c9c179428791020a1c6c5817b1e890b16831868482fb35f47f3817d1e71088637392850eba1cda059ca6b0166286c53491db14d902ce53482c5149603848318a27147a098c167822114da14f49518a5d0166299a162ca4b14d203845138263145e0e5c536853d235e07fc9518a5d077e34f49788a670d0a18a451e863b0cf635043cd40b38a9e18a433d80b2855b1e548488bff085501de325807683873c640e18e46853f437485a823720dd0a6e85990d5046e4192119c3bb046506c68e381b08143028419a415182a22182144c16d106d09ae31e826a8507489400442819026002213dc37d053d099616a80088467153c119421f878a1bca0e4c247114d06de3f0842a835b006416f8120823b0c4c342931f02da059409780e10cea0d347c2811d06ca3354560853f175233543b48a92823b04bc29f8ba90cea4c7c0b6831302ca1a141a68f85035a335408e86c10ece3dd20d6c31302da0d9208ec12f1f0a03848a7811d05fa33547ad8abb1eea08dc00d41ab84aa3d020d2c7550405066e9b7899882af121433e91ef051210d40ab4179a4264a8a0b9c64505d501d62eb80750ab646da0b4c58102d105560728dd3049a4322063c691000d031617a8d8a814302840c781791ae102867cd81751bf10036004838304be00248ed800d0896031411480c702aa05cc101924b00f202820aac38302aa00220b9c44b018e080c11480c50012492c8ed838305a6076c0aac3d5235e071c41e40eb8d5e0022063c089001903162a48008814313f41aa8b2705c2072437c84dd03350036006822880471ecc10f8173031235aa006c00d01b9004e2eb85cb0855003600484cb0a12003405080c9018a0024070802504f6031c013815500260d8c0d684fd02c9004e05080c9018a009c0aa800d00460e3400483ad01c20994012827b018e0e0c35988b9117a0b0c00981a502ca0d9c141830b0406)))) (q (q (q (ReplayFast.packedGroup 6 0x53c03e838b040602041c58dc7040603c410a9081012101f60a780f10852169403e820309620bac0d7804701ba0cc41ef83ff073609f403584b701a2009c93180e101f602ec05e414f805a0d6c21c8d9f1bde107c1f48de0805b06240a7802d0daa1b5c8d18777077a10e423b80e5123a449c208c41f06b50ef60e2814e805b015c01680f1077a01fa0a7c0f1029e080c1dec181053a08540409081036709047e3407d81e201f20a7c0f1071612c417581af0852037403585a5008e009c1ff814f04fa03ec34286e9017a038405d418981e2379c86f841d082210a489c85a503120ef41ff8203086e06ca1decde708520ef422680b1086110de0d79081048242da218d0df0442093483843bd89620ef410144119bce037c20f9121071644d4208820308721ef41f48c1120e110766f380df008e02ac214838b040610460c0900488131a74798816f1f450a662d685a903fe0a6430e4407807a076a202c3dd16690b36007801d001a0b3405a440387260d6a200ca5f03e627fa080c04b02010fd6256838b0cce0b34091415383063562088c3c702a604421f8cdad1f8605d47b043ed815a0bb479343eb9afe3efc11d8faa87d311dc1f2d24912390246048824d046e36ca1efc5a502f10bae258808d01b90026175800887bb469c004404b809600220ebc1d700110c16182800886270c4c00442218442002203ac07500110f6e35c800887b34a1400440e181c200221e8c50d001105e60bc8008845f08bc00441c7838e0022198c331001108ae1158008879f138c0044119823200221e6c6a300110846108800883b3076400443c98b0e00221e0d2a300110ef65bf8008877715ec00443b9962200221dbd14f00110ed69c0800883ff07fc00443b3974200221d7d2970011097e12f8008875b129c00443aba3b600221d4cfb100110e8e3ee80088737484c00443998cd600221cbc73700110e562ad80088727140c004438d89fa00221c5c50900110dee2ae800886ef15a400443738ac600221b5c53f00110d8629d800886b715ac0044351894a00343e8434f88360d2e10980dc867300242e8853b0fce0ce407e4349859202c48dd8457078a48ea1a3cfa71af608ec7dd41a788c616fc0d34109821200221a2c19b12fd0b56004853b0b8a04d2159c00901be10942119254828f0024101814704424d5a150cf911f32417c7314233808210aa01ec0090566002401e84e302e500f6004803d03b22cb201ec009004a2c9c55184bf007a0f1c15087af02a6030c24f8b210022037c05380ab13de045c0dac1b504650616159800881cf039c16a804306c101f603e8185030237da19ecee9049a3572152c2a500110cde9258008866b49fc004406980d24a32197c545001105f60be818f26f50aa6710842a84730aa4018823917250aa631a825709dd08e611c82511b4d071606f80f381623042052d36d01b9002600480a481331d7460886468123367c1209030801302448318091077e46cc1548335065e002454b92c5013200a45628a75135203cc0f9835316b20e5c0e2433580122baa197c6eb01210c8e21786e719590c7e42691628637118c23290cf027e3a2a18cc64707c23b8c8fb426797fe18bc632409984ce0264048426790e60242106cda5046e36e2020c0410419063e133818f1701099e03c817d02f6099a18bc68b0d223e7206cc0af0c420362175c4250ad5083602380de813300940048ac505d64ba404c8a97059e00c41068aea86270c4c11443058a1213f40cd897f0a12080c18283138c1208bc9428309883e191a182c4bf03362612181c0dd18020bba17ac4d505e90bfe0408dd90b0205d47bf42f79b9e060478642f580124c7c59942e7a25a21ec8a3414583e60512140c58101b9087e0ba8fd2834b35ec6b2816f1aa5047694a800882131f6446940e985da027e0568f2c809703a40d284d50096027c0848aa9161604bc5384109949a04bc577404b81d204740d2816d20c6012c0ae409f81d2075c3d3809f0a7e2eec084801101ba01b4342821f0d1602ec1ea830105fa064210fc1d70f4e027c29f8bbb0212004406e806d00d606941468f67048235d2074c1a502da205c08e84d5034a05b45688a4d06a60574140804b0b2e1a1405d836315de04bc7c2404ba5a24aac8c9809f05024b4c025822925fa0ebc16986b303720b9c17a8083002210945d681d71ea603a432284e5043e1ee217ad193013e4aac97e92d105020b4c06e812905de498c2ed833b028221bc15e879685df1914109842a85cf33541b4411d823a29bc98f8b2c823b0694596811d103e2a9a0d2c4e3034a25fa0ebc53f03ad0b962088e21066d00f657980bf164e00f459641e98ce612620a5c2ef03d2052a10ac303042a06040b78d6e842b085475e42e195c603d44ec42d99736279a0b4c0d302d10aa64f680a5067a2852131c43501b106865e8900a83370b640cd820302e64dbc0d089a504060aa4067936f0ce6256c4a58263059e0c2216cc20302e64dbc0d08b111275066e101819b02e50aa630680b10f06234a0d0c2a91351067602c80dc81ab0354346862a82e7260c10182eb0d720bac4cb89a30c3624e407089590eca0efc8d789aa8113192c989406788c6119474b40558b7e118c81f4053a53a0e7c1c0877080670bdc13240318066019c6c9805120820b94018403380ce) (ReplayFast.packedGroup 6 0x840768453016a0c1c850409d885602740dd837b01be0374119808d00d6160424f88bd004203b4229839307fd027621580df00e7059483183e302560e4c1ff80b1015e13ac32383dd02e627bc59381db06aa2a1415d402186fa09a200ec40301be05b41f1801d04fa046200ec16d000a059416b83e300e600840eb9219003a09f405a800d05160274193830d144646da13ec0b1043109a63f2830e84c30764323830301bd08761c6802d07c60a4c99740cd843a037c06d815d075608a42128645027e033210ec3cf06d1085698687eb0d01084e23184691d21082e7058fe91fca12e47f041fd871a38820f8cf691eda417c72f41ed85e6048a0f0c193000d045606f80dd180201bc08a403380660f720dac36b0781065e0f4800682b305646e0825521c5064e3fd8f36825f0a8c584812f14dd04461e3811103d906261e1816482a74a643e892f103fd013e027800901b904ee2d0814e821735c40c08ebe809f054c046923f01a201bc02780d3001a0cdc43783890312418c0cb813b08e20a5494c835b079e0c141c68403035a1a140da810b0d0a1b140c9828d00aa0fc41208df2836b03141a18d71035f05bc6af413ba47e054c046838901a603440c490630162003419b813b06b60f54321840306ba188c3f78203071a06bc0598a71136a299451681b514b506be0d7810b8216001a0d7c1f314220c7c4f1413ba0c62d445c4813a832f48fc0a9808d0712034c06881890162003419b85c70b8a065c09dc64320c60d6c20183cf03b2107c03e916f042a04ec0d780c503a7041453b41af822e049c21e81e91f1104ee0f08a770bea04ec3d54197816206ba0c4c0b1073e06240cb8771035f176c1a841898312065e1c0929c831306241cf87710bde168401580fd06b60f543f4838b06c906261cf82690ee217ec94c41538012037a0a7c3510bbd03ee48e870f03f903e61178396815b02040a9405380a619cc08040538ce625fa01fcb2715e62cb41b88a50805b00dc212864700fa09841a9839309d60e2c1c6803700f201f401e83ad015a199c210802d007e0d940848117077e02b4333826116ca03e48d9812307da10f478d403fa1f6443c049843d20b6045c3de803e807b2174593803d00a614cc29a815d022e4b4c4f7405384c22c9c07c8b2d042e065c378880e806f0e2c01b8173071a0e4c06f80dd029e014c0918043039e04a41b5804b066e074c1c5839302460bd41fa86bd015a29dc0988f73049a3d62029c14f071600dc0b9802d072603ec17680531e0223dc0d7405382e60bb412b824d00a60eb40068369007e3b82029c667031202b438a8052835f3bf420f87151e060954018414f871600dc0b98393035e03ec1768d4f029e199c0568d60835f037406f838b006e05cc1c683930246010c0e7812900960bd41fa86bd015a29dc0988d7282a7374c0a98d8283130bb433383ed015a23dc78d418781ba037c0918337015e4b6410e81f10231053e1d68406829b053475781811e6d05360b881751d8d03ee1db92d102b903a67e881811dfd00de184803680a73bb40c08fb6806f01f406e80df00a600dc016838d07260e2c07488f701f60f5442e8fe102ea0bdc7bb8043025103ee06e80df06d20d941df86430c8e08bc94e83d3027e49441ec88f301f606041f540fb84823bc2074c0dd01be190c323813f24a21482040c0811e1e063476740818302061c7f24053805a0e4c1c580df01ba01f404080cf075a0f54323822f06ca49449b6841f00a60f641df83d3236623cc29080e91aae0ccc17040e9887a0fa44298d50814f0fac6bb8093887a0fa2040c07d01ba037c1c68393071602040498123008604a4092804b01d2199c42e82f51ace3774098820a8127020403e80df005a0e4c1c58093008e029c055885d1afa374c6aa82f7087a214a049c08100fa024c14485228127037c06e808d00d6009c0748081012503a618982cc812701f41c986670ebe36340a681831ac102061c58368806f0e4c1c58037024616c40404037805a00dc6a98f0111ee3bf4209841f1e06095401885f3023100de016838d0716191c20f8037012623dc04f819b03023f4a04fc36910ba4322049c09303360da442e90c4812706047e740379b8236f421e859b006e4e32016c3930716053c016809f01260a7403e409f82e603ec06f402d8312053c1c9838b005a048c2d8931b01ba024c17a80d101c22cd2049c38b072616c4091814f0103037c28281cf01ba4c6c19b82a50c860bd4068809305861f3a016c07d029e037c016809f0102062459a409f8102053c1c68393071603a410a80e1033902060a78081076e08bc32380dd083e014c04683d9016902060a7838b010100b60a78045005a027a040c369010100b61c686430c8e0374109802d0679027e053814f071a0e4c1c5809f01d206ba04fc3930312199c1c58151013d06be1f1821481f7371c7ec8175053a03ec7b7407d871601f20c4c3ad029e0e2c1b4885d0716037c06e8feb05fe01f20a7c38b08361094210814f075a00341b4885d0dca442c88190f9222a415c82f83e91d2a034c0a5414f8726109421081890836199c0d7814e8313034c3338189035f191c0564189a29a455c89884b91ca9053e8a6913f22ae417c75140fb8086485a074c3ad0cce0eec98f80e8817b015c02a407d860a05ca016c02d01e2)) (q (ReplayFast.packedGroup 6 0x260148421022a0f3c1ed808300b600a420180d902e61084004807506c210e406980b109ce0ddc152822f0a3a1f64110828f0006051408d80ab03b60f54478822d064a0c840f680ee82373f5c08d8e6920be3f420a2c24f028a3fe41f4900a828b04d41678145143d04d651581f3139d04660b9802d20c607a4097816502310456131839681fb176c2ee80fc8213394c70284c71c9500a6014810388420d6a002c0050e2a30d437340e383d204bc7ba40a3a136118c8514029879e033c03a83cf0146109c1c68025005205941b380cb0d0a02ec0038f8500fa212c080409781960d9c0b2817303b604bc79c40298106016c04b8011010e0f1416e802901c60422014c029079e028c081861f06d20ff408a813502e5022e045829a826b00a401281db23ed04561e780a30c3e0da48bb815c82070f14041805b012e004403a80a3084e0e342018439044e03e4069800300fa040c13a85b5040a0c4c333854707b2190429582b9029220cc11183e906aa0dbc862410381f2034c1138361026a00a41e280750146109c16580c1166a04dc1ac802c8147108c08180a3022a0b2440585cb078a09ca08ac36101a60e5c28f837682070d842d081988147096416a407582a601d407c408b847a426203ac08b0872066c05184170836034c1d783db000601d4055c56d07d20a6c11e824f2131028e081819b06c2028c05581a3085e0fdc1fc844d032a04520d1c1030336104c1c682ef01b9040e081819b0116068c09481a907160e341b38e21014602ac057817307c20f240ed41a98336040c0d18361085e00ec1fc844d079e0f3405180af02e6065471081db07c1068e20d835a8207066c05881030346105c20d8229075e0f6c15887d88347028c06e83b901c221b2081c6450b9e040c3dc40fd86c203f20cdc4150b920d840cd80fd81fa457c2fc85de8337106420a85a10fb20eba0ccc7d906ed06561ca9085081a091c3b9408b8116054e209835a811706640a981950ae6102c207808b0eba03e2045c93f06c2116c3ec83d90a8e01141b9808b086a086c10c838b004e0bc42f080ef03130c9c0c48366832b0d840ca80fd0b5a1f641b9838d0f5206a20cac361032906661b085c9082a169c07e81958866457c3ae8396832719cc6ef415386b6106c1c68e2104b9016e0de84e700b504a60948d9d006209441298dc4825304a46ca803104b64152094c1291bae093c6dd4129849a48e2023c15325324a241574013816a03840238013046103ee08b80fb02520646201826082532c6409492e907861d4c80e83cf263e0dec1cc81230406214c1ad841f07aa0ed484080fb0a4206446ab83e91aa10646094837b07322c641e187530cce03ec1ea83b521024ba480e819106b6068c1e7931f0246080c429868b0b063c2a094c0fb16320f3c101835b07aa033c20180dd071a10649b680df025246cc19b83b7077e304402c91b50d0a01240c8868b1eea160c6ba4129963203ec06e80b707aa0d041ad838d09d6100c1e7820314b62d0c09481f313f504a61e782030262077c38284dd032a066442990630d0a059400387db032504661508f9e81f72c6408383b3079e080c1ad83d5019e100c1c684250842036c322864701fe1d7404d81eb0c76000c138929d14460efc1b2816500920b8c18b80fb1f11041e58c83cf04060d6c1ea840301a6021c1c684250752191c04d811d020e04a409183b520c6046208ec66707ae48f41ce85990ea5041e1ad838d079e080c0838853073a418c90681650233012418b80b382323e7a04dc6850dd60852044c5a900ed021608e83dd0111007e2bb90f48037006c0cd8403010a0ee404d801f0382100405981b5140907061498b5481370f6c042c35b010a026c1c68b54813702142018b4f1672006c5028b23033606d4974920d15160e7404d849315bd06d614581f314c902161c183c1003f0b4c201819b00360f3c04282d9003d02161c1801b0336100c16983770a9a0f3c07091af03fe0ec41df865504fa059434282d1080202147ba81b5016727f40f980b2836b4a943c3878d233e1dfc38487c703961b1c4d789cb0556079200fca491636007c58e419b88060f3c10183b906c226441e083cf0036246c101835b09d6264c0cd847b1736266424e917712bd006e00d83cf040612ec1c2898480370bd41e78209036a0e841e983bf02ca1a14168804b010a3e6413e8f7507aa0d0424b81c1080611d43bc870d03f20a545a78b03156a0dc4153801a852b0f3c417420985ea0dac52485590782012c339813108062c6c9528b230f0e4b4c95592d10efe2c4c32a820885272d3c145c01f14c909f6168862c83730f3c2ee8259084a06741e780170b8a100c340823304d610942ee82590cc60a0433880fd0bd6091c1018293127e45bc17d86cf03720a2c262827c85273adc75e8eb3087a2c62145c00b084a1b8c145813f01b90a2e34581908503002c1e7820306ce1ff40b2804f0dc6037c00a804b026619cc13ecd750b060a32099c13102662912134d0a9218e09046e84233801a12f45a885c5006600b411441199f3204646ba84211f1208cc25c8e06846704640698d748233096c7ba402187160e34039841f004101ce1c98c008043008402380730b5e0fe4140816504560c54076c0b5002a474a010c04703760dec06e808d00d6160424f88bd03ae) (ReplayFast.packedGroup 6 0x17474e8e99012603841d980a70c6e3a7c23180550bea043c0938b4d00c20dc47308e8906562c02053c09301c20d6c21280d300ba3a34322864723861d7474482371cfd024e069835b084a0174735807d01460e340438083079e0da41b381d700f6076c0a486450c8e19cc750815d009a099202ec35b00fa028c1c68425010e020c1e7805d2016024c1b4836703ae01ec0ed81490c8e19cc3ae914b20d62022049c35b084a017405180e10126191432391c30eba2022049c0d307661094805807d071a020c04988f10f3a3e5409391488127438c85d8809054e1d7409a81d700590176069835b00fa028c1c68425014e03841d9809300ba119400d903f16a6298c2db85c30b8204c49b990bf09b23d8a049c0a701c20d6c20d822f0842109488f80b301261d741ec81d12275024e837829f07d2024c9b9843906a244ea059c35b0836109407086450c8e470c3ae829e814f0d6c20d807d01460e34212808701060f3c1b4836703ae01ec05384652006076c08086470ce61d7489e906b053d028e1ad841b084a01441ea91092202028c0698e9308ca029e00d8b2081470d6c2128051084243dc88483d5010e390421f803507d211dc82a8775234608bc1f983970b262c640068218813b438c71b843f21a90246816815c811316b449f406380c6044a03ac23304d501461a083d500a20f3c1aa80eb130901461aa8051079e05ca028c6ab0d421ab4028808900ea0eb40ff804d24c6191203ac3cf00ea02441c9809d0c96463c322409da556099409181511e5102468a191530036192c272918f0ba64544231913680a30f3c04492b100a2080c8bb885c80a31aac34a808925620142044d2b1079e0d544c2405180a205b403ac5db00662172028c383000e05b40bb8183031a0ddc7cf8f2b1bf60dec948404d8bc60222023c69d21b100a6160886e803f055400f904f1ba20934863401f84720c6c2319059049a376a005c3cf0012007c2bf8577001600a4023804d07f61b9c38a805104620e4406b405180120b6c1d285850afe15dc02889f30146072403682bf069101461b381f71ea20f9c2948652808f10ac0fe818a8053002400f812906d22cd432d82648017002400f85850afe09741b48029071a2cd40b0800b122a10aa014c0290012007c12e83690b0a15fc59a861502c100a6004857703160fec00f825d06ce0c8c3738daf18a605cc2788b2d06c20e540ab4017805209340fa400b88aa037a004c35b001201d400b842b0012005c00580df08aa191a005c009002e01d43fc83cf008e002c1b3805100f70dec0884051879e011c0b9838d042e0f3c023800b06d205cc00b8009028a014406f4067964e27bc15d80f5040101461fe802103b6358c0d58f32808f0f3c0b983f9071a005c00480752512037437380df02521154016809d06ae0ed4342812f03d202ca01cc15901c900a66cb82371b55005e048807b0bb2100c00483cf083e0e34023800b06d20d9c01c83fd00a2035401480670b4249dc0538613078e05cc20184eb01ba06b400b40a78912029c1bd819c814f0d84297881b01bd01461e7804700160da48fe81371669011e1c68047039a1a1403d800901ba301c0f480510b060832028c051214e08ec6e640478806002422281ff008e00b203dc07b0eba002406f4091883e03f203dc41f01e6116a033c3cf001610141b4405b829a069201cc52d10ae0f62014c3cf00160d9c004807506d200a422d817307fa00941e280d505ae45cc2158c110a42076c1a383eb012223dc053402981f2002403a832f08520f3c005836706d20b5c1e2842b0b4249dc19f848924be047c06a91730bb213ac1b08c11089e039c107852f06f605cc00bcb2713de076c07a8ed2801700e40148009079e01d421c800b00ce005c113822500b6028c8fe87e125320fe43248115006209440b9807b0205019e00480750872019c2e8822500b6028c033813f0f6a497c3f0841f0c92030408ac24d04ae039447b904c818300c467382512192431c86283e50509028e215874b0251005e1e2825d0472075416385a70b8e0302005c0090016180431b8039079e01d421c8017022a054c12280a2822b09a402b8102802f095c0b9826902360452005c029001201d419783cf032a47f42d08be9002e002c0cc85a5005a10a2081d0c7020643220ccc2d721064d3c1d38120832b002403a842b025205161c880de80730f3c0a2803882a70d544bd414586aa05ca01cc00900ea10e46e98dd10072376c2318b20807337446e987b500ce04fc6a5846500ba417c6eb841f0fc2373c6ca80390469019e12e8e83047100a61e780cb001201d40a28067219e36ec86380292191019e0338dd104d2096c12691010fc2413a0a2c00900ea0cbc1e787b5028a497c3db841f005a4dfc2d185a70c664d8c8418c29047245bc1608d34828b002403a842b025209741fc86e701620ce2033c0671641046e300805500f601846d441159bb6096c1268241222e41643f090ae80cf04546ed910d04b609040339117180e42ba08ac4630426374c300825b180e4422081c1a7219d00a602b8439034d00261b0825f005200240698103022900261ed8009023600a421c80db016205120a4c1010689051606d835b0c8a026421091c30156000a08dc42301f90026004835a81df07cc3d540d9a1ce43b4870905f1d1d))) (q (q (ReplayFast.packedGroup 6 0x1482004c009000601f40af80ac80130e3400e8011079e002421290810312148406f804924a100260018039003a004400683cf071a06241c9819f05220cd40044011837e06f40088b8280131d7401680450bc20be410c808f0aee002405a401d86b600bc0118079003a037c018807901be037401081e7006e01ec0228520806f0f3c15a8366803b00740178023261200c401b8021079e0d9c1b48079064e0134290824119420122026c3cf06d231f429080498bc2304201bc38d00f2008406e80e1079e0162018c01d00f200c407080a48063008c017801d21023dac60f8079083e0f3c1b48367064a4d5c0db85e1013100867b582411ec10076023802f004601e4215801d079e0dec17a83b901ba037c02080c3022202d49748366803b01e406f801d1ed6096c7ca401d8726300401b838d004216cc00e402f80f20f3c0178203065e00c403e8429220e0f3c10183fb02e60f543498091130a02148884031805e01e4018807d085900c6017807d009201e4214860104ae09440388ca1105200c2024c02300a23dea017c023009206340178f3c8093008c7bd802f80f2037406f85810101008e011804702ea05ec7f2402380f2008c10f802f006201f41e78203038a10b2017c3cf007a015c011821f040610e4017825500fe438c36a91a3123a1044869402380f20934072856f00460e4c1c6824d01ca01e403e817502e20122011c24d01ca04ac03c83cf085a2f3c01181c5040501261e78ecf05fa061a023c07d06b500f60018de321b60f3c06e900101be00f403e82030162051a01ec17503023e2c2c08f1c806b01cc216400d81be000e01e8047001a034c1ad841b00fa00d4210838d084a0f3c59a83d501c20ecc001875d005a0b1408c40038c6e000c12780ab01b20ab41958127016500f6023800d01a60d6c20d807d006a0e4c1c6808309d60f3c02880790706097c01e91af077e1a140b2812f03d20a8201ec3cf007a075c0334047808e0d6c1c6800d01a61094323875d0006191401a841b01060f3c028824f01561e742e880e100660da41b6809e808f0d6c1c6800d01a61094323875d0006191401a841b0106093c055879d01c20572006c00d06b6109402986470c8a011c01a8421079e014411780db04160e5c083804d018d00361ad842500a6191c322804708420e34043822f00fa036c1cb8107027e003416991932572012413c4053808e0d6c210822f072e045a023c35b07260e34043808309d60f3c028843904060174023808b03ae022404b807b01b6014c033c1db00cd014e01a835b071a109404383cf0c8a03fc09f809b02ba014c121824f001a099430192b900ee40da051c00d02b9026e1ad842502ba003418c4067842e019a04bc08906b60f3c1b380830116075c023805d0872080c210838d084a0144105809706f60a0c06b80bb04fd025e1ad83cf06ce00d41c6805102ca025c0a482670486212c7ae40898106022c0eb8035008e01741e7843904060d6c1c9838d07aa0384831875301b60f0c34281650136047405180890d22102400340a3879e0e4c0d68bd48137418c1ad838d079e1d4c1e1816501c24af41ea80350872080c2128087001a099495c830123ee090c1278edd02de3d22045c43906b60f3c045809b07aa20f48d7409b879e080c1c9838d09d601e404d408b879e10e4101835b07260e3427580790116026e066803c81170d6c02e83cf087210941ea80e106ca02741df8645253a07aa023c35b084a028c32280510842216c02e8439006a0e4c1c6808701b604fc045815d0136047402380c1097243a2060c69d1c75022e00692b90062202411e808b087e38b2059c1f11ed502ae01887ed101208f482f909a81470d6c21c805d00a2108442d809d0726028c1c181c681470d6c21c805d079e0144210885b013a0d44101838d20e6187459a92e920c61a040b280e2813b0f3c1b48365077e0f4c8d7839f0c39017601a835b08421094323805d1c6a0274719843d1c71027625c844121ad0176028814b0872017404e80a308821a7489483d704d9028e05183d70d3a44c2051c24f20cd027625c844304da0f5c34e914c80bb017404e824f0d3a03941eb8e4e813b07441278e2707ae4e2202ec69d1c920f5c1278e1c806b0d6c21084250146017401a80ab08b6191c08b814302720b9a01ad0e31c6e435404e8477006a0fa43ba803123460f5c1f9859d21dd02ae02e80a306b610841c68425010e0f3c117807d01b60e5c0598645027e03548c982d3001a4ae402680c1009209e45408e1104ee3eca024c3cf01c246bc02c83bf009202ac0fd40c180ba0d6c2108393071a109406081e2809b1734026803303fe0da2060c0c12326036c1e7805301c246bc0d683bf040e0a6c4048311087e08dc71240d580ba0d6c0598421045e0e5c06b80d502b9035e1ad838d0136057206ac35b08420174117839701f61094322807d08360e4c1c680e101aa07aa060c0c1201503560f183a901c2036c1e792e9253a0efc0b28207035a068406081f303860e3c21f810881833fe421f8e1081670d6c210805d045e0e5c03e838d010e0d4405990730c3a2cd414c839f25d20f4c3df821b14ee1a041df8105032d02ce1ad807d07260e3427580790706071c00683cf074600f2053c3512389024e070863680bb034c1ad841b00fa028c1c9838d084a) (ReplayFast.packedGroup 6 0x58c16e82e50056037c2c0807d01c2000400f81d704f60d5416c8c350065007e1e78021078a002c1ad838d00060374064800f02c606f416e821d00fa0384144802d000a10642d08239003e006c8fe400b86b601f41c6800500420f14070800301ba0324000813d006e0a1c16380090056089c005801b08c600e4144803b9ef205d46e8403980420f14002800301ba04f4163822706b603241c680370056038400585dd048e006c03e80df0a320d54019cc11003d002e000800f079e4a6401681d7001500161ad80050042038400180dd01920f3c1c6803700560da40eb8001001e0f3c00585db00660572005c00b049100ae070800301ba0324012802d03ae00aa01bc3c5236e46e40d8838709fd0016000800f0006037c06e858100420f1419582c706f20cd4070835b00fa0e3400281db006b0c4c0ae402b8002003c1e78641006d0086000800f079e00ac0b980e1000603740648021006a00bc1b181d703b500de0ed8172806b000400783cf0b1a075c1a682e9146d00be1e7817300060004007801d071a10640b28009050e00bc0ba80bd1ef100be0978d66803b00740be402b8042038400180dd079e301c1b385dd01be08e402280a30431009e0e28238804319140708001001e0f3c0b98021072a0e341e881da8043003c070800301ba02dc201803e802704ec05782b2800f03bc08740018006009c010801303b2001c00080dd01be360c6c58d870eba2dcc6bb8d8100aa018402f824b1af2358c8408d7c804f0084003800124be000c6c34021800217640108003004b037c01a842a804701a41a5402183b23884009800303dd004e00380031af5004600780dd0992037a003c1d90022008403c80dd0002003c1e78b730012004c06484710046006c2ed835b080601f401281ad0b620cdc05c8141009608540038027200e131c7a24027802201e406e8b730042008c1e780010806004c0648471003600241ad807d004a16c42ed800f035a050419b80b9042a012c0f0802b08c609047e04023802201e406e8013019200ac0108b731f42008c008807901ba000400980c908e200ac7ed82411f91008e1e781730012003c09380551e75004e008807901ba2dcc00085a10056008406f80270026008c9778455029d008e06e800f01be0234068803701be01cc2d0881b0bc6008c119802e806f0f142d082c7070e49dc19f401380f2037400780df011a03441e2800100560044070800900420f3c00d863d23221d741ad82c700fa01cc09e802500260da402181d7016a10e41f4834704823e92013c00100f200ac06f80270eba08e2017c61704221862013c07901ba003c06f808d01a203841e78366802300ac010807901be03740468001001e0f3c008842d085e00ec0378455180216ac0bc802701a2080c070810d237200bc1af818e802300ac010807901be03740468001001e0e340398063085603448dc8011078a0cfc1c3812c802301e406e80df000201cc1c682ef002100be1e28510805701e406f8001005600bc1c68073055100be06f842d085e00ec71085ab02f100ae01580010b4247f2015c5cb00021684123807901be1d7406e808d001e21bc15e82b7005201b401085ef00560f3c00d835b080601f403984190012004c0128043004e1f3c0e78297016a07b421c828707d2118c7d6402580f203142318094804301e406f80dd011a003c1e7835b071a059401080290656388401780511fc602f47f6402180f20f84000807906b6008406f881b079e003c1c6802300e6084421c83e308321684004801307d208640b5402381be01cc1c6834f085618f416a402181be0d6c039838d01ba023400783890b0200141a780750855001600783cf02ca0f141f182c723220de419a80ec80030d6c001800101ba037c046800f000a00a41f0400581be0004007802100820374046802d0c820f84437806d057a0adc41f81d70046418c002800b0d9e02d2011c38d00210086000838d085638841f04001884a106420f80090042000400988f7203602f4802401380123fcc05e8ffc800300246c48d811afe004c6c580550b36118c236800110e1008621280dd01be023420c8009083e01f40078029004600846c48d7f1af235ec2cd847707d21dd46bb91a307e60fbc07b8d4f179e08fc6be4021884a037406f808d001e00a420c8009083e009447b8020804710640048425083e004c011802583663f62011c009087a00867e782411f7d004e6c4843d1afd00463428196801f0ee412f8383004a008c1e1800f06b64a740f587530059003e01183b3018601941e7820305ea00e400180df006e0eec01e800f01520d6c1c6801107aa004c016809d0a42006c0108463002d00f601183c3079e01ec15a40398046000c03283b5079e080c01280df0776077401b803117462fa4094403781be0ecc061806507860ed417a81850376011472d875d02b602d4977802d0bc24622018c0310482093481940319b4208dc6da4017802e03a46df402384be0e0c0ae402180060e34209841905dd007606e816901bd00461e783b520c601940b3400986b601f401e801d0012000c6b580510022374c1c9838d079e03746c180df011a05bc6ac804300f600842d880d101c20da2010c16f1ab2418c17e8101098e37cc1968520802301f46e98d6b079e03746c1816f1ab20d9417e8039180e)) (q (ReplayFast.packedGroup 5 0x240258337000218f420f8233005a075c11580c900d603c498e918f00260cec0dc801f0262131c50c828c80270f3c1b380cb02663dfc0c988f71eed00461b583c1000a003c1e780cf07aa466c98e8003032246cc14a918f002211c41df8280800f001400783cf000e003400980cf06b64c7400181910022013c20f80fd0029004e003800502ba000c1ad81d9062608cc1a7800b804a191a003c007080e0002003c093000b0004007800301ba037c046800501a201bc005842d004a190403e8013000e004c00180dd01be0234007800501a201bc005842d004a00b403e8641000202bc00d40138006037406f808d001e0014068806f001610b4012802d00fa0e4c320801907120b7c00083cf1102007409080af198e074a005c00301ba003c002801901be02341c4886f01a20b7c00083cf0016004c0238017014200741c6839323ce2f3c090804b0b6207fc83181330041005e00b8013008e000c06e800f000a006416f8001079e001c1db802708060492013c00f000a004c02380170002001c8cd801b820a043a00bc013008e003c027800301ba037c046800501a201bc004838910de006c0ec8099002e46cc14a804b077e04cc01084631ebe3da411b8f4e80433d5c6b8823b1ec9005e00180df001e004c02780990806006c02380dd011a0014068806f001200641c4886f05be0f3c090801700b500760858175035d005e00b84630061004e1e7801302e6080c18989848027000c06e80df011a003c00280d10026028c00e803500290076009800301be002c0518c11079e0d9c1b485db00360374046800f000a0344037838910de00041b583c1020200741948021004e00ac7ab8f65046e3dc2015c175098e37fa013c01f1f1d008600180dd01be0234007800501a201bc004838910de0004231801f1ebe35a41208f68803f05d40988a191b7d007613786810c25004e00280bf0002000c06e80df011a003c00283cf003a0924005838905be02840ae83932632004c663401d8006037c0078001015e076a005c3d50006037406f808d001e00141c4886f079e009c1018287017e000c06e80df011a003c0028389079e21bc0138203050e00741bf837500164d3c068806f0012006416f801b0796118c19d817f071a0e4c931890706160cdc090401d8006037406f808d001e0014068806f00120e244378001079e0f54013800b04063274143801d0036032c231803a803b000c06e80df011a003c0028389079e21bc1ea800b193a032c017400b8006037406f808d001e0014437838901a20f3c013820305120c7400e83930b6100161ad8021078a00141c6800b079e000c06e80c9001e) (ReplayFast.packedGroup 2 0x238005000e0004001800903ae020c06e80c90c6d000e0018001014e0012004c02d06b5000e00380af001900060038011000202bc1fe80cc80030014003836b0782008c001800b000a000c06e800f01be0234014835b000e00441b583c10046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27950 : (runProg 6 (evenMask 217) (s27950,get4 s27950 0) p27950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h60 h63 h64 h72 h80 h88 h100 h103 h104 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u60 Z3265 60) 63) 64)
  have u56 := (R u64 (R u63 (R u60 Z3269 60) 63) 64)
  have u48 := (R u64 (R u63 (R u60 Z3270 60) 63) 64)
  have u32 := (R u64 (R u63 (R u60 Z3271 60) 63) 64)
  have good : Claims4 f s27950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R (R Z7453 u80 80) u104 104),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5167 u48 48) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨Z2770,(R Z6902 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z172 72),Z4422,(R Z7544 u104 104),(R u72 Z172 72)⟩,⟨Z1117,(R Z5455 u32 32),Z1117,Z1117⟩,⟨(R u109 Z2115 109),Z6422,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7090,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z485,(R Z4688 u62 62),Z7699,Z485⟩,⟨Z1349,(R (R Z5683 u56 56) u103 103),Z1349,Z1349⟩,⟨(R u100 Z2277 100),Z6588,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3460,(R (R Z7230 u88 88) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z576,(R (R Z5007 u32 32) u48 48),Z576,Z576⟩,⟨(R u93 Z1490 93),Z5996,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R Z6784 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3710,Z7349,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4182 u62 62),(R Z7486 u80 80),(R u65 Z30 65)⟩,⟨(R u20 Z941 20),(R Z5220 u62 62),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u100 Z1859 100),Z6266,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2786,(R Z6951 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z276 72),(R Z4498 u56 56),(R Z7572 u88 88),(R u72 Z276 72)⟩,⟨Z1146,(R (R Z5537 u32 32) u48 48),Z1146,Z1146⟩,⟨Z2161,(R (R Z6462 u88 88) u104 104),Z2161,Z2161⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7161,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z507,(R Z4917 u56 56),Z7736,Z507⟩,⟨Z1388,(R (R (R Z5728 u32 32) u56 56) u103 103),Z1388,Z1388⟩,⟨(R u109 Z2320 109),Z6644,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3533,(R Z7265 u104 104),Z3533,Z3533⟩⟩,⟨⟨Z599,(R Z5042 u48 48),Z599,Z599⟩,⟨(R u93 Z1529 93),(R Z6042 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2549 113),Z6802,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3763,Z7390,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4236 u48 48),(R Z7505 u88 88),(R u65 Z65 65)⟩,⟨(R u20 Z995 20),(R Z5253 u48 48),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1940,(R (R Z6318 u80 80) u104 104),Z1940,Z1940⟩,⟨(R (R Z2889 u88 88) u104 104),Z6986,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4547 u32 32) u62 62),Z7625,(R Z325 u8 8)⟩,⟨Z1193,(R Z5575 u62 62),Z1193,Z1193⟩,⟨Z2197,(R Z6502 u104 104),Z2197,Z2197⟩,⟨(R Z3208 u128 128),Z7185,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z539,(R Z4958 u103 103),Z7789,Z539⟩,⟨Z1413,(R Z5803 u56 56),Z1413,Z1413⟩,⟨(R u109 Z2360 109),Z6693,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3578,(R Z7301 u80 80),Z3578,Z3578⟩⟩,⟨⟨Z671,Z5095,Z671,Z671⟩,⟨(R u93 Z1581 93),Z6084,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),(R (R Z6821 u88 88) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3880,(R Z7414 u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4352 u48 48),(R Z7523 u104 104),(R u1 Z104 1)⟩,⟨Z1042,(R (R Z5287 u48 48) u103 103),Z1042,Z1042⟩,⟨(R Z1976 u104 104),Z6368,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2991,Z7062,Z2991,Z2991⟩⟩,⟨⟨Z406,(R (R Z4644 u62 62) u103 103),(R Z7656 u88 88),Z406⟩,⟨Z1304,(R Z5633 u48 48),Z1304,Z1304⟩,⟨Z2237,Z6544,Z2237,Z2237⟩,⟨Z3384,Z7204,Z3384,Z3384⟩⟩,⟨⟨Z559,Z4985,Z559,Z559⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5841 u62 62),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6761,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3645,(R Z7324 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z747,(R Z5134 u56 56),Z747,Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6146,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2682 49),Z6843,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4088,(R Z7434 u80 80),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4147 u32 32),(R Z7459 u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5173 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1789 u36 36),Z6212,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2774,(R Z6933 u80 80),Z2774,Z2774⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),(R Z4451 u48 48),Z7549,(R u100 (R u72 Z185 72) 100)⟩,⟨Z1121,(R (R Z5483 u48 48) u103 103),Z1121,Z1121⟩,⟨Z2133,Z6430,Z2133,Z2133⟩,⟨(R (R Z3050 u124 124) u127 127),Z7101,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z491,(R (R Z4702 u48 48) u62 62),(R Z7706 u104 104),Z491⟩,⟨Z1355,(R Z5694 u56 56),Z1355,Z1355⟩,⟨(R u100 Z2286 100),(R Z6606 u104 104),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3467,(R Z7235 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z580,Z5023,Z580,Z580⟩,⟨(R u93 Z1494 93),Z6006,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),(R Z6788 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3719,Z7360,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,Z4202,Z7492,Z35⟩,⟨Z981,(R Z5230 u48 48),Z981,Z981⟩,⟨(R (R u100 Z1866 100) u104 104),Z6278,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u63 Z2807 63),Z6955,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4524 u32 32) u103 103),Z7579,(R u72 Z285 72)⟩,⟨Z1155,Z5553,Z1155,Z1155⟩,⟨Z2176,(R Z6470 u88 88),Z2176,Z2176⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7173 u80 80),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z511,Z4924,(R Z7745 u104 104),Z511⟩,⟨Z1393,(R (R Z5736 u32 32) u62 62),Z1393,Z1393⟩,⟨(R u109 Z2324 109),Z6656,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3542,Z7280,Z3542,Z3542⟩⟩,⟨⟨Z607,(R (R Z5049 u48 48) u62 62),Z607,Z607⟩,⟨(R u93 Z1533 93),(R Z6054 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2553 113),Z6807,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3811,(R Z7400 u80 80),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4247 u62 62),(R Z7509 u88 88),(R u65 Z69 65)⟩,⟨(R u20 Z999 20),(R (R Z5260 u32 32) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1949,(R Z6328 u80 80),Z1949,Z1949⟩,⟨(R u49 Z2895 49),Z6998,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z332 72),Z4596,(R (R Z7635 u88 88) u104 104),(R u72 Z332 72)⟩,⟨(R Z1197 u88 88),(R Z5587 u32 32),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2210,Z6512,Z2210,Z2210⟩,⟨Z3318,(R Z7191 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z544,(R Z4962 u56 56),(R Z7804 u104 104),Z544⟩,⟨(R u20 Z1421 20),(R (R Z5812 u56 56) u62 62),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2364 109),(R Z6736 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3594,Z7307,Z3594,Z3594⟩⟩,⟨⟨Z694,(R Z5100 u62 62),Z694,Z694⟩,⟨(R u93 Z1593 93),Z6096,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),(R Z6825 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3884,(R Z7419 u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4374,Z7528,(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R Z5293 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1996,Z6382,Z1996,Z1996⟩,⟨(R Z2996 u124 124),(R (R Z7070 u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4656 u48 48),(R (R Z7664 u88 88) u104 104),(R u65 Z440 65)⟩,⟨Z1329,(R (R Z5643 u48 48) u56 56),Z1329,Z1329⟩,⟨Z2241,Z6552,Z2241,Z2241⟩,⟨Z3413,Z7210,Z3413,Z3413⟩⟩,⟨⟨Z563,(R Z4991 u32 32),Z563,Z563⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5855 u48 48) u62 62),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6770,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,⟨Z3671,(R Z7334 u88 88),Z3671,Z3671⟩⟩,⟨⟨(R Z771 u80 80),(R Z5141 u32 32),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z6154,Z1712,Z1712⟩,⟨(R u113 Z2719 113),Z6854,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4095,(R Z7438 u80 80),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4158 u103 103),(R (R Z7466 u80 80) u104 104),(R u65 Z22 65)⟩,⟨Z926,(R Z5181 u62 62),Z926,Z926⟩,⟨(R Z1817 u103 103),(R Z6234 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2778,(R Z6940 u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),(R Z4482 u103 103),Z7559,(R u65 Z227 65)⟩,⟨Z1138,(R Z5495 u56 56),Z1138,Z1138⟩,⟨Z2150,Z6440,Z2150,Z2150⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7120 u104 104),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z498,(R (R Z4716 u56 56) u62 62),(R Z7710 u104 104),Z498⟩,⟨Z1359,(R (R Z5703 u56 56) u62 62),Z1359,Z1359⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6616 u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3498,Z7241,Z3498,Z3498⟩⟩,⟨⟨Z584,(R Z5029 u103 103),Z584,Z584⟩,⟨(R u93 Z1498 93),Z6014,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),Z6793,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3729,Z7368,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4211 u32 32),Z7496,(R u1 Z39 1)⟩,⟨(R Z985 u84 84),(R Z5242 u48 48),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u45 Z1873 45),(R Z6294 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6971 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4532 u32 32),Z7586,(R u72 Z289 72)⟩,⟨Z1170,(R Z5560 u103 103),Z1170,Z1170⟩,⟨Z2182,(R Z6478 u88 88),Z2182,Z2182⟩,⟨(R u60 Z3076 60),Z7177,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z519,(R Z4929 u103 103),Z7760,Z519⟩,⟨Z1400,(R (R (R Z5743 u32 32) u48 48) u56 56),Z1400,Z1400⟩,⟨Z2329,Z6666,Z2329,Z2329⟩,⟨Z3566,Z7290,Z3566,Z3566⟩⟩,⟨⟨(R Z616 u80 80),(R Z5068 u48 48),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,Z6066,Z1553,Z1553⟩,⟨(R u113 Z2557 113),Z6812,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3824,(R Z7404 u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4326 u32 32),(R Z7514 u104 104),(R u1 Z89 1)⟩,⟨(R u20 Z1003 20),(R (R Z5264 u32 32) u56 56),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1967,(R Z6344 u80 80),Z1967,Z1967⟩,⟨(R u113 Z2933 113),Z7022,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4604 u48 48),(R Z7641 u88 88),(R Z352 u103 103)⟩,⟨Z1254,(R Z5602 u32 32),Z1254,Z1254⟩,⟨Z2215,Z6528,Z2215,Z2215⟩,⟨Z3339,(R Z7195 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z548,(R Z4971 u103 103),Z7819,Z548⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z5823 u48 48) u103 103),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6750,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3632,(R Z7312 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z718 u80 80),(R Z5116 u32 32),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6118,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2614 113),Z6830,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z4055,(R (R Z7425 u80 80) u88 88),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4392 u103 103),Z7534,(R u65 Z128 65)⟩,⟨Z1095,(R Z5301 u62 62),Z1095,Z1095⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R Z6404 u88 88),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨(R u60 Z3002 60),Z7082,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z459,(R Z4668 u62 62),(R Z7680 u88 88),Z459⟩,⟨Z1335,(R (R Z5658 u32 32) u48 48),Z1335,Z1335⟩,⟨(R u60 Z2252 60),Z6560,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3433,Z7217,Z3433,Z3433⟩⟩,⟨⟨Z567,Z4996,Z567,Z567⟩,⟨(R u29 Z1477 29),Z5978,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),Z6775,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3682,(R Z7339 u88 88),Z3682,Z3682⟩⟩,⟨⟨Z776,(R (R Z5146 u32 32) u62 62),Z776,Z776⟩,⟨(R Z1734 u36 36),(R Z6174 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2753,(R Z6859 u104 104),Z2753,Z2753⟩,⟨(R Z4104 u48 48),(R Z7442 u80 80),(R Z4104 u48 48),(R Z4104 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4172 u48 48),(R Z7477 u80 80),(R u65 Z26 65)⟩,⟨(R Z932 u84 84),(R Z5211 u32 32),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1852 100),Z6254,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2782,(R Z6947 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z247,(R Z4493 u48 48),(R Z7568 u88 88),Z247⟩,⟨(R Z1142 u88 88),(R Z5516 u48 48),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2157,(R Z6454 u88 88),Z2157,Z2157⟩,⟨(R u60 Z3061 60),Z7139,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z502,(R Z4910 u32 32),Z7725,Z502⟩,⟨Z1382,(R (R Z5723 u32 32) u62 62),Z1382,Z1382⟩,⟨(R u109 Z2316 109),Z6630,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3527,Z7251,Z3527,Z3527⟩⟩,⟨⟨Z590,(R (R Z5034 u62 62) u103 103),Z590,Z590⟩,⟨(R u29 Z1506 29),Z6024,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),(R Z6798 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3737,(R Z7375 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4227,(R Z7501 u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z991 20),Z5249,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1924,(R Z6309 u80 80),Z1924,Z1924⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6977 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z315,(R (R Z4536 u32 32) u48 48),Z7603,Z315⟩,⟨Z1187,(R Z5568 u56 56),Z1187,Z1187⟩,⟨Z2186,(R Z6488 u88 88),Z2186,Z2186⟩,⟨Z3202,Z7181,Z3202,Z3202⟩⟩,⟨⟨Z531,(R Z4933 u56 56),Z7777,Z531⟩,⟨Z1409,(R (R Z5794 u62 62) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2356 109),Z6680,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3572,(R Z7296 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5090,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),Z6076,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),Z6816,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3861,(R Z7409 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4338 u103 103),Z7518,(R u1 Z99 1)⟩,⟨(R u20 Z1007 20),(R Z5281 u56 56),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1972 u104 104),(R Z6356 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2978,Z7032,Z2978,Z2978⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4627 u103 103),(R Z7649 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1286 93),Z5618,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,(R Z6538 u104 104),Z2225,Z2225⟩,⟨Z3359,(R Z7199 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z555,(R Z4975 u56 56),Z7835,Z555⟩,⟨Z1442,(R (R (R Z5830 u48 48) u62 62) u103 103),Z1442,Z1442⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6756 u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3639,Z7317,Z3639,Z3639⟩⟩,⟨⟨Z722,(R Z5125 u62 62),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6130,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,Z6834,Z2628,Z2628⟩,⟨Z4074,(R (R Z7429 u80 80) u88 88),Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z141,(R Z4403 u48 48),(R Z7540 u104 104),Z141⟩,⟨Z1108,(R Z5423 u103 103),Z1108,Z1108⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨(R u60 Z3009 60),Z7086,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z475,(R Z4678 u56 56),Z7692,Z475⟩,⟨Z1344,(R Z5675 u48 48),Z1344,Z1344⟩,⟨(R u100 Z2270 100),Z6578,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3454,Z7224,Z3454,Z3454⟩⟩,⟨⟨Z572,(R Z5003 u32 32),Z572,Z572⟩,⟨(R u93 Z1486 93),Z5986,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R Z6780 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3692,Z7344,Z3692,Z3692⟩⟩,⟨⟨(R (R (R Z801 u8 8) u32 32) u48 48),(R Z5161 u56 56),(R (R (R Z801 u8 8) u32 32) u48 48),(R (R (R Z801 u8 8) u32 32) u48 48)⟩,⟨(R u100 Z1750 100),(R Z6188 u88 88),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2763,Z6865,Z2763,Z2763⟩,⟨(R Z4115 u62 62),(R Z7447 u80 80),(R Z4115 u62 62),(R Z4115 u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R Z7455 u80 80),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5168 u56 56) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u36 36),(R Z6202 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2771,Z6906,Z2771,Z2771⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),(R Z4438 u103 103),Z7546,(R u100 (R u72 Z174 72) 100)⟩,⟨Z1118,(R (R Z5459 u32 32) u48 48),Z1118,Z1118⟩,⟨(R u109 Z2116 109),Z6424,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7091,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z486,(R (R Z4694 u48 48) u56 56),Z7700,Z486⟩,⟨Z1352,(R (R Z5685 u62 62) u103 103),Z1352,Z1352⟩,⟨(R u100 Z2279 100),Z6592,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3462,(R Z7232 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z577,(R (R Z5008 u32 32) u56 56),Z577,Z577⟩,⟨(R u93 Z1491 93),(R Z5998 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),(R (R Z6785 u80 80) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3715,Z7350,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4183 u62 62),(R Z7489 u88 88),(R u65 Z31 65)⟩,⟨Z962,(R Z5224 u32 32),Z962,Z962⟩,⟨(R u100 Z1860 100),Z6270,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2787,Z6952,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z277 72),(R Z4506 u62 62),(R Z7574 u88 88),(R u72 Z277 72)⟩,⟨(R Z1147 u88 88),(R (R Z5538 u32 32) u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2162,(R (R Z6464 u88 88) u104 104),Z2162,Z2162⟩,⟨(R u60 Z3066 60),Z7164,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z508,(R Z4919 u62 62),Z7739,Z508⟩,⟨Z1390,(R (R (R Z5730 u32 32) u62 62) u103 103),Z1390,Z1390⟩,⟨(R u109 Z2321 109),Z6645,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3536,(R Z7266 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z601,(R Z5043 u56 56),Z601,Z601⟩,⟨(R u93 Z1530 93),Z6046,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2550 113),Z6803,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3765,Z7395,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4238 u56 56),(R Z7506 u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z996 20),(R Z5254 u56 56),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1943,(R Z6321 u80 80),Z1943,Z1943⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6987,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4548 u32 32) u62 62),Z7628,(R u72 Z328 72)⟩,⟨Z1194,(R (R Z5577 u48 48) u56 56),Z1194,Z1194⟩,⟨Z2198,(R Z6504 u104 104),Z2198,Z2198⟩,⟨Z3209,(R Z7188 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z541,Z4959,(R Z7797 u104 104),Z541⟩,⟨(R u20 Z1415 20),(R Z5805 u62 62),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2361 109),Z6696,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3589,(R Z7302 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z682,Z5096,Z682,Z682⟩,⟨(R u93 Z1582 93),Z6086,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2591 49),(R Z6822 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3881,(R (R Z7415 u80 80) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4362 u62 62),Z7524,(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R (R Z5288 u56 56) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1983,(R Z6370 u104 104),Z1983,Z1983⟩,⟨(R Z2993 u124 124),Z7066,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4651,(R (R Z7661 u88 88) u104 104),(R u1 Z408 1)⟩,⟨Z1307,(R Z5636 u62 62),Z1307,Z1307⟩,⟨Z2238,Z6546,Z2238,Z2238⟩,⟨Z3385,Z7206,Z3385,Z3385⟩⟩,⟨⟨Z560,(R Z4986 u48 48),Z560,Z560⟩,⟨(R Z1462 u124 124),(R (R Z5845 u48 48) u62 62),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6764 u80 80),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3647,Z7326,Z3647,Z3647⟩⟩,⟨⟨Z748,(R Z5136 u62 62),Z748,Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2708 113),(R Z6848 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R Z4090 u103 103),(R Z7435 u80 80),(R Z4090 u103 103),(R Z4090 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4148 u32 32),(R (R Z7462 u80 80) u104 104),(R u65 Z19 65)⟩,⟨Z883,(R Z5174 u56 56),Z883,Z883⟩,⟨(R u100 Z1799 100),Z6214,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2775,(R Z6935 u80 80),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z195 1),(R Z4452 u48 48),Z7550,(R u1 Z195 1)⟩,⟨Z1127,(R (R Z5486 u62 62) u103 103),Z1127,Z1127⟩,⟨Z2136,Z6432,Z2136,Z2136⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7107 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z492,(R (R Z4703 u48 48) u62 62),(R Z7707 u104 104),Z492⟩,⟨Z1356,(R Z5696 u62 62),Z1356,Z1356⟩,⟨(R Z2291 u124 124),(R Z6608 u104 104),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3469,(R Z7236 u88 88),Z3469,Z3469⟩⟩,⟨⟨Z581,(R Z5024 u48 48),Z581,Z581⟩,⟨(R u93 Z1495 93),Z6008,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),(R Z6789 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3722,(R Z7362 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,(R Z7493 u104 104),(R u1 Z36 1)⟩,⟨Z982,(R Z5231 u56 56),Z982,Z982⟩,⟨(R (R u100 Z1867 100) u104 104),Z6280,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2810 u56 56),Z6957,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4526 u32 32),(R Z7580 u104 104),(R u72 Z286 72)⟩,⟨Z1158,(R Z5554 u48 48),Z1158,Z1158⟩,⟨Z2177,(R Z6472 u88 88),Z2177,Z2177⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7174,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z512,Z4925,Z7752,Z512⟩,⟨Z1394,(R (R Z5738 u32 32) u48 48),Z1394,Z1394⟩,⟨(R u109 Z2325 109),Z6658,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3560,Z7281,Z3560,Z3560⟩⟩,⟨⟨Z611,(R (R Z5052 u56 56) u62 62),Z611,Z611⟩,⟨(R u93 Z1534 93),(R Z6056 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),Z6809,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3813,(R Z7401 u80 80),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4314,(R Z7510 u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z1000 20),(R Z5261 u32 32),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1956,(R Z6330 u80 80),Z1956,Z1956⟩,⟨(R u113 Z2921 113),Z7003,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4599,(R Z7637 u88 88),(R u72 Z334 72)⟩,⟨(R Z1198 u88 88),(R Z5593 u48 48),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2211,Z6516,Z2211,Z2211⟩,⟨Z3325,(R Z7192 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z545,(R Z4964 u62 62),(R Z7806 u104 104),Z545⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5817 u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2365 109),Z6737,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3596,(R Z7308 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z695,(R Z5107 u103 103),Z695,Z695⟩,⟨(R Z1604 u127 127),Z6106,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2605 113),(R Z6826 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3885,(R Z7420 u80 80),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4378 u32 32),(R Z7531 u104 104),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R Z5294 u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2003,Z6386,Z2003,Z2003⟩,⟨(R Z2998 u124 124),(R Z7076 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4659 u56 56),(R (R Z7665 u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1330,(R (R Z5645 u48 48) u62 62),Z1330,Z1330⟩,⟨Z2242,Z6554,Z2242,Z2242⟩,⟨Z3417,Z7211,Z3417,Z3417⟩⟩,⟨⟨Z564,Z4993,Z564,Z564⟩,⟨(R u29 Z1468 29),(R (R (R Z5864 u48 48) u56 56) u62 62),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z6771 u104 104),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,⟨Z3672,(R (R Z7335 u88 88) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R Z772 u80 80),(R Z5142 u32 32),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1729,Z6156,Z1729,Z1729⟩,⟨(R u113 Z2720 113),(R Z6856 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4096,(R Z7439 u80 80),Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R Z7469 u80 80),(R u65 Z23 65)⟩,⟨Z927,(R (R Z5183 u48 48) u56 56),Z927,Z927⟩,⟨(R u100 Z1846 100),Z6238,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2779,(R Z6941 u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),Z4486,Z7562,(R u65 Z232 65)⟩,⟨Z1139,(R Z5497 u62 62),Z1139,Z1139⟩,⟨Z2151,Z6444,Z2151,Z2151⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7122,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z499,Z4904,Z7716,Z499⟩,⟨Z1360,(R (R Z5717 u32 32) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z6618 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3505,Z7243,Z3505,Z3505⟩⟩,⟨⟨Z585,(R Z5030 u103 103),Z585,Z585⟩,⟨(R u93 Z1499 93),Z6016,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R Z6794 u88 88),Z2522,Z2522⟩,⟨Z3732,(R Z7370 u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4212 u32 32),Z7497,(R u1 Z41 1)⟩,⟨(R Z986 u84 84),(R Z5243 u56 56),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1905 109),(R Z6298 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2835 u127 127),(R Z6972 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z291,(R (R Z4533 u32 32) u48 48),Z7591,Z291⟩,⟨Z1172,(R (R Z5562 u56 56) u103 103),Z1172,Z1172⟩,⟨Z2183,(R Z6480 u88 88),Z2183,Z2183⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7178,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z522,Z4930,Z7761,Z522⟩,⟨Z1406,(R (R (R Z5745 u32 32) u48 48) u62 62),Z1406,Z1406⟩,⟨(R u45 Z2334 45),Z6668,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3568,(R Z7293 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R Z617 u80 80),(R Z5069 u56 56),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1564 29),Z6068,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),Z6813,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3830,(R Z7405 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4328 u32 32),Z7515,(R u1 Z90 1)⟩,⟨(R u20 Z1004 20),(R (R Z5266 u32 32) u62 62),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1968,Z6350,Z1968,Z1968⟩,⟨Z2942,Z7025,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z380 72),(R Z4608 u56 56),(R (R Z7644 u88 88) u104 104),(R u72 Z380 72)⟩,⟨(R u29 Z1255 29),(R (R Z5603 u32 32) u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2219,Z6533,Z2219,Z2219⟩,⟨Z3351,(R Z7196 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z550,Z4972,Z7820,Z550⟩,⟨(R u60 Z1429 60),(R (R Z5824 u56 56) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2395 45),(R Z6752 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3633,Z7313,Z3633,Z3633⟩⟩,⟨⟨(R Z719 u80 80),Z5118,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6120,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2615 113),(R Z6831 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z4062,(R (R (R Z7426 u80 80) u88 88) u104 104),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4396,Z7535,(R u65 Z129 65)⟩,⟨Z1096,(R (R Z5303 u48 48) u56 56),Z1096,Z1096⟩,⟨(R (R (R Z2054 u8 8) u48 48) u56 56),Z6408,(R (R (R Z2054 u8 8) u48 48) u56 56),(R (R (R Z2054 u8 8) u48 48) u56 56)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7083 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z471,(R Z4674 u48 48),(R Z7683 u88 88),Z471⟩,⟨Z1336,(R (R Z5659 u32 32) u56 56),Z1336,Z1336⟩,⟨(R u60 Z2258 60),Z6564,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3434,Z7220,Z3434,Z3434⟩⟩,⟨⟨Z569,(R Z4997 u48 48),Z569,Z569⟩,⟨(R (R u29 Z1483 29) u61 61),Z5980,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2506 113),Z6776,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3689,(R Z7340 u88 88),Z3689,Z3689⟩⟩,⟨⟨Z778,(R Z5157 u103 103),Z778,Z778⟩,⟨(R Z1735 u36 36),Z6182,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6861 u104 104),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,⟨(R Z4106 u56 56),(R Z7444 u80 80),(R Z4106 u56 56),(R Z4106 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4174 u56 56),(R Z7479 u80 80),(R u65 Z27 65)⟩,⟨(R Z933 u84 84),Z5215,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1853 100),Z6258,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2783,Z6948,Z2783,Z2783⟩⟩,⟨⟨Z267,(R Z4494 u48 48),(R Z7569 u88 88),Z267⟩,⟨(R Z1143 u88 88),(R Z5517 u56 56),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2158,(R Z6456 u88 88),Z2158,Z2158⟩,⟨(R u60 Z3062 60),(R Z7145 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z503,(R Z4913 u103 103),Z7728,Z503⟩,⟨Z1383,(R (R Z5725 u32 32) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z6632,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3528,Z7254,Z3528,Z3528⟩⟩,⟨⟨Z591,Z5036,Z591,Z591⟩,⟨(R u29 Z1508 29),Z6030,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),Z6799,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3739,Z7379,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4231,(R Z7502 u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z992 20),(R Z5250 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1925,(R Z6310 u80 80),Z1925,Z1925⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6979 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z320,(R (R Z4538 u32 32) u56 56),(R Z7606 u104 104),Z320⟩,⟨Z1190,(R Z5570 u62 62),Z1190,Z1190⟩,⟨Z2187,Z6494,Z2187,Z2187⟩,⟨(R Z3205 u128 128),Z7182,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z533,(R Z4935 u62 62),Z7782,Z533⟩,⟨Z1410,(R Z5797 u48 48),Z1410,Z1410⟩,⟨(R u109 Z2357 109),Z6682,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3574,(R Z7298 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5091 u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6078,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2577 49),(R Z6818 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3866,(R (R Z7411 u80 80) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4346,Z7519,(R u1 Z100 1)⟩,⟨(R u20 Z1008 20),(R Z5283 u62 62),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1973 u104 104),Z6358,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2979,Z7039,Z2979,Z2979⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R Z4631 u48 48) u103 103),(R (R Z7652 u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1287 93),(R Z5620 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2234,(R Z6540 u104 104),Z2234,Z2234⟩,⟨Z3373,(R Z7200 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z556,(R Z4977 u62 62),Z7844,Z556⟩,⟨Z1445,(R (R (R Z5833 u56 56) u62 62) u103 103),Z1445,Z1445⟩,⟨(R u109 Z2409 109),Z6757,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3641,Z7318,Z3641,Z3641⟩⟩,⟨⟨Z724,(R Z5127 u32 32),Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6132,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2660 100),Z6835,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨(R Z4078 u32 32),(R (R Z7430 u80 80) u88 88),(R Z4078 u32 32),(R Z4078 u32 32)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4404 u48 48),(R Z7541 u104 104),(R u20 Z149 20)⟩,⟨Z1111,(R Z5426 u48 48),Z1111,Z1111⟩,⟨(R u45 Z2084 45),Z6416,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z3018 63),(R Z7087 u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z478,(R Z4679 u56 56),Z7694,Z478⟩,⟨Z1345,(R Z5676 u56 56),Z1345,Z1345⟩,⟨Z2272,Z6580,Z2272,Z2272⟩,⟨Z3455,Z7225,Z3455,Z3455⟩⟩,⟨⟨Z573,(R (R Z5004 u32 32) u103 103),Z573,Z573⟩,⟨(R u93 Z1487 93),Z5988,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),(R (R Z6781 u80 80) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3696,(R Z7345 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z802 u8 8) u32 32) u48 48),(R Z5163 u62 62),(R (R (R Z802 u8 8) u32 32) u48 48),(R (R (R Z802 u8 8) u32 32) u48 48)⟩,⟨(R u100 Z1751 100),Z6190,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2764,Z6872,Z2764,Z2764⟩,⟨(R Z4116 u62 62),(R Z7448 u80 80),(R Z4116 u62 62),(R Z4116 u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4142,(R Z7456 u80 80),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5170 u62 62) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1787 u36 36),(R Z6204 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2772,Z6926,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z178 72),Z4446,Z7547,(R u72 Z178 72)⟩,⟨Z1119,(R (R Z5462 u32 32) u62 62),Z1119,Z1119⟩,⟨(R u109 Z2121 109),Z6426,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7093,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z488,(R (R Z4695 u48 48) u56 56),Z7703,Z488⟩,⟨Z1353,(R Z5688 u48 48),Z1353,Z1353⟩,⟨Z2281,Z6596,Z2281,Z2281⟩,⟨Z3463,(R Z7233 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z578,(R (R Z5010 u32 32) u62 62),Z578,Z578⟩,⟨(R u93 Z1492 93),(R Z6000 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R Z6786 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3716,Z7351,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4194,Z7490,(R u65 Z32 65)⟩,⟨Z979,(R Z5227 u103 103),Z979,Z979⟩,⟨(R u100 Z1864 100),Z6272,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 Z2801 63),Z6953,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z282,(R Z4519 u32 32),(R Z7575 u88 88),Z282⟩,⟨Z1148,(R (R Z5540 u32 32) u62 62),Z1148,Z1148⟩,⟨Z2166,(R Z6466 u88 88),Z2166,Z2166⟩,⟨(R u60 Z3067 60),Z7165,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z509,Z4922,(R Z7742 u104 104),Z509⟩,⟨Z1391,(R (R Z5733 u32 32) u48 48),Z1391,Z1391⟩,⟨(R u109 Z2322 109),Z6648,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3538,(R Z7268 u104 104),Z3538,Z3538⟩⟩,⟨⟨Z605,(R Z5045 u62 62),Z605,Z605⟩,⟨(R u93 Z1531 93),Z6050,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),Z6804,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3767,(R Z7398 u80 80),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4240 u56 56),(R Z7507 u88 88),(R u65 Z67 65)⟩,⟨(R u20 Z997 20),(R Z5256 u62 62),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1946,(R Z6322 u80 80),Z1946,Z1946⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6990,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4590 u103 103),(R Z7633 u88 88),(R u72 Z329 72)⟩,⟨(R Z1195 u88 88),(R (R Z5579 u48 48) u62 62),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2199,Z6508,Z2199,Z2199⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z7189 u80 80),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z542,Z4960,(R Z7801 u104 104),Z542⟩,⟨Z1416,(R (R Z5807 u48 48) u56 56),Z1416,Z1416⟩,⟨(R u109 Z2362 109),Z6704,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3591,(R Z7303 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z692,(R Z5097 u48 48),Z692,Z692⟩,⟨(R u93 Z1590 93),Z6088,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),(R Z6823 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3882,(R Z7417 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4364 u62 62),Z7525,(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),(R (R Z5290 u62 62) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1984,Z6374,Z1984,Z1984⟩,⟨(R Z2994 u124 124),(R Z7068 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4654 u48 48),(R (R Z7662 u88 88) u104 104),(R u1 Z420 1)⟩,⟨Z1327,(R Z5639 u56 56),Z1327,Z1327⟩,⟨Z2239,Z6548,Z2239,Z2239⟩,⟨Z3386,(R Z7207 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z561,(R Z4987 u56 56),Z561,Z561⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5848 u56 56) u62 62),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6767 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3649,Z7328,Z3649,Z3649⟩⟩,⟨⟨Z750,(R Z5139 u32 32),Z750,Z750⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6150,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2713 113),Z6849,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R Z4092 u103 103),(R (R Z7436 u80 80) u104 104),(R Z4092 u103 103),(R Z4092 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4155,(R (R Z7463 u80 80) u104 104),(R u65 Z20 65)⟩,⟨(R u20 Z894 20),(R Z5176 u62 62),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1800 100),Z6216,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2776,(R Z6936 u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z221 65),(R Z4462 u62 62),Z7553,(R u65 Z221 65)⟩,⟨Z1128,(R Z5489 u48 48),Z1128,Z1128⟩,⟨Z2145,Z6434,Z2145,Z2145⟩,⟨(R u60 Z3054 60),(R Z7112 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z495,(R (R Z4704 u48 48) u62 62),(R Z7708 u104 104),Z495⟩,⟨Z1357,(R (R Z5698 u48 48) u56 56),Z1357,Z1357⟩,⟨(R u45 Z2297 45),(R Z6610 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3472,Z7238,Z3472,Z3472⟩⟩,⟨⟨Z582,(R Z5025 u56 56),Z582,Z582⟩,⟨(R u93 Z1496 93),Z6010,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),(R Z6790 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3724,Z7363,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4208,Z7494,(R u1 Z37 1)⟩,⟨(R Z983 u84 84),(R Z5233 u62 62),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R u100 Z1869 100) u104 104),Z6282,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2817,(R Z6959 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z287 72),(R Z4530 u32 32),Z7582,(R u72 Z287 72)⟩,⟨Z1167,(R Z5555 u56 56),Z1167,Z1167⟩,⟨Z2178,(R Z6474 u88 88),Z2178,Z2178⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7175,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z513,(R Z4926 u32 32),Z7754,Z513⟩,⟨Z1395,(R (R Z5739 u32 32) u56 56),Z1395,Z1395⟩,⟨(R u109 Z2326 109),Z6660,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3563,Z7284,Z3563,Z3563⟩⟩,⟨⟨(R Z612 u80 80),Z5058,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1535 93),Z6062,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),(R Z6810 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3816,(R Z7402 u80 80),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4318,Z7512,(R u65 Z71 65)⟩,⟨(R u20 Z1001 20),(R Z5262 u32 32),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1957,(R Z6340 u80 80),Z1957,Z1957⟩,⟨(R u113 Z2927 113),(R Z7010 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z340,Z4600,(R Z7638 u88 88),Z340⟩,⟨(R Z1199 u88 88),(R Z5594 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2212,Z6520,Z2212,Z2212⟩,⟨Z3333,(R Z7193 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z546,(R Z4968 u32 32),(R Z7809 u104 104),Z546⟩,⟨(R u60 Z1423 60),(R (R Z5819 u56 56) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2382,Z6748,Z2382,Z2382⟩,⟨Z3613,Z7309,Z3613,Z3613⟩⟩,⟨⟨Z696,(R Z5110 u48 48),Z696,Z696⟩,⟨(R (R Z1653 u80 80) u88 88),Z6114,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R Z6827 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3886,(R Z7421 u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4386,Z7532,(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),(R Z5296 u62 62),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z2051 u36 36) u48 48) u56 56),Z6394,(R (R (R Z2051 u36 36) u48 48) u56 56),(R (R (R Z2051 u36 36) u48 48) u56 56)⟩,⟨Z2999,(R Z7078 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),(R Z4666 u62 62),(R Z7674 u88 88),(R u65 Z447 65)⟩,⟨Z1331,(R (R Z5648 u56 56) u62 62),Z1331,Z1331⟩,⟨(R u60 Z2245 60),Z6556,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3422,Z7212,Z3422,Z3422⟩⟩,⟨⟨Z565,(R Z4994 u103 103),Z565,Z565⟩,⟨(R u29 Z1470 29),Z5974,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6772,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩,⟨Z3675,(R Z7337 u88 88),Z3675,Z3675⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5143 u32 32) u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1730,Z6160,Z1730,Z1730⟩,⟨Z2731,(R Z6857 u104 104),Z2731,Z2731⟩,⟨Z4099,(R Z7440 u80 80),Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4167,(R Z7470 u80 80),(R u65 Z24 65)⟩,⟨(R Z930 u84 84),(R (R Z5185 u48 48) u62 62),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1847 100),Z6242,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2780,(R Z6944 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),Z4490,Z7564,(R u65 Z233 65)⟩,⟨Z1140,(R (R Z5499 u48 48) u56 56),Z1140,Z1140⟩,⟨Z2152,(R Z6450 u88 88),Z2152,Z2152⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7123,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z500,Z4907,Z7718,Z500⟩,⟨Z1375,(R (R Z5720 u32 32) u48 48),Z1375,Z1375⟩,⟨(R u109 Z2314 109),(R Z6620 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3506,Z7245,Z3506,Z3506⟩⟩,⟨⟨Z588,(R (R Z5031 u48 48) u103 103),Z588,Z588⟩,⟨Z1500,Z6020,Z1500,Z1500⟩,⟨(R u49 Z2523 49),Z6795,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3733,(R Z7371 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4220,Z7498,(R u1 Z42 1)⟩,⟨Z988,(R Z5245 u62 62),Z988,Z988⟩,⟨(R u109 Z1906 109),(R (R Z6302 u80 80) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2836 u103 103),(R (R Z6974 u88 88) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z298,(R (R Z4534 u32 32) u48 48),Z7599,Z298⟩,⟨Z1174,(R (R Z5564 u62 62) u103 103),Z1174,Z1174⟩,⟨Z2184,(R Z6484 u88 88),Z2184,Z2184⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7179,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z524,Z4931,(R Z7771 u104 104),Z524⟩,⟨Z1407,(R (R (R Z5748 u32 32) u56 56) u62 62),Z1407,Z1407⟩,⟨(R u45 Z2336 45),Z6674,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3569,(R Z7294 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5071 u62 62),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),(R Z6070 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2574,Z6814,Z2574,Z2574⟩,⟨Z3854,(R Z7406 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4334,Z7516,(R u1 Z91 1)⟩,⟨(R u20 Z1005 20),Z5279,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1969,Z6352,Z1969,Z1969⟩,⟨Z2946,Z7028,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4615 u62 62),(R Z7646 u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1278,(R (R Z5604 u32 32) u56 56),Z1278,Z1278⟩,⟨Z2223,Z6534,Z2223,Z2223⟩,⟨Z3352,(R Z7197 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z551,Z4973,Z7825,Z551⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5826 u62 62) u103 103),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6753,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3635,Z7314,Z3635,Z3635⟩⟩,⟨⟨(R Z720 u80 80),(R Z5122 u48 48),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6122 u88 88),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2616 113),Z6832,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z4066,(R (R Z7427 u80 80) u88 88),Z4066,Z4066⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4398,Z7537,(R u65 Z130 65)⟩,⟨Z1099,(R (R Z5305 u48 48) u62 62),Z1099,Z1099⟩,⟨(R (R (R (R Z2055 u8 8) u36 36) u48 48) u56 56),Z6410,(R (R (R (R Z2055 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2055 u8 8) u36 36) u48 48) u56 56)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7084,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z472,(R Z4675 u48 48),(R Z7689 u104 104),Z472⟩,⟨Z1342,(R (R Z5661 u32 32) u62 62),Z1342,Z1342⟩,⟨(R (R Z2264 u36 36) u48 48),(R Z6572 u104 104),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨Z3451,Z7221,Z3451,Z3451⟩⟩,⟨⟨Z570,(R Z4998 u56 56),Z570,Z570⟩,⟨(R u93 Z1484 93),(R Z5982 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),Z6777,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3690,(R Z7341 u88 88),Z3690,Z3690⟩⟩,⟨⟨(R (R Z798 u8 8) u32 32),Z5158,(R (R Z798 u8 8) u32 32),(R (R Z798 u8 8) u32 32)⟩,⟨(R Z1736 u36 36),Z6184,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2757 u56 56),Z6863,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨(R Z4108 u56 56),(R (R Z7445 u80 80) u104 104),(R Z4108 u56 56),(R Z4108 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4175 u56 56),(R Z7481 u80 80),(R u65 Z28 65)⟩,⟨Z934,(R Z5217 u48 48),Z934,Z934⟩,⟨(R u100 Z1854 100),Z6260,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2784,Z6949,Z2784,Z2784⟩⟩,⟨⟨(R Z270 u8 8),(R Z4495 u48 48),(R (R Z7570 u88 88) u104 104),(R Z270 u8 8)⟩,⟨(R Z1144 u88 88),(R Z5524 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2159,(R Z6458 u88 88),Z2159,Z2159⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7146 u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z504,Z4914,Z7734,Z504⟩,⟨Z1384,(R (R Z5726 u32 32) u103 103),Z1384,Z1384⟩,⟨(R u109 Z2318 109),Z6636,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3530,(R Z7257 u104 104),Z3530,Z3530⟩⟩,⟨⟨Z593,(R Z5037 u48 48),Z593,Z593⟩,⟨(R u93 Z1527 93),Z6032,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),Z6800,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3741,Z7385,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4232,(R Z7503 u88 88),(R u65 Z63 65)⟩,⟨(R u20 Z993 20),Z5251,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1936,(R Z6313 u80 80),Z1936,Z1936⟩,⟨Z2867,Z6982,Z2867,Z2867⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4540 u32 32) u56 56),Z7612,(R Z321 u8 8)⟩,⟨Z1191,(R Z5572 u48 48),Z1191,Z1191⟩,⟨Z2188,Z6496,Z2188,Z2188⟩,⟨(R Z3206 u128 128),Z7183,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z534,(R Z4955 u32 32),Z7785,Z534⟩,⟨Z1411,(R Z5798 u56 56),Z1411,Z1411⟩,⟨(R u109 Z2358 109),Z6684,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3575,(R (R Z7299 u80 80) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5093,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6080,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2578 49),(R Z6819 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3868,(R Z7412 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4350 u48 48),Z7520,(R u1 Z101 1)⟩,⟨(R u20 Z1009 20),(R Z5285 u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1974 u104 104),Z6362,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2989,Z7054,Z2989,Z2989⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R Z4633 u56 56) u103 103),(R Z7654 u88 88),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1292 93),(R (R Z5628 u56 56) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,Z6541,Z2235,Z2235⟩,⟨Z3375,Z7202,Z3375,Z3375⟩⟩,⟨⟨Z557,(R Z4980 u32 32),Z7846,Z557⟩,⟨Z1451,(R Z5838 u48 48),Z1451,Z1451⟩,⟨(R u109 Z2412 109),Z6759,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3642,Z7321,Z3642,Z3642⟩⟩,⟨⟨Z729,Z5132,Z729,Z729⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6136,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2666 100),Z6836,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨(R Z4080 u32 32),(R (R Z7431 u80 80) u88 88),(R Z4080 u32 32),(R Z4080 u32 32)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4406 u56 56),(R Z7542 u104 104),(R u20 Z155 20)⟩,⟨Z1114,(R Z5438 u48 48),Z1114,Z1114⟩,⟨(R u45 Z2089 45),(R Z6418 u104 104),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3041,Z7088,Z3041,Z3041⟩⟩,⟨⟨Z481,(R Z4686 u62 62),Z7695,Z481⟩,⟨Z1347,(R Z5681 u103 103),Z1347,Z1347⟩,⟨(R u100 Z2273 100),Z6582,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3456,(R Z7228 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z574,(R Z5005 u32 32),Z574,Z574⟩,⟨(R u93 Z1488 93),Z5989,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),(R Z6782 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3707,Z7346,Z3707,Z3707⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5165 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1753 100),Z6192,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2768,Z6876,Z2768,Z2768⟩,⟨Z4123,(R Z7449 u80 80),Z4123,Z4123⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4146 u32 32),(R Z7457 u80 80),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5172,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u36 36),Z6210,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2773,Z6930,Z2773,Z2773⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),(R Z4450 u48 48),Z7548,(R u100 (R u72 Z180 72) 100)⟩,⟨Z1120,(R Z5477 u56 56),Z1120,Z1120⟩,⟨(R u109 Z2122 109),Z6428,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3049 u124 124),(R Z7095 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z489,(R (R Z4696 u48 48) u56 56),(R Z7705 u104 104),Z489⟩,⟨Z1354,(R Z5693 u48 48),Z1354,Z1354⟩,⟨(R u100 Z2283 100),(R Z6604 u104 104),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3465,(R Z7234 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z579,(R Z5021 u103 103),Z579,Z579⟩,⟨(R u93 Z1493 93),Z6004,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),(R Z6787 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3718,Z7359,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4198,Z7491,(R u65 Z34 65)⟩,⟨Z980,Z5228,Z980,Z980⟩,⟨(R (R u100 Z1865 100) u104 104),Z6274,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u63 Z2804 63),Z6954,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4520 u32 32),(R Z7576 u88 88),(R u72 Z284 72)⟩,⟨Z1154,Z5552,Z1154,Z1154⟩,⟨Z2175,(R Z6468 u88 88),Z2175,Z2175⟩,⟨(R u60 Z3068 60),Z7168,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z510,Z4923,(R Z7743 u104 104),Z510⟩,⟨Z1392,(R (R Z5734 u32 32) u56 56),Z1392,Z1392⟩,⟨(R u109 Z2323 109),Z6654,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3540,(R Z7269 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z606,(R (R Z5047 u48 48) u56 56),Z606,Z606⟩,⟨(R u93 Z1532 93),Z6052,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),(R Z6806 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3773,(R (R Z7399 u80 80) u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4246 u62 62),(R Z7508 u88 88),(R u65 Z68 65)⟩,⟨(R u20 Z998 20),(R Z5259 u32 32),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1948,(R Z6326 u80 80),Z1948,Z1948⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6995,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4592 u103 103),(R Z7634 u88 88),(R u72 Z331 72)⟩,⟨(R Z1196 u88 88),(R (R Z5582 u56 56) u62 62),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2209,Z6510,Z2209,Z2209⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7190 u80 80) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z543,(R Z4961 u48 48),(R Z7803 u104 104),Z543⟩,⟨(R u60 Z1417 60),(R (R Z5809 u48 48) u62 62),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2363 109),Z6717,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3593,(R Z7305 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z693,(R Z5098 u56 56),Z693,Z693⟩,⟨(R u93 Z1591 93),Z6092,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),(R Z6824 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3883,(R Z7418 u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4370,Z7526,(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z5292,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1987,Z6378,Z1987,Z1987⟩,⟨(R Z2995 u124 124),(R Z7069 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4655 u48 48),(R (R Z7663 u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1328,(R Z5641 u62 62),Z1328,Z1328⟩,⟨Z2240,Z6550,Z2240,Z2240⟩,⟨Z3390,Z7209,Z3390,Z3390⟩⟩,⟨⟨Z562,(R Z4989 u62 62),Z562,Z562⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5853 u48 48) u56 56),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6768,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3651,Z7330,Z3651,Z3651⟩⟩,⟨⟨Z767,(R (R Z5140 u32 32) u103 103),Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6152,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2714 113),Z6851,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4094,(R Z7437 u80 80),Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4156,(R (R Z7464 u80 80) u104 104),(R u65 Z21 65)⟩,⟨Z908,(R Z5179 u56 56),Z908,Z908⟩,⟨(R u100 Z1801 100),Z6220,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2777,(R (R Z6938 u80 80) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),(R Z4464 u62 62),Z7555,(R u65 Z226 65)⟩,⟨Z1131,(R Z5490 u56 56),Z1131,Z1131⟩,⟨Z2146,Z6436,Z2146,Z2146⟩,⟨(R u60 Z3055 60),(R Z7114 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z497,(R (R Z4714 u56 56) u62 62),(R Z7709 u104 104),Z497⟩,⟨Z1358,(R (R Z5700 u48 48) u62 62),Z1358,Z1358⟩,⟨(R u45 Z2298 45),(R Z6612 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3495,(R Z7240 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z583,(R Z5027 u62 62),Z583,Z583⟩,⟨(R u93 Z1497 93),Z6012,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2520 113),(R Z6791 u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3725,Z7366,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4210 u32 32),Z7495,(R u1 Z38 1)⟩,⟨(R Z984 u84 84),Z5240,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R u100 Z1870 100) u104 104),Z6284,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2820,Z6965,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z288 72),(R Z4531 u32 32),Z7584,(R u72 Z288 72)⟩,⟨Z1169,(R Z5559 u103 103),Z1169,Z1169⟩,⟨Z2181,(R Z6476 u88 88),Z2181,Z2181⟩,⟨(R u60 Z3072 60),(R Z7176 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z518,Z4928,Z7757,Z518⟩,⟨Z1396,(R (R Z5741 u32 32) u62 62),Z1396,Z1396⟩,⟨(R u109 Z2328 109),Z6664,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3564,Z7285,Z3564,Z3564⟩⟩,⟨⟨(R Z613 u80 80),(R Z5065 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1536 93),Z6064,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2556 113),Z6811,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3823,(R (R Z7403 u80 80) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,Z4322,Z7513,Z88⟩,⟨(R u20 Z1002 20),(R (R Z5263 u32 32) u48 48),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1960,(R Z6342 u80 80),Z1960,Z1960⟩,⟨(R u113 Z2928 113),(R Z7013 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,(R Z4603 u48 48),(R Z7639 u88 88),Z343⟩,⟨(R u20 Z1202 20),(R Z5601 u32 32),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2214,Z6524,Z2214,Z2214⟩,⟨Z3337,(R (R Z7194 u80 80) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z547,Z4970,(R Z7810 u104 104),Z547⟩,⟨(R u20 Z1427 20),(R (R Z5821 u62 62) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2393 45),(R Z6749 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3620,Z7311,Z3620,Z3620⟩⟩,⟨⟨Z714,(R Z5111 u56 56),Z714,Z714⟩,⟨(R (R Z1654 u88 88) u128 128),Z6116,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2613 113),Z6829,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z4051,(R (R Z7424 u80 80) u88 88),Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4388,Z7533,(R u65 Z127 65)⟩,⟨Z1091,(R Z5299 u56 56),Z1091,Z1091⟩,⟨(R (R (R Z2052 u8 8) u36 36) u48 48),(R Z6402 u88 88),(R (R (R Z2052 u8 8) u36 36) u48 48),(R (R (R Z2052 u8 8) u36 36) u48 48)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7080 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z455,(R Z4667 u62 62),(R Z7675 u88 88),Z455⟩,⟨Z1333,(R Z5657 u32 32),Z1333,Z1333⟩,⟨Z2246,Z6558,Z2246,Z2246⟩,⟨Z3427,Z7216,Z3427,Z3427⟩⟩,⟨⟨Z566,Z4995,Z566,Z566⟩,⟨(R u29 Z1473 29),Z5976,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),Z6774,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3677,(R Z7338 u88 88),Z3677,Z3677⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5144 u32 32) u56 56),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1733 u36 36),Z6170,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2734,(R Z6858 u104 104),Z2734,Z2734⟩,⟨(R Z4103 u48 48),(R Z7441 u80 80),(R Z4103 u48 48),(R Z4103 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4171 u48 48),(R Z7472 u80 80),(R u65 Z25 65)⟩,⟨(R Z931 u84 84),(R (R Z5188 u56 56) u62 62),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1848 100),(R Z6246 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2781,Z6946,Z2781,Z2781⟩⟩,⟨⟨Z244,Z4492,(R Z7567 u88 88),Z244⟩,⟨Z1141,(R (R Z5501 u48 48) u62 62),Z1141,Z1141⟩,⟨Z2156,(R Z6452 u88 88),Z2156,Z2156⟩,⟨(R u60 Z3060 60),Z7124,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z501,Z4909,Z7719,Z501⟩,⟨Z1381,(R (R Z5721 u32 32) u56 56),Z1381,Z1381⟩,⟨(R u109 Z2315 109),(R Z6624 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3512,Z7246,Z3512,Z3512⟩⟩,⟨⟨Z589,(R (R Z5032 u56 56) u103 103),Z589,Z589⟩,⟨(R u29 Z1505 29),Z6022,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),Z6797,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3735,(R Z7374 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4223 u103 103),Z7499,(R u1 Z44 1)⟩,⟨(R u20 Z990 20),(R Z5247 u32 32),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1920 u103 103),(R Z6306 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6976 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z300,(R (R Z4535 u32 32) u48 48),Z7600,Z300⟩,⟨Z1186,(R Z5567 u48 48),Z1186,Z1186⟩,⟨Z2185,(R Z6486 u88 88),Z2185,Z2185⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7180 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z529,(R Z4932 u48 48),Z7776,Z529⟩,⟨Z1408,(R (R Z5792 u56 56) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2338 45),Z6676,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3570,(R (R Z7295 u80 80) u88 88),Z3570,Z3570⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5088,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6072 u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2575,Z6815,Z2575,Z2575⟩,⟨Z3860,(R Z7408 u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4336,Z7517,(R u1 Z92 1)⟩,⟨(R u20 Z1006 20),(R Z5280 u48 48),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1971 u104 104),(R Z6354 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u60 Z2962 60),Z7029,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R Z4616 u62 62),(R Z7647 u88 88),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u93 Z1281 93),(R (R Z5606 u32 32) u62 62),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,Z6536,Z2224,Z2224⟩,⟨Z3353,(R Z7198 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z554,(R Z4974 u48 48),Z7834,Z554⟩,⟨Z1440,(R (R (R Z5828 u48 48) u56 56) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2397 45),Z6754,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3637,Z7316,Z3637,Z3637⟩⟩,⟨⟨(R Z721 u80 80),(R Z5123 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6124 u88 88),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2617 113),Z6833,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z4071,(R (R Z7428 u80 80) u88 88),Z4071,Z4071⟩⟩⟩,⟨⟨⟨Z139,(R Z4402 u48 48),(R Z7539 u104 104),Z139⟩,⟨Z1107,(R (R Z5308 u56 56) u62 62),Z1107,Z1107⟩,⟨(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56),Z6412,(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56)⟩,⟨(R u60 Z3007 60),Z7085,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z474,(R Z4676 u48 48),Z7691,Z474⟩,⟨Z1343,Z5674,Z1343,Z1343⟩,⟨Z2269,Z6576,Z2269,Z2269⟩,⟨Z3452,Z7223,Z3452,Z3452⟩⟩,⟨⟨Z571,(R Z5000 u62 62),Z571,Z571⟩,⟨(R u93 Z1485 93),(R Z5984 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R Z6779 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3691,Z7343,Z3691,Z3691⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z5160 u48 48),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u100 Z1749 100),(R Z6186 u88 88),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2762,Z6864,Z2762,Z2762⟩,⟨(R Z4114 u62 62),(R Z7446 u80 80),(R Z4114 u62 62),(R Z4114 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4176 u56 56),(R Z7484 u80 80),(R u65 Z29 65)⟩,⟨Z936,(R Z5218 u56 56),Z936,Z936⟩,⟨(R u100 Z1858 100),(R Z6262 u104 104),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2785,Z6950,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z275 72),(R Z4496 u48 48),(R Z7571 u88 88),(R u72 Z275 72)⟩,⟨(R Z1145 u88 88),(R Z5527 u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2160,(R Z6460 u88 88),Z2160,Z2160⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7159,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z506,(R Z4916 u48 48),Z7735,Z506⟩,⟨Z1385,(R (R (R Z5727 u32 32) u48 48) u103 103),Z1385,Z1385⟩,⟨(R u109 Z2319 109),Z6640,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3531,Z7263,Z3531,Z3531⟩⟩,⟨⟨Z594,(R Z5040 u62 62),Z594,Z594⟩,⟨(R u93 Z1528 93),Z6036,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),Z6801,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3756,Z7386,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4235 u48 48),(R (R Z7504 u88 88) u104 104),(R u65 Z64 65)⟩,⟨(R u20 Z994 20),Z5252,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1937,(R Z6314 u80 80),Z1937,Z1937⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6984 u104 104),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4546 u32 32) u62 62),Z7621,(R Z323 u8 8)⟩,⟨Z1192,(R Z5573 u56 56),Z1192,Z1192⟩,⟨Z2189,Z6500,Z2189,Z2189⟩,⟨(R Z3207 u128 128),Z7184,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z536,Z4957,Z7788,Z536⟩,⟨Z1412,(R Z5802 u48 48),Z1412,Z1412⟩,⟨(R u109 Z2359 109),Z6692,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3577,(R Z7300 u80 80),Z3577,Z3577⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5094 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z6082,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),(R Z6820 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3875,(R Z7413 u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4351 u48 48),Z7522,(R u1 Z103 1)⟩,⟨(R u20 Z1013 20),(R Z5286 u103 103),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1975,Z6366,Z1975,Z1975⟩,⟨Z2990,(R Z7056 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R Z4634 u56 56) u103 103),(R Z7655 u88 88),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1293 93),(R (R Z5630 u62 62) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2236,Z6542,Z2236,Z2236⟩,⟨Z3382,(R Z7203 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z558,(R Z4983 u103 103),Z558,Z558⟩,⟨(R Z1460 u84 84),(R Z5839 u56 56),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2421 109),Z6760,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3644,Z7323,Z3644,Z3644⟩⟩,⟨⟨Z746,(R Z5133 u48 48),Z746,Z746⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6140 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6837,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z4087,(R (R Z7432 u80 80) u88 88),Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4414 u62 62),(R Z7543 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨Z1116,(R Z5449 u48 48),Z1116,Z1116⟩,⟨(R u109 Z2110 109),(R Z6420 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3045,Z7089,Z3045,Z3045⟩⟩,⟨⟨Z483,(R Z4687 u62 62),Z7698,Z483⟩,⟨Z1348,(R (R Z5682 u48 48) u103 103),Z1348,Z1348⟩,⟨Z2275,Z6584,Z2275,Z2275⟩,⟨Z3458,(R Z7229 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z575,(R Z5006 u32 32),Z575,Z575⟩,⟨(R u93 Z1489 93),Z5992,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R Z6783 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3708,Z7348,Z3708,Z3708⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5166 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1763,Z6194,Z1763,Z1763⟩,⟨Z2769,Z6879,Z2769,Z2769⟩,⟨Z4132,(R Z7451 u80 80),Z4132,Z4132⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27950 ok27950)

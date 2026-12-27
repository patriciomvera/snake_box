import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s34870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 1130533264412213352) (lf 57349)) (node (lf 6509813785) (lf 100066497314846) (lf 1153049061244076102) (lf 6509813785)) (node (lf 12685058205) (lf 117657945423896) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 8265060184905422045248) (lf 8523603999) (lf 8523603999))) (node (node (lf 13355835527) (lf 3424567) (lf 7305739390291907379208) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 819754099167117364) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466154191170060422) (lf 7084324429206577840156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1130522263121756172) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 3244399) (lf 8781442890692871716878) (lf 11745222791)) (node (lf 132504104607917) (lf 864774695634010128) (lf 132504104607917) (lf 132504104607917)) (node (lf 1958087) (lf 819754091852234782) (lf 1958087) (lf 1958087)) (node (lf 17114718439) (lf 1130512368188047382) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 139646432993296) (lf 8781623047872106397734) (lf 963853893275631750)) (node (lf 9076626847213796245654) (lf 900818886352863248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 109964048269376) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280234678) (lf 1130534360165761072) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1204359) (lf 3293449) (lf 1130538762238869612) (lf 1204359)) (node (lf 1368227) (lf 139646432993310) (lf 8781713156148537688168) (lf 1368227)) (node (lf 12953575607) (lf 7084360455804573614104) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 1130480481410842632) (lf 843877) (lf 843877))) (node (node (lf 83572078723204) (lf 3195205) (lf 8707836055084459556872) (lf 83572078723204)) (node (lf 8707709976289488486540) (lf 1135007172595253302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 7527136358968959959068) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1130494775464869902) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 3539321) (lf 8707908115977032499214) (lf 12013723795)) (node (lf 33538930286629) (lf 918820090991050768) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174915785) (lf 918839882200645662) (lf 16174915785) (lf 16174915785)) (node (lf 16175194349) (lf 891802896575283236) (lf 16175194349) (lf 16175194349))) (node (node (lf 1677893641) (lf 878307490654584856) (lf 8707836077074692112432) (lf 1677893641)) (node (lf 106115288719513) (lf 1135012667535654928) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272279) (lf 6641611587432091074604) (lf 15101272279) (lf 15101272279)) (node (lf 1693418338862694456) (lf 1098979474550980664) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630618117) (lf 3211543) (lf 7305541231908302716936) (lf 4630618117)) (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 7896107267041817853976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1130511267736879112) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559947) (lf 3391821) (lf 8559928838321111941132) (lf 15944059559947)) (node (lf 97318524477583) (lf 963880284506996808) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012041) (lf 9371909845535072895004) (lf 15638012041) (lf 15638012041)) (node (lf 9224444023324234301610) (lf 140747891392526) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339658901) (lf 3539327) (lf 7969786155846221561878) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 139646432690192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832836757) (lf 1135024762163740702) (lf 14832836757) (lf 14832836757)) (node (lf 17248952497) (lf 1130500274633703462) (lf 17248952497) (lf 17248952497))) (node (node (lf 119307280490633) (lf 13087506460) (lf 8707836081472738623544) (lf 119307280490633)) (node (lf 94905178124558540946620442) (lf 1144046255204073488) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 8265060173910305767468) (lf 1810643) (lf 1810643)) (node (lf 141304224653501) (lf 1098986071620747332) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 6789077433839769534472) (lf 1006706695)) (node (lf 11745468587) (lf 918828887084392492) (lf 11745468587) (lf 11745468587)) (node (lf 13758963909) (lf 918820090991067164) (lf 13758963909) (lf 13758963909)) (node (lf 6778560549) (lf 140754333794312) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 3514795) (lf 8707836057283482812428) (lf 112711552966797)) (node (lf 62125695688749) (lf 1080987068958376032) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124504285601103884) (lf 819749693805658142) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9298240007368016167084) (lf 1130531059751780372) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 30238650327047) (lf 100066497314832) (lf 9076861016248450646038) (lf 30238650327047)) (node (lf 101717107957911) (lf 864785690750451728) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 100067235512366) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 1130538757541249062) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 33537050976269) (lf 1008895937198424092) (lf 8560262135479863541828) (lf 33537050976269)) (node (lf 9224227824150015983770) (lf 783709901133430808) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 7896071253637961613364) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 1107994370387132486) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 155655) (lf 3260675) (lf 1130537662458789992) (lf 155655)) (node (lf 1946361873) (lf 107215269134366) (lf 8707908156658962727000) (lf 1946361873)) (node (lf 16980091037) (lf 139648178307096) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 8855401031261475225664) (lf 1827031) (lf 1827031))) (node (node (lf 7305658333200028598407) (lf 3391803) (lf 1153022668803866632) (lf 7305658333200028598407)) (node (lf 130304007577771) (lf 918833285130903604) (lf 130304007577771) (lf 130304007577771)) (node (lf 40136939708425) (lf 8855211860285916020764) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 1130533258238197772) (lf 7986798663) (lf 7986798663))) (node (node (lf 26939175854093) (lf 3375473) (lf 1153022669206519822) (lf 26939175854093)) (node (lf 131954281685164) (lf 1008889885857349648) (lf 131954281685164) (lf 131954281685164)) (node (lf 13624729743) (lf 963869282075574302) (lf 13624729743) (lf 13624729743)) (node (lf 1974385) (lf 1062934734277804054) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 83567380250648) (lf 7969822198936891752496) (lf 963870385950048390)) (node (lf 35737953558581) (lf 1135006070465789968) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 138551351017536) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913385) (lf 1130538758212337712) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1335435) (lf 3244301) (lf 1130537662861443182) (lf 1335435)) (node (lf 10773132750418740527108) (lf 12080930868) (lf 9076897090125446414440) (lf 10773132750418740527108)) (node (lf 17114325175) (lf 9297969744653746339864) (lf 17114325175) (lf 17114325175)) (node (lf 843843) (lf 1130484879457419272) (lf 843843) (lf 843843))) (node (node (lf 109961364447366) (lf 3342661) (lf 8707908112678497615880) (lf 109961364447366)) (node (lf 26941189316623) (lf 918839882200670272) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512009) (lf 9298023790048298139676) (lf 13490512009) (lf 13490512009)) (node (lf 13282160193960349040712) (lf 891797947900542990) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 15944596496403) (lf 3391869) (lf 8707538824106122330132) (lf 15944596496403)) (node (lf 64324987297813) (lf 245776) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761491) (lf 1135012667535654942) (lf 1761491) (lf 1761491)) (node (lf 17248952559) (lf 1044925283906158628) (lf 17248952559) (lf 17248952559))) (node (node (lf 48929945329673) (lf 963853888912908312) (lf 9076843016143592292400) (lf 48929945329673)) (node (lf 864792845495992472) (lf 1008916274136809488) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441666201) (lf 9371729710346070769708) (lf 119311441666201) (lf 119311441666201)) (node (lf 1040507) (lf 140749837656120) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9076428662987640897544) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 16913031292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 9371864807339775852568) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1130522262853320712) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 3359063) (lf 7969669056758351577100) (lf 42333143965709)) (node (lf 131403384971431) (lf 1144024264971190339) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679563) (lf 11677319198) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 1130493676355878932) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147957909) (lf 89620666875920) (lf 8560117995003019984918) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 12214255632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443482309) (lf 1144037459110920222) (lf 16443482309) (lf 16443482309)) (node (lf 16577896691) (lf 891803996086911014) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850667668) (lf 810737553593761820) (lf 9003056044246666379320) (lf 972878684850667668)) (node (lf 1548443) (lf 6346382606463792283672) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 7084360467899201519662) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 140750642962500) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3457325) (lf 1153003977105915912) (lf 1543626759)) (node (lf 15772016811) (lf 1080971124496269356) (lf 15772016811) (lf 15772016811)) (node (lf 15369543813) (lf 1134992876326076444) (lf 15369543813) (lf 15369543813)) (node (lf 15638241445) (lf 698140415009931276) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707914) (lf 3309923) (lf 8781695091172493295628) (lf 918828892453707914)) (node (lf 35737416605713) (lf 1135039055815114819) (lf 35737416605713) (lf 35737416605713)) (node (lf 112713566560397) (lf 1080958476085461022) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007367613317292) (lf 1130534358286712852) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84023517438318590189256710) (lf 109962102112272) (lf 8707836070477622345764) (lf 84023517438318590189256710)) (node (lf 135802505339063) (lf 1080958476085461008) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 131953073193006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 1130504673351368752) (lf 2023543) (lf 2023543))) (node (node (lf 990878240020267148) (lf 1080949679992627228) (lf 8707908145663846449220) (lf 990878240020267148)) (node (lf 8389140541) (lf 900803493189894168) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 7896125296833490157620) (lf 15101304989) (lf 15101304989)) (node (lf 141304358904001) (lf 1044953871208480856) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 140754334580840) (lf 286739)) (node (lf 6509797393) (lf 123156241842206) (lf 1153049062452035672) (lf 6509797393)) (node (lf 4362592287) (lf 8855211858086892765208) (lf 4362592287) (lf 4362592287)) (node (lf 6510338137) (lf 9371954901322555981888) (lf 6510338137) (lf 6510338137))) (node (node (lf 9739988966106397196292) (lf 3350935) (lf 8707745983091911983112) (lf 9739988966106397196292)) (node (lf 130304007577765) (lf 1080962874132160564) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745221) (lf 7379508363183486566428) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 1130537656284774412) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957193) (lf 3482023) (lf 7969885230639977381902) (lf 1140957193)) (node (lf 16308936883) (lf 85763920461840) (lf 16308936883) (lf 16308936883)) (node (lf 1071978770662473870) (lf 864791188308672542) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722695729) (lf 140747555692566) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31337759301653) (lf 774708756306296856) (lf 9076626843361478115376) (lf 31337759301653)) (node (lf 4362543159) (lf 963870381587218448) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348809) (lf 131954818023496) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986815033) (lf 1130511270958104632) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 140754334629998) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 13422362659) (lf 9076897092324469669996) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 9371765728147973521432) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 1130493675550572552) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3260743) (lf 9003074032256896827400) (lf 2885804043)) (node (lf 61026049810471) (lf 1008911876090257472) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564270277) (lf 8265042150715703230492) (lf 14564270277) (lf 14564270277)) (node (lf 128108541542600) (lf 1044920335231418382) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10182728842672787832836) (lf 3506557) (lf 8560262109091584475156) (lf 10182728842672787832836)) (node (lf 101716973740181) (lf 100059182252048) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352197) (lf 1144024264971190302) (lf 14564352197) (lf 14564352197)) (node (lf 16175177961) (lf 1071946881670430756) (lf 16175177961) (lf 16175177961))) (node (node (lf 48932092846089) (lf 1080947480969371672) (lf 9076870037741356564528) (lf 48932092846089)) (node (lf 499763) (lf 1008918473160097808) (lf 499763) (lf 499763)) (node (lf 1008925627905540248) (lf 9297969755648862617644) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056427) (lf 972885282054144068) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 8559928836122088685576) (lf 10000375941)) (node (lf 819750800901554310) (lf 783720904101576748) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1614019) (lf 9298239960631389061144) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1130533257969762312) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000833945388945089052676) (lf 3539287) (lf 1153022669072302092) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 1080976068271767619) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663115) (lf 13422362654) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 1130504671472320532) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6641530511650192507012) (lf 4496539664) (lf 8560181045397803286550) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 14362001424) (lf 31339772698647) (lf 31339772698647)) (node (lf 990910679371776148) (lf 105564659515436) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16309182643) (lf 1044926383417786406) (lf 16309182643) (lf 16309182643))) (node (node (lf 237595) (lf 864780749122306076) (lf 9076861034940148318264) (lf 237595)) (node (lf 1564827) (lf 7526974227183351070744) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 8265006131814288850990) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 1044943975603830854) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764917767) (lf 3178801) (lf 6789149491433807593480) (lf 4764917767)) (node (lf 26941055131685) (lf 810743601377476654) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736542807803314182) (lf 105563585773596) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 1130494775330652172) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204107) (lf 3309929) (lf 7305586271203111387150) (lf 17043571204107)) (node (lf 11215908654132681342992) (lf 1144052852273938499) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15906480269) (lf 864786790262095902) (lf 15906480269) (lf 15906480269)) (node (lf 13503584177088541573222) (lf 747682760361295894) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 100615582834835) (lf 117653516083216) (lf 9003074047650059616292) (lf 100615582834835)) (node (lf 100617327796375) (lf 819750793317302288) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 109963242962996) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 1130512369932877872) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080563215) (lf 1144000075715338268) (lf 9076861041537218084932) (lf 2080563215)) (node (lf 4094009373) (lf 1080947480969068568) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 9298239976024551850036) (lf 16980353229) (lf 16980353229)) (node (lf 141304224555201) (lf 1071975468972752984) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1130537662727225452) (lf 1204357)) (node (lf 6510092305) (lf 131948912074782) (lf 1153052360986968152) (lf 6510092305)) (node (lf 8523341879) (lf 7527055291976643887128) (lf 8523341879) (lf 8523341879)) (node (lf 15101305049) (lf 9371954913417183887446) (lf 15101305049) (lf 15101305049))) (node (node (lf 9740205143287027277830) (lf 3473729) (lf 8707754990291166740488) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 1144013269854871604) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532535098123534404) (lf 7379517370382741323804) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040911047) (lf 698139315632504846) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 3424633) (lf 8707836058382994440206) (lf 1543675923)) (node (lf 1482805) (lf 810733698323546128) (lf 1482805) (lf 1482805)) (node (lf 1843401) (lf 1080963973643681822) (lf 1843401) (lf 1843401)) (node (lf 1657386792662138928) (lf 1130500274499485732) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5972893719) (lf 819744752580083736) (lf 7969885249331675054128) (lf 5972893719)) (node (lf 4362543129) (lf 900825483422728208) (lf 4362543129) (lf 4362543129)) (node (lf 5973401625) (lf 131955757547606) (lf 5973401625) (lf 5973401625)) (node (lf 7852466233) (lf 1130531062167699512) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 140753998405750) (lf 2483101701)) (node (lf 1026919682631049378) (lf 14362632278) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197728433) (lf 8855301930079440338968) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925351) (lf 1130500272620437512) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3408201) (lf 1153056753664835592) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1135012667535679552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119310502109321) (lf 9298077833243826683932) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 1130534357884059662) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 3408255) (lf 1153049057888632852) (lf 86321931657363)) (node (lf 134702591025317) (lf 117653515780112) (lf 134702591025317) (lf 134702591025317)) (node (lf 14161584277) (lf 1135019264605519902) (lf 14161584277) (lf 14161584277)) (node (lf 16175177905) (lf 1130538757407031332) (lf 16175177905) (lf 16175177905))) (node (node (lf 101715094462601) (lf 89620666892316) (lf 7969885253729721565240) (lf 101715094462601)) (node (lf 516147) (lf 1080987063388209168) (lf 516147) (lf 516147)) (node (lf 761883) (lf 8855301941074556616748) (lf 761883) (lf 761883)) (node (lf 14020088513050675216444) (lf 1062957274601717828) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 6789068426640514777096) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 864785697394393132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 774704900767727644) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1130537656016338952) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093899) (lf 3473755) (lf 7969885229540465754124) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 1080981565829988419) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285601153092) (lf 16912449566) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127590605) (lf 1130512368053829652) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447000599) (lf 94568939094032) (lf 1153040261929697302) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 17046683664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269854576788) (lf 131952938975276) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549875) (lf 1071947981182058534) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269899) (lf 900827138327379996) (lf 8560181070686570725444) (lf 1269899)) (node (lf 2056371) (lf 9297861658262689251352) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 7084369478396991160372) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 1071965573368102982) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 7969786148149640167432) (lf 11208302727)) (node (lf 59926672416781) (lf 918829986596020270) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512007) (lf 123155772080156) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 1130511268005314572) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3244397) (lf 7969741115451901263886) (lf 9961448974183116652550)) (node (lf 11216124835161333661712) (lf 774702701744422928) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1663175) (lf 1008901980485435422) (lf 1663175) (lf 1663175)) (node (lf 17114734831) (lf 1130504671606538262) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782161559) (lf 131948912074768) (lf 7969786164642314584102) (lf 118209782161559)) (node (lf 135801968320663) (lf 1008901980485435408) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 123157516910646) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 1130531061630828592) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 4362330141) (lf 94568939094046) (lf 9076770970644182138950) (lf 4362330141)) (node (lf 12953559213) (lf 100065759117336) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 9298023804341949300790) (lf 8523620447) (lf 8523620447)) (node (lf 1157564759124213952) (lf 140751985139800) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 1071984265065775208) (lf 90117)) (node (lf 4362330129) (lf 105557411520542) (lf 9076861042636729712710) (lf 4362330129)) (node (lf 16980091061) (lf 123155503644696) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 8855355995265201438784) (lf 15101321431) (lf 15101321431))) (node (node (lf 11208417415) (lf 3522871) (lf 7969822176946659196936) (lf 11208417415)) (node (lf 90673421238059478307602444) (lf 864790088998453300) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 7379472334386467536924) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 1044920335097200652) (lf 7986864231) (lf 7986864231))) (node (node (lf 95667109314694) (lf 3285391) (lf 9076590795872761413646) (lf 95667109314694)) (node (lf 131953275027628) (lf 900803493189845008) (lf 131953275027628) (lf 131953275027628)) (node (lf 1630351) (lf 864790088797028382) (lf 1630351) (lf 1630351)) (node (lf 16040911023) (lf 1130522263792844822) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386017198226) (lf 702645109250031640) (lf 1153040263003439142) (lf 963870386017198226)) (node (lf 9076653869361651826838) (lf 918833285130780688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 117660629778496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1112522164304265398) (lf 1098975076504469552) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1335431) (lf 3326217) (lf 140753327317100) (lf 1335431)) (node (lf 1400995) (lf 11544059948) (lf 9003074085033454960744) (lf 1400995)) (node (lf 12953575599) (lf 7379508360984463310872) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 698136016694919176) (lf 876645) (lf 876645))) (node (node (lf 900803497552822404) (lf 3227973) (lf 8781623031379431981064) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 1144014371850010678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 7896071240443822080028) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 792718756098211854) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3187075) (lf 9076861011850404134926) (lf 14161207443)) (node (lf 31339638464533) (lf 1008892084880637968) (lf 31339638464533) (lf 31339638464533)) (node (lf 16175079629) (lf 963875879145439262) (lf 16175079629) (lf 16175079629)) (node (lf 141303419363561) (lf 1130512369127571492) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410069) (lf 900803493190197272) (lf 8781623053369664536624) (lf 3825410069)) (node (lf 106115288703129) (lf 1144019866924613648) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564384969) (lf 7084333445201925619756) (lf 14564384969) (lf 14564384969)) (node (lf 1693418338057388088) (lf 1130537659237564472) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 7969624018563054534664) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 16107462768) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151792) (lf 7896125281440327368728) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925315) (lf 891797947497889800) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 3440973) (lf 8707502790911056789516) (lf 42333143932939)) (node (lf 131403519221927) (lf 1008916280780783688) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906121) (lf 9371954881531346681884) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 140754333843470) (lf 1941613) (lf 1941613))) (node (node (lf 10537345173) (lf 89620398407696) (lf 9076590800270807924758) (lf 10537345173)) (node (lf 9002857885867424759972) (lf 11543085072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449541) (lf 1144031961552699422) (lf 16443449541) (lf 16443449541)) (node (lf 9445818464107210014896) (lf 1130504672680280102) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 119309428007061) (lf 774708756574732316) (lf 9002983986652628320312) (lf 119309428007061)) (node (lf 1564861) (lf 1144052852273938448) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 9298077842039919706156) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 1130537660042870852) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543577607) (lf 3326247) (lf 7969669054559328321544) (lf 1543577607)) (node (lf 11611234443) (lf 918841537910636588) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 963856087935860764) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 698136016963354636) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907278172292) (lf 3162467) (lf 9076770938758344933388) (lf 774704907278172292)) (node (lf 35737416622097) (lf 1135030262339436640) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980293) (lf 864785690750451742) (lf 13758980293) (lf 13758980293)) (node (lf 8855504637150434525356) (lf 1062934734143586324) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447049751) (lf 105564055535632) (lf 1153056754604359702) (lf 47832447049751)) (node (lf 135802102669491) (lf 900814488306286608) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 105564793733166) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549813) (lf 140754334040102) (lf 16980549813) (lf 16980549813))) (node (node (lf 85837127663780156267462668) (lf 1008892084880957468) (lf 8707836088069808390212) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 810731499300306968) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 8265006135112823734324) (lf 8389369885) (lf 8389369885)) (node (lf 141304359002337) (lf 1130538759688732742) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548871) (lf 3293443) (lf 1108013062084804712) (lf 548871)) (node (lf 4362313753) (lf 109955995164702) (lf 8781695132953935151192) (lf 4362313753)) (node (lf 1564735) (lf 6641602569237720039448) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 9298122889031309770816) (lf 17114587351) (lf 17114587351))) (node (node (lf 1122313) (lf 3473723) (lf 7305793433487435923464) (lf 1122313)) (node (lf 95119232770189) (lf 963877534721294388) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745223) (lf 9371720694350722990108) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 1071941932861472780) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140973577) (lf 3408241) (lf 7305793436785970806798) (lf 1140973577)) (node (lf 1466419) (lf 1080947480969019408) (lf 1466419) (lf 1466419)) (node (lf 16040681615) (lf 1008905279020367902) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946281) (lf 1071941933532561430) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 107212584501272) (lf 8560118009296671146032) (lf 1253401)) (node (lf 31339772813337) (lf 1144013269854748688) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 112163608428616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913369) (lf 140749300785200) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1597579) (lf 3260685) (lf 1108016360619688046) (lf 1597579)) (node (lf 10773348923200854310916) (lf 12214255651) (lf 1153055660595642472) (lf 10773348923200854310916)) (node (lf 17114325167) (lf 9371756720948718764056) (lf 17114325167) (lf 17114325167)) (node (lf 843811) (lf 698140414741495816) (lf 843811) (lf 843811))) (node (node (lf 109961364447364) (lf 3162439) (lf 9076842994153359736840) (lf 109961364447364)) (node (lf 61026184060967) (lf 963875884313002048) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906183) (lf 9371810766343270563868) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 1130512367651176462) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 29139004465171) (lf 3416479) (lf 1153003977911222292) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 94560953024528) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1990867) (lf 1144019866924613662) (lf 1990867) (lf 1990867)) (node (lf 141303419363505) (lf 1130531060825522212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825410057) (lf 1008889885857701912) (lf 9003074054247129382960) (lf 3825410057)) (node (lf 101717040857240) (lf 1080973869248479248) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101272265) (lf 7084360466799689891884) (lf 15101272265) (lf 15101272265)) (node (lf 2072827) (lf 140754334187576) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 7231763262812585050120) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 17046986878) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 8265105198911463276568) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1044920334828765192) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3408215) (lf 8707538819708075819020) (lf 42334217707533)) (node (lf 131404458746023) (lf 1144024269602144328) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 12080021534) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 1130494775867523092) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312389) (lf 85766403489808) (lf 9076626829067826954262) (lf 10537312389)) (node (lf 9002857885867424645268) (lf 12885426192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832672917) (lf 1135039055815114782) (lf 14832672917) (lf 14832672917)) (node (lf 16443662515) (lf 1130512369261789222) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667656) (lf 810733699330375708) (lf 9076843020541638803512) (lf 972878684850667656)) (node (lf 2056381) (lf 6420169582758764707864) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 7527082325669036064814) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529086) (lf 140754334285892) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2617368583) (lf 3522861) (lf 6789140484234552836104) (lf 2617368583)) (node (lf 15771984011) (lf 1135001675037114412) (lf 15771984011) (lf 15771984011)) (node (lf 8412634141899923931268) (lf 1144000075715035164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 738675560435449868) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980775231620) (lf 3342691) (lf 9076861010750892507148) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 1144046257687216240) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832738501) (lf 1135001672419213342) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 1130537656821645332) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279848181778) (lf 109955995164688) (lf 1153040262869221412) (lf 84023517546408279848181778)) (node (lf 101717107859607) (lf 1135001672419213328) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 139649654702126) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800691) (lf 882802294390292528) (lf 8523800691) (lf 8523800691))) (node (node (lf 990895282651873428) (lf 1134996726765027356) (lf 8781695121958818873412) (lf 990895282651873428)) (node (lf 4094074925) (lf 918817891967811608) (lf 4094074925) (lf 4094074925)) (node (lf 1810637) (lf 8855355988668131672116) (lf 1810637) (lf 1810637)) (node (lf 141304358772929) (lf 1130531064315183192) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 1071986464089030764) (lf 77978150488493595035746308)) (node (lf 6510092317) (lf 123151745310750) (lf 8781713147352444665944) (lf 6510092317)) (node (lf 8523358271) (lf 9297933715856727310360) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 9298239982621621616704) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 1153029265873731592) (lf 79791760533807327459983364)) (node (lf 103915728511117) (lf 1135006073083625524) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166948361) (lf 7527082315773431414812) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 1107970729880502284) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175837705) (lf 3252619) (lf 8560181040999756775438) (lf 26939175837705)) (node (lf 12282388627) (lf 10469212176) (lf 12282388627) (lf 12282388627)) (node (lf 1679561) (lf 900819985864507422) (lf 1679561) (lf 1679561)) (node (lf 1657386792662171752) (lf 140754333909014) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 48929945346069) (lf 783715955561054232) (lf 1153022671488221232) (lf 48929945346069)) (node (lf 3825655833) (lf 1080963973643681808) (lf 3825655833) (lf 3825655833)) (node (lf 6510288983) (lf 138551887888456) (lf 6510288983) (lf 6510288983)) (node (lf 7986683961) (lf 1130512370469748792) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1089541) (lf 3260687) (lf 1130538762775740532) (lf 1089541)) (node (lf 125906229502117) (lf 13423108168) (lf 1153056760375722092) (lf 125906229502117)) (node (lf 141300197744825) (lf 7379562404179991855128) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 747682759421771784) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3293511) (lf 9076861008551869251592) (lf 9597722763)) (node (lf 34637770711055) (lf 1008913531800387648) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012101) (lf 9298059818845317169180) (lf 15638012101) (lf 15638012101)) (node (lf 131957033582792) (lf 1130531059349127182) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10182836931263069331474) (lf 3539325) (lf 8707836061681529323540) (lf 10182836931263069331474)) (node (lf 134702322573477) (lf 105557411479568) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443449555) (lf 963882476215304222) (lf 16443449555) (lf 16443449555)) (node (lf 132507057856689) (lf 1098968479434702884) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84122774184073) (lf 1134996726496591896) (lf 1153055656837546032) (lf 84122774184073)) (node (lf 499755) (lf 1080976068271767568) (lf 499755) (lf 499755)) (node (lf 778333) (lf 7084369473998944649260) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 1130522266879852612) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 8707502788712033533960) (lf 11074117765)) (node (lf 1035927981531652258) (lf 783720897659125804) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630403) (lf 9372026936926361485336) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1071941932593037320) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 7305793435686459179020) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 1135019267223158860) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772246155) (lf 14362001438) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091597) (lf 882790749048438804) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 13086474256) (lf 1153030366324899862) (lf 1237015)) (node (lf 65424767508519) (lf 15033171984) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854691476) (lf 109962706092076) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9224480056519836713138) (lf 1130531060959739942) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 864776894858919964) (lf 9003083065844430651448) (lf 253979)) (node (lf 2056383) (lf 7895909108658213191704) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 8855301942174068244526) (lf 2056395) (lf 2056395)) (node (lf 141304358953199) (lf 1130531063107223622) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 8707610875103090622472) (lf 4765048839)) (node (lf 59926403964965) (lf 819750800632234030) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821732469624815622) (lf 109961632350236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 792718755963994124) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603766799) (lf 3342697) (lf 7969669057857863204878) (lf 25840603766799)) (node (lf 11216124835161333678124) (lf 702645106632753168) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 121509793800333) (lf 900815587817930782) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666995246) (lf 1130494776001740822) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879251) (lf 123156241842192) (lf 9076861023945032040484) (lf 118207768879251)) (node (lf 135801968418983) (lf 864786790262095888) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 105565330604086) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975260759) (lf 972874286937866288) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 86441664369572064459407374) (lf 1335326) (lf 1153051260133146692) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 1134990677302820888) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 7379562420672666271798) (lf 14832738461) (lf 14832738461)) (node (lf 141303419248833) (lf 1130534362850115672) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1108015258624950299) (lf 1335429)) (node (lf 303139) (lf 138549404860446) (lf 9076897081329353392216) (lf 303139)) (node (lf 4228243487) (lf 8855220865286147522584) (lf 4228243487) (lf 4228243487)) (node (lf 17248821469) (lf 96767426125872) (lf 17248821469) (lf 17248821469))) (node (node (lf 9740205143287027277828) (lf 3522881) (lf 9076689871766028861448) (lf 9740205143287027277828)) (node (lf 6936768500368374268044) (lf 1144021519816441908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101532526851584983048) (lf 7896026204447548293148) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040911015) (lf 698140415144149006) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3449251) (lf 8781623034677966864398) (lf 10134659219)) (node (lf 31339638579237) (lf 819740897712504848) (lf 31339638579237) (lf 31339638579237)) (node (lf 1974473) (lf 1135007169977434142) (lf 1974473) (lf 1974473)) (node (lf 1657386792527921200) (lf 828752501791981604) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 31337759301641) (lf 819738699561877528) (lf 8560181059691454447664) (lf 31337759301641)) (node (lf 11511056563710617616408) (lf 918839882200645648) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510288969) (lf 139652339056726) (lf 6510288969) (lf 6510288969)) (node (lf 7047159865) (lf 1062950677531951160) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 140754334695542) (lf 4630585349)) (node (lf 1026915284114751620) (lf 14362001475) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197695665) (lf 9298023787849274884120) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 828747552714588168) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3424585) (lf 5534662810227242549260) (lf 13624270987)) (node (lf 97318524510375) (lf 1144019869408149568) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595131529) (lf 9371864809538799108124) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1098963530759962638) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876947) (lf 3441023) (lf 9076861015148939018260) (lf 10268876947)) (node (lf 134702591025301) (lf 123151745007632) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443400341) (lf 1144026463994478622) (lf 16443400341) (lf 16443400341)) (node (lf 17248952553) (lf 140748495478820) (lf 17248952553) (lf 17248952553))) (node (node (lf 119307280507017) (lf 85766403506204) (lf 8560181064089500958776) (lf 119307280507017)) (node (lf 516139) (lf 1135030259721961488) (lf 516139) (lf 516139)) (node (lf 778315) (lf 9298023798844391161900) (lf 778315) (lf 778315)) (node (lf 14020088513050138345532) (lf 1130533261996294212) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 7969660047360073564168) (lf 13221798021)) (node (lf 1400875) (lf 864785690951942188) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 819740897712521244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1107970729612066824) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3490139) (lf 8560181039900245147660) (lf 95118293049477)) (node (lf 1450033) (lf 1135024762163740739) (lf 1450033) (lf 1450033)) (node (lf 12249052438445024641036) (lf 17046683678) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127590573) (lf 972862741596012564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650327059) (lf 107213926793232) (lf 8707908120375079010326) (lf 30238650327059)) (node (lf 93696104730989123407855654) (lf 783720896249823248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 138550008840236) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 1130534359494672422) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286173) (lf 918820090991370268) (lf 8707755023276515573828) (lf 1286173)) (node (lf 1400987) (lf 9371648634557661675544) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 7896026217641687826484) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106302) (lf 1130534361642156102) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 8560081958509419560968) (lf 13355786375)) (node (lf 59926403915789) (lf 1008901984982138926) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503909063) (lf 131951865233436) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 891797947766325260) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879765196810) (lf 3309933) (lf 7969786151448175050766) (lf 9961448981879765196810)) (node (lf 106114751783085) (lf 783709901133381648) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958091) (lf 1080959575597105182) (lf 1958091) (lf 1958091)) (node (lf 16175194287) (lf 882790749182656534) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782145171) (lf 138549404860432) (lf 9076590809066900946982) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 1080959575597105168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 131953610063926) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 1062946279485440048) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6509813789) (lf 94562496643102) (lf 1153040265150922822) (lf 6509813789)) (node (lf 12953559197) (lf 105563317338136) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 7896107283534492270646) (lf 6510338079) (lf 6510338079)) (node (lf 1157564758318907584) (lf 140751984877656) (lf 1157564758318907584) (lf 1157564758318907584)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 1130534363923857512) (lf 155653)) (node (lf 6509813777) (lf 105564055535646) (lf 1153051260267364422) (lf 6509813777)) (node (lf 12684992669) (lf 131951596797976) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 9298077853035035983936) (lf 1843423) (lf 1843423))) (node (node (lf 13355901063) (lf 3277113) (lf 8560117987306438590472) (lf 13355901063)) (node (lf 97318390292645) (lf 900827139937992756) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964805) (lf 7527046286976412385308) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 1130531059214909452) (lf 7449927751) (lf 7449927751))) (node (node (lf 9346855575561) (lf 3309935) (lf 1153018271159943182) (lf 9346855575561)) (node (lf 1080969475564880044) (lf 918817891967762448) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1958031) (lf 900818886352863262) (lf 1958031) (lf 1958031)) (node (lf 17114718383) (lf 1044920335768289302) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026202252887867526) (lf 878287699444989976) (lf 8707908129171172032550) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 1008905279020367888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 123158187999296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050110474928310) (lf 1130537658700693552) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1597575) (lf 3178765) (lf 140754334613612) (lf 1597575)) (node (lf 1466531) (lf 13087637548) (lf 9076861061328427384936) (lf 1466531)) (node (lf 17114341567) (lf 7527082313574408159256) (lf 17114341567) (lf 17114341567)) (node (lf 827459) (lf 1130481580922486792) (lf 827459) (lf 827459))) (node (node (lf 109960357789828) (lf 3260741) (lf 9076770936559321677832) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 1144014369366499382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564270279) (lf 8265006121918684200988) (lf 14564270279) (lf 14564270279)) (node (lf 7047258185) (lf 882790748645785614) (lf 7047258185) (lf 7047258185))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 6789077440436839301140) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 1134992876326060048) (lf 64325255864357) (lf 64325255864357)) (node (lf 16175079625) (lf 1008911876090232862) (lf 16175079625) (lf 16175079625)) (node (lf 16175194345) (lf 972867689868099620) (lf 16175194345) (lf 16175194345))) (node (node (lf 5972893717) (lf 900827138058944536) (lf 9076770958549554233392) (lf 5972893717)) (node (lf 864792845495992472) (lf 918844280247222288) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564384921) (lf 8264925065921484406828) (lf 14564384921) (lf 14564384921)) (node (lf 1693417238545760312) (lf 1107986671322202139) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 8559919828922833928200) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 16107724912) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231119024) (lf 8855355973274968883224) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925283) (lf 1130512367248523272) (lf 1925283) (lf 1925283))) (node (node (lf 42334217674763) (lf 3457357) (lf 8559955859918876213260) (lf 42334217674763)) (node (lf 131403519221903) (lf 1135017065582231619) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262138234951729288) (lf 9298239962830412316700) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 698140415546802196) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190661) (lf 83567380201488) (lf 7305739397988488773654) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 11677319184) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564237461) (lf 1080987063388209182) (lf 14564237461) (lf 14564237461)) (node (lf 1990771) (lf 882796796832153638) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007049) (lf 878296495806578716) (lf 9076770962947600744504) (lf 119309428007049)) (node (lf 1548467) (lf 702645106767003672) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 9371864818334892130348) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 1107993270875504708) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617319431) (lf 3375405) (lf 8559964864919107715080) (lf 2617319431)) (node (lf 15772000427) (lf 1080958479508570156) (lf 15772000427) (lf 15772000427)) (node (lf 13490495621) (lf 1008892084880654364) (lf 13490495621) (lf 13490495621)) (node (lf 16443580645) (lf 698139315498287116) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095354028164) (lf 3195235) (lf 1153040261258608652) (lf 918820095354028164)) (node (lf 62126769446959) (lf 1144037461594194016) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480331) (lf 918828887084204062) (lf 15906480331) (lf 15906480331)) (node (lf 9298240007368015970476) (lf 1130533258775068692) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47832446984199) (lf 105557613084688) (lf 9076626836764408348708) (lf 47832446984199)) (node (lf 105015777091751) (lf 918828887084204048) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 109962840309806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 828759098861748272) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386137229) (lf 1008913529384468508) (lf 8781623064364780814404) (lf 103914386137229)) (node (lf 4362575925) (lf 819738698689265688) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 8855301945472603127860) (lf 1843421) (lf 1843421)) (node (lf 141304359002305) (lf 140750777180230) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 1130538761970434152) (lf 155659)) (node (lf 6509797401) (lf 112155286855710) (lf 9003056061838852423768) (lf 6509797401)) (node (lf 4362592311) (lf 7084324427007554584600) (lf 4362592311) (lf 4362592311)) (node (lf 2089183) (lf 8855446067257749012544) (lf 2089183) (lf 2089183))) (node (node (lf 40133852209159) (lf 3506491) (lf 7969876220142187741192) (lf 40133852209159)) (node (lf 103915728511141) (lf 1008905283517022260) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964745) (lf 7084333436405832597532) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1130534357749841932) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854089) (lf 3441009) (lf 7969876223440722624526) (lf 26939175854089)) (node (lf 3691421747) (lf 1134990677302771728) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 1080962874132037662) (lf 14966907023) (lf 14966907023)) (node (lf 62129856946225) (lf 1130534358420930582) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1677910037) (lf 10939990040) (lf 8781478938181588418608) (lf 1677910037)) (node (lf 3825655861) (lf 864791188308672528) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 117661166649416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913337) (lf 140754334122032) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1335443) (lf 3293453) (lf 1130538762373087342) (lf 1335443)) (node (lf 10773348927598900822020) (lf 12215148598) (lf 1153056760107286632) (lf 10773348927598900822020)) (node (lf 1581121) (lf 7084369463003828371480) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130485978969063432) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3211591) (lf 1153049057083326472) (lf 1138699)) (node (lf 61026184060943) (lf 963875879145463872) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502125705) (lf 7527172387765978988572) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582820) (lf 972862741193359374) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 29139004497941) (lf 3441021) (lf 7969822183543728963604) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 95660598870032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728659) (lf 963880277192015902) (lf 1728659) (lf 1728659)) (node (lf 16175194289) (lf 1062939682415673380) (lf 16175194289) (lf 16175194289))) (node (node (lf 5972893705) (lf 1008913529116033048) (lf 9076861030542101807152) (lf 5972893705)) (node (lf 105565532881048) (lf 1135017065582231568) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101272217) (lf 7527082324569524437036) (lf 15101272217) (lf 15101272217)) (node (lf 2089211) (lf 891820488761327684) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 7305550239107557474312) (lf 11074084997)) (node (lf 100617059360903) (lf 17046683715) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 9298122867041077215256) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1130531058946473992) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3424599) (lf 9076473701182937939980) (lf 42334217805837)) (node (lf 131403384938639) (lf 963882476215304259) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 12214255646) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 792718756500865044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12147990677) (lf 107212852920336) (lf 1153022669743390742) (lf 12147990677)) (node (lf 1499191) (lf 13422362640) (lf 1499191) (lf 1499191)) (node (lf 16443285653) (lf 95669054717996) (lf 16443285653) (lf 16443285653)) (node (lf 16577880275) (lf 972868789379727398) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684850651272) (lf 819744752848519196) (lf 1153049060304551992) (lf 972878684850651272)) (node (lf 1564851) (lf 7084252369413516525592) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 7896026214343152943150) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 972886381565771846) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 8707601867903835865096) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 1135001672419401772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 94568469331996) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1130493675819008012) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707908) (lf 3178857) (lf 1153051256375050252) (lf 918828892453707908)) (node (lf 62125695672337) (lf 1144046255204073539) (lf 62125695672337) (lf 62125695672337)) (node (lf 15906480325) (lf 810743593928343582) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574823) (lf 140754333892628) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84023517546404981246148614) (lf 109964249595920) (lf 8707908128071660404772) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 1144008871808172048) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 100067638165556) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 1130511270421233712) (lf 8523800663) (lf 8523800663))) (node (node (lf 990895282651873420) (lf 1134992876326379548) (lf 9076843027138708570180) (lf 990895282651873420)) (node (lf 4094074909) (lf 963853888912605208) (lf 4094074909) (lf 4094074909)) (node (lf 2072797) (lf 9298077846437966217268) (lf 2072797) (lf 2072797)) (node (lf 141304224686305) (lf 1062968269717995608) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1130534364192292972) (lf 1106053)) (node (lf 4362280977) (lf 123158389325854) (lf 9076861052532334362712) (lf 4362280977)) (node (lf 4228309039) (lf 6641611576436974796824) (lf 4228309039) (lf 4228309039)) (node (lf 15101321433) (lf 9298239987019668127816) (lf 15101321433) (lf 15101321433))) (node (node (lf 9740205138888510980100) (lf 3408193) (lf 7969885227341442498568) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1135006070465912884) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 8855247889082935050268) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 140747891376140) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288473613) (lf 3375481) (lf 9076689875064563744782) (lf 3288473613)) (node (lf 16308953267) (lf 774704900767711248) (lf 16308953267) (lf 16308953267)) (node (lf 1843405) (lf 963870381587218462) (lf 1843405) (lf 1843405)) (node (lf 13577312605488510992432) (lf 747687708499165220) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910025) (lf 810737553325326360) (lf 7969876242132420296752) (lf 1677910025)) (node (lf 4362543157) (lf 1135007169977434128) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 139651399532616) (lf 5973401673) (lf 5973401673)) (node (lf 7852597337) (lf 1130522266074546232) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 872488965) (lf 3293455) (lf 140753864188020) (lf 872488965)) (node (lf 125906229436549) (lf 13423370312) (lf 1153056760509939822) (lf 125906229436549)) (node (lf 141300197744817) (lf 7527136356769936703512) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 1130494775062216712) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3342663) (lf 1153051256106614792) (lf 11476770955)) (node (lf 61026049777679) (lf 1080969474624847936) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490495625) (lf 9371846795140289593372) (lf 13490495625) (lf 13490495625)) (node (lf 131957033566408) (lf 1062934733740933134) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 1153040261795479572) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 109955994861584) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352149) (lf 1008918473160097822) (lf 14564352149) (lf 14564352149)) (node (lf 17248952557) (lf 1130537657895387172) (lf 17248952557) (lf 17248952557))) (node (node (lf 101715094462613) (lf 1134990677303123992) (lf 7305793459875714990136) (lf 101715094462613)) (node (lf 499739) (lf 1135019264605519888) (lf 499739) (lf 499739)) (node (lf 761939) (lf 7527136367765052981292) (lf 761939) (lf 761939)) (node (lf 14020088513050675347548) (lf 1044942876092203076) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 9076437670186895654920) (lf 13221601413)) (node (lf 1035923583015338118) (lf 878297596391964716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663171) (lf 9372080980121890029592) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1130534357481406472) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017453136398098436) (lf 3391835) (lf 7969876222341210996748) (lf 81000834017453136398098436)) (node (lf 8781505959783715651726) (lf 1135019264605519939) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 15033171998) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 1130511268542185492) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 30238650343447) (lf 1335312) (lf 8560262110191096102934) (lf 30238650343447)) (node (lf 65424767508503) (lf 16107044880) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098997070428668052) (lf 112161729380396) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007157) (lf 1062940781927301158) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 878307490923020316) (lf 9076897063737167347768) (lf 1286299)) (node (lf 1466539) (lf 8264843990133075312664) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 9298023799943902789678) (lf 1663131) (lf 1663131)) (node (lf 141304358887615) (lf 1062958374113345606) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 7231916385199915925512) (lf 9597689991)) (node (lf 26941055082509) (lf 819750794189783086) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504384708614) (lf 112160655638556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 1130500272888872972) (lf 15369543845) (lf 15369543845))) (node (node (lf 81604190059559036492267526) (lf 3178861) (lf 9076473702282449567758) (lf 81604190059559036492267526)) (node (lf 11216124826914795126800) (lf 83564897173520) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130305886822541) (lf 918829986595848222) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584177088541573166) (lf 792718756635082774) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 100615582834823) (lf 123151745310736) (lf 1153055656032239652) (lf 100615582834823)) (node (lf 135801968418967) (lf 900815587817930768) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 109963377180726) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975031351) (lf 1130522265537675312) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080612377) (lf 548894) (lf 8560262136579375169606) (lf 2080612377)) (node (lf 8389107741) (lf 1143997876691779608) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 7896071254737473241142) (lf 16980353181) (lf 16980353181)) (node (lf 1157564759124345056) (lf 1130537661385048152) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1108015261108060268) (lf 1597573)) (node (lf 319523) (lf 138546787147806) (lf 1153055659521900632) (lf 319523)) (node (lf 8523341871) (lf 9297942723055982067736) (lf 8523341871) (lf 8523341871)) (node (lf 17248821465) (lf 129752774959212) (lf 17248821465) (lf 17248821465))) (node (node (lf 110511187370119) (lf 3547567) (lf 1153030365385375752) (lf 110511187370119)) (node (lf 8707709976289488486564) (lf 1008906383028650038) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 9371765730346996776988) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 738675560569667598) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 3473785) (lf 9076770939857856561166) (lf 12013707411)) (node (lf 29140480991253) (lf 864776894657298448) (lf 29140480991253) (lf 29140480991253)) (node (lf 1974497) (lf 1144014369366392862) (lf 1974497) (lf 1974497)) (node (lf 132507192107241) (lf 1130504672546062372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48929945346057) (lf 864780748853870616) (lf 9076689893756261417008) (lf 48929945346057)) (node (lf 106115288719541) (lf 1008911876090232848) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288921) (lf 131956428636256) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338862825560) (lf 1130533261190987832) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 5239505895649074839560) (lf 1409392645)) (node (lf 1026919682161262724) (lf 15033720928) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 869299194305118384) (lf 9371810764144247308312) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 1130504670667014152) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 7305550241306580729868) (lf 7453250302387237781643)) (node (lf 131403519221931) (lf 1144019866924638272) (lf 131403519221931) (lf 131403519221931)) (node (lf 15638143177) (lf 8265105201110486532124) (lf 15638143177) (lf 15638143177)) (node (lf 15906726091) (lf 1130537656418992142) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537312403) (lf 3473791) (lf 9076545764274534137878) (lf 10537312403)) (node (lf 103915996881045) (lf 131948911771664) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832836805) (lf 1008923970718318622) (lf 14832836805) (lf 14832836805)) (node (lf 141303419314353) (lf 140754334023716) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 119309428007063) (lf 107212852936732) (lf 9076689898154307928120) (lf 119309428007063)) (node (lf 516123) (lf 1144037459110920208) (lf 516123) (lf 516123)) (node (lf 778267) (lf 7527172396562072010796) (lf 778267) (lf 778267)) (node (lf 114852565098911132447113276) (lf 1071964473856475204) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 8707529810309797806088) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 900827139401121836) (lf 3154485291) (lf 3154485291)) (node (lf 11953940559313576148996) (lf 864776894657314844) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 1130538755527983112) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 3318163) (lf 9076689873965052117004) (lf 112710479093893)) (node (lf 35737416622125) (lf 1144031961552699459) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124496039062568972) (lf 783720896249823262) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127393965) (lf 1130522263658627092) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836371475) (lf 95668450738192) (lf 9076843001849941131286) (lf 47830836371475)) (node (lf 93696104730989123407855638) (lf 810742494416699408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 139649520484396) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 1098969578946330662) (lf 16443662517) (lf 16443662517))) (node (node (lf 1946329101) (lf 963856087936163868) (lf 9002902928456405270596) (lf 1946329101)) (node (lf 2056363) (lf 10200793112) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 7379562419573154644020) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099733975230) (lf 1098987171132375110) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 9002803816279254106120) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 1135002774548742190) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430036103) (lf 6420241642551826022428) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 1130512367516958732) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448981879765196806) (lf 3162479) (lf 8560081961807954444302) (lf 9961448981879765196806)) (node (lf 132503030849709) (lf 810731499300257808) (lf 132503030849709) (lf 132503030849709)) (node (lf 1663119) (lf 1135002771930857502) (lf 1663119) (lf 1663119)) (node (lf 17114718443) (lf 1130511268676403222) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145159) (lf 138546787147792) (lf 9002839861568947552294) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 1135002771930857488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 138550679928886) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050111280365782) (lf 1130533260654116912) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 2080579601) (lf 98966985670686) (lf 8707908146763358076998) (lf 2080579601)) (node (lf 16980123837) (lf 109961363914776) (lf 16980123837) (lf 16980123837)) (node (lf 8523604055) (lf 7896107289032050409536) (lf 8523604055) (lf 8523604055)) (node (lf 1157563658807279808) (lf 140754334449752) (lf 1157563658807279808) (lf 1157563658807279808)))))) (node (node (node (node (node (lf 90119) (lf 3227907) (lf 1099005862830047336) (lf 90119)) (node (lf 6510092319) (lf 105557613084702) (lf 1153056757825585222) (lf 6510092319)) (node (lf 16980091053) (lf 138548666662936) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 8265105220901695832128) (lf 17114603743) (lf 17114603743))) (node (node (lf 13356032135) (lf 3359035) (lf 9076626821371245559816) (lf 13356032135)) (node (lf 97318390292621) (lf 918833290969448500) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 8264916049926136627228) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1062934733606715404) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973581) (lf 3342703) (lf 7969822180245194080270) (lf 1140973581)) (node (lf 131954281685166) (lf 963853888912556048) (lf 131954281685166) (lf 131954281685166)) (node (lf 16040681671) (lf 918833285130780702) (lf 16040681671) (lf 16040681671)) (node (lf 9372026984762366017710) (lf 1130531059885998102) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386017198214) (lf 89620398456856) (lf 9076861025044543668262) (lf 963870386017198214)) (node (lf 1515577) (lf 1080962874132037648) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 131954281152576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372058511608756486326) (lf 1107982275759226928) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1204363) (lf 3195149) (lf 1099009161364930670) (lf 1204363)) (node (lf 29140078338053) (lf 11678277678) (lf 1153051262549065832) (lf 29140078338053)) (node (lf 12819292335) (lf 8855247886883911794712) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 698139315229851656) (lf 876647) (lf 876647))) (node (node (lf 900803497552822404) (lf 3293509) (lf 1153040260990173192) (lf 900803497552822404)) (node (lf 1433647) (lf 900825483422752832) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 8855301932278463594524) (lf 15638012103) (lf 15638012103)) (node (lf 7584161865) (lf 1130511268139532302) (lf 7584161865) (lf 7584161865))) (node (node (lf 1220629) (lf 3375485) (lf 7969669061156398088212) (lf 1220629)) (node (lf 64325255864341) (lf 1144000075715018768) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429390024) (lf 1080969471201902622) (lf 131956429390024) (lf 131956429390024)) (node (lf 132507192074417) (lf 1130522264732368932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759285257) (lf 918817891968114712) (lf 9003056039848619868208) (lf 31337759285257)) (node (lf 105565532897460) (lf 963880277192015888) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509721) (lf 8855220876281263800364) (lf 123709622509721) (lf 123709622509721)) (node (lf 1024123) (lf 1130538758749208632) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 8707493781512778776584) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 16912769148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620096901296) (lf 9298077831044803428376) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990851) (lf 972862740790706184) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 3490125) (lf 7305586270103599759372) (lf 24740957921293)) (node (lf 96218744414351) (lf 1135017070347386952) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 11543085086) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 738675560972320788) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268876933) (lf 107212584452112) (lf 7969822184643240591382) (lf 10268876933)) (node (lf 9002839869819446395028) (lf 12080021520) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449493) (lf 1135030259721961502) (lf 16443449493) (lf 16443449493)) (node (lf 7986913395) (lf 1130511269750145062) (lf 7986913395) (lf 7986913395))) (node (node (lf 972861642219094152) (lf 783715955829489692) (lf 1153040264211398712) (lf 972861642219094152)) (node (lf 1548459) (lf 85772107743256) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 8855446056262632734764) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 1130538759554515012) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764803079) (lf 3391789) (lf 8707538817509052563464) (lf 4764803079)) (node (lf 11745452171) (lf 1080958476085649452) (lf 11745452171) (lf 11745452171)) (node (lf 13758931077) (lf 1080949679992324124) (lf 13758931077) (lf 13758931077)) (node (lf 15638241477) (lf 1130484879725854732) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891447050372) (lf 3228003) (lf 8707908114877520871436) (lf 918828891447050372)) (node (lf 62125695688721) (lf 1135039058432458864) (lf 62125695688721) (lf 62125695688721)) (node (lf 13758980237) (lf 1008900880973791262) (lf 13758980237) (lf 13758980237)) (node (lf 9298226494919463764140) (lf 1071941933398343700) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84022336846697872777953286) (lf 107215269134352) (lf 8560172045895129923620) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 1008900880973791248) (lf 105015777091735) (lf 105015777091735)) (node (lf 103366625961301253300994070) (lf 117659421818926) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980596) (lf 828759096714264624) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 846763051944411276) (lf 1080953531236483100) (lf 1153040265016705092) (lf 846763051944411276)) (node (lf 4362575917) (lf 864774695634059288) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 9298023803242437673012) (lf 16980386013) (lf 16980386013)) (node (lf 141304358904033) (lf 140754334302278) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 286731) (lf 3326211) (lf 140753058881640) (lf 286731)) (node (lf 4362313745) (lf 117653516083230) (lf 9076843038133824847960) (lf 4362313745)) (node (lf 4362592303) (lf 8264916047727113371672) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 9298167925027583557696) (lf 1843297) (lf 1843297))) (node (node (lf 40133852274697) (lf 3522875) (lf 8560172030501967134728) (lf 40133852274697)) (node (lf 97318390243469) (lf 1080962877555081268) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 7084360458003596869660) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1098963530625744908) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473615) (lf 3457393) (lf 8560172033800502018062) (lf 3288473615)) (node (lf 12282405043) (lf 1143997876691730448) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 1135006070465789982) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913457) (lf 140747891458070) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13745439023113) (lf 13087473688) (lf 9002839867066505691184) (lf 13745439023113)) (node (lf 35737953558553) (lf 900819985864507408) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 123158724870216) (lf 1777753) (lf 1777753)) (node (lf 7986815065) (lf 882806692436803640) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1597587) (lf 3162383) (lf 140753461534830) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 12886237248) (lf 9076870070726705397868) (lf 88255274414894044026257412)) (node (lf 4362543153) (lf 8855256894083166552088) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 738675560167014408) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3227975) (lf 8781713103371979554824) (lf 1006739467)) (node (lf 25841409253391) (lf 1008911880586788928) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 7896107269240841109532) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 1130522263255973902) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83417800140907063963435012) (lf 3473789) (lf 8560117993903508357140) (lf 83417800140907063963435012)) (node (lf 101716973740197) (lf 98959536406544) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1008916274136809502) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 1130533259848810532) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5973155865) (lf 1080953530968047640) (lf 1153051258790969392) (lf 5973155865)) (node (lf 516157) (lf 1144024264971190288) (lf 516157) (lf 516157)) (node (lf 14564270233) (lf 8855247897879028072492) (lf 14564270233) (lf 14564270233)) (node (lf 2056435) (lf 1130512371275055172) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 7969633025762309292040) (lf 13221568645)) (node (lf 127005875298439) (lf 783720896249823267) (lf 127005875298439) (lf 127005875298439)) (node (lf 680003) (lf 9371954879332323426328) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1062934733338279944) (lf 7315726437) (lf 7315726437))) (node (node (lf 80999653353768227677749252) (lf 3490135) (lf 8560027917512914272268) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 1080976071694614604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1925323) (lf 12885426206) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 1130500273425743892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925125) (lf 10938990608) (lf 1153029266813255702) (lf 12147925125)) (node (lf 31339772796967) (lf 13690830864) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854691524) (lf 98967589650476) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577880243) (lf 1130522264866586662) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 819740898585133084) (lf 9003074058645175894072) (lf 1269787)) (node (lf 1564843) (lf 7379400274593406222360) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 8855256906177794457646) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 1130522267014070342) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 1153011673687425032) (lf 2617434119)) (node (lf 1417261) (lf 1144008871808360492) (lf 1417261) (lf 1417261)) (node (lf 12027664485213765386246) (lf 98966515908636) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676901) (lf 747682759690207244) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3211625) (lf 6493929531958414721038) (lf 1171471)) (node (lf 62126769446929) (lf 1144052854756982908) (lf 62126769446929) (lf 62126769446929)) (node (lf 13758931085) (lf 819750793317302302) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574767) (lf 738675561106538518) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517546408279848181766) (lf 112155286855696) (lf 1153049058962374692) (lf 84023517546408279848181766)) (node (lf 135802102669463) (lf 810743593928343568) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 105565196386356) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 891809493645049904) (lf 8523800631) (lf 8523800631))) (node (node (lf 8117414155484147122316) (lf 1144003926019784732) (lf 1153049061109858372) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 1008889885857398808) (lf 8389107765) (lf 8389107765)) (node (lf 1810589) (lf 8855401024664405458996) (lf 1810589) (lf 1810589)) (node (lf 141304224686273) (lf 1130533263338471512) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1099008061853302892) (lf 1138821)) (node (lf 6509764625) (lf 131952334995486) (lf 9076870059731589120088) (lf 6509764625)) (node (lf 4228309023) (lf 7084333434206809341976) (lf 4228309023) (lf 4228309023)) (node (lf 17248821471) (lf 8855401037858544992332) (lf 17248821471) (lf 17248821471))) (node (node (lf 9740205143286557491204) (lf 3440961) (lf 8560181037701221892104) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 1144013272338382900) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 7084369465202851627036) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 140754333827084) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473609) (lf 3408249) (lf 8560262105793049591822) (lf 3288473609)) (node (lf 8929043885775664726162) (lf 783712100156669968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1974477) (lf 1008906378532012062) (lf 1974477) (lf 1974477)) (node (lf 1657386792662171696) (lf 792723704772952100) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3825410071) (lf 810731500307120152) (lf 8560172052492199690288) (lf 3825410071)) (node (lf 3825639449) (lf 1144014369366392848) (lf 3825639449) (lf 3825639449)) (node (lf 48934106505241) (lf 138552156323916) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852597305) (lf 1044936279022436408) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 140754334679156) (lf 1409359877)) (node (lf 810742502000967812) (lf 13691805772) (lf 1153056760912593012) (lf 810742502000967812)) (node (lf 141300197728441) (lf 7896071238244798824472) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 792718755695558664) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3375433) (lf 1153055654153191432) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 1080969471201927232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107668906181) (lf 8855355975473992138780) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 1071941932995690510) (lf 1925227) (lf 1925227))) (node (node (lf 10182836931263069331460) (lf 3383707) (lf 8707908119275567382548) (lf 10182836931263069331460)) (node (lf 101716973625493) (lf 112155286552592) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443400389) (lf 1080976068271767582) (lf 16443400389) (lf 16443400389)) (node (lf 141303419347121) (lf 1107975678689460260) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119307280507029) (lf 1143997876692082712) (lf 8560172056890246201400) (lf 119307280507029)) (node (lf 1007677) (lf 1144026463994478608) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 8265006130714777223212) (lf 761931) (lf 761931)) (node (lf 14020088513050675347516) (lf 1130531062973005892) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 5534689829625983565832) (lf 11074183301)) (node (lf 1035927981061849222) (lf 810742501865848876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728707) (lf 10469228572) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1098963530357309448) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3440987) (lf 8560172032700990390284) (lf 95118293049483)) (node (lf 8781505959783715618958) (lf 1144026463994478659) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 16107044894) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 891797948303196180) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47830836387863) (lf 1597456) (lf 9076770944255903072278) (lf 47830836387863)) (node (lf 65424633159703) (lf 16912449552) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269451923604) (lf 117659287601196) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566517) (lf 1130533259983028262) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269907) (lf 900805692213452828) (lf 7969885260326791331908) (lf 1269907)) (node (lf 1466523) (lf 8855139800492854706200) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 8855337970971087274030) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310388959) (lf 1130533262130511942) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 7305703361494888349704) (lf 10134560903)) (node (lf 59926672416805) (lf 918829986595848227) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430052551) (lf 117658213859356) (lf 14430052551) (lf 14430052551)) (node (lf 9003074085041038983332) (lf 882790748511567884) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961376916589078724614) (lf 3195245) (lf 6494001589552452780046) (lf 9961376916589078724614)) (node (lf 11216124835161333678096) (lf 10200743952) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8707854107422429315212) (lf 963865983540641822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584177088541540398) (lf 1130500273559961622) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 118207768879239) (lf 131952334995472) (lf 6789194543922755797030) (lf 118207768879239)) (node (lf 135802505322663) (lf 918829986595848208) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 117659958689846) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421719) (lf 1044931880975925296) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2080612369) (lf 1597470) (lf 8707836089169320017990) (lf 2080612369)) (node (lf 12953559221) (lf 98966247473176) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 8855301946572114755638) (lf 6510338135) (lf 6510338135)) (node (lf 1157564759124345024) (lf 1130538760896692312) (lf 1157564759124345024) (lf 1157564759124345024))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 1108015258960576620) (lf 1138823)) (node (lf 1351843) (lf 139648916504606) (lf 1153056759033544792) (lf 1351843)) (node (lf 8523341855) (lf 6715425574329711493144) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942040) (lf 698134917183275016) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187370117) (lf 3178821) (lf 8560262102494514708488) (lf 110511187370117)) (node (lf 8707655931444491223180) (lf 1080963977066709046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502125765) (lf 7379562406379015110684) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 747682759824424974) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 3506553) (lf 1153040261392826382) (lf 14161191059)) (node (lf 64324987412517) (lf 900805692213133328) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101173961) (lf 900825483422728222) (lf 15101173961) (lf 15101173961)) (node (lf 141303419363565) (lf 882795697320525860) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48932092846103) (lf 864774695835664408) (lf 8560262124484747264048) (lf 48932092846103)) (node (lf 101717107974297) (lf 1080969471201902608) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973286937) (lf 138554572243056) (lf 5973286937) (lf 5973286937)) (node (lf 1693418338862825528) (lf 1130534360702631992) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483134469) (lf 3162391) (lf 5534653800828964536328) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 15033172035) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 7527172385566955733016) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892515) (lf 882790748243132424) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3375437) (lf 7969633027961332547596) (lf 1155085)) (node (lf 105015240155303) (lf 918844280247222339) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564270217) (lf 9298122869240100470812) (lf 14564270217) (lf 14564270217)) (node (lf 15906726059) (lf 1107970730014720014) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657349) (lf 3506559) (lf 7305703369191469744150) (lf 86321931657349)) (node (lf 134702322458773) (lf 138546786844688) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482329) (lf 1080981565829988382) (lf 16443482329) (lf 16443482329)) (node (lf 16175145137) (lf 792724804284579878) (lf 16175145137) (lf 16175145137))) (node (node (lf 101715094446217) (lf 10940022812) (lf 8560262128882793775160) (lf 101715094446217)) (node (lf 417835) (lf 1135039055815114768) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 7896125292435443646508) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719085) (lf 1130534361507938372) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1105927) (lf 3260711) (lf 1153002877594271752) (lf 1105927)) (node (lf 3020251147) (lf 918828892922937388) (lf 3020251147) (lf 3020251147)) (node (lf 11953940561512599404548) (lf 900805692213149724) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 140747891343368) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 3375457) (lf 8560262104693537964044) (lf 112711552835717)) (node (lf 26941189365777) (lf 1080987066810892384) (lf 26941189365777) (lf 26941189365777)) (node (lf 12249124504285601153036) (lf 810742494416699422) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167116) (lf 1044920335634071572) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47832446984211) (lf 98966985670672) (lf 1153049058022850582) (lf 47832446984211)) (node (lf 101717107957927) (lf 819749693805658128) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 98967723868206) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 1130537658029604902) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093878285) (lf 963877533110681628) (lf 1153030369411907652) (lf 4093878285)) (node (lf 2056347) (lf 774702701744472088) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 7527136372163099492404) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 1130537660177088582) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 7231952413996934955016) (lf 11208351879)) (node (lf 90673421184014633310388236) (lf 1144009973803499566) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15503777927) (lf 6641602571436743295004) (lf 15503777927) (lf 15503777927)) (node (lf 7047274567) (lf 972862741059141644) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3211631) (lf 8707655914397899292686) (lf 11745222795)) (node (lf 132504104607919) (lf 819738698689216528) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827015) (lf 1144009971319816222) (lf 1827015) (lf 1827015)) (node (lf 16040943791) (lf 891797948437413910) (lf 16040943791) (lf 16040943791))) (node (node (lf 819738705199775878) (lf 139648916504592) (lf 8707836071577133973542) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 864790088797028368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 139650191573046) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050111280365750) (lf 1071953478740197424) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 4362330137) (lf 98960543219742) (lf 9076843028238220197958) (lf 4362330137)) (node (lf 12685058221) (lf 112160387203096) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 7896125303430559924288) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 1062977065811017832) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p34870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd44124890382da217c421c90310850d2e26180a8868f0d2c1e28346a6d3182423b8582a52b021c94a5367828617bc2a9529f88564a7a9b2c4b30cce1aaa9b1c1871bce0fcc6d5418787d20f941f38db08307061c0108182a6c3087c02982368dd3046c0a846e58dd218c4372535f897e187a9aec7a70bbe032c97086cb05024d6e4978869922221a2435c93324ce227443553598cea08fa9abc5ef03d14d5629c85d6a6a702cc07153518e921d9a9a7c749269b19c43b35349a69230e41018bf0a6974d2c4ce8203130d4d2e0fe821514094d260fe82151a4d4d1e08d818083db07540f648f3912223ca9a2c80111d908ae10d803f04f608aa0f6c5ef03d94b760598102a5b718242eb47f98166039a3c2c7ad0f561fe23c0c7810c761e125ebc13d267d096634f825897ab4b741048bd703ee2fc2270c42309c1250696d8bd4911f25041e0889d111d4d0e1ae893b1103246c4404bef8bde153491d4bd5a6822f540fb8beea68307f41048c64a67f17bc91d533d8efe1df41bc8584a6770dbc2c2533983aa07b23eac7d5266f108c3834bcd979a0854101820f17892f3699b8bcd03ee2f9a99bc1fd0412317299ac0b301c9462e0ec81d501c946268c4918a84c7088c1318030a6672bd457981fb16114cc6238930701314c2e033930aa65f0d4c124532d884610f2995c06700724c2a455c81b100320044558470a653008c32553278d1a11c62258470a437044404a51d5a3aa1e5c3ca91c4a3ab47543cd921aa64b112c0398472a6470c3c1f053218f1a1e2c8df531f87920f6c14d531d84421a6c325531b843a06541ab809104924c66929881aa62f14b42eb5315812a213e4279313924a207243ac91310e94c463548247261f494c4764871924621c2986c5310bad4c2e225847126130254983c8ab1246206a982cb1303f62ca2981c261059d3bae7d183231dd54c060f88b348e9b192c3d7874d0bad4bfe25b86aaa5fb1a3c35652fb881e10c248cc92d0f42204e409891888b7112422d52f9909a4bde49188aaa5eb0d4c6ba4c5f843608aa5e7cc9f18be07fc5e747b78f4e1eda979c1dd162544960d0819503564492978caf503f22c02977c1f116511ed63d387b4a5db3b7c0d0818d1c9601dc78252eba5d638ac0c68e26a5d706840ca8ec4a5d31e9c1f787b6a5cf1a3c35552e586461954021822c8173098405c810281db1d8c3e140e981d2005c07652e38ebe1d6432552e187e61b2c3dd47c58f5a109430387eb0fba1a5c1fe85e70f8a1aec22345b78c0e4b82270c26105f60b5226ec4dd0b6e1382925c5df0d8a492a970c7ad0fd64b7e21287dea5bb2f5c0fe8c66a5b7085c108820517894b662f887c4888f1eac3e187c50e9219ac3254445843e01343398339047902ae22383c3088902a605580150151201603b80a89007004c4028802a4df02dc27380e6a3530bec937518ba33e462c3c991a8a3134b648c4879123494b663cd878f23214b5e21587e0a5ab19a435752d38caa08aa968c22125a120462298810a5a30dac12b47db88521f6a41ec855025e2036406883ca59f14a42c352cd8e7e129c35952cb8ae61202964c5370a92175a963c2210d2a0952962c0b9058e040a18ac31507c14b0e187837ca583046c0c247e18f5a1f82442c90311094afe228821f00b600c295ec5290bad4aee2f585d69073249441c48fd924623f295cc4f909fe15ec2eb52b79d723adc2eb52b5a56223ba959c67500b611aa453c8dd114d4ac6492884e90af1d243c148118aea129424042bf9022215a05ec1d901790aee15f82bb07c14abe281850105a94ab61108258a55704840bf52a9823605fa423c5e9108d4a9e20281eaa54b052c09e8030828f04ec0a38030a547140c7b752a184c20b520f5c5ef03d54a7e3d6860d0e0a1f7a94ec2210d42096294dc3fb088520a64898828a5230754948483b920620ea47cc91311f14a663d587c4a52f249445052958d42095a464c9371191219e4958866919f2384467529390262332945c1d525154a461fd81eca51f229c46e8854a4eb0fe493a523f8be648fa945c5f525151f6e3d687daa51b228449288eea51710240f652898eae0fbc3dc5287921e1c5a942c87b123624b2941c26105a14a0634886aaa4ff19943b3863b0d551ad6317877e8d671acc31786b4a4cb1a5c3bf493592161c6a487c935126e242240ac815121d0fc61f89264a4fb491449343ed927224a41f64d31975e07dc698526f87f210f21f6c3ed24dd49ee1d19240a4f30f5416c5277844608941f0527584c20a82939c179038d49c63d584070dba1f1a92cc7a724b149be3d385e30eae1ee2422c92b1089497e92f843090f324ac43c526d88aa115c2eb496992da25a4018526b88ce00c2934d2490e35499e3638280a4cb178c36387baa4c70c3c13083ff07c149863d383950eae10c43db925f9252225292ec401028248ea92dc30d06b949662f187b8a4af05240e65255909a494e49188589137250421888199032226a471c80111c618b2437c91110dd494615c890910db24dc436524f823600c2926c5290aa5492e38b87bb2493242c494c92b1251212649b8848a48f24fc425c8e11095491649b8934a4870f141be524187ee10f291fc1d501c2211e20281ec902f205c423523d881217d40f5c1d5028607aa91dc1d503d548e636083db0bad) (ReplayFast.packedGroup 6 0x1eee3d387ba8f9f1ea43e7489d892250e2441c89d11052236470888c91232384463480f9122203a411c8911045202e46e880a91672374459483591ba20d2416c8dd1059231648888c4917b244445e48bb923622ea43dc91b10f5222e495888a901324ac40448c192562302469c93711a521f649b887c904f249441347ff92461ffa316c8eb0c592366474862c91ab239c31645bf91b216fa469c8d30b7d223646d85be911723542df43c1911a0f02444c88b0781202644483c0802720240094807900e004a3ffc7ff0025202e4058012901f203c009535783aa4d5a9e1c06d27850d2e0e2834a8707114c1c14377891a0dda9acc21f26b108ae32d822aa64f01cc99352d98f564b628d4c42323514b7e3d692dea5a3020c9684811810a204296ac69525a94b1603f92c4908f0754423412583ae04923a9c7af0ea509b6111826c8fb31eb43ec47dd8f5a1f723efc7ad0fbd0956110825484a7088412941e783aa079a0f4c1d503d107be0ea81ee847f087c11f423d843e08f211cc21f047108ee10f823a84a3088412846c18f621b023e1c7ab0f8512062298480862f089418b4237843e08da3e3c7ab0f8d49661fa925888d7114423552d78c1a4b5a9fec69d27f94e9604193a4a58f01fc963529d810e4a72959c451256549c62f89270a88f13bc235544587aa0f3c1be54438a52160a402c1b91009510603c822105820952152c4d10bad0a7e14f83c7054950fe24888d6a87b043c977543b815e03e2a1cc04511ad4df6256807b08a61a649be84810ad6141ca1bc53f0bad50d625684530ae60e0a9e4c66d2791498e2139262a86701e49db48639122218aa18c43b075903460ee80d0a85f07c45ee542d83ba04baa10c69728414c4610e82ab0e1e4c42987d30f0d5150ae02784b927054d4e9a986a8a8530a9c07c52a986d6020c95442578442095c12a835f05754ede11093b6a84f0c6409a54178896505aa12c69f06da215a9aac5710ef9152e2a59354a847087415a824688bb112422e53ab8892194c9d54249843a09229ebc21d0d024f5a9cfc21d27860ad49cf54218fa61df2a0fc10501290966041822106f20962a0ec67f08e1506e0018094a52b088494a5419806e06a404b40ff81fe00c2a0bc55f08e54e2e10e938a91af1124329845c919b15942df88cd1236235a94ac36b2529505634093a0a827194c33d870f0d5150460898094a76f1a7c9db540f8d7a175aa06c1a1012d502e08b809491e7208c47986a8a81323cc41152d78e0a4b5aa03c7110d51501698980968afb4c6404845798afa15e2a01c7830c661ac2a00c8630c5a22444755317810a4c5a9ffc195012114d629a85d68a1b14342eb53fd88a602142c08480a6d701bc9b5400d801a03e29fdc7270d5d23de49288f6922703e4417c923105d24064898900a7f309e432c84d70d994fde0d080909207019c0c7811912054f4e42c82f4a74f06f49e9490386ae158c48193a690e3087443853f582160242483c6f310c6224448353f383e203f217bc42f05ed221e49b8887078120c60cc8830a74308749d053f18e921df29f7d3db27854e4e0d59392a7db198c35d871d0dc54fae4118891116a11be225846ea7d30d449d353e78382012c051539b80e64e6c9d353e584424a529f1d37901f14f860d980a68ab3012c05045558aaa17042ac539ba736218a9efc073274d22be39192fc8263010408c81dd026120c6036844b0abe07c42398169115e0034489883101e94f7623893db81f24ddc45753bd8d221ab2450c8a1124a01cc9de4871848e0bdc42cc87110b14f660bc877ca76312ec9d8483f924620fa9ebc35104914f562e68582a793114402a93c8a7a715dc1b78182a73b0a9c3795393a73a025a997c21d265d1b3635c86cc86d30d8c1b49392a7a3156c3c05375823205b298bc69308a612ac9ba44f388a6199c02a84a108d613cc98b8030a58f0b0496353cf8c7a18fc01853cd88960d5c9c293a7271b4e3445953cb88a6198c02a84a1279313d423544e989e613a42eb45798af2175a9e3c1ab012d4b2e229869109564b2a9e2c6850de54f0e3428470a783019c238437780ce4e621b9c37306ee0f821b3c36707c1239649288e50c594efe34984a127614ef64569326a777198c35653b9843a0194997c68b265d026e35d86e281330264000809aa76f0db412b53b58e5e1ab29d9c68d26154ec633386b0a75f11249d55313a62622829d6c03b0b154eae01d845ca7531a2498553a7843a1a3412453a58d2a4b429d1c22104ad4e861548246a73f22cc9c68246a73b208c9cdc891116a4c9a9ccc44b0d121574239539785864b1a9cac1c501514e4e149828707c14e4694b88aca71f1e043c186970b6d4e3646e88609003200444f45718c821c1a2b6c5710ada175a9a9d2f711d907960f29352a7170aac123458b8892197422e45898b12171c2c553898b4a4b3a9c3c7490ce2192a9b6c195012d22c61ab936c82d3112c2398169108622c2620c19d0abe31029c2c6890ac611ca410c8dd10414e0e0dd938180ee029a1c1c69d00f612021c0c381079a0e0a9bfc6650d614b9610d92e4a6fb01ec34c856f09014db610e936ca6f70874154824701ea4de642e9377922620c29bac57509014dce00c801502fd4dc600a8180a6df08741239319012d4db6340806f04914dae10e81190322)) (q (ReplayFast.packedGroup 6 0x2106340884d2562494c47782470d520a9c384879b060e474425cc43b246512b609888a12276210425c84ad098647c49019225008a194c41e4841826209040629123272a474405481bb22c20e040f883511a25203e22e91f08263120c054884122e604c48f886610906203c9ca91d1114244ec0228323045a213441f80c5224601ac0dd916103e20d440b34841914244ec09891f1008a1124241880f272a4744062912300d6087402680a5270601ec8b0920302320d440f8848702ce48944208669100608ec057828f21d504c6241880f272a474412088a122760314891813122e64acc277942b21d645841c0935706a2041c0ee8b1a8263228489d8483101e4e548e885432462013c021865f29924894333813125fe43aa407c483242a203c912848b0922480c8f8807b009e0292969c501245d203e90a848311421cfc40791f1090a480c34993e90d5d203e39f8483018a448c035821d114244ec027866729aa4bfc357807b00ee43ac33c920322c202bc01e844b0232157c40788b508e91cf639e92329143012c450921503824b4c901807b095a029a969c8a1242a07040259441230e4b4c054544180f20282969c8a1242a130c91280c5224601b433f848308e222d443192d300ee45849eb91d100da19fc23888b510c6091c9a082a7245e525491952d3914248542acc1c10ab1228602588a122c2229603b81b3014122860a9858f0096031489181f11142480c2c4855f114a489426094710152461c0df91d107020d4468a48a59142480c2af858f02a61624062912303e20664a5e8bec9143012c03d94ce907b228422e4837802e040a406c4852981031603a80c5101a47c402784b90149203606292d300660134025804922e644ec8758661097e04c60549395031606ec8e891610646077408c883d0459031603a9215297e44eca209225258e461ca6a91f1008a4b4c026804922e643ac33094d70152062c06291d1064608b4429883b03ba04da062c661008a112410e880522c204640378131106e203441d87ff10aa229462f80c508bd535e24184af08ba228490152d380ea029424192d2a9ab013c25d80a4a883485403a94cd23a25104a69d1f1290f013c25a80a4a88352fc89d948721d600f4a2084910ca6227496994611152013438482bf246645cc62f94d1887609bc18454bf80ea012c05280a1090606fc96991d123e212ec3cd9224a5a701d4969922525c3130405252d3a5a652fc90a81c5037647448b092e1230e0e0425f9468a5c352fc90a84bf25c1510633c86812882461aa5fd4bf240601d4a67c4a9014952fe969867f297e4bdca0b9161037252eaa66c79b2429532ea2f9458a993150ca63c797246153161608102a987050420085f32475521e03a8049290e0292a60c5032405521e03a8049090612a425a84bf240647c490a94bf290e461c16092dca97f01d444f889d22760284a5ec79b037e4742a5dc79b23a152e6023845ca96f1114a5ac79524610c7640e881b2562494c1168c5f048e09241f5831d04ba1054404887f06b952ce0329418a9631ff43fa84330fc152be34680730556514a2a0c2cd0d364ab229ac2cd27f106462a0853482cf04640c88166a82f01c4a0b54ad874210f221fc421087d4f6e03693c3055a4f6aa55c30f068152a634f825481fb15341a140fb81fa001c07d54a7855a1bcaa52c6390dbd4fce03493f2a947171c2a854a18d1e198ca4fc71d0d59527633292fc9673157c59c549b8e4e4bf2a4cc6912775525e21483e0a92b10ec3958306a92710ec184549183ba2f1aa47c8610495523603793d6a9170cec2a754898bca1542a43d2f7264d52161e18384900f201c07c5483809e5206333846aa6f30aa49bc547f8d221ac2a3ec6fb04a951ee1fd923aa8f301142c55477971e058c5d3547580920292a39c7230d5551c603c80a4a7e31a449f8546f8be607a2a36d37f0aad201e9bb8806a8d74e4423953fb80f24feaa34c3511ae9519e23586710aa51cf639e86b2899b01ec9c240bd899a02f2a32cf211e46175a009c8430025518e03b8180a8c35164329804528bf23bca2ed29708b950560359414a8b71a0412354598ca61aa2a2bc699090151560dc80a6a71b4e349ef5453a80e4c9aa28c66d08d5513e3a9864aa89b1acca25c7f3015551262f481e8a6f303e49bc8246a88f01b4a1cd3270d1a0aa4a03c8b510c6091a9fdc2c327f31a6c12a53e98cca15529e6c04508b904be097883b002532c60fb8cb0a73f198c35553878d4212029c2c69309014cf634f933ca637018c98d416980e205a29bdc06b26f54dbe032936ea4971e9c92553118d024c429aec64f280d4d5634b9354a6831a149cf4131834a04c2620c48d18814c861f9935ca4731ec491c526787e6499a97fc451288d4b8603f80a4a5a701d4050528980c2505249bc68f27f524ae38693f8924b01949d0492388a24e1a48dc07327992446225938491d701cc9f448e98f124c82473c21b25a5238610b934091bb1e9c97040ed8f5603b23e2c7c50b6d236e33392fe8f7b1e9c3de422f843608ba114c21b045108b610d822c83c707440f1445f8892117a0f9c1d303e5092e10e824a848708741214473889611ca123c21d048d091610e82448f971ea43e547d18f521f423e6c7a90f990fc63d383f0918f1e9c94447b98f4e1ee223ac44b08e9) (ReplayFast.packedGroup 6 0x1cfca8f922f002642cc96391232a42025c40d92f7278604baa90c4830d65547e00990b300ca01848c392c7224554764558096aa371cfc00990b32a0254660d69214aa2f004c859803910c2208404b809126fa5456a8a9202a6fb004c859937d091201548f85515802642cc281810b2245544e03e8102aa23199c25b86b0aa1f1a4c250937eaa1b004c8598033007208ec8b9550b8cce47c2a84c2b52a0f025498c8246aa0b0c641d35503a9e6025aa80c4bd0d6553fe0098111216553f62819122a9f71a4ca7cc4ab0d6153de00990b3031e06a48b09317242953d6489881aa9e7517440e54ed8d2a1ac2a74c48329c31cfc3595437832a45829f9c6a104a94df600990b309061224a5b5353a6ee4fca2bfc28f29ad095e14b828f04764d843178631065e095c15d801f04a609b41b283e0852f0cd414b453f897e02a2009c57f097e15fc009939523a1004e2bf94e90afe408480e92250f2e48c4919854323e212fc30e93532406121c009807100da458489181bb0b6214fc27e882ca6a753b48c38079244a15fc25f87972462408480e93870ad615bc27c9436a5a74d4c2384013a9da461c03c9225246615fc30e84bf0f2e48c42a191f129c2004c8d6937d27ce44ec02294610e124b4c293920327231354238939108b553c622d94efa51a1aa2a76d2250afe1e5c918854323e2004c8d694ed00be01ec03a92032246121ca1c54eda44a15fc3cb92310a8647c4a708013235a53b487594ef2406121c0399311245e1414a1c9122a9df004c8d6937d0a06448ca6fc06b29bd53b62bf94eb897e51d29bec57f20424074a7592250f2e19ec33f9231245e4df490154eb8afe53a626186b30e7648caa73c03f04ea317aa72c045064608b2a71c06f06a20922a70c57f0ca619448f885432461537e057810926f15376339823ca9b718bc11d54d982924932a2ac07728a9535e334823aa96b52d490a483d8cba011441e54d5a5624b8647786a8a5b74a548e8482d8a524b6a312c0af04ea00fc034821b023207740678825105a1ffc42a862518bd4b36a179122963722a415f822c901b011c330945c8aff485400991ad0afe480c4069173163600cc027804923e243ac242827529792c6e90a92cd0afe480c4068b1b244a45cc03b8013235a4b842418485014647c40d9866722764bfc875829f26ae534e13a94c9822a52ee0ee8b14a5c34854966880d163648948b992e10cc25322970cb1b244a45cc03b94bb23e2011ca5c88a9057e08b405081b303724b82a64d1f1297701dca6a52e1a3a20c8c89d4b1ba2e62c6c00991ad0066013c02491f121d609d4a67480da59a4854026880d244a2c6e3cd8b1b23a1203602692cd00ee4b822bfd2cd00ee485400991ad297600cc027804d009247c48b990eb04ea5324a679225270a15ec2bf82750cc2408480e94bd18be20344288855224621d445384f90a02042422f85d7245e135415685e505ea1c2429354cf892252f2a64c483297952ee96684a929294b4e38792d2a92b01dc0524297852e08da966d495259952de8f8866725fd4b368b092cd22455256a4a90eb0092458490a8075014a120ca5b918700de12a4901855f0d1a11cc45a886325ba0a9c12354b780ea52548758049014202cc11094b72406114c35093e500620954213831306fe06fc092c52d024952de03a8535245e52548758049014a120c0599161242a004c810901d00e2157c3428473115a22cc94b88f1296e489425d93fb0d2a47c48b982550cc2011c22d82c709aa039c99a8405053952de9178075002646b4387945929a551ce3479472a92b4854a4a9123296e52eaa5fc853107604d2a5ec66118be4a3c22e54bb80ea02fc00991ad014a013c02691f122e60a7c13a880d022a2d8aa5bd4b70952480aa5bd21522c252dc236855f0b122d42a5bc013022a46b2a4ad2cd22c14fee34a866927d34e8c12a823d24c608ea966c013287a46b2450c675047904c657d8b0105ba2be2062c3f9087a0f3c15040138262461c03c8013290e47c4062921509221214912812fa59a480a062c0c52246004c2418131230e01e4052804921d602bc02691730436521c8f884490152062c01988a122764e540dd91d122c20c8c0ee8069023204ba980c1f1166d344e9f991608027344c87580c52246004c90a84bf015206ec8b081072601004e098918700f2521c8f888a12276344c875803d018a448c9fd922f0026480c9e188ad252e50fc22e92250c9a1a54260873f0d5d344e06291230262461c9fd922f0026480c9e188ad252e01e4450913b0092029426084bf096a489490a889d23e11cae33a823a802704c48c38079002643ac256c049299d004e098918727ca0d3403c88a12276031489180af007a12a49c380a50152156c027804d031605e48f8917322c2112410d80690232004c0b641318e564894260813082d30a3c11d413182d201dc09880c52246029402490eb020e2d320b4c72b244a12b48b08169240601ec34984af090218249674169914244ec25692150326046409880c522461a342af81f102d12c6e03b81b901411cae25692150e5652ea420d0eb2276079c08392f28e57031489188a1227604c4256872b22e652dc90a472b8d02485403580430caa210497288e723a209bc58d88ed24a6091c15382b5060648bc395923296371aa438484b90611))) (q (q (ReplayFast.packedGroup 6 0x4bc87580350006235c912532b8006489433a805b0f361e548e8923125b70ce411e456f903620bc97b9253002642cc031853d025e43ac91788f322464f0c05781052a12480c8c3856f0d4250a412a48f390364bdc29e922f0006489433d85030deb11c4901462391e6025229ec6230a7a4582311c12f21d6000c91280132166123c9018497242a53fc91788110d42140c8c3912300ca0ad405793e30ded14f609790eb002642cca7f803500c64ffc00990b30006489424a91f1092e485424792032042407440d92530ade188c29e86ed89f20b1a2b7c003244a48bc04380810add188e00990b3000648942479203090648bc9c385030adf461c37b9122858f15bc2b585d6825f000c9128013216604bc241848f092e1254901921523e213bc28692b30c9a18bc33891730a8a2044918803922764584194818f02320796a5f822c825f004c859812f24061bb4031806522c2461c94a812f2406004c85986ed00ca461c35080612246018c8b0805f0006489431191730caa1bd4917867b204240748e892db235a1c3c9f282550d52109c1b882c711de0f8495888e725ca09bc89d805103c94b6e00990b30dda018489180b300ca461c02f94c48ddb1bb400192250c4645cc32a86f5025e480c917867b002642cc04b881d10424a5c95888f111ce08b4354826f0e121c3c8d692332926474419180fb0f3644ec91892150a9a129430e91f10a4e344e26a845a922748bc00192250cf6516c12482a7071a2096182843b23a11bb600192250c4645cc32a86f5245e19ec0c588250dda207441092b111e208b435483190e1e0e5c8d6923328624742412c12f2406004c859806300ca45848c381ab25b51bb637a80132166025409795148c471bd40979203002642cc02988252276244c89180610c46025ca0c8095031e48540869161235a204414794da8c47244c891922f0006489433d881b10421bb447e88f1235a1c3c3548623294d2ace2a69230904b20948918913825e5302412c0530dea244c41291ac9227004c8598061245e000c912867b0e1e0ab40868095103e208443a88f105ea5164354826f23e219449ac833f2461209600990b300c21bd4376873d82160252376c013216601840298003244a48bc40d92530dda461c37bc2b528b51bd60979203002642cc01c803b22e647c433a850c85170a2c1f0450d893a189a097c0132166019c9178003244a19ec097803300aa014c02891f122e644ec32992d3002642cc033850d10425032286c003244a48bc919870f235a1c24329885529ca239ca6891d0825f004c859922f0006489433d850d224604bc085930a8ddb000c9129021203a0a3c11d82570ce6531c8e8450da45e004c85980670006489433d84710166004c8598067116a208c0978095012e045c0d581950342085410b81ad235a47448b0913b242a01f408d92330c3a10ec5578ab3006104be0019225002642cc01c803b006e45cc8f8913b0cea189c258854d2969000e00990b3025e46b408b800289e7199c25986268007000c09791ad245e004c8599021203a13cc90180670a1a120c9be848d091243ac90a91f10dea207440d92b124a60bdc8c3869500fe1bb48b994e70cbe4dfc91846f58a8a44ec00990b321d600d49fb450da45e13cc901812f235a1434a5791868a1b14348f8922f09e6480c34280132166000c810901d00fe1bb499591728ddb016c9fd462780aa4bfa286d22f09e6480c34280132166142601d930a89ff23142df44f38a06000a190c5090a190bde343938a800704bc8d6922f002642cc89182ad021a000c8e8832124a620bc17b9187274a344a190c00323a20c8400990b3025e46b40868061245e206c4128095012213fc87580af09e644eca7b818f2406458434293a526f2461a279c4ff21d6120c00990b30c4e47c4244849309e6480a313c3210cce016418d846b22e6135413a80d289ff120c9be920329ee44ec02894b726fa480c00990b3092613ce90a9317286d0c8600990b3006600e401b917322760c6e33480ad866e08f2001c013216604bc8d6810d245e547c87580ad0066000c01c803b006e45cc8f8913b0cd2151490a81b10636206c04c848325fd0c6e00990b3021a0ab40308912815b547c8758013216604bc8d6810d245e0ab4030951b103a206c958925325ee23f417b91870d2a0c6c90184a7015a189c38492d522e602c407d923086374df49e142f78d0e249207dc3250e7902c633286aa815b04bc8d6922f203e406c156801321660434a8f80612a36207440d881f10ea20bc07d80f901620bdc38484a7015a494c95890eb20424074300841f0dda1f349d08939230e088404392d522e613fc27c84f323e21984116832106362022313c6f50c4e1bdaa8fc013216604bc8d6810d245e0ab40308035015e53d4a8dc0132166025404881b10336069c90a916122764c5c2a29203091247c2a8bc66108b554263438035020a542239ec65f045904be39e94e9002642cc09790eb094e480c088922f0d0a004c859812f21d653f601a930a8997132c36052c7861e0dfa2bfd4fd240504be00990b3025e00cc01c857f22e504bea8d873f2a3e48bc00990b3025e461c34392c71036025c241937d24061a4c28186af224619a415a91732a2e091a963d22f0d0e547c92992f7048e0ad4891850324064df4238412faa36) (ReplayFast.packedGroup 6 0x4bc8c388f3012a1a042b792030006207494b9161010a15d4a2b849f11ad095e0979187002642cc01b912300c2000c086941510c220840488095031e06a42479161242a480c34c8810801b004c8598037025e461c891806100061a3c00694f724061a3412b91ad021a4e844308821012a12248f884a18e4a4d9212bc013216600340d4921500061c9ca80400d802642cc01b912300c200340488097021a53a48d6400d9036494c40e9297025e461c00990b3001a45cc001868f006e448c0308257235a04349d082c90c421a3491892032a1e4dfc8f8833d8906117212bc0030e4e54840018727103a4a5c00990b3006e095c3268667101d00360018669001a526c8d6431b8026042c859400d8cd2000c3478013216600dc097918722460184086800d29ee480c34689250d622184241882101290036891812f230e0aa400990b3021a19a401b80610122207440d9253105e4e84314800d1072004c8598037025e461c10e912300c2200c05790eb00a6509c11e42c98cbe0ca4048884f045909b602b831a825f0b24912812f23a24e948b08013216606541649225025e47449d2916109424b32097c013216606ac1649225002642cc09791ad106245cc01c912300c20434a8d881d256203ec9188665252e09b4001869b067a0c8c89d86ab090615348f889138cc252e2418c2c9244a09b41b8800289430b24912826d094247c433382568943062c164922504da004c8599123025e46b40868061000600ec41892310cba12848e8837122e6024440e9297256208b4194913b03864854249858a8943004c859803b0006546c40e92b101f61282418c2c9244a09b4a4e80028e7b120c35546f58926117219ec013216600e408680610122207495880fb2462199440d92f7045a188433091f10d56004c8598061067912868b983718cd24bf219ec4a109061bd2164c0132166448c09791ad021a23cc164818b0132207494b8371067a1cf446b42cb859653948b9473d867a000c34d8255054e23cc00990b3021a062c04c881d2562408480e873d22e61954116835f21d620c433892310f2e0ca43ca91d12276070c90a483180aa23cc001869b0a1a4bfc90184b10cfe48543cd883123a24b448b0473d8cea016c9f4433d80061a6c00990b3204240740198039007645cc8f886752a1a0cf411e437191e6004c859812f235a448c08682c90316026440d92f700c2021ca0e9202867b095493193a28597193448942c9802642cc09780030d360b2489d873d25a247440d380132166448c8d6810d15ed0b264798013216604bc8d69123021a000c34d80612042407439e808304aa4e8c16582c906d60dc41f091d1067a45cc01c8655012a207494b92b1297203ec55991f0867b015c19e8237080a1ba2489c675101d23ce00990b3091e0d94901482580ae19cc19f823c8e7b458400990b322460654a1747238ca653ca318c8cb0ac915fe086930a8adf00dc98543658a02000a1afc65529cd0cbea79809484db448c09791ad000609b4912872324650a5e13a8b4284db004c859810d00061a6c136947d002642cc03080870106480c8b0848f0cfe066c998426d802642cc384810d00061a6c0309021203a4744136825327ca4e8c16582c92406008400a828b22e60a5c1f0832f062e18cc11e426da3a2004c8598709021a000c37d826c866b21d417a4297802642cc030828b22e60a5c19a90ea851719fc247828a84db0d7c1b280030d36004c859806104aa007c00a80872406123c33f826d22e60a2e01c86550c4509b6810901d04da0cd4875829705150cd633f80132166123ca7e426d846e08ec19a863104da0f8212bd2fd000504be00182c30d36448c0979225272e1c9c0438253240615bc12b881d25624bf40018727002642cc32686310cd21994383917324621834214803918be08b419287dd04de20922b7c0132166120c244950b0d5d04be0019123002642cc0978257091e15b6280920284af004c8598061265643ac12b917300721cf212bc00305861a6c00990b320424074147805304aa08ec12b80830cea47448b091f1033614f601d8096825f004c859912300c2004c859881b25ee000c161869b04aa021c901848f2839000e00990b3245e000c912812f21d614f42b791610ada45cca0f91ad26da244c8c3857f22464cac9ff881b23a24bdc94a940c8aff15fc479938a8aff004c859806100ce15fa9b6c56f22c214f409790eb002642cc478882127c6004c859812f21d614f4478882126d9507e32a867b0e1e5354a734913802642cc91780650a7a04bc8758003244a15b48b98655006a19ec354870924664e2c40e881b2562494c473822d04de244a9ffc003244a15bc8b0853d025e43ac917801321664cac40d92f72786480c3cd86a110224852995c03500c2507a2b6c53d002642cc09790eb006a000c91293ff103a4a5c2b688d791ae47c22b6c003244a4cac90a92330c3a15bc8b09021203a12c495984eb09c6150c2b692310f2e16c40de91d0a6574cac9ff540da786480a9ffc56f22c214f409790eb002642cc9c593e380ca0444033918701324f8c90153fb8aea127c9c353e38d42004c85988112a314e2e29e8013216604bc875936d806a486a2b7c53d002642cc09790eb006a018c2b7936ca6fb150c90a532ba6fa4cac8f8537d903a4a5c29e80132166)) (q (ReplayFast.packedGroup 6 0xfec99f542f8dde1f2aa14c30d071a0caa17fc42305fe110aa13c46d0a21503612e82e1050150162f687c2a7ff1b2c2ef87bca7eb102494c48dd8bbe23729f4c3e705d6499c1dd9260a7c710c49ebc3b906594bfe2fe92fe97d3104c3e645bb884252b2198c33119a10ec61d887170b762fa44854cb1861a0e3465853158bf2448a368c5e7080e181c3f1842925321f743ef86d1262932462038c90a7471bbc3e75397911a24c29c5d25f0f714df62f38cb2a6db180489153599122136209cc5e902714cc630387e30c3d04e6423923b00a2035c09c8030a60f070c30f4cb187de32c2648c5e7260d30ce338846a96eb17a491d4b358ede1f348e8879e86632dd41988b3518662e640fb9330966b07e459a8203254e2c7a5e7cbcf19320e7c6485331a54e327a98ac697088d4c1e3f68362a5ff1db43e652cd924e231a42bc5b7084a181c3ee869710ad32c6196887b125a1ee2639c1eb175331cc6588ba8a50f4a2c2fa82952531461e1fc82fb230d4a16294858498e707ec6394b7596ea498e5a681f718e5493e30185a70c3d49060a4834496eb2dd41fc81eaa46b01fc01852338dde0ec268fc5a708fa05dc2c446418c6619025d7c6050c3d2dd61988bfc86c71b5494c43598ede0d72198c18b1a3e08040fa81ff03fa2c7c5d48b9903aa48fc2f488470c0a2e9491d835905b60a54143830105f62eac5ba9233175e1eb421287eb0fba0f84220836306620eaa919c41b0bd21804377923325322eb436283b1a50e1f3a1acc1fd03ea2c7c1008ba9108e035c0c58d1f0bd248ec02881ff173218149128baf0a3a2eac1ac86eb0dde2dd4270810117ae25a21acd225175e180420f85e9247648fc5d292330c3e110c055842308420e1c5ba8b8f02aa0d645d685470f850d66300841f0bbe1b143e78939127624f449f89291102205442587bb0e2e07cc1d882a906b148ce2f487f10f9e2eb449c85df1252231c90a8b8097d3230426f4b35966a080c0ff8b02966b2fa410a8b349a3f0fe42028bcf979e347c10581f917d1347e61981f51a3d48c6942832ca45f24e449488c6a44b10943f58442a42b053491d52038ede48d2662c6cb198947c693e87b8a3a3204c49d51ada4fa448a8c3c423088545ce09391618bd251ea89dc7750f99448e20c876f0f9943ae30185a10c3d42ce409892ca043233c49f4891912224c280fc92d2037204c3d24c0598f630140fa8cd69567445c0f8915491e724bc46284de91af0a6c13286de91130164a2848418cd61d9c320c6410dbd20e6210839d248120c602b8236901f17a4948472788420e8422046f580ca123434680970d634c1c239456f8cc2539a266c04d047512be25784cc8adb018408680908a6b069ca72884f013112e603e924e893f1a341234371a9ce044c98a411d823a0c5a1b2c03902264c541af400d82220262001c0030a0a00321a7c6070fb90c6e01d81b1280a162a159c03728324c4ca1f412f8cea12c4313401380fe14d2006c49f002642cc159912300c204bc8f8803b012a207494b858b2462117409791f1001a198441291728567000c00990b3025e47c4244856c825f00340978545242904be09790eb056613cc91242b3801a1e54559412fa246004c8598105006a003409791870a8a48541b292030d1a0abe246930a84af1c943574135806e1bd2006c0132166448c085913b04ae04d400990b3001a47440d3812f230e00dc10e912300c2024440d82af21d602bc1599173059647c422487ff02324584001831b06e2489218dc013216600dc34084950d624c2c90142cb8cea016c11d42b3903a4ac400990b3006e000c19192e5045a4894330868f26ca47c2157c81d2562004c8598037055e45cc19192e5045a489433084f323e10abe40e8839002642cc0d3803700a60abc8f884ef26b203a418c81db026d0abe40e92b1252e004c85980370452193433482cb092a4892114c0530475078621a83e0826b04d489d8013216600348e881a7006e448c030826f07f215bc8d6831b01222074958822922e60a3c420413583c2188489d8013216600348e881a7025e461c01b82570ade46b4157813526dd08a61918228855f44ec12b81e10c9a000c24182af25ce4892157c0132166194c328849723e24df491841e1a276004c859800d23a2069c01b912300c24fd4097918709724894340856f235a44ec12b8013216600348e880372246018400186eb2036407c40e881b1042209c958925311e24b94a2d93d7049245cc15382af056645841a7830504de0a3c87580af020a033c0f08889102a1ac4901848f0e2e1aa2358c0030d322044a6644b98ade46b489d8257002642cc00691d1006e448c358881b24a60c1c15384b88d63004c85980610216546a25cc12f230e004c859912300c2000c25c82468adf44ec00990b3001a47440d3812f230e00dc891806100060434048881b24a64e8425cc68d0ad9095e001872d0e4a46b412b9224826b0a9c183400d802642cc89d800d244a095c8d6812f230e04d490a84972966448c030881b24a6516c15380030e5a0c1c006922504ae12e48d6449f8636448a09ac0132166448c085800d244a095c8d6812f230e1a0400990b3006e448c03088f3012a207440d883924a609241a6849f0232063c919843b2a0a004c85980370269127e891800d244a004c859803700c2) (q (ReplayFast.packedGroup 6 0x764534822b10a223e443a892b289252de0818ea4a8930ab408482f494d3013c52f8f1e94bb53dc52e4a63809e298a52ece8b0baa07542e28c6d14ba3b9c02c8a6389ee297c7de4a5d83ba3a2a22fc4d708bd256e45783c907b60a842ea81d703aa17140ec92bf00ae13dc4ad8fbd1d163b9c26b827903ba32124adc5c50baa07640eb92bf09ee22bc02683c907b60a8435c870d14ba387c4ad8e6f04aa19e434a94491d05297613c8a5d14bf135c6aa4a5d84f238fc0898b4294ab0aac6a649c58ae60dfa4adc2ab0d0e0194483c907048d22be1e483db0542298c45783c907b60a840eb83d103b252dca8d94f714be29541688221006254144ad8e8b0e1a29a452e8e830e763a524adc1d5138a03244ad55059d0e54147964a55a9ee2954a8c85d503ae172c0ec9523044200c42298510aa4b0ab40818e62a9ef5494a7b8e86aa3752dc45783c907b60a842ea81d707a217140ec84f708a200c411082d12a32548c52a95252a363a1aa92c27504f23cb2a91d523055a0aa47ac55238baa172c2e285d11d3e547e15592b6aa33076408154b7915e0f241ed82a10baa075c1e885c503b23dec7398f7f1e2e546413d84f708a200c411082d11e7e295415a93a182063a8a457c3c907b60a842ea81d70b8a07644578f7b1ce64e8478b827b2a3252dc27b55199e2e09ec0eb81d914be135ca5b8f6aa7430f241ed82a114c522be1e483db0542298c1e883c907b60a844578505059e4e842ea81d70b8a0764a8d82792a322954018845109ee297c26b8f4505523a92a8dce6f1cc639ac154827714a954669d0827907920f6c1508a2294c7075c0ec8a62a96f1144511803094c708ec10f86350061297e0eb81d914be298c01853a187920f6c15081d703b23a1c9d08031043e3cb413a8a22a7430f241ed82a1115e3d54743845108a63ee47ea80410d1a01cca5b8f2d04ea198462f884d24a64e842828eb4915f075c0ec8221006218d44578e872a0a08ec796550d8cfe4c2aa82c275144922be2e285d508a213dc229950504ee196c531950d1cee39ec02388af1d061c4433f84872a2b535447348af8b8a175422884f704ee298ca868635115e3a52a86c63508a2135ca868fb5115e3f22a86c27708a21c4453487291f91541631a84512a1a09e453184d704763c7a52ec3c907b60a847438e731d162974a82550d847639aaa82ce8b1d0e193c1e483db054239cc0eb83d103b239bc16882ab14aa09dc735821f257e00c473b84531cf601cc243931094ab075c0ec8a5514a200c252ec70903ae0764110803108a239dca5f8a5d29ef09dc73554bf83b2075c33d8221289200c4a5bc635047551260ec81d7257e39dc02680571c3e399424a9460a7eb140c73d4a5d88a639ec243851b14b903b62f6840301d934c610c8d30a72f0ce411c53218cda19ac2a748819102225a3b0c22304420b3a19fd28b00a22ea211fc33f047d1d6e3ad87610c950a0e06e81ee84ff0a0c1d9827e975716945d553079a62498e58e81fb166534c6108820518b9026e390809a830f061ca5b4bcf8f4e2f3a1f8c4090f85061e1f88cd1030e34c26c7c5f527e92ea62fa8ba89a6336041038d8e9a3f10a464fc60d0fb90b5e1f382dd193d08fe339823e828317d40a042d385ae0f3c1694cb5817e32ce0a19356993f09741404b998a3a1fda0c3ccd107e2061c5cc4bcfa72e1eea5d5c1430aa1061e2d681870bd2050c0e681c903d20124a4a418787e233440c38b99066317a492e414182822ea20c3c3f119a20cc40c34ba9881248ea198d23d1731061e1f88d81030e33441018baa830f0cc40c38cd1040610440fc8cb5069a0e1c1f88c9f1a3e2f3c6418ba91965347e6c98c9f030e10c444a89291aa617a40c386c70f761edc0a185ad0bbe1d540f4855509de2e9265ac3f1074d32be05f81272891327e1758d5297531b1c9304b999732327c1018b1e973307dc0fc8b9887e33344a5b83f117523642656c4250fd653925d4c51d175132663b79236974f179ca5f4b8f84ba0b7c99043f1a96e33445d494b719a20fc4983926290af1fac1fe85e70f864cc45d685a710ad0fc6a5b83f11a6253a465a43f1a96e53a466894b7066253dc5c78c9907e61b1c1d08601083e0fc40fb8cad124e49145d387cc995b1eec2ef8cac974f1da43b68d1f195d0fc66688601083e2c7c1f88927248a1f343b4876d174e347e2d381791a3e072c9bec1c9235b012c0524c99aa0a2eb61fe87f10e4d2e3e66894b7175a2e3c0fb94e919312eb66688601066252dca7b8bad26fa46b41f8537d86623344a5b94f70d8e0fcc6688601296e448c49c89290f76177ca748cad8a2a32b25d6ccd12a1a179c9be81f71759543666894b72a0a1fc4a5b950b8c0a16b430f5505975a07dca748cb2a6fb17a49be54ff87fa4a62a7bcb6303ee320ca74c3fb03d54c1e2f483fb247610943f58607260e1102a72c3f707461102a6dc7570f4153469fe938706f953368ad81f122411f3e20f86010f9d31ce303861e975331cc1fd8ba8a98f10943f28440a98319bc11d54bf8fe24a62a5bccd117fa07f45a645718c7615c2a5ac5df0f7552b619d8766a94f1ea43b7830d111e1f32a4ec24d0755526e2a38bae823b1d3c08e547d8eda246648c9258a87f1e848e887cca48f1f4492381f2975714745d554378fe643ae2f290eaa863) (ReplayFast.packedGroup 6 0x12c02681d50cfa2d8c64180c91b7919f67718f2d07920f5c24284871fda3ffc1a58f9b06820c8c6a746258a02117c457808d1c9e013479694f707920f6c15088f71f723a1c809856f10a221d43128fff0e1e51249fb462588be22bc0468e4f009a3cb41e483db054223dc743804b1dc617142e884af0a063ad42a885751e120454312408d88be0f241ed82a1115e23dc7dc8e870066044c0468f2d00ae37047ff867d120a1254a86467d88be0f241ed82a1115e23dc7dc80331d0e023479680571b823ffc24a8ee302263ad4030932b0566206c4108fed24a623c4a0a8f552826404c33e850126163f5233ec67d0cfe40747ea8573094a4e1a6e0cee31f72044c6e0848909263f547f686930a02140c40890131d6a3c2405782ad00c253d49fa4dc19f72023479686691dc6370440d92f71e363f549938f550d2a1ab439d90229e3719a434994f914d137060898f1b27ea02547f68f0900ce4c5c7ea408d822615bc42a8821011a3f540338489012902366e0856f10aa2084426882f011a4cac9fbc5031d690236089808d0a02140c8098eb5015e0ab407c4dc18ade2154410800d0ada12246e048f79d0e00cc02d804f00b253dc7968e4f1dc6044c23288f71e363fb49fa8f0927ee3ffc473884d24a652ec0068091091e01947ea93fb1ea952ee0eb818b034e4dcc0c08f9b069a15d41b58fd527be3d529fbc03327ea3c2498b8fd500ce4fda9fac063031e024278dc1a9001a15b42468dc19d6a24162818fd491ef3a1c40e92b118be0d7c32f8fff202e150c7f688f72a1e3f5247bc48d1aa5117e4578dc108be17442e288db809e012c2a8445f9b8222bc22f88db11ee391c2808e431e36135c52e8e3f0cb608ac95888ef120a392c388867f09161aa278dc8db08be22bc1e483db054223dc6e08f1b0a02390c723827900664fd452e822b10a220a4a5b85051c4552de057810901a54fd62ea85c508b2121427b8dbc9e3722bc22f88db11ee17542e293f508b2135c27b8f1aa7eb120c52e8e3f0cb612cc24e8e4b1c861c4433f94d504553c6e457845f11b60f241ed82a111ee09e42828e2302122d926e0c8db07920f6c15088af08be23dc13c85d50b8a3c6c22c84d709ee33940ea8c8507920f440fd81f91b8236d430e84429e370f241ed82a1115e117c46d8f1b11ee09e40ea8e3f00b2532471353c5a4aa08aa78dc8f704f20754027804b1e363b4c0ee8c6c9e3717142ea804f09ee3c6a47bc0331c3e013c026804b1cee53dc73588f71d061a3c47d8a6909864dfa534c5c50ba2154247bc6590e22239c95888ef0a0239ec243867f0d51236e22f88f711b6140473d48db91ee117c45780330a0a398c08686231d061a3c5348489091a39dc73f872511b529a6019810d0c463a0c0338095103a4a5c95893c51cd6196c53453c58066075c0ec92bf00ae39dc7328659026a162c73f94bb1d1d29a6a7b8c5f1cd5188e03387110c9e123c33f862292b72154410800c920b1a3c25048fb8b8a17442ab48f7822609e41e483db05422d0a43bc8fb114e116a3a2c74511c5117e4ad88af006621dc22f8a5d04ee196c62f884d11fa23dc729804f1f7923de15383db07a21ae438686f30d0a23dc02792af1f5923de1ed83d1255e390a22fc3c907b60a8415388f707a20b5422f89050d721c345348e1f125623d495788fd278a390a534c04d022a39aa482ce53009a3cc222fc659006609dc62f884d10a2215447e88f9114e241422f8e8a920b1ae438686f312561a149fa48f78066241438688f71c3e013c0268e7729ee39ac32c82f518be298e958887291ef1c3413c82f510e623dc958892b0456297652e805b009e38ba52ece3f009a3c7a482c5d50b8a3a2c729827914c521de1ed83d112b60b4416a82a7115e00cc43b94f714ba196c62f884d10a223f443a890505ea1c24388870d20063a2c34a85031fb2019c1b8848d09123fc446d8fbc920b0f6c1e882a702263a2c95786b90e1a1bcc3428e7a90ef0f6c1e8895b05a20b5415388af07920a842ea81d70b8a076495f84f710ee044c7459505255e1ae43868e7b0d0a019c37984711166241243bc05703b2075c95f82a7006629a4a5b870d297e541413c82f510e621dc47b882112560244769818b031e069c77d8f8f2a370dac9b955059cee12249fa54bf8e1a07640eb92bf012a207440f929710ea0bd413c8e771cca196409a858b1cfe3a3ca5f8e830d2a52ee25e937ea96f3a2c7de8f1b84f2297a534c1d903ae4afc03393f514d2140c7ec4a698e1a09e417a887311ee24ac2818fac94bb00cc2ea85cb0b8a1744a7b8e6b1e62044c38682f510e621dc47b882112563c7c02c8ec714ba0244033850328c929760eb818b034e063c78d8eef06d605fa4adc95b14d22974a828e2f02260f241ed82a129ee2d0aa04d40901292976a828a6907920f6c15088af12b6297438694f703b208ac4288875289252dc0818e22a96f54141e483db054222bc4ad8a5d29ee1c34115885111f221d4a24892b03b252dc08994f7115e01640ec810307920f6c15081d529763a62a82c3c907b60a84457895b14ba53dc1e483db05420764a928d4c94d30f241ed82a1115e256c52e94f714d239ac32d870d0066075462f885110ea546473182ad18fa33740fb82f494d317142ea88af009e13dc1e483db0542256c52e870d29ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1743c787950b1e00ec35893ab113e4a5c92992f711de504c481945913be118c39180670c4a166404b47238e463f724efc065048e0b9c04a490380ba1ac49d5929711de504c3c784590b1e17142e8867f0d02153c23187238b9617447ec8fe11fca3d243e9874926791ac601d87228c4b019c23944638a02140c745932b1d6d0afe2808e4281a31aec98e405d81a23ddc02e82bf0f363d9215fc05d01a23ddc739800703ae07540ec8463057e240c3128f870d623bd46208e1b037e3b340ee8f8b0062114c4ef855f1edd3e2e0ea89be9c37001c0688f7700ba0afc48181871ce6163c0eb81d91c6e044462189550061310e22884530989310673980d11eee118c003805d057e240c3128f870d62163c2e585d10b0a11dc0c346b18316075c0dc836f1c6e062401a81110ab616047b7867f00ce1ac404946258f1e3dda15fc46300ba03447bb8007057e3cfc9db8624960f11940c342bf9aa600cc0c583871c3639cc0e78681057e3bd40dc81b51c6e3b3424b8065001a0acc7b5805b0f1e0c7478b446380ba03447bb81d708c605fc1b7862488c701742318b070b1e17142e8855103ae07542e285d129160542583cef501a23ddc02e846303ae07642288031131a064c766854d0f2a3e0a481c483092220067b587458cda36f2231cef500ba03447bb8e73000e118c79f82bf857e125c2488e37009e3daa15fc6811aa6163c73983db079217142e8878f1f0e0afc35487090f2a3e0c7c5866b0e921efc3b3814f0672154414d84670dc90afe47788f1252e208415f8e37033a0032231cf7708c650cc312c78f1f0d118e2318f6f1dea163c1ed85cb07a2174471b819d276e3e1c2c38561255e1d14583446380663bd42c78f7703aa172c2e8846d0cfe122c2af941700e2161445688b5252e208c15f8e37033a31045e98093098a118c0648c42857f013c0258f6b113a3b3202ec0d11eee20046a9805d00663dcc739800707b60f242e282bf247238dc24a848f1ed63dbc02d805909da0a6c78b8ecd0a86240c11688551042189431c86e70dc61cd43e1523983aa013c0258f6b1d9a121c0ee92a31d46041c58946f583ae15d40c042bf9ee63c6c0688f771002354c0198f731ce638dc15f86f52435354e32986551ed6016c78b46f5903a4ac494b803308ba3dac02d8d531e2d0afe0eb806700ca018c7b78f3f1dea15d40c4837906d63e1c3c88f6480bb2004019801b003a03447bb8e73000e0764326866d0cde19ac7b58f171f0648e471b805d092a051c22e88a910460afc07d8f650222025403280630de948e62e285d10096155a400c1d903ae3dcc91c803108a63dbc0688f77000e37047b584871e3638dc033867f0ca639cc020880108b948e673983db0792087c14d81d51446213c4df4f1b897e061a6e0c66d096236f6276846a9aa708b4481c5450a863b341948f8281a303442618903000d320e0338a5f8362025a482c7310d5d22be1a693de909f031c4aa44c383ae07649e740d1800e198c73983db07920f4401980d11ed6130c71b884f1ee6124c39888af120618e434786950d261a443718f3f05a23dbc7c3829b00ca1d141bb8057116a3b3441181a90125240e39893ba915f1cc433188af11ef144c35748af87b60f4434786950d263dfc79f82d11ede01943a295191d4602bc15a93ee8183198c06086ac909f12dc00344c381a2001c4278f7309861cc4359484f809617142e8858f0aa11bd677a92a91e7d12de398950088bf198c39884bd0d550346003866300b6013c02c845f096e03447668e370cf21a5434986911e7e3dbc7c3806512063bd4250855b0dea06f49b9834d27be218445984748e8b076408293a08deb3e1c79f8ecd1e2e0f241e883d71eca0d041be83230cfb0d4c6b644a183ae0f441eb8181031206f41be445f80b23b340278e3700663dcc0d4845f0d2a1a4c3488f3f1ede3e1c2ae86f488bf1cc49b240d18d5e03063978f8a811b199c25b94ec800f0f241ed82a1115e02347bd8e73000e3dac068805b00b23b34027803309423ddc78b822b10aa208413d821b1c6e0754258867d0c4a3dbc2258067091e117c04a8c830252030440546259022189233ecf771e2e08ac426925304f638dc2e583d10cf219f42478f6f0a021a8434e8f3f1f0e1f8403282490ede357233ecf1704f6354a250c05b1e2e3dec739822b10aa2084426925300b23b340278e370066006c00e867d09423dbc34a869100ce3cfc7c393df12064cbc1a68ef51eca06f49b944a18cce3c5c7bd822b10aa2084426865b04363b3433e8f6f0942112c7bd85d50b9617142e892391efe192c35c86850e8919f698b86258a063bd4751810527e9034602c8ecd009e38dc02d8f1700663dcc0d480d1091a3dbc2818ea300c20414115884f0121034602d8f1704f6034222fc95b045503462328d52800f02347398f7b115e0f241ed82a10b8a174422c865909ae117c13d8f1700ae154402b84590b8a174400382390ce6155a003c04d1c6e08d4003849509123ddca7d8f6e800f015c766804d1c6e00cc22d88a3115220a441186250222024c00380d08c4b015c766804d034238da22fc5c50baa116427b808d1ce63dec1e483db0542297a046c8af00660f241ed82a10baa171422f8e8711ee13dc7dc808d1c9e0134a7b8f2d0c4a19f426084bf1ffe533c7f6467d9faa) (ReplayFast.packedGroup 6 0x1c390825906be004a315c62b091a12247d8462b9f5a124c7e6456f807200d4735435f8cc6026c34788f68027001c12c86b1001a01747418e4b1f6a00d40098f290ade198442a882105160dc4995806706bd0a2e244862a80271c8433780130cde0a2c04d435f9fa2143c758423f80ae08fa145c513030d0966003800d00ba0f6c1e4829b05160d7c741826f0e4219bc009825903b2075c95f85010ff713140c3462b8a023f42237c06726120dda12cc1d903ae4afc7da85011fa2044c01a82592752402a12cc5011fa211243908259085a403c3e9861d0ff509660338113006a025412c881f054e21d41784259806a019c04a881b105e4bdc40e85051d624c2c2379327015e03dc3158f51100609640ae8f0490e70f6c1e887070a0a0b3a1afc68f000e1c841e483db053619bc356428b801a001c1e483db0536392c347866f293d004e0ec81d7257e120c280801325ce392a009c483002612249738fd08027120c9738fb4801b001c1ed81d707920764006801302124afc14d86b0821314040678495091e240a067ce43090e38fa009c00d0906017400383db0792042414d828b092e125424780131cfe39ac73b8e7b007213b444485031cca150c70d8e631d1e0184164818b031e3aea009c3c907ae118c0098f311fe23ef413a84ed11123b9c2a1902706920ca46a740138a061c3c1af80131e4a033c756435f8e1e3c7c0678ea480271c3c28183c907ae370427680590a860d240098ec71d32033e13a835f14c65122009c3db07a2140c16a8113006a075406782751d3a02bc03082ad162e03346e58873025a004a439c0cd025629dc53c8802819f1c3c089803510e6209c958835f1d3a02bc03082ad019e293c5298da10256200a439c113006a207443993f528920bd474d93fb2a45118e08980350baa172c2e285d128ca3eb47ec8fcd04ea0d7c6e080590e1e214442a8ed70a8621d44108fdd05ea4fd43c482a705563bfc7f082591e910a2e1e483db02120a6c006805d000e0f5c70f8e531c5e1c3c13a835f10a221d4a248e230a06390c24584871c8e38fc6e080591c4e150c72b83490652397c39a8dae8213003402e83db03ae0f440ec92bf08c6387c7298e3f090e390c2818e2305aa04241454541819a2d6a231c1d903ae4afc02e83db07a212542478e771f7a3eb4089850305aa3a94145c2ad1689004e40e8090801b0174231854100260a2c01a811318820034a868e92801b31042a0805d08c6004c14581d903ae4afc10f8e9508a600c402b811307b60f4428192af001a206c4109253107e23c476284a51bae3adc03092891eb21a849c388110ab63b6a6ebc70f2826375c1568ea49db73adc7738f0b251204640c78f5902da0d349564ec59fe2504c7d8400d806a0034995809503163ab403186f51d353a4e01a81d903ae4afc7ec8fad2826194ca2f4c418a82118c009828b006a07640eb92bf1882240c32985050a023aa4a79932a9883150402e846300260a2c0898ec4851707640eb92bf00ba39fc73b8c4105163a2a620c1d903ae4afc73b805d0cf6504c74988ed1cf64bdc9e0428b80763102009c05d0a82004c387828b1cd63a2c01c8c418a0239ec620950c9d7f39dc358c66d0d6131062828e1a851701742a08463006a044c76d805d18823afa009c05d0a82118c79d803502260a2c0098e931d7f3afc792428b8cfe019c14580951e4a208447886a928b2194478f85431e653cee73f8e6b0caa3a4c73d867f00ce4b4a79bc6f51df53b6ea8680138baa172c2e285d128ca0d94a0f806500c23f647a480131d513afe1b2941f00c23fc42878eac9d771bd47344e958a82017474a8117000e1c84384805d0baa172c2e285d11d763afc7629465283e3f62762c0352a193afe7358e7b0517019c1454ebb800e1c8402e81d703b24afc75d8e771d1639ec01d941300ce502275dc1d903ae4afc3848ebf1f7a3f6433f8eba9d7f00d40ec81d7257e1c2433d8ebb26163eb275dc0350ca6532a74ac0070e421c2402e854108c6075c0ec84531d2639fc7f8867b283e3c9410f92bf00623ec402b94591db623c441081a100193a4e28184a500ba2d3470dc10d0226398a620c4a5030d15062a0851b030d150602e8e1f022a01742a08c409a2701cc9884c419ca61c3c5aa49df8f12395a4adc0af02124f6a2a0c0071cbe150471f8e1f00ba01042808e430cfe256c72d867f0e3e1aec32985051c461e240368e5708e219ac3df88ad0dbe4a5c689495b8e3e1aec34b87d30a0a1c1c71182a7015e042403693dc8a83387c02e800707b6075c1e481d9257e0a6c717941f1ca61aec2a0871f1cbd150633684ed0dc5118e02e800707b6075c1e481d908c6150470f8e3f0cda4afc14d8e2f283e394c35d87951cae397c3df871f0dc1240e2808fac8d6313b404d454180ba163c00383db03ae0f240ec879b0f2a1e3c35892bf0536256c4818e8f1f423ccc1b2941f00ca01848138f5d1d760db42a0495b9d263cdc1b2941f00ce01848158fe10a1e3afa481c1d903ae4afc2a689031f523a5479d89df12b60d7a481c7bf0e6a240a4efc1d7031606740d48ec506de05fa481c66d08a2075c0ec86e10dca191493546b18b8a17447c78fc11f921ac47e244638b1e001c22c879b0f2a1e3c23187238b8a174471d8e571cbe396c358c66b0e921efca56855088c7)) (q (ReplayFast.packedGroup 6 0x4b4a58fc1d903ae4afc3578fff009e393c1ed825907920a8c0038e8703aa4aa47ea867f091e019c58f81051d6a4b4e08182a7058211c4a038f54a553013c72783db04b20f240ec81d7257e0a8c74386af1ffe07542818eb5020a2c7c24b92a91fd94ab65ae80cd17054aa60ec81d7257e3cb40278e4f00b23b8c12c8e87079207541eb8543202e0d24194811103ba2c6212cc6af1ffe3f147dc82590092393c935c495030d09663578fff24d63f5428090130cf6114c7e28fb90ca6075c0ea81d901c6401c018850304de3d5410f8eb51e5a01ac15a804704b149ae3578fff24d6061a7e2c0551f8949ae24784871c9e3ee40248fc589de462a6afc3db079207540ec80e501d2014c14e46afa4d61abca3a8e4e8d5f49ac2798fb900761abc7aa80651abe3f54244868d264e334498588b510c6091c15380f325ba3ad26afcf5507b6075c1e483d107ae076422985030a021a4c75a901305b20ad4513803100a601449bf8f2d1dc6405c1a483291abd1abe93584f307b60f442e285d10d2a09549548453255e401c39f80511f8a1aba954d26b09e63ee48158fd4a5471224238528983aa0764071526ba9c2001a91cc73f2a0140ae2448186a04f1a4ca88500783ae076411080870061096612c8c5e9fe319a4a7d4fe18a86513a7eec0650129375e0eb81d91bad3f1633285568c5315347714243866e154a0adc21d105e494c123824301ea18a40ad87fe9f83193c3544ec59b0a31e40fc8cd49cef075476281d51ced3ea62f183f50f753e867bb848f1edd3e2e0dd807b1d4a121c7544f65892a125c7d84f5d810e4fca762cec51622081c5914ec5842607e459d42f583f22d2a178c00d1c6e3b14711807f07920f6c17882a11c9e387c13c85051c6638dc1ed83d11ca60b4452a42f185e200347628e23010201fc03e86631c6638dc1ed83d12942394c16882ab05ea1a4439886ac9e770aac9e982f685e300347628e2300fe38cc71b805d1c3e0bc415585051ca50bc67118e3705e2392a76bce430916033c6e08e4685eb38ac7198e430b960f441eb85d11cb60e142c6856306ae3732178c07f1c66017c0408e430d1a091c42e887505ea393c00a81d51dae0bc459481f916253b6e1bd83511ac13b160068ec51c8602147158e37010e38cc15483d101de0f6c1678eda85eb09e438882f49d8b003476280831c5650f471b4ed784de3b5a785c0cf1c953b6e02e81f116593b167628e32967316140f88b389daf09d4a608e2e9d8b003471b868d1c3e02bc02e805f26f1345668a80f31b990176006805d1ce604440838e3700ea3a8a02ec117022a043c70f80751cc50036003800d0376017275dc1f5128539de9838b9c826304c458acb2b03ea2c526dece771d06121c73d4a258922061a4abca2512ae121c2488fcc944b3eb47da848b1f61255e7628fd0909f18d431b8030852f01ac9bc41bb8cda013c25a8dbc80bb01741ed83c907a206ec10f82210536288c14b8275109e546428282d0909f088473783d10ec2398c1548a26852f07544df821f109e39aa0ddc00d00ba07544ab804d009606ec7358ec7022a4bca0ddc00d12ae0f241ed804d05362894025805d037609d473241bb87920f6c0068957009a0a6c025829700ba0754a698e771d76027c0c38487092239ec73f85030376398ca1e8e689d7717142e880a9097e1542512c1d5198e31b40fb8b4292af075c0ec803113ee07544e081f712ad0a5e14b8ebb1d0601741ed83c9043e006c14d8a251e513b162428fe8852f3aec741805d022a3aec741800d00ba0f6c0eb83c903b2255c018804d05360a5c7944ebb801a001c2ea83db0b960f44331873109821abc34786950d260b44a8c85109d2b3a0c13a8f2893cb279473b4e938096072270dc98d03ea26fa5d2c5d50b9617142e88e7b04ea51925b1c1d703b211440278030963f2e9458f80cd16c5289613a8a24942b26344df81f513e5279613a8f1e935b26b44f281f51429375e10f804d0061372e1ed83d103b2040c28782d0944b075c0ec8a23144a00c2620c487030d29e6331871d25cd15f60ee8b208593069c1918c228253025498c82f6818701942be82f68027140c758400d80ba003453c8e4b01860f6c00983d10a060b547418eb120060ab40898b448187003453c8e4b00ba3a0c009800707b6075c1e483d103b23f4409482d104420b2422892bf09da00c414d80590186150c7f4848d160d0b268018fd10d0a392c08980351f6a122498542af83ae075402b833703860542094c00d14f2392c00990031d060174620822102523ed4244895b2a323ac2094c68500ba3a0c0898035000e0f6c0eb83c903b2114495f84ed00620a6c02c80c30a860abc7f440c39dbe3ca413a821b00ce112c0898035079207541eb90070692197c19482c929ce36b463f8129109a030c3ff4c418026003453c90030d0a392c033805d1d06044c01a83db03ae0f240ec8f510556091c4308821012a12247da92bf05363ca413a8a5494f329e400985d50b9631043498510988329e400980070e62198c5ad890296f739bc7ac8f4912b63a7a5adc4a70d5d29e61ed80070e62198c00983d12a320d7c1684a77806a00ec73b4a4f87920f4421e49038baa172c288481f903e23dc5b082e1173d23de16e82e516d1207e5ad8b7b05d62dca1afc6950d59096692a82468027) (q (ReplayFast.packedGroup 6 0x3a56247848d09123fa46e08fb49207279448189e50ade017474a8fa11ede54347bb409b8c5e026a74ac0070e4201745a2931f00ba2d0c1708b5493cb00340438eb507a202041ed82cf00be005400385011e1227947a88f151e7e39bc74a8f449e1312743a249e5801a017c4f28f7f20063cc47458fbd1d2b12541b249e58ade4c7c006805f00ba3dec4308821012a3c2415a8d4d1f36279424a8e949f373ddc24a8f6a9ef71a1c17b82471eab0ad47514f339ea23d64a098f449e5b12747714f099d62125475249e181324cac4f04eb59d6a3ddc739800d01023a8c0438f3f00be001c7848f25aa1214047bf4f09890612547b58ee389da4aca75ac00d0102021c75a85012a453ad61e8800d01020f6c04382cf00ba2d125bdcb7b1e7d213e029884e9d0f198c9da4e698f7e393e21d87f69c3b1ccca4c408d80ae02326ebc0850b0536863df8e5e91c301fc4704b1f852a13c40744a699e4a15343ca8f3293c3065473441cf8b5e073a4b4c50305b123860ec94c4909f19bc14c823a8c871a449d8462989e2462a253c1d512e60cf64f081f714210c76a50851084b32f349788af2839f07544a0933282b7075c0ec884e8127075c0ec86430c8a00c2046c2912981001e04680931c9e12a47ea84c11ffe19fc25f8fed0906075c003889f25ee505c3c78f09203a1e6c03b8f9b06de06e40bf4007811a056c7dc80071e5a1984023833c8127024c7ea806702b63ee40038f2d008e023424181d5039e3fb412c8097012a238430e902284b302340e78fed097a3ffc0498fd50cfe019c0ad86291f71073e0498fd500ce056c7dc80071e5a011c0468483039d024e0ad8fb9000e3cb4023808d090612947f68093039f073c0d68096839f001c796808d02b63ee43308047090653ca049c06127ed001e0ad8fb9011a120c0e780150066014c0268057000e393c77182591faa12942538fed1ffe06a444e831d1152208ca5980931eaa01849f982c11d6909660e7804d1c9e056c7dc808d00ce09647f684bd1ffe19fc4b486298c52206a4b4c08d04b23fb425e8fff063a073c0268e4f00ce00cc2418094863b073c0268e4f002a014c0038e8702b63ee40828dd71d6909660e7804d1c9e019c02b8ee300a63a1c019808d090606a412c8111012509660e7801500a6001c046804d08da056c2c784c50e7e19a4727881b25ee0ddc9de901c839f0964412808d039e3ffc25e815b14d1096604681cf1ffe130472784a71faa019c0ad8fb9007612f47f68669090607540ec9017275a227c45492f710460ddc80e869104b23b8c0d480930d5a1cfc29080e500b9096604684bd1fda405c13687991f35073e046831d1c9e12fc7f68259011a0c7472784bf1fda11140e7431d82b63ee4329821f011a120c0eb81d900760c747ea8453094a00c47f6805f010a3c240ce95028e5719cc96d431d863a19fc033815b1f7200ec04684830e56206c90d472b80ce056c7dc8629a5ee4a8a18ec08d03aa0764743851301c9056e4b4808d096a393c2588fed063a3b8c0d4815b1e5a19d402d81d903ae4afc01a849d1faa019c2598fff0cfe120c04b881b24a64bdc31294170f2a156c784901701063d549ef834d25b607340c1431d811a12c47f684b31ffe1e542a6901682b7023425a8e4f006a12cc7ff84b11fda056c12cc795202d056e0ad8628839f1e6c7cd415b811a12d472784b31ffe195424e8fd500ce19fc2588fed090638740e7941910361e543cd878f25ee405c7cd901d0c4a505c2ad831d284a3d52046c259002a056c7dc8187011a3ad4040807500fa3f547278f09091e12347ff8fed09e615142a18e871dc6405c39580350232063c79681e58cbe0ca40f2408d811a3d540c3815b1f72096400a83db07920f441eb80ef163e3c2403b80851c9e3f54247848d1ffe3fb427985450a863b8c80b872b1e5a0a8c1a4832924723dec16782a929ee3682395c4f307b60f24395923905412c7e58f8e4f1fe2054c0468f5502b63ee40ea83d107ae3f140548e8703e22c440ee8ee3037e3e6c1bd835116613fc60ad8fb91f8a041c7434b1f82b63ee4977810512d33f1474346af855207c4664408d830e056c7dc8259010e01e47ea8e4f091e12347ff808d1fd9056e0c386af1c9e1254244803b09263ffc7ea8fed1fe23cb4330923904b2009400a90071eaa3cb40428f0901023ad402f83db07923dec14e810d055225a474380af29ce056c426496984b20054944468b8d164c6a357c25900ea01e403d80771d6a3f5424384851ffe1abc7f64937926e1442357cf0903e23d541e883d706963e6c1bd8351199909661e481d507ae1abc7ff82591d0e001c4b48fb9163e375c75a8187092a12447278fed009601349ca8ee31e5a3e6c1a081dd020e0c8c58c4dd783b2375a58fc9691f72096400386af1ffe076458f8dd78a06040c7ea82c10cfe121c7aa807325512c7e4b48fb904b23a1c3578fff07b6075c1e481d9030e121c24a8fd51c9e114c28080311bae0a8c75a82211eaa0f6c0ea83d120260b6415a895d138e031c528496992d2393c58f80a492d31abc7ff81d903ae114458f803104423d543408259000e01944b48eb50a063f5424792a892d307640eb8451163e00c41108f5504b23a1c3578fff07b60f44077810512d2123c7ea850120260b6415a895c963f119c58f52a983b2) (ReplayFast.packedGroup 6 0x548c129881b24a60bdc123868d1fb1094e00a800d00a200cc04a8097021a1d4c0d48eac826b1cc400a800d0d761a3c439870501bd04261208089000e0424009412b8d1a514a084c0150baa172c22f868f0a2203ae1ed83d105a2546206fc01b003a198c1e485c50d761c74325870704a61b7c06f86e08113004c04480eb0ba2171400a800d00aa03d6028855081d712ac0c340998d26198c3988b5a8113004c2418693000e198c48240138116001c1ed81d507a2022404c848327923e6c009848f092a3d947d680d3002a00cc028805302123b4c78f8fbd0a060b5432a8ea500c204341568b1701d60244061881d10363d14958883f0d424e1c94e822d1022156c1a6812b02da3bea075c18b031e3cda009c0990112001c24193c91f363ed431484931fd212247e8803b09060f6c1e8801500a2004c1458edf2006140c75882d500c203ac04880c310363d4441f86a1270e4a74408855b069a4dd478240eb8316063c37a8f04813303ac7bb80991ea204d47e882b3022e1a3407a42b381a6022209ac089013203ac7a88f7700ca0acc7da803b0026025440d925305ee1404801409981d602247bb82b31f6a0cbc229900700a2014c76f8f290cc2004c29a82cd1f2e018c782951b031606f404c8fe9103a4a5c09a4013821a004a166c0eb01123ddc1598fb5065e114c80380531e521984166432f800e07540ec8fd1065e3ca414c805308c50cbe1598fb5022e198403382cd80760cba159c00700aa13d48c540eb8112001c07582b3007600e43ad82cc856703ac280808901d60acc2298621200e015402880531ed63ef4387856f021a140c7524621811203ac1598571000e1d6c7a28dcb00ca3dac752810d0c4202523adc66d0a1918867b595230eb515c62b880068567022400382b30ae3005431442b381d61404310865308b203ac04483db07a20b442b88f3f1efe019406980511d9a0acc7b984a50a063d546b245719b96548c2b880610eb6043404a475b9036208492988f128b63cca2b8ce9f0ae20194988462181d6114c044900700a218843bb810d0eb6140c74c47778a06042c751475b8a0204342b8867b0e1e51823a9cecd021a3a62310c08901d6114c80380510ca6517c3108ecd2826140477346218ca653cc0d080988ae317542e585c50ba2140c95b456f9e3e3b4c32a8fbd0cf61aa447788f125622084972809927ea3e3c0c5951b1df50b364278f1e81d702242b78571059a00cc01d8039006e001c0ea81d909e203ac14c8f1f1d8e370453442cd81a6001c16684f10c410b3602980150baa172c2e285d104de0b3495888e728ca045ca8642cd859a2074a0542cd83b2019c03280611e923aa416681028c43075407445718ae23dba094c1d503b204a22b8c067000e07540ec8129000e18a433f81d500a63c5c2b880551ed6354c33f93908adf0224003856f1ede019c31480330cfe001c0ea80531e2e13c42b8c0e904de18822b7c00703aa15bc033867f0ae213c431480e90066014c1378f310c43239c97c84708ae319fc00381d50e1e15c4278918b01d200cc02a805304de3c7c32a95148ae319fc0339345282515be00381d51fb213c43148fc501d200cc0298fad04de3c84a0992b511cd142614c846389e203aa094c033007600e47b58f1709ea0a6407540f580664c2a069c629000d0226003800d00ba005402f89e5011201fc03e80d301ea04a42318f3f1cde3d2477880350cfe025440d882125ee23c4a0b8f331b823d32231c00d011201fc069800713ca03d4094846314ee00d401b8e731cf63a2c7328d130ca2153474744638d02003402f805d012a206c929945b08c60aac9858f6e88c71a0402e930b1fb104a6006805f00ba3ddc7418f51200600d409440f5801a005423180f51d2a3f4207ac48f0a11034e282808993ca003402f805d000e03d40448fd11ede3aa473d80af006a1424995881d1036209c929882f282a3d2407c82a7055a034c7ec425384a60dc422342538b960f441eb85d10ea61efc3ee40d3800e19bc00680250d764c7434d8023002a01741eb85d1047a08ec129826f0e42034c2b884d50ef21b7c3ad87528a13120c24a8ee31f590226006805f00ba0224247867f0a12020ca7e867f091e398c45589e08a13123c006805f0a1200d47398e63287239ba284c67f091e0174985436589aa03de329845a8113003402f801500ba001c7bb8e831d6200d474a80951036494c0448f0501063d4434689248113001c7bb8eb11d06003400a8e9512b6400c35d805d00be00d404a881b105e4bdc05780f50cde2794011802501160f242e2815312220224805869b263a0d941538371088e1c8435d87070dbe144c3bc877728ee03da1b8c6bb0fa61c7c3834365800e005474a805f006a025440d882f287503d64f2800d00be017400383db07a24c7c2b78463012a207440d92b125ee2e942258903054e0b3c12682d5010603d47bb8f291d063ac4782821b06e209d405788030c42331c0ae847281eb112c02e800d00be15bc04a881b105e4bdc98f867f08e60d9474e8e6b1dde02bc07a815d02c628ac3ff436580ba003402f809510364bdc33f8473089620bc40e821b06ca3a8c7398ef5015e200c0ae80f486cb19fc00383650a123afa5d2cfd11ede2e944738f2088c74c7c00680151f423a547e88e7b092a125c7d686b108c5)))) (q (q (ReplayFast.packedGroup 6 0x38ec9d38129021238ac713818b06520464a16409381263c247219417278638ac03e8e22818313b4060412b8112392c0958e470f36022472580071cbe391c3ca878f1cae1c8c3df84ed0dc904ae0958e27039e38ec72f94930019073e72f861d030e068c0e7412b8112392c0948e3b0f2e151c72b4129801a070c72f810983aa10ec30e8bcd1ced03ae023945c812b022472580070d76025472d8e5f01d6277c069c00d000e19ac3df86e10dbe09bc14884d509da38bc0698e3e81eb15d425040eb800e022472586bb012a14041eb85d11c86033c76b848b08a219b400d8fe11c8d037e9878246812b140404a40c19c7e135427880f70082387a04cc0891c960034003826f052a0a4470f8e2f007e239a04ace431cbe0254241800d000e0dc415382c308f238ca04ac0891c960034003809506e20a9c16185011c66390c3408073048e04ac42d80cf1dae121c95886b10066297413788e6812b001c35d80891c96061c28080cf0cda11441e485c51dae006c22384ed0dbd022600680070cc61ccc04a868f0e7a001c04c80950d1e03ac72180891c6601cc094812a813302540758e43011238cc34780070d7601cc00687330b960f44743939f0fba120c0848706812b022471980eb1c86001c00687330baa172c28880951cb6548403981d9123604ac71582a72a2502560068e1d000d02260758007001a17542e588e10639004e0f88cee801b0304009800d07b60f4404c82d5057e004c00680951c9603041e880990ec2094c0448e4705e211b424580df00aa1fea06fc1d703b200c46218186812b001c06083db07a2026416a8013001a0bc427880891c8e213c279850127da38bc71f8e4304de011c04a409981820224009800d05e2001c04c83350d2a03d406f862881eb0bc42ea85cb0a2213cc2e285d108a603d480343358132004c00680c10112391c71b82f1000e392c19a8e530e1e19ec2558e4308a6401c3ad80511c7e389c2489460895717542e59426866b026412993f88133004c00680c11c4602247238e37000e38cc03580991c860cd4725848b28710cd6009800d000e022472380c11c4638cc03580991c8638dc17884f31c7e1214a1c40999c660bc471b875b0a0238fc729828b0132392a145c65309224c42129c00d002615c41784129854e0dc472f40c18112004c0068e4705e2001c0ea84f10c52140c7e280e90066014c7218e3f04de38bc04ac485297900362558007012a18a40064095812a12ac04480070b96174403d8079013a01d403b858502520f441ed82cf168a2bdc5948b5102ae0a2c77a409581120304006805d012a01ec003825316990a2e77882a91d35094e0dd8956812b0304006800714f201ec04a40d38cc20a2a060c4ab01a50226129808900f612ac060425380260bc40038e37011207541298e4b09e218a4074803300a609bc28085031c5e239c7298e2310a21c3c156810f06690ace2b98e5a8113004c00382b30a6a022417893c9019e061a044c4ab0a6a0acc0448007037618a4094800d0afe14247b78f6b090e3c6a284c07700f215bc7a48e7b1dfe1a04284457f80ea3e2c0c3456f80ee01e433f8187090e36f47a285091df514d60448013000e3ddc7258fd1095618a4094800d1d0601e403a80771ea23ac4782868d0a1302bc0f8937a856712fc15944ab802a0124006447980e604aa145c04705150b3603993408567004c1788483096238fc00384f103aa18a4074803300a609bca5e8e2e811312f404486b2826b011c3308c5e812b17542e580750a21022639880068027001c0448095026a004c16682b30c550b3600384b7002504a6314805c812b001c00986630e6202543498b5a812b001c009808908f20b3409480d3001a017402f80951036494c255807f1e920bdc2828fd889570b3400380130112034c23c805d001a017c04a881b24a61cc433194a11fb23dec1af8f48859b001c0098089059a11e601c803b03aa07641598a770a123c7a166c089000e18a4166432f804a4ca2166c00700265284033805d012a206c9298129000e004c33182cd065e1a5498586850d5a1cbc81742cd80ba003403f82cc865f11b45bd9523093d0b369d9930b0d0a3d62145c45b251e317a094c007011204a47b7828b0026198c39882b31ed60b3425e86291ee600ec7b7805d08de4ef47c342cd800e02240948f6f0516061a159c4b30e890a2e2418489100104a6044800702520a2c7b984931e123daa145c01304a6001a094c28b01023a8c2298089200e3cfc0328013000e04a47b984ab14f23dfca8486291ce504a614580811d46114c04490071e7e01940948f251ce504a614580851dea06742298089200e020479f806500261a4c00381292796025c7b5881d10364a5c929858b1ef63e0c7bf871d08f202c2145c0890183034c00640898026001c00a800d00aa02247b580c10912124c7b78f7304a71a4c22f40c1811203047b78135802603ae04c8006818300540068089000e004c03380c11e7e03ac34780df02130a9c09540eb9e7e3dfc07593411d45030634a80c0811302240038013021204d434a83c907a2061c08b85191cee3a1c22141358d2a0054006805508be18aa084c1090112001c0098135002a003402a8f451e9212240198f5901d61a142bf8e9e8213022400a800d00aa004c003824100ca0424315813501d6) (ReplayFast.packedGroup 6 0x36f61f382808d7b1af42884da1809251c211dc23b009a0d022b4c4dd11222372133c5b50ad102f613380d9017909ce13987b69aa713c437247238e4636dc1768e0c992b19ac37049219106248211ac235068d320e34f87829887088c11082d0899f133c4164b7b87e60bb4363926726b61eda11dc34116f608ea381c66f0dc11bfe37f87030c951cce3d78732975717ac95e4ba78a52155c2a985a327912e96810856484532dec114834096f70d04339834484ff032c365827e81371aec04d870696b7178406483b0882b1eac0604101882a491443e8101110d20be212882e85731bbc15c46b18d4e1c6a25dc3f309764d6c3584b358d3a1dfa583c69f0efd2b862e785c30aa120be3f4882e95bf115c228855687630b9c20e86ef076129e696e8015266929de2fa928b052a1f1a199c3d506660a72455c41511551a6e34d870692231a44488877e94d30c3c1bd41938326417a52fc0a114ba012c0f34a5d80920282515c4c90a21279603b817e93c3012405149df8d3e01fc12a487390e643424adc6910efd255e03a88370149246e26086b2922318cc3564905a38e45640cd90a69207109422048fba346467c38591a091ef05541ae48e18bda1f1a455c76f285d040608087ca90e7041484441378bda100c09b482f8df220ba369c6d325b104de3b187c6826701d403e81c6800b04dc002813290a717042e684f684cb1ec413283e090a301d4052483f8722464a3a9c0e10ea520be30687de90070734a4a81c885631694294936682030efc158835a81ff040407f4801a5ba00543fc47ff881e104467c47fb82920d1a3bbc3d5078e0d0a3b0c81511311d7656f8ae10c951d6e26786c08ea717cc0f7471d8ef61c7239ed23b0e7a4ce23a2c05329ad1cf602880e68e6f10ac950473386220f82391c2ef05d2371a230c4610b5e155238ec7790c951ac636586b08def101407082a0895721a416b416980a605a2200c40109551bd636292690de31b14a5a46b7853e0a8c13083068d63032c140465f880248ea31cc419166918ae36393e88c531a047e0462180ca297a2eac48d190511be246846e8b9710749d1409383fa024a044c65f0111171617188f68b17019c95140cf8a522eaa046c08d019d15fe20392868ae3125ca59456f80ca1bda157c601055d094e20c8252895b01ec2564535808e545a1b8c69706e1127e039849e8a130ff4a6344c389264eb225dc3f327fd12ae2f792148943179c998447180e22442231c3e924c10fc692f92e887a31c3434282ad0d721bca1dbd1d50f121e443c791c2876b0ff45d343358bea0fc218ec4bb29050bc6043938685ab4acc9e4829a857f4ce419f80e68567052c0f742af883e1f32129c5fd227504e62028138847f3a0473f85d6847310040f541cf85ca4bea095c2d105aa02cc91a41298aba43ca084c6dd25b103d61db83b50b7d034e032945a818317ac264882c81331efc04ac61d0fe9024e0fa82011645023624784951f590226194822c807b0034003803d0e6e397a01ec08d0112392c0038093002a3b5c721803d012a017c33c809881270234721803d0112392c0eb83c907ae07642618093019e122c24392bf00aa01647238a5d1c3e389c2a181291cad024e01e800d011a390c0498679012a02664568470812b00f431c862f0112392c00392972562030404c86e2812701cc0368e3311c2388a046c03d08fe00f434e8e5b0d420224725808d01ea1e3c723408d807a1a641e8869d1cb61a841eb8e2b070a02342818e22811b38cc1ab8e5307b60f4407782b505b2004a01ec0891c96172c1e880951ca6024c241803d1c7e3c2c22484910a06391c71188111c560234717821b008e042409584810ae6396c3f080d2825701a40448e4b0cf6001c0ea81d9002a021c2a38e331c4e0ad408c824710b64ac44018099015e118c70f41098112392c72b81090f2e38ea084ce57007a38fc0468e2f008e024c24180891c963c2c2818e230922391c4088e2b00d2194c04a8e530cf6075c0ea88fb038604ac08481508257114c18c814f045a401c4268e3324a6508a084c0150211023604980891c9600f471f84911c8e17142e8812b011a0abc2ab408d8256001c00682910cde0f241eb808d068a08e2095c007001a0a443378093011200f47858e4b1c7e124472388111c56120c04a8e530cf60f441eb823f1c4e04ac240855b0ae64e5c71d837f26d64f9471940d38112392c00680d3000d04ae0498089007a3c2c7258e3f0922391c4088e2b0a06388c04a8e5307b60f441eb8015010e1cac71982d91c760dec15a83510d4e373a01ec093090602247258007007a19547718e2e81a71e4472f8e691c7500f600380d31cae13b401e8da1108100f60498483000e4f240698e570a9a3b8c276866d08d60224725812b003638bc70f8e27007a114404a8e530cf600341e483d706320d043ae822d0c96213435b88fd0de21f247348e5e8257024c04486a71c95034e0498483000e4f2470f84590112392c1e483d70eaa034c52e805900b6389c094c34906521a9c0ea81dd1929042624087890565034e04980070112392c7848ed68127022472580951ca619ec006800702560a5414880991c3e38bc426885310aa4bdc41d88a71cbe042472b80d3122638fc2a18e47160e024a084c0891c96397c01f800d0f2a1e243cb8e471cb6)) (q (ReplayFast.packedGroup 6 0xf4c3d68fff1e863e44340941328b23e7c3848699255e1c1a7ffc4530f62174c3d783df0b92170c10f8fff0e9a192c34c900b0f223f1a805d413200f1e448165003a02a504c7dd4fff8cde19cc7ff86810f2e3d7a7ffd35d0f2e40627f8c67f0d023d2a7f6c79b0f1e3e9a7f0c7911fed3f660dd8fee9fab3f547558ea11a263ae27ead2f724a650547ad93c31e953f167e98fb7091239327e0c6530ca23f0a7b2c3fd1ec9298e13b8c5e85f3298c17c4fbd8ce23d625d9cfbd177e1b2c5d94fbd8d921b1c5da4fb9866e4d8206fc68101bd0c061fc8301088520c69f28f5d1062109c27083ad06fd3eb626492ba8013157c0044fa18076196422e45f39cae17cc5a94e278672389a7cdc07700964f827cbcf97213a477c24991fa9f2f3e5c853848923cd3e5e242848d2125216603982ab05ee21641794f8f869a494c9ef4f8b806a50427c3c28f05951d16147874492571a34992487789ae010443b892a88eb4bdc23a4f83a10606648304f7f808e08ba7bdc93912523ea27bbc3fb03d93dce30192849edf21442884f6b8bd6153a6adc6c91ab50fc61f282eb0d8e0fc27b2c7f10f853d662f285a124993d5699086df0f62503a7a8c3fd0fe2110a1cfc30f073e49027a6c2eb0861247e1fe87ef0da50e261c48430919f233c48f4f49872a226a265c6cf09951b6636c875f0f8d3d1620f92fe911f1ea412e888f0b953cfe20f81f294ef101c53b40998e6a02622eac0390ba90226021808898870f6c00686c307920a82095cc4302552f3e1f48bce88331064a5349bd810a53424c2c985137a08344c5498583f608044c24e878aea3cc2156c2ad21f2446c15590fa855b0ab4743917881fb03f41a04f378a860d12799c083268d383630485848b8f171c7064f31810a1202794c6a10c951b0602a846a84d709ac3604f25a0fe121c8404f21a36e12248dd4f1f9de23bd68468ef5213d0d1e1a385568807100c3e34f17a7aa144277fc21f1dfd3c562fa87c68c1f0fdc99640938c1e024a785c52d03113c162cd8d949daf0aac76b4ef19de2478424491f49dff088c14e4efb9de2423477ac48721293bc6247849523ad1b9e33786e69d7f3afc9824eef8bea4a2c05982be9dcf199433483429daf1a1c4384ed38ee2455a049c9410126183c4a08af5041a2c42049c09303f62bca766c76f19353b1e40987a286670ffc1994ebf8422081462b4eb59d622bdc1008b289d63085c1028bdc868f4acc1a34ead81923162754c6370c8a1b9a266c66f09993a961e683c306913a8e03d804d01493a7e06580c718c13a7602688509d371eb418794969d330f541e383489d1f34c49318213040e2c42640c0c919013a2e94b93ae9a8f14a441684f90b09303e6078d469c2317ec4694d479ac638446a842ad855a0aa48c04c0f9a8e303a743c2b5234533265948ccf05c6332266ece8719ba0b8c5954e8785ba0ba45964e579cae2d2c1028cce9caf081c10c8b289c230b7c5a54e0d8b9a1442607cc0f1689351e17482e31a9935162fb8564981f0b745a1489b8826226c97f486590ca5032133c267118d2c8e67381f5181d219672b886496132cec59181f5161123de47b830d101221fa685c5cb24fa1bc23ddd27d0f750da61b485f29207080c68545f39b0a080c66a43699d1610041b441e7a6c220c40f3436986d23a2c48194e907550da62f98e8b07f6109422185f30c1a1eb474583fb084a07543ee929f06060da44814d258d4e061a661c6730ecd32f61f486f4819f17bc067436986d207b2481c5f31d160fec481402b9cde00ac325483780ea20dc051413f81b604fc0f3437586de0ea2090c375024121ce4399108994b34f40fb8cbc80570cbc0158102989f183428092de8243048418bc74f062d17ce2f98c4f1c22080c6a44c4f994a53a42f98c4f03fa3522652c5f3198607dc6a445f38be63a2c20481eb1d0d040608092cc8be73a3c2f98e0f0e47080c6a345f39d1e17cc74392a718c917ce7478d451d0e31943918d850406104c67386c7194a339ca618e7f1a1507a62f9813f03d132963728309235d3196652820f04063192652cca503ee34926a2ce8f1c1a080c6a24e95a3a21e8a747ce8729d23a2e63c81f719a9094e0b182529d0f300c0fe8cd48ea710143a9431f880a0c7a159c5ef080a036c1594e81817e4a2a3dbc6c70f6d39fe36384628e2b1a04343871483d303740f44245843a500412245bd87d21eea080c3ef248a04042de91229cf717bc416474d8d3a1d32404c25d07d620223dbc7570f6d1bde36b86f691ef0c341c588f6863f050c3a9427d90ce202418f827c8213101c0844e77880e0f82739c66f0dbd39be014802302051d46214860d0a5e1bf43f0474b8e961d9a297c60d0c961c7438087e0877f1d44297831686570c34195416f884e4a0a0b5c4a90145009e013801901c904061868100801305bc004816a86170fbc37842b7877e0c2c15b4e6b80920392734c6c50761399631787069cc71a0412441018f521dbc08047498e921dfa72dc6930c95395e92285ca9ca714b42958316856f0df412082b684a710643ba934304a5390e14e80531c7719a411e4e37a4fa4bfa719c1790c124e22717c5e3245e4db2450c05b114138ae33287669c4f014ca6e4e1f8952161270ec029003603926e7c45708a2153a6e5c05300a20d026e3c6550459) (q (ReplayFast.packedGroup 6 0x3d4c75983d30b921ec43d683d90b9e23e43968707060e1a5c1d18385201a16347cc856306a634545c848f98b92174c28848d5801e01d400584830ba6172433489368467003c03a85c900ee01e400585d30466235447ac68f0a2123561e983dd059e3acc7bc8f531e0e0aa435283a303e23322352cf071ea60f4c1ec8edb1f3108ce1e983dd001e01d403c82cf004a1ec43d7821f0c9619a41198f7924f6303a007c04d09060292005c483001e3a8c005400f8d4a00440078fb70b92114c10f85c30f62174c1ef86750e9a40347948f530596120c45083dd07963cb431382a111aa3fac47a878b201123d618c882506723b847cc81a9234523563528011001e3edc33a84830c4e402c34c8f2d05960f741e582a1043e172422985c30f62174c1ef874d11420f642a28543068a1cae2e487ab11aa4042352c00f092e114c3d885d307be17242e187ab043e1a94375872b059619d43a688f50f221e248e18f8b1fea40dc46a926691eb1724229821f0b861ec42e983df0cea1d3445082cb07961eac1ec8ff70a8a499c2a183452076235630e874129611cae3d787ad1f661b3495a8fc68d9b1e443c48f911f163f0a352c46d2326140422987b10ba60f7c2e485c3043e3efc33a874d0a8640b402dc7892051002e0088e4d0d4a016c0078e4120161724229821f0b861ec42e983df0cea1d3472e8f291c6a120c33c87ad0d9a23d4929800b04921dbc526405b843e003c72086751e5238d410e900b0d3239542e484530b861ec42e983df0e9a397433c848300b600447268f2d0d9a394447c86b911aa1d1c72c872b0f2238f2419ce490a8620c63c48e588d9b402c34c8e5525661354165826f0cea004472683dd07963cb431382a11ca24604366400f843e1ebc3d884531062192c34c85c90b86174c1ef874d1e52003c24a848307ba0f4c3d68ea31c6a397472a847b0a060b6471282b51ace1db46b54831801e124424a84830c5b19cc33786530892140c418805f010a021c03d8e2d1c6a39247288e591c4a1a042808e550d720ad431692bd1cb918b610e874706ae18b4431824a906318bc24086731d46392472c85730d071e2472e416d820e4c02007c0110906003c7518e4c8023087c3348e5a801f124c224845909063fac88d8f8b20121974930800f0021004e1558d6080233c1c95e900d27ca3d4c1ab83dd07a61404281900505b23acc15a8012801f4af41e983d9069a0e1417885030a02156c759810b200a087c794866f20021ae495e900d0d063acc7ae82a71e0e3e2c8048747001e4d4c46a400f9d663d741538f0700c60f64007801101f220cc421816d0316063c77083371061498695e900d1f1640243a3865d089202144088575252a515c33c85031ea64014759821d00ca0ad4930834d0496216c42e88e526ee1ae4800884f1d0a0414a1d5261837a060a88dc08b09060f741e983d91f322fe49308085102215d480694570d4226f428190051ea60b647598353056a35825fccf990b920f4c3d683d91e0e066c4e28f5306f60d445fc8d7f223640343b693891aed446e3d787ad0d3a446a4e2d3e5138a0bc2977c7291fcd4b9e031819b0a79485690a92dd9f461e547ca4f298f621ebc2298f2885331ec43d587030dbe0a6426a8e21008203da96dc7931fd54b6630e92d3887a1e12966d3eb012d4b062bb92bf8f5e1eb434f877ca57b1ebc3d692b4a5771e247af4b358f5e1eb459a52b7890e51e295ac69d0ae61df294ec65325394aa67ef92a38f2a3f3a950c7891fc54a7624a93aea51f1e24816526780b60f741e592668ca31a047b68f8b1f0a194432992899d1623ba7c5c7af0f563e2a328c7ab0f5a19443ca86a91eea1c2404a8f8ca50f206c97b93d1125549f603e92c0a4c71ebc3d58fe30f123f7c7c5c339198514367a980651ef2401417b886110423e2c74288b30cea14349938fd2852f01949318fd30a02140c8028eb30d0e0bdc0868861052e2084a0d5263a95e511c9319004a4d31c3479d5267825e370415052638a0a3aca930c48327fa3f1292fc7af0f5a1df43bf855b069a45e2926c76d2075490639d8fe6a2f34e344954e5b8f621ebc2298e5a8ff3014c14787f88e731ce48bc5235834e14f2917c7b10ba60f7c2e485c31f8e3ebc90dc4530e9948563cd91d78f2e3fd28eac1b1034e3b72733c035006e399a8e1c7892026150c7d151bb8f561eb404a9012a36f135c22d51af8a063aca8d1d3b910be22141a987ab0f5a0e6c21690110e821fda8bcc7b10f5645e28c9cfcf1f663fcc34c900aa3031ec43d587090e1639448bcc2910e0544ee2808e548a7b125429e4ec580ca114c3d887af0f5a087c805864b0ce644ec76287870ae61ebc2e487ad0b9e1dfc2c3513ba2761ebc3d68f07201a3edc804819b0f0e00ec04b8573103a3fac94b84c2a2771ebc3d6913b201a3edc3c384930ae63faa89dc7af0f5a125c24a8fc71f66446e2b98786a213123c24a8faea1f33fac2478e48a1e73f2c2448e60a1a310f43fb5095a12a39247e784891f65425684a8e41091a3eba84ac485092639124adc7af0f5a256a817cf9509163e4a762c79720653a3e7478ec4a0473eac3c8903a9fc33fb47f08f94a0434084243848b1f6540867e784911f5d40763cd8fcea02f12a40c350138f221e3c7ca500b8f621ebc10f84510cea192a7ffc7b107ba) (ReplayFast.packedGroup 6 0x47e38f911daa188c25f8e4100ce00dc0d380968c474bdc3d887af146a192c34f93271e8d0006002845d00025072088c5d30b92170c2e78739022114fe357867f073e001429f88250d521c2404a8fcb1f563bb4022845d1152208c3118f1b1cc1188e03392348a7f0014344439f84ae092c002839f1f1614fc80490330cfe3f0431188ed0d131aa43848095206d188e41d8f5f00e619fc3d6925325ee11cc2ad88af0f0114fe1cf8257049614fc8068fc70c4a397401d903b012a1d0439a8f890c46000a312c0051e3514fe1cf824b000a1d1441d853f1ea6189441e8ee08c4b1a247db453f90761c24002867f10623d1c29f94611d9514fe418883b1e8e02b40e186250cde14fc3a08f571c6a3d0401d862290771ebc3d6869f06da1dfa418cf8b1f821c2400288310e821ca441d88431a26497c7df862f256e02b47744843800a3db495b8ecf107b02b4317925e907719fca7748319f16170c2e786250aad1d161cf824b000a1ebc3d680950c4a20c433f883b0efa1dfc2ad857706da1d147a38ecb1de651e4038946a90770e7c04a869f1ec60e7c002824b012a18944188745873e3e2c04a8073000a507445692970e8920c67db8ee10d1351e444f92f70d121a7c9938f528d131ebc3d6877d0efe156c1b6892b1ea5189600280ad066e070c31783ab06da497c7b1439f84ae11b400287af0b921eb42e78fb31fee3e2c7fa839f1dba02b4317877d26761dfa1cfc46d0f5e173c3d685c9267a20f47a74257849611b4312800b073e3fac12b84c4873f002c312824b1f1612fc1cf88311c990e7e1cf862510761a24125800511b202b432688432512217a311c1170c45210e056864d000a210c78388f908e1210e7c59009015a18bc19b81c325a2210c7a9889f1f1e0eaa46cc6251f1622162e185cf0aad217e38480050d51210e32e8005275d04467f7816902211896125862520263faa312c24b10860e7c312872920211896421824b073e20ec47a865f1c9a217c00290051ef2404439a90010cb2221435c851b14621894344844b0ee62364459858a8c4b1964344862511f33a2c45648f59f321da423685c907a60f642e78f070b1a0dfc46ac56306aa35da442c7ad1b2a12fc5ac81171c99217e3a09010908720ec1cf87090d120014a2c88ed25ee11c43c88ef90cbe162c71e483b84961b347db46fb8f12025437d482b86fa4bd212bc44504ad1b5e7a9876907a60f647cc837d06a635ea161c7b10f5a0b0c34d46839ca21ce471c465f809a12fc9c1439f8d061b5c32f839e8e8b40dc7e592b71dd902b602b80ac8df73e2c7fa46d78f121abe1218ff48d4b14543fa468384963fac04a90108cbf3e2c288c7692376408a1cfc24b073d029e25f81c1014d12f625f81c101510e7e04a839ba0220c1e3c49036812b1eac3d6809484af1e247fa424b801612f42e785c30a9e090e4128ae0846f3b9441290188223135c11f40d59b2a36443778d64801700140c3400985563592002c4830016002400281112566425411b80d521e508f63d887ab0e621b7a11bc00909060444959800b000a4254119c0d51fcd0446002848302221acc279800e82230014004800b07960f4c84a8111046608dc22180d58c3a035211bc7ab0f5a3f9c39d87f684670014004800b212a08cc29195008467002400280d521e5079e3478256825f39147ed8f711fae019438681171e7504462e985c30e721d1427b40d58f561eb439d87f4801f174c2e1800f05961cc427b400f87ba0f2c36b873f0541001600780090016120c7e28e4d1fa60b2c45092b3091a09bc18c84d521f204bc2a28e851dc2399c08881dd03420354002883b1055003e004800b07961eb40b688a1001e079c24784971f9e150c2d28fdf073e1e0495041e782da0f2c3d68e45091639242a185a51cb20e7c3c08682801f002c004816d09064acc00781e71c8a122c724861d1cc1079e24784971f9e18747f3416da21239142438e40801f003c91f8166801f003c0b3c94101262c22007c3cb0b8648ec0a681e68013002c241804d001e002471d88a102ce3f4c81080a900f201dc7808f4b00ea3aac2e985c907a60f640e282331f25059e00488a1009a38ec007807500ee01e4241816d015208dc0b38efc846f0f4c1ee82cf090e12147bc8eb31ea63fac15481c50d4905b600580091142013471d823d0cde08dc007807500ee01e42e985c3051e13dc121848720023acc7838e8509ae05b2121c4830ba617241e983d91f6e3d1c7538efd20424e541198f908013120c00480a882cf0f4c1ee82cf1e8e3a9c3578f6c8013003c03a85c9004a002c3d885d30f5e087c00481671fa619a447a864a82cf003c03b800b1e0201e47a580751d56174c2e483d307b208cc7c981c502cd08ce1c3835106f62d2466680f31ac2144435386fb1af50026007818b06320f4c03b807907b20024245848704660e1c1bd830704860f2c1ec8f0304963bf2183c3cb07b23d3c7a3824b83823cda121c351291a2d24666885f110a080c1cd423387960f640b381c503823cdc7c841678016170c2e7902f088a090a004c00f07a601d42e4807700f2017c005848307ba170c3d587ad046623547598f531e0e0c1c15382d90e5a00247cc9395066e0e8c32f87f70c3e3a3a004c68d03160d44125885f108607c400481671fd6070477043079e0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da4224803b04961aa494b88f110424b9c77b81111eea1e5444e8621047a3e12088c7ad094a15d46ca8a3127fa363447287731f1103de02082490532095c33d80330e1608dc1259297066e03dc252800a81ef00cc3278001000a087c1b286a911da23c4929882101ee3f0c3398f29245e4ee47a340f78c9e001401d81a701ee0e6c7fa867302210e6e002803b01ee13540d8889d0c4214f4030823d1d221fe475e423d843e19cc412823c86cb3e447ca8fa3113a209476843378066010414c82490e1619ec12b823704964a5c19b87971f22130c7ca4337808209243cb80451f55092e33d870b0c9e001497042378066193c0028e3d25c23904019864f000a4a5c0d38e2102d21e6c11b42498532095c33d80330e161ae43278005066e23bc476929724a623f41cd8f8b06ca09247208e59034e51e4710824b1c510d969ce8f5c84933e2c94b80330c9e0014124856f1e8e3d7c0d394791ce23b2c125c28f1f71092633d824b00ca09241a69297006600141b28b351f423f1a1cdc0051c720bcc3288f40866f00cc002833705e618a47a043379f1600cc002836507361e5419b92bd107618a47a7439ba06618a441d8f5e86cb3e2c351839b0f1e1d0437d43379fee011481d429984ae00cc385864f000200147d78f711c8a0a6419b929711de18a47a5883b24c50cde00281a71cfa0a3c71393611fbe0cdca3c8ed8853300ec33d870b0c9e00147c9945911de23c494b8821034e03dc73e84d50ff23aac03081ab0a79095e00080d3021a12fc7e782570f363e4a12bc001088a1e547ef410d809a1bac2e985c91edd034e00290168083010402d804105b619ec019870b0c9e00141ee83d3021a390435488ed24a6034c1668f4681a70aac06942379c921294316422991de4a5c7d0410d800a504c47688fd008219ec019870b0d72043437982a705563d7471a410d800a00cc3859413008208dc08688ed11fa19ec35c82288497140c750423d9e523b2a114c2db07ba0f4c3798503255e0aac114423796aa146c5a642299eba3a82020c0330dd6193c00080051f5e21dc73e941311de23b494b80411f423912020c0011f5e00cc3278005008253ac7e780a7113a209476c404180ea01e47ea4033800200cc7d780411fad03463c48fde8083213c73e8041046e3f4c39c8f7101a23f6c002941311de4a5c07b84d504521cd47f340d181a23914266826f109e39f402082371fa61ce47b880050f561eb4390822909aa03dc4518829296e3aac74e851f0fea3f9a068c84f1cfa010411b8fd30e723dc433780050f5e044c11e94131fb61c8411480d109aa3d2c07b93131fb903460688513146908f6329884f1cfa0104002945e846f1ce47b8884f1cfa19bc00287b10f5608f439884d50e0609bc48d8e45046e3d2c28992d4846f044c0328fdd103a206c4139253296e0bdc75585051fb500ce00287b10f5e087c229801100663edc800884f0cde1ce47428f290c963de40208f530cf21a6480282ab046e090e02d8e4c846f044c0329506806714040198739046e1ce40229024846f3fbc3ca82432031016e2548ea2806708dc02d824b1efa095c9468032849700143d887ab053240544278703099a092c7468e550a42044c5a64299800a504c477929700660a6401d80411ca212b474442998ca6001422e4033800a5304125803306c908de000821f1f7619bc366922e80b7114c00287b10ba60f7c2e485c3043e08dc12b9003282619bc794874d1ffe40b47c5805a84af114c00287b10ba60f7c2e485c3043e3e047be867b0cde51643a687091f1214447c6878f0df508de00288ef252e08dc7be884f1cea010407b84d504521cd47c6423791da494c10f8237202a19bc7948f5b282a140c75c423791de4a5c32980050e1e095c6c884a5095208dc33782290532135401d845a846f3fbc44e8795046d095e476925304ae0bce1ee83d3059b4abc7ae425787ba0f2c1e982d104ae1cd41508f57095a0aac0698e5084af00147b182ab01a635942548e6084971ec43d586e684531ec43d58e72834f01048db40578f2a015a000c0010b1e090c000858f014f170c2e7854e80af1e6c7d14001873e000402b80a70f2e3e52053c05700020e7c053839f0c3a0f2c1e987ab0f5a1fd43c287410879029e3cb8faa80af095c125900d1fd63edc1cf80050f5e1eb402b862f0efa156c2bb8f07014e3c6c72640a780e23e64002803b03364b3204cc72d0585015e12b824b201a0e7c7cc8feb1f6e000400287b10f5e087c04c8057034e1a7c96092bf0c960cbc78380a71c9a066c51a85a9131d069e7cc800507a60f647a981a71c9a12fc32f81b79e0e0deca3441a780e600ec92f8697200a0b3475981a710364f1a0d3d25325ee23ac9ef892b1e0e0d342ad81b724f902663aa8884808b1d0404a40018002092c1cf8feb20121eac33987af04ae403404c9001198620947db80050ba60f2c2e180451ef205a474284f703de135c6cb8c750f3a42cc92c40459dc2011432c845d114621d444f92f707960f64808861d012a1e143948709085a401443b93c31d0a3acc114826f05e60a9c15589df1ea502663d68099202100063d680010ca6193c7e08fb31f7602647e54001800a14fc47788ed11e24a5c97b88210d5e00047e181a71e3639620d3c67f0b15000697b839f04ae001410f8673104a) (ReplayFast.packedGroup 6 0xfb637886c5125e231426e439f9e4a123c24a91b487371db41f682ae871f0e3431c434587d24e2a136c30f073a0d120e0c30f073a0616210837a805f00bc9368dcf030a11447e484531fca0754012801d04da16ac0c384890146397a0c2c02f24da114422b855708a23f242298fe50382397c2d7902a805f0f641e580011b9e00bc1c78adf00023cf42298fe708a207040e190f31f560c940c385a903090e3e1a481c3068500be6e784511f96000479e80470cba115c2ab802f063205341c78483163652e21c7c7ad0c7a191c1c78acb073616843be924d15810e6e4d289d9041a2b0a017c02f030a168c1c78a84830b1eb454d863d0c8e1df49268a8a805f000479e84511f9619742298fe70f5a18f401780250c8e0c947d5839b0906168ca5c877d113e40ec97b84711e2606141b593271ec50e6e3d5838f0eae2b1a1c7c4531fce1144012801d014643ca1b6c45508ae40d481b85d686cb07f410a8a0886ab262c10189a086730bec93a4337822e1bd2124c519049108ce11991988637180c2c242498492061a17fc42326050be62f4861e859709dc09a42c18ac64322136c9851359092600e80250906029422884530492095c241863d0c6a1aac22884530492095c39d8f9684af3bc4246849709264762124c24905821cec12b826c858311442298f9684af114c228825705331214245908e84db114c2288ef4849318d431e8483049211442298efb0d56427a124c6350c7a120c229826d090a0922136c45108a6120c31e86352116423424586ab211d095e845824b8922425a124c4910d56425a121c5e326b23ea211ec3f7088508de3878f3a846746942b1914084531304a7041e7820a02420b4c06302d1069e32a86a882d300e40cd809682230fec17f405780ae043608b810f209d015e87d810b20f100ee13c9268806f519c2a840338cb609dc17c8a62802313b42a485370e6a1efc7aa86170a4d003e35d8e650dbd002e2f38f64800b1a7449140018002228433a82cb07ba0f2c0088339006e002c00292b31dc6189c1508033015a003c35940058002004401b88a1067220948058005096a12cc24e803b000212cc25a800b006e402c00287ab0f5a015c3c9879b0fea00cc394900d1c9a1a7c28640f78abe3c4a005c005000222840058011104a0ce401b85152566149424e84b3096a402c1e583d30b861eac3d6803b00ae1e6c3fb8ee11c9a48ec0d5843d039a3e1ca488e8480771eb47688f991c7a3e4c7f6869f1e8600ec2b840ad9f56015e3cd9010806f015c28a803680af000400582cb00ae00de008882500163b7400088a106723e548058679000a4acc25a849d1c923f3c8ea803700ce547202bc3dd079613bc27682a11ffa00ce3d587ad0e821fd2008c0010016004433a80ad0b86173c2a940118016000400884b300664b747cc403380020044259800b00ae002c01940578f2e015c7fa403381ee4022008c00111420f2c1ec83450292002c33a82cb07ba4acc77186270542004408680331fc200041658ee307ba0f2c33a8627054202a4005800502d239843a0811082d32ff40d891d682230004805869705963b8c1ee83cb0cea189c15082db000a1a0c72a870b1b2100ce3d587ad1f561d043524011800222841e583d9068a05241658ee307ba19d431382a10152002c8058679000a004434786910d2a1cfc0198e3d1f263e747ca8f9f1f4e3d0c22586b906ee08744568fa30cae1d1c472403387b20f4c348869506fa1eb40198d7517fa03541c782fb1b0104368048f9901ef1e647f5400b800212c400540419fde1e6c7ce403b90363e3c94340338d1e1a448168ff30f263e7a000c001008200cc01d82431fa500ee33480111c8a13040f3810d1fb500ce02080330002001401d8faf1fa6112432c866901ee09b47c58ed91fbe51e444f81111fce1cec35641118cf21a3c34886951fb63f8c7a586b90e8e087447140f780023e4c1198fcf01ee1a443c98fe281ef000407b866900661ec43d787ab043e192c5249241148a1b142898a3681ef19a400287b10f5e087c07b8a350c9503de7c983d307b21a4434a8fe310563d2a069c7ab0f5a02663a08e4e80770264280804100223edc019803b1f16029c95e872a807700ec32c8011000a3e640698f5300ca03dc7f586210636207480492970ce620940d393cd02d2431207bc011000a0f4c3d683d9094a2fe46ca857527fa36344de900d0eea35d2069c0111f32001410f8f5d0d423ca416086731d664024030831b1fd612944088bf881330044020800507ba0f4c1668f79052e3d4a020c001008202647d785011f7d02660208099000203dc0698e451f26189480e40f781ee034e069913a81ef3e2c0008e451fbe189495140998082000407b8fdb013200047ed808b0d46001408884c525de3642088cfdb25de02547f34099807600cc00080050f621eb438487111fce3dc404c8f4b1fe204447c987911fc61a5c38382a726de06c404a8fce822300047c58095255103de0208033000a03dc7c58501205204443849031012a1e547f9411182223d6c114862882234f941b6928e81bf019406f40f78082044428084a50d4600141e983d91f3e03dc40889c506f63c347ad8d7506aa3b12088c0410a023fcc3cd8f9e81ef1a7480340418066193c00286b90e1619ec02082570532092407b8f6d1c72)) (q (ReplayFast.packedGroup 6 0x1bc7f3815d1ffa122c02f87ad10763d8c92f862f034e1e041a6836f01ee45e20d3c06f1fce086c818815d1ffa122c0008f3d0cfe017c2e485cf0ab616144958805034e00e4730421b80de3f9c0ae8ffd0f5e17243d685cf04363d8c99e815d015a3ff210dc0ad0916168a0aec21b02ba398210dc06f01e23f9a0d3c0011e7a1ec43d588ad11664ac447888e7034e09bc384870b0dc24092078c48f030d01fe6ca876f1ae901be03f8ffd01e201bc813901083df19c4794406f80fe3ff4078806f2076150c18340f1830e3f2c0789011092a398403f8ffd02bb4e5402f40f180023cf47e5804700fe3ff434993171e2603c4730850308be48e476190251f1a0b2c42a8821032a15b2078c69300fe3ff42e185cf00f64f9ca36407f80de40ec2e483d307b2173c2c7807f1f9603c478985870ac20bc47b1838506ae37ec2488493202212bc73040f180fe3f2c02f80f10926201473040f1803a01bc81d878f20221a4c3d887af01e228cc32540f18cca1e2c81b40ad8f1e40ea03fc06f20764efc3c7901080df01bc80892bd0d3a170c2e793bf26fe153a037d3fd1e26017c95e8ffd00fe3984a198f630d0201bc0c384911f9614040dd85032062409476186b90e160ad4483407fa7fa3c4c02f92bd1ffa000479e803900c6067424b80971036494c41d8b351ec60d34731405f80be3eac03f895b20761e343c9903708ae3ff203fcfab00021ebc1e587ab0f5a0f6480880ad0f2e408c7fe90370efe18bc314405f80fe03c47f382f100be404405690230ae63ff202fc07f044203c47f38f290d42017c7d580011e7a07bc730803907a60f643328667206e3f2c07d8855114e130c7fe92cb1d0e0dfa078c01d00fe08843d887af01e2404434a815d0c9503c6236807f1f56000479e81ef1cc200e43d785c907a61eb41ec85cf091e19540788f1306fe05a440e92b1267a189411640f180fe0de4811407f869a3eac0008f3d03de398401c83d30f5a0f647b1837d06f64ff47f393df10b62184958882101f6175481b8ffd0c4a15dc11693f10caa404202fcfab00023cf40f78e6100720f4c3d683d900be0d34078807f1ec60dec0be80851fce4f7c42d88612562208407d85d5206e3ff49f886251b8e404203fc05f00023cf40f78e6100721ec43d7807f010e093c1268ec31fce0cbc0ae9011091e19fc6b28cd101e64c2a0aecfab00023cf40f783cb07b219943338ee7206e43cc1928d7081e30f4c1ec837d01060dfa02fcfab0b92173c02f808701063f9c78980f12076163446a40f18f5e1eb4583405f80be40ec0788b351fcd03c602f903b1ec63eac0f78e610f621eb434680f110c2127ca7182a71e2601f47618925056a3e3481886970e5a1c1a078cf630d1a017c81d8fab00023cf40f78e6100721ebc3d68821114e17547fe80f1206e03ec4269253093e538c789807d0aee3b0c3c382b50d2e40c2078c54312b63f2c94e901080bf3d8c02f8fab00023cf40f78e6100720d4c997885b10c24ac445980fb206e03c40428fe702ba4e6a078cfab00023cf40f78e6100723d8c02f932f10b64ac407d903710c222cc41083531e2605a40cd809102ba3f9c23e80f082bb39841bb90f30a863ff2078cf131ec6017c0008f3d0072086c1ee83d301023b0c280903105b20ad453a8cef1b9a0574078880a88af00043d783cb0f560f6422b8e2a8c53115c9a8462580023cf41928323206e151c7764623803a08843d887af091612148088fcb0d2a199c325462180023cf4245848520223f2c27981bb1d2e08ac81241ef8c423d8c7d583d307b207bc03a80771d863c4c1bd835103e233320f7cfab00023cf41e585c307b251d40f780a48c433eac0008f3d0796170c1ec8da128e207be74b804b1dda0d040f7832303ba31ba2d7c62f0ef9168e34b925e8b170f4c1ec8769105515c629485a10a9d14de3eb877c88b70f541e38340888b449482c818d20c10db61b28bfb072a2fda1b2c397073235ba1b0c01926e10d560e68361038d084e1098c59041a2f7a109c1fb04022f2200ec36d06ca00741aa8a41042608644a643558a6e0d521b2c36506db10041aa86350c8e07ac22d844486cb00741aa89d504260db21aac01d06aa259c4a381ff12a50d5600e835506ca26821aac01d042a0d522abc2ef0e35114e30387d8811b10a43ef401d803a290404684528a930b9c20e9232897f108425f453f873a4b0a29ec42305f64a0a286d10309db45ec15a91b0899b1f9496f44bf873a4b1a229c01d097d114620e888e84930fec2dd408da9d21432017c4cd030d0076124861d003900961ee84ec803b092430c851d0a6e14f4124863d004a007430a802f0b5602c4051808d13b22694104896c811b114c22884cd24da0234807453d87f648ec12485470c2a00ba1b6c537148100be017836c8a6f16b412444578a8e0d0221fc3f7087d111622884570286111228dd0930a364272293c653008e53c2292c7bb0f9d146e24390ac8a230cd42a38ba88a1b27040fd89f684270844109896689ef0fe491244bf897e2902276c001053913360b68fc485ff0bec17f44c187d21bc225fc4bf1316085c4a944bf840a08044a344b5873a1102259c0f322090d8e2038362873f0e7c790908488e31b54a7f445d84ea078a22dc4090ecd115620481ee887f0e7421f44458bde155a136c3f704d9) (ReplayFast.packedGroup 6 0x1cd414e80d51a9901be004850100fe034c3d785c90f56173c03d81a702da01bc0dc81c50b0e1204127862f02620e8c3b341318012034c03f813082db1c2404a816c80df0b6c1ee83d30a020b4403741a78012034c16d83cb166a093c2dd80a882630b6c1ee83d30a020b442e185cf042605b403781bf0aa501be03d82db00020f741e585c30f561eb44f0829b2672069c1228bcd0fee1cd40378130848b1fcc60241a787ba0b6c1e5800105361eac3d687f5034e1cd4037421380f60b6c00083dd0796170c04a861d038a1cd43c289e1053a01bc94881a784262c8c643416d8e1e1c447f99015092206ec7df40d18ba617242e185cf047e124473c40258012034c16d8187004a01fc00083dd07a603440b6848b034e0b441228e5d1ec23ce47fb902d038a0b3403982ab0c3a1c3c11b8da504322162122c00901a2061c069807f05b600940b6848b034e121c02f87af0f5a09143bf87810c5e09e42bb90f9204201dc0dc804f014509e616d83dd07a60b442e485cf0b0a025430e87090e6a1e142168279038a0cbc183807310b20bdc037885d0c4e240441b8fbb07a23a9a183c3cb0b860c1c7a3432f8796170c7df83078a8a48ec0b34245801203440c380d300fe0b6c012816d0916069c02f83cb048a025430e87090e6a1e1421685bb015209e671a8e5501aa2162122c2db07ba0f4c168848b21f23d3c13c8a551fe5069e3d785c90f5a173c39480951fee499499d942082db1ebc2e487ad0b9e3f8c0b6872924ca508404a933a82db0b2c7a582db07ba0f4c1688a551fb5034600480d305b6061c012807f1fe200041ee83d30f5a03440b681a71e46195416583070e521cd41688fdb1fae1ae41558da914a61dbc3b58244860f02543c78fce8597000479187ab04ee09d47eb8e7d0e6a354a0d3c76901a600242e485cf0916069c13c80950c3a0714165427980023c9c13b8278834f002406982db034e00961e58025015a1cd404a9020859b17242e7827704f2025430e82cb8e6a16c4037858d00ee278213ccfd92041069e243848b0012034c03f816d0d4e1e240d380950c3a1ca43c2842d10b240a42a18fbe834f174c1e585c90b86173c8108ff50ce21534313923b1dba532411f416d9e96122c2438f4f02273d1c2a192ba81a3069c722407f81a6002408982db05e620ec2e485cf00fe0dac0c3858d02da03440568e5d1c8a38b424585631c92355c04a873501a901fe41d93e500fe061c068c497091e05b47e78fe30a86034203fd3e510763974722807f034f05b4245883280ff1eb403f40d38012034c0d38f4104f238e4089c1130372546ca2a4113859602a40e28113030d0b2e03c948684f30f741e98187091e0b347b841a784f238e40d38f750387125c0c341a7834e09e471c80390796170c30e878501e23dc495e8f89059606f40e185bb1dee48ec1ab8ebf1af10b2e7c4824107a60f642d885751dee0e1434583571d6235e213cc1a70d021eac3d68187049e09e43fa87351efa0b2c7ba81c50b62156c1838f7100e6121c7b685430a8a3e1476780eb01110c1e0e2807b257a15d44f08f891dee39d49e288b085971eac24584910f1e1e547b88f6d1f123e1459a839d269d09e630e8f75091612447b88f6d00f6521a127c7ab0f5a2e643c240d381a6002210dc5031d5d044e0899020834f00043d587ad01323c620aec5c30b9e519a089c5c90b9e50cc2c382f081ef174c2e485c30b9e0aa4a8f40d5800238c413b8e5080df000406a806f1e5d035613b82751d1102b600083dd07960a6c9e4802480e31c4432c804704ee5452037c2791cd9017e004803b8e761aca004c009015a40440378fe70b921eb42e7805f00e200ec7fe848d1cc20c7432186b31e0a148c2c185951c3100ee056901100de3f9c00480710cce17243d685cf2a2251fc34a903b1ec600ec789858d0ac6366a038c0011e7a0f741e587ad1f9612147fe9239096e3e3414e902504ee357202fc009015a40440378fe700be17242e780710d22256c06a836f04361612038c009015a40440378fe700be17242e7807101ee160c2c68f6302ba00ee039951128561a3c7309031247212dc2798f8d204a3a5c089803a81d711d4426407180be01bc7f380ad20220024038903b01d6069c7fe83d307b21dbc6bb83850d2a086ea88815c834f3c4c81d83d307b2188c7b1838506ae35da075c009015a40440378fe700be4e947b1876f27be216c95880eb1ffa12343108e6081d70024056901100de3f9c02f80eb02bb0d2c87940eb800203ac79e4071815a40442ad80d500e240ea075c5430a8a40dc0448eec81ab1ebc3d686910ef901c605690110d6601bc7f3855b00be15742b18ffd1e2606f428e85b080131eb4038855b00123d8c95f924d1b29002600e80ad20220024818868f00e2156c0378fe700023cf43d887af0f5a28cc6ca864b0c9a199c7e580eb10b64f7c1a687750f0e40ea004c0ad202201bc7f3800901aa11e2004c6eb04820f741e98f8d05a20022038c0ad202201bc7f3805f1b1a0574818868500e222d443180f71ec601cc12382f71f1a035615387ad0e7e035207bc5c90b9e03da038c92b08e63d8c03893a51e25057600e8d8d015a40440378fe700be000479e87b10f5e17242e7868f1466192c32686671f9603ac456892b1ec603de9d2883b0b1902b60ae8ffd015a))) (q (q (ReplayFast.packedGroup 6 0x342032c0790de60a9c12a405f803a08843d887af0ce2192c34f8fe08083088424b848f092a3fd47e781ef1f6500ce1108e491cb2122c2488e4503de3902008c013004a002400083dd07be0f2c1ec803300820194037805f00fe38c47248e5909223904338854d0022189c1a08e291ca23884151807080ff00041ee85d307be0f2c2e485c307b2173c24b84951e4e3fd47d986710a9a004431383411dba3fbc151823f00e30c8c13d8d4e80df3e5424b8e3c80cb38d424b8f4e80bf00041ec83cb0eaa0d0c1e980651c623924192848b00be39149fe837b1c5a0d446b6406580020f641e587550686125c2478f271f9e00e404580fb00fe21349fe9253291a3c0a020c06f0026009400080330f5a1eac00483cb07a60f647f0921500ca010486840658a9a0d049a740418e120004032879b1eea3c9c7a78fb30d0201c439a804080cb3f840008f951e3a3da471e8f431f22195406f868100ca0a2c03882a71f3e0dc4020406f80121d0400487ab0f5a1fd400980251b2201bc3d58d930f6214546c586c500821b7c444866b014d01be0128001013100ce04880090e82009400980090122061c0568f9b00ee0f4c1e5843d012a00cc037842f0f363dd2019c00107b20f2c1a083d30b861eac2e78d731ade0df404b8032812b0f2c00083d9004a0d041e9843d0026030c04a8d6e81870e44037cf951ed21244a43806e815b0f4c1e5843d07b20dec05680c301a63da2061c0c301a700041ee83cb07a61ca439a82d1053a303a061cf4106a23bda056cd73199a080c5a4409987960f641a08d71012b026401940918026009400083cb0b861eac1ec85cf012202547cd8341012e3f8204cc7af0b861eac2e787670ce2154204bd34f0aa1025604a87b107a61eac1ec837b012e3e547a78f0306a2523442d92b125ca3b742a68fb3026a09bc64a8fef030e026481081f10435025e1ec80010f5e0f2c3d5879b012e0d049a68ae0812f15345128f90812b000478e879b1e4d024601292150025022e7ca83251fe901fe1ec83d306fa3e547a7867d1fed019e033807f1b5a1b146d7407f8d961b1c6f540679bda36c43648df080bf397471e83d307b2019c71a401380be004a037c42f1f2100ce00080331e3a3cd41938ec880673bac19283291da100be331872f0dc1004e0128009005e00cc7db8013030d00ce0008f9907960f6403780fd006501be0008f2b064a0c8c804854d1dc1004e0098fd307960f4c24292d91fd5019e1be867c80673de40008f2b015a353c13b827500fd004e1e983d900260bcc037837c80273e649f2806f1ea640341a98f7907ba0f4c12080330e524014168801280673e6404a92da805f00740008f2b004a3e6400487b107ba1ebc1e987ad07b200cc7268039005e3d4c032806701a601bc806837d06a64cbc5168d7f10b64ac407d90090116192c34c90050e821b5c37789691ac1022e3d58d7d00023cac01c864d0cd6317c80086c70e8235ea037c7af07a61eb41ec93fd0d3a0dec3bf406780120094019802f1ea63e641e983d90b16403403393fd036d019e0128f99001200cc0178f5300023cac726806500724e4c7e9402f830e393401780d300ce3edc24980c280cf08847948f991e0e066c03180011e5600e4338900901f62154410806f012100be7cc802f27fa0bc42ba92db201900be0008f2b1c9a00e47cc8fd300ce034c017818b012e207494b92b101f640240458fb70cc24eba045c0010f5e0f2c3d583d90a9a19c41a08766805f034c726808b005d034e7e98e4d091a030e0228fea811700047958f9907960f64045854d068640241928c23036215147f5408b80023cac7cc83cb07b20d041648ee0806702a4004802500020f2c1ec8741006601ec04a80c301160d040a280a4818701ec0008f2b1f320c8c8d68ee0813334643638d1a81170f2c2e185cf26fa06cc91d808a80671d0404a80011e563e641e585c307b2173c01981b306823b8491d83230117154477080011e560f741e5804f0376057480084ef1d0a0a8c0ee827b18fd00ce7f58fd300023cac7cc83cb0b920f4c1ec85cf1e0e16140e481870abe012c24294711f6e0dec7a9854d06a20d0c80483251bb5009600487ab0f5a017c012808b01323f4c0198e4d018601d405481c51fd6061c24294871f6d030e7bc80c31d663f4c0198e4d0b92173c06981b9038a3c1c59c8fea81a700cc0548e4c8187043c759408b80121eac3d68099004a017c00480331c9a140c7598501200a0bcc7a984ad1ef21a1ca6f8e8480671eac3d6803301323de2037c10b235d00ce0008f2b00720b6c037883b201a0bcc7e9808b1fd6025430e87090e6a1e1408b9001085a00ca045c0011e5600e408b846e80ff3a149e4900080df3d4c03282db00023cac01c83dd07a6045c03782d1200a0aac34380c31aca167c7f580950c3a1c243c2842d10e101be7a985010e523f4c04a8feb091a0a5a012c00901a601fc012818701160b6c00083dd0796123c24a806f012a187438487290e6a1e1414e842d01aa3d2c165812e81ab4af406a81131ec1035634080d50a0603da06ac065022e21c2037c48f092e0b6c00083dd07a63c9c7a78fcf00ca045c28082d11fe61c3c15582371ad209dc39a8fee804b009400480d300fe140406a806f030d035616d83dd07a60b4400083cb1c6a395438782ab1ad2) (ReplayFast.packedGroup 6 0x3cc0f982df144507ce3b79102836f00bc2118a26825b10842118a7314e20c34205899302aa0e2c096887f06b104b6210842314e60e2c18683eb10f20cb4093812d1752271a0d3d4e9139906165118755034e00bc1e188e1034e19240178425084218fc3bf86c30eaa0f0ca0284250842108c3aa800b030a102c322863f04421fbc21987d5036e2a5c5518aeb143e29fc1f5830d071a0b840e985fb04ba46448bb918d1ece0f0415a8357109607ca0dbc7a90bf206dc54f8a81140229cc17085cb07d6074c12e827d127106de2fc821f0ede4c5449e886f041a0e347d281b6841b08845388a8f04ba0b8427682b8836f1dbc1f5838d083246441389164830b2b945088a9d14f6061454641a7805e108c2108425036e083412a86c3084a108413c827b0eae2a5c3009123127224a47d489c929d2069c0fe825084ab192421284210c7e1dfc211825504c609a4363827484d32bbc5498a1b154229f430083eb061a074c2284255884a10842118269041a09e4291827704a909ee3ab8a8084f31d5c4fe42778eae08040fd81a729d22722134c6490c7e1dfc10682690d9609d60018757152e1dbc54042698eae2a1a106caef1526286c5508a7d030b0fac0e9860102db097420c402f82da061431b86490f561d9c51183cb08861eb410687f50e1200bc3d5819a805f001424187ab0c8a088410f8f351ebe3e1413a82771d224064754802f09aa13d48048fc30d02149a106c16d0796110c51181850c6e05b43d586450fe61b84106851504d1083631b86490f561d9c80c8f7d04c60bb4128418582da0f2c21e820d0c7e18dc356816d073a0612106c16d07961eb431f86491446292c4aa843d073a1dfc1068a2d14861dbc1768f88841b1eb452583cb0c7e1924112821f0efe28b43b78185201a0d0c1a085471fc1061651686490f5a18fc3bf8a4b0ede0e8c4c6903b0fe610041068a3c82db05b4111822507fa0f8400686c3076a07740c289be84d309a457386c915a509a636586c7159d05b60b6826904f20fdc0cd86370c92087c3b38a23236609dc8ba4279888609a60b68223044a09a41f081d513e626fc5238a2303f61b1c51e87f3148509a621b83fb137e291c51186c71486512c0c2ca3d03f627ca0b6c00d24ee0f8c1fb83fb02da10dc0c2826882db0fec1fb83e304f228a44df816d01560e845238a2d0bc61ef4493887d13e607ec0958a3d21d628e213cc3fb1429083610689be84d302ac32286370442088c3248a29148e1d9c3ab917d231e473c370871f05a2474c1558a26830b191431f86370442192411289bf1452291c5118fa91262205c1348397071a1b844c68a2d0fd206149ec837c84d3291c2f18a290c6e192410f87570ece46ac8b8832308b9098e547875715cd0956546875715c509464bd875712bd068e0d19056849f093c0d281ad035e4162127c24f2106068c82d424f8356068489641998332093c0ca81a1224d093e0cc905b031a418a122c97703fa285a0ccc1a5035a066482b4241835606548a3422b925e24cc43488191b7a0eec21841e783ce08ac502423f8c8a18dc91f84050dbe3bfa11bc2e905de2992116d2b91e2d08ae10789b88437086c0fb8a1b0d8e27e210dc9eb0d8e270a109ca1703ee279a0c2c221044a06120f7c01b0052324436980e68213006c01480e3021238720f3c1e703f2080c4a441e793a207dc4b141dd83aa1eac2049276836f295c3ab8a6a834f26543ab89b282d307540b4419b945205b63ab8a4682d310841fd927682bb288c06389be8117022c3ed41478ec653620a2c0cb0192322a09ccbb316ca2da43628b6a826b4f9429e41318532422a097c01f002a0392095c163071a1dc420b925a822709a426540fb972603ec6fb82031a3103fe1f28f4881f73464a748c2f03fa2e4a012c0250fb903de20485f502960a0a06fc4771c19035630387eb084a1f72069c6070bce1f7401287de81a317a463940c38e021bf4009409f86d225ca04ec09f013a0042030c0b300a20072012c69725321aec012403580c200d40f340ad8c06510a053c7831d361df200ec01d0971026600e852e812f00743a84095803a1bfa048c01d01fd022e00e871c80ff00740954071803a04e2037c01d028d019600e92a480bf00743684045803a098a019c01d25c500c600e87c4804b00742234013803a192a008c01d00610026027807b09461204060846a800b002400280450012001430e802507960f4c9694005802600943d88011044200cc7f09215000a01ba020d4a906fe0942019c0330022088400980250012000402f8f271f2a3ecc0378f2900ca20747f093fd1e0605a40208e4880cb000479380470caa1eac94b92b10a6a04d4116808b0cd63fbc13b86c90d9601947ba405f8022004c012805f00df1ebc2e487ad0b9e4cf47f040658e82385202fc013004a000402f879b1e39017e008803300260094004805f04423ca43cd8f910e82011c032864d0f5638541618f9f0cf61e54a2c94f11f4623bc33592b11f3a1b2c09a40658e120b0c7cf870b0f2a3e743358fa280bf0bcc0084033804a004c00880330eaa4852019c22100663e548178fa309223ca43388f9080671e6c019404185e24f9405481791d2651c2019c041006608840008f271fea017c81086a11e5214043358ff31fde19ec38586b900ca23fc958822b1b42)) (q (ReplayFast.packedGroup 6 0x159a089c3f72645002634e800881ef03dc8f78489240103de24a848f23bd02f6264840904f203dc0ea85ed0f56175c1618095022614b40098091017a28ac23f801084931134227888a848b16d42d9876d0ac908fe38c890f0f9d08861c88393071a308210dc5e70f8d01ce0398485059a4e6204fc3e71e99011e023809e8427102477741ed8ac215748a241518022054406b81ec841b101499c41ef879a49e20f3d145229615748a340258d761af200dc01b0049069e00d824480c3006c030408b8036022a04ec01b0139030e00d80c281a7006c069401d803600720cdc01b1cb5057600d921a8133006c04c40978036025a04ac01b0129024600d80908233006c5b1406f803601ba032c01b00c9017e00d805e80e3006c0384033803600ca018c01b0061004e00d80128023006c008409f9226198458d404397362c840fc8b368047010c08c401b803628bc4f9820312a9006e0ae801b004613dc525809f0c7e18dc32489f312aa07f40fb898d137e0924198823f0efe1d9c0cd8a2d0fe632620aeca3d13e608144aa402b84d200ac657822a8037255400d89f3040a147451e4029a3e23d1200dc955003600a455a8203142d00a600d89550426006ca7481ee8037006c4aa81e7003600a41288954821310ac110402d925a24cc43d881927c500ae1ca83e908c64ba41dc923080530c2400dc02d0c6e191401583f90dc2006c01483fb01c610e44aa821b02ba43b2015c9f312aa00ac1028a3c805700ac084802d0c6e191417d86e112aa0c1c0ea821b000d00ae08489550c8a18fc31b864900560c8c0798205064a069c3f58ec10419069e322863f0e0e03cc0fb817f24ee07540d38eb6864b03cc32486370c8a18fc01584a7041a49dc3838ae50dde3ae2191c323040a29ea191c1f7138e0754183d27702ff146400241098c9218fc2118425084205fc21a810885ef0e541a242f38a5216842c3402d805a25520adc54b08d2056a169c76d25fe166474a406980d202bc40342cd901a22b2165c4d10a9507963028fac823304640f242c98a060b4a161c52b1f590afe365856885732ea4096854709410ade0ea860b0a5213a406742ab872e1d5c80f82688553102478a429b87421e0214cc46b052f13ac271930c847f027c11f41478b4a051a145c48d05310a0e02588a4815b1684056427d884214fa13dc5e50ae109e62f886d884ef19847bf42758c023cfa138c3b9056d09a61f587b684c70bac73f409988520262129cd3118c90916305802587fa10943f280250999089620492710dba03843a988250d6d087e13086f681a71f8c069409f843e027a111c5df1961087e203821e841b088c11287ad084a0f820eec7ab1ced06de21583e082ff191431f8425266d05a618682528213292c5138a2d0dde091204fc02d0212258c04f817f12910426016809f1292253c08481fb12e5042604f87f1021208341da86c3005a253c1fe89490f5618fc1118649044a06dc4bf81dd12862eb44b0877f0ede40e41f0842302d225720eec02d03ea253a0dbc02d129e215c75d4169883625dc3009232813f00b44bb87ab0c8a18fc32481dd013e05a4212842312c225fc4ae87070dde06dc4b987f1048b1dfc90141b7805a253c91e82011285027e0168963129e10240ff81eb128500b604f802d036d087e36a8efe813f00b4014809f043e1fbc48f83fd0bea11c439e409f805a09140ee809f07fa081410b81eb130d027e2118e6f0c8a18fc21287070c6e192453d8a11013e1d7457280f3086a0b9c3779100848b00b410fc33d042208144dc402d805a087c216934a843f48f410f402d843e10240f5802d0fe24d2a016c2450059095619d83a8848b087c20485e7005215fc28a82be805b087c19a85e7005a08dea4d916083df09144d7402d843e102411b81ef005a10240f5899d0c7e192428890eb09422aac3be8abb0b321db48d2402d805a0946953934a846f4a2c10f42218c0e1f7a10fc21f0fe2079a10fc6050bce187c2d689bf04122632106c223043e0b6c106802d080e0a6a106c223043e0ff414d802283df1fb40f741f39752179c19a85470c3d06de0db8a05129e086450841b7836e081c1028962836f2abc1018972834f271c4f386ef13dd063e0dc81c50b0d06163fb90ea82ff07e44f9416d8ed24da20b0d0a722b2063c89a412d8fc60cd2017c5f508a900b6016823712b20bac4bb402d92c62ad41768a58804700bc2128a4b0c9200bc21284210c7e1dfc0b0812d0846102c1108023005a05b41d1817f030a27cc3008a27131a1dbc0aa913d05520aac923418593e626343b78155228505b610f802f078604b4112834113e605340a48e1a82c300bc2108a2c825b00bc2108a2d005e1094525812d005e108c51389f3144628a40e9860107e605b2096c9f3005e10945258185005e108c0b081a714a204b453e41a782c200b40178421004605fc211802902061094205863f0c921dfc0d3896103fa26620d3c221034e03cc0db82df03fa26420dbd0f722060d5c87741a78f52074c4af895912861dbc47b4161805e10840b0896103ee069a0b0c649005e1094210863f0efe074c30081b70846008c01481030f52102c216822103e6257c4ac876f071a0c34404893910fe22ac3e8835d06b61bac0b08ed70a1907ce324802f084a108431f877f036e108c01180290206) (q (ReplayFast.packedGroup 6 0xd2e3f1929e84a3090c128834b13e20ee44db85ad07820cbc57843c1877226dc2d681d10f4e178c51080f515ba146456485950892113c225844d0bfe06141ab88d302c622dc55282bf09320e841e08791238d0ee610489808697179407a8607006203543f587690c3e163c2d6834b0772074c4d48983136a17fc2f187a706ad0ee61a581f503fa252a1a5c031143a26ec417851506950d5e227844b07a5094612183570a3253a420083b90fe21fac1e08af1144226dc5648a990b2a0e5c35387570bfe094446787a4877317a45d785110bd251ec2a2854708020754224844b0c2a0d0454c8af10eae3f0c8ee837f89f206421a0c6150bd251ec0ea87ad068216da1abc5e928f6075412180f515ba1eb430385b70fd603441a0c4fb0321090e07a8a3b06ae090c1a0851929d210041bf81870b2a113c225876d07be159420f88c9131227fc48a839729b50dfe407851908920dfc3f883b50a224f2419691e686ff2b141bf8a1c871714441974243848603d428c89d713ba26ec1bfc41f07bd0d5e0158357140d0d661cb87a086af03d40158aad0bfa113c2258519154e16543b68565252624ec157434181ea17f43008a0e865f18141b84243865e090c0e8844b068216541928515048a28321a0c5190486145455f433b8d4e1e72197c0f504861454566424383a2178412187a90a32113c22685fd064a222c2ca89391e8a282a196c595030d0c963d4844f089611342fe876d1199090e3d480f5141e090c4b842bf8892112c1bf40f58b4203d2121c6010bc21124227844d03a2032419640f58c061464224844b0a2a090c2f4861f057e0dc43f9818701ea2b5456886a7080253a454489a7072e1d5c2cf83d081eb203c05f87eb0fe60fec224844f089a0c943d385df09b622fc07a83c106ae286207ac44d0892177c26d88c5118622ec28c8187089e112c36283ed01ea1a9c1a08499071618044c04325943a53a44be81fd13690afe01582bf12c90c8e224844d0bbe4d6446e42bf80560afc0fe8a06857f14540158aa90486267c1988a830a3a2adc1918ab90bbe0afa191c02b0486076c19742bf87de0d62121c02b064a0cec19286030a2a0dc419181f70a3a0afc1218a1c8647180c1928515064614644eb89db0a3a27a41a086c30d8a0ed44f643418d4e1124225844d09b2230c46088bb1216126c08b86b08677274c0fb8a06864b145419283b9005625bc4a5833b068225f21e0c7f30fd62bb2192c325077314744bc43518a3a2ada192c6030a2a0c8c015832506a225921b8c5e70fe2187a1a8c9510f521454224844f089a18042df88c512de136436186c5076a25f2192c1d103a626ea191c5d90c3e00ac19187f113a617845544323864627b42f08ad4857f07dc50c4185889e112c1a8402b877200ac1e182bf085a0c94384851515ae104c1ef8acd030a0afc28a896f247a08544d3432586e200ac15f832515da148c56b432587860c943d982bf0a32104c1ef83c10a462b3415880cf196619c431343c1805610b43fb83c086e30afc1b889a70a4626c21b8c3250f660dc415f852308650dc6015842d15da1fdc1b883c1a1d62b62192c1db0832148c5748ba9064a0f0220cc2bf083500ae15f8515077200ac15c8ad48057145415f841b0a2a0afc21a8a6107721004544875707d2106421586c7005510d61dc8515057e4a9c4d38433842a25ba215c515057e0bbc4b7441b8a3a2b4220cc3b90a2a0afc1cc8395134e0cc454443d18f4a247445e849881830f4406042f38c060bca205c4c9105a14a40ec81d7081605dc23e9284881701bc00884670aa10f460eb81d90892112c7e68fb108fa119c0084329800a175a15fc32907a20afc28e83b9089211344bc84a115d2177c10a89b106622a44463892f118a136426d86cb017e211c53343dd88d609ea15fc51d06520afc4bc820f13d248f41ee42bf86520afc28e83c0857f0ca415f851d15d90afe19483b919664a9c05f82bf0a3a2ba21efc59506d50afe22483df057e27ea1efc5df0f521124227844d03a61804196437786ee26ea1eec21513610f4e124863087a314742d6832907810f363ab83950bbe0d121e0c9b1042a25e21abc1d30c02234a194c9f503a60d5c30083290782080c0ff8377247a2512194c44f089a0ca21e0c9f5040625f21abc357078227d41e681ff13690f361e183c106ae27d41dc86a708220cc454a8395254e29b436482eb013e1d8438d43c187720ae41dc83c313ea104426a85190892112c35383c10d861b24154813714de1d7c54c82b307ca0e544c0846b05de10c444c88bd093216542cf8add019e26da1e0c3b908920f3448588c107810f361e186a70aae26021e1c519030d0f0674084dc86af1124226835687730ddc4fa438b8b3e07ac4c4437f8d4e12621bbc1f906ed0de62f28bae86ef080c4a540d38856034a121c449089a283412189ba86e316641b8435787d2177c1ab437188260dae227844b0eda4bfc2fe8ba486970d2c5064359889211341abc6c526b21bc21a9c2e325f50d4612488cb0acd0d365548341156d0d2e50c834188921134121433d8b56187a19dc96500622602197c99f247a274a196c4ff09b50ca62ef86c5179d0c960a189e88647178c2ef89da860f1b147d442438d8a090a166c7eb0c3d0916122929312763d12161c42901a50946227844b02ae) (ReplayFast.packedGroup 6 0x85c10c834d0a3a3822154c2a906620c8c69f8e171bde10441e6432386461044669432386461b1410184631a110c8e6f48463254e0c8a1a6c331069a37821accca303ee348a1abc20f05510d361f786f50d4e14646fe4219843210b41ab421996a20d3410c82031a7908661a6821916a104fe202813e86af2d441a68357066a32921abcb51040a084419a8c62869b2d4470382051a450d067668cc0851b0a1414683e0866b53a410b4325840a318a191c6c50d8e36fa18ad2a71945085e10b8c4d16a207f46a04217862a2d4410b820317d90c565a88215042d01a63d783148013002403442f78012202a154c20318c5085e600821705510afe35387a285532d44124c209049109e636284de84932d440fe8c62848b1bbc36282e724961c5c1d983af24a1085e10b82490a3a085c28a8245042e146410b880f017e34fc69986050d8a177c13c916100a20fec0ea8005055210040c88d09098e23cc46342a99a5a34fc353859f16a2023c699840117ae342404883ef0dea043c054904e84f32d440c2880f017e07f46a18d3f1a6633dc2ef8e688493348c122c1fd16a1087e17e821e8487527417f40a78e66029a10bcb5104030804103cc4b03fa34f2100cb5103a7081410b8bec837b359c16f8d56834f1d5c17b41858fd60d04068416d897e3ccc13e41119752018494540f5925209a2076c7f3022103760a691608013002407a81fb13e900ae2d285eb0815006e306801a801300240158a13001200ac07680dd135503b60158009057d0376015800913c653a4558820312e9002600483250012252a049c0d901ba0042045c6650cc60aa2009c47d1c1900260b68013001216744da94e90115002691e80130b3a05b4049800903aa2624009859b0b3a268c29485f90f52163c0e9841f082a269c2ed8249127203b2049c0930b3a164c91e89a880130614004923d0127164c56d4009830a163c04980cf08ca00240bb81730022069c29485ef03aa1eb430585d7016e32ca049c1850b36033c158867102862b14564802f01261b02004c009034f48f45784009819e050c158867103aa1eb43059389250a00240e341858b3a17bc4da89b70b2626a40d383d082db004c0b6859d080217743d3844f089a265c46389271312074c708416d82da08640de416d8bba113422787a7002618440b6892711a6074c0c2416d82da1774a7481eb02860f8c3dc8755056208045548aad08c216445534201828617740f583e30f721d54158816d040e08645068461048505b630885dd0f4e1124227844d02da234c45f824482db05b40e98200848b32d426d424392e216444b54201a54e27ea0ded4e9048505b6365832281db05b43e64013802603d41ac80ed128a08144c44185a9d2281a07ac02b147d030601785f5174e0aa2049c7ab056e050c017408b9572081c50e401b8fba1f8437c87fc8027004c4ee802b13c6006c2ed85dd13b627b43d580c10b4a024a00dc02b13c6006c2fc87a9089e11344dd81d3083e223449f82010f9a260c3b4801313ba4db471989ce8037004c4ee89f10c160ddc4e9801b069a27b200dc9f100262774305837713a6006c01589e3137617ec0e9844f089a1e9c46988df0c25006e01589e30bb2177400d89ec8027022c4dd808b048a004c07a89f08027022c13c89d3084a074c122802b13c617dc009844f089a06140a98163139e0e8428489ed0f4e0d5c4698769124e4b1c46389ca830b022c13c89d3048a00ac4f185f7002606143d389ed0fca14247fd81bd1e2109e6045802b13c6081c04589ba848b022c4dd802b0116278c122820713a50916015808b13c6113c225824504f23512122c08b0056278c2ee89ed07fa004c4688883048a27c421287e529ca1c9c4dd89cb0256273a122c08b089609144dd4325840a26ea13cc02b13c617744f685d90eda27c4306801a8487259410389508117004c04580eda9d203b4102820712c903b6a74808b12a20864503408b805625d4509802b29d2080c5584013864a260c4c4802b1356090c2ee89b50026112c12289b70fca0ef2009c02b1356090c2ed89a70bba26d420482790892112c6c7833501da1b3c3ac89970026262412289b706d61dc44cd808b0d3247ec2a191de86d700ac4d5844f0896351446888830256266c3bd808b0d32481a121c02b135617dc227844b07721da46a28243136a1134227836b1195090e12189b7005626ac2fa860d00360f421b5c7a706d50ee601589ab077226d412189b707821f941e8c99f040e26221e0c02b1356262464f8425077b081c4cf43b98772266c3d3802b135617dc227844b077a159c0b1898887731e9c01589ab0bee113c22683b902a626240e98207111a267c49884bf118e265a1dec44f089a232c1b5c36b11150ee601589ab0bee06141b5c1d313110c9619283598402085c4a843518eda0d621a6c5ed00350c960158a13057f07f44ba425180ca4d5a121c325077a0daa07ac9bb03a60c92015c02b0a32094455380f5155a0afc4cf8597069a274c1218abd08020ae45418ab906a20e5c3ab83ef0d4e0aac3d28a5b122e48fc49486f115510afe0158251069a274c1218abd01ea2ab428c8aa7254e0cc42d6923d14b62a0c0688ab90fce2adc2ca82bf04d224a445c434d848600ac1288abd0772267c2d684a10a3a14541a68ab8877300ac12881f5140d))))) (q (q (q (ReplayFast.packedGroup 6 0x101491d884703aa1eac28c8187077e10041e08be307ca0e5444d82a90b4243ac051844d00660e2c0588375073d017e57a82ef04b214640c386a700be32f45f9405f8bd2101491d805f0fc604b45f282550afe20fa04dc2030822026c22384b304b20fa43788605124e49142f48325161e1fdc97f84b50c3d0c9622386c504b2211c1f486f1125e205420280db0a32061c16a86b10dd60b6c1928bd701221cda04dc605088e080c04d8b0f04b210142f4838f0d864a6410d875517de146430e81870d4e0cec15480b1072200cc0518257092d0e4601980a31e3d02c6302808b01624a04a39847b0b06162408885c686773d143b685951276204c19d438f8406111c04d8b0f04b217a4202923b108e14640c383bf07220aa420083c10b4209ec29480130eaa05f41c743918d4e3d143b68595127624f440988150f4610bc358409b84b2101422380d3064a1f8c6c786c3025a1d54250858f00be2bfc28c809b030d0b56353871281371a9c358839120362432023cc030136111c1d88047181a2c0417683f304ff1bd435383c2808f177c224892f102a231443484990f660b541f38bdf15ea09fc06586b109ba18ac02343e789321ecc16a825904061044231848881372ffc601809b09660f9c223d34916150f9e1f38259251617a4204873d016e1eac24d8c0d17ce2c0417686c9083e111a24dc3e70932104c12c928b0bd2102439e80b70f5612fc24d8bde897f12642098259251617a4204873d016e1eac1018af909371b24223c519030e1ac4484924525fe10ac15443e784b210241f38c3d01a6305a1f3c3e701a62c3c1018bf487cf2bec1018be08137026c1d8cc3504272fac1018b048137096425982132516111c05f809b17e22f9c5ef8af507ce126a04dc7c9054e0c141d884bf1872303458086ef0d9203cc880809b21fd12fe300820316162be436483e710c912ce61d8bf304062c32223c259088e0ae45fa444784260a9c18283b1088e30f458087e30965111e10182b9161d0ec61d8844718710ec617282e1181909162ef86c5048a041c1d844b9a48a3d1225bc5e50aa512d62d082a8895b1a44a01449b81961b2424d8864894f2f145ad8be0871f2bd457e8b0315fe1804353838e83e71fc430281f2894745840ea860503220be224fc549093716cc1d8449985d60bbc57c40b1880e1aac05886db04350776130842703b904c678f82570261125e1459096864b125c60b832515f5125e17282e71601125624a80cb01922f2224acaf3019a2be2248c30b08023052247c60115f6342c1f7848988022bf2243c219108d09c63b48270890705640ab8d10886710cc40f4479873a52aa23bc4011a0511d60ac8157166111ce1cb8b7e814f1a5c05344718d92384a237cce90d96352a236cb11019a2caa234c24d00c9119e63386c518d1113e1ce844e88cb1d5c6584461a03e231a22fc6b1030d11763648cc488af032c75642358eca053c11a42d58d8a1b2460940c18d8a1b2467540338f5610ac26885ed03aa0b5423d847d0066030221ac4350192032c63e44358a822c5a0a2c145164e03345b643bf80b20efa10bc2ed042d09e62ef8278856f1eb415b4433886610d21e0c4050781044e210811288ab1a5c29b445180ea2972227c2fb0c1d08b6304822c889b18246a3422b87ce08aa225c40f0826104467f44498d8a16f2060c0650181111e16e8c10887b03345b04435886a374c1768da2886b0b9c16f8db884d7134c135443385de17141748da6805f0124017442b83aa39ea1efc00d07be310a20dc76f16e110661db920c882b108425a42d58f62133a14ed2b305aa0a72205c08b0d550fb6210806880bb003402e83df8d86357a1e9c06f03990f4631986b4879b214c7b543c197ae0862051c52911b60ef405143bfa8a215343e343bd80ee01ec942402b8c1200aa150ce4305410ee631794a4850b174414241358a1e04d214fc8d7053d0ece03b8a5e850b173c1df83e083c300041fc828503c1051e2f68146871714a42c18085259d0d66339829c86af013ca2842c78a0e0b1a0dbc7ad04c206da1a6c40524750c9617182ef183508861108324866b0bbc1718cfa8443088419a417b82fa05ec008433587320e5460f4325844230b41cb8dd8862b033c61982b085ef14a47064225a38e45340ce908881ef03dc28d402f809600ba10fc21f044905ce0bb81728433035c10c41dd862607720b5c07b02d505ce0b98010840f0204008420181da0aa43f881d316a20c9465241d3855253a41008b5103a61474103420181da0aa45a882010716074c1b442018fe20802154cb5105520d5c1ac42a981da2d4417b8203042a0aa217bc0ed16a2348c0fe923d186d0aa691e8bec85030bdc430421981b6004210bc0cb0d920a02076c2a916a2086410b8335037a0d340768314869b2d44154821707650cd66ab82e91b050c561a68c76842f085c5a88cd303ee0cd463b421784321474154821716a20c5417782031a7d0c5669181f706290ece6ab82ed1b310c96108832486ef35dc3b78d9a86e70dcc3a78c8285530aa45a883b3042e53a41bb43b3997e07dc6a043778552382c5a882031a810dae03b818885530aa45a8834d83ee334a154cc77042e53a415443238d4e1bd2154cb510646083c191821704322d4428a851d05510c8e191851504310c8e5a883591bfe) (ReplayFast.packedGroup 6 0x2e249538b5d196a017a023d4e9003610040fd8de303f6240c5c2401b84ba090c079801b0896011c9538cdd01fe069c2ef85151a75097607982030486011c079801b08964a9c28e842d086603fc2318bc10d8e2db2121c1fb003603cc1218cf916760ce46a44243803603cc10181fb16f22ef407f82dd254e2d9a00dc01b0a3a006c65980bf01e6011c953825d05be090a171c6c7045609a216fc33507de146428a82df19f633cc1918cf485bf0e541f7840f06a6069c44a85df10ce34dc3158ce484bb090c10180f28487006c121851d01e62cb42078047167a098c9538b2a8487006c28e80f30822006c21680470f664a9c28a84330272118a00dc1fb01e610b402383ef0f661ffc121825d19f22cec1718757072a069c97d85b90bbe225c69a8813247e14846738d2f039e165468b801b0f410976079820303f6011c07987ff048607ec02380f316f24a9c6598b67017e145c02f8bb0848707ec21687b30ffa0da45bc8bb905ca098c0d38b670bbe0c7c5d8417d8eda090a079c25d0a3a03ca049ccb303d6050c092809302ea071c03c817c84bb53a40fd80470eae37445ce80f3254e36dc16f825d0976145c70040f3a9d2358ca7480f306be011c69392a719c609743ab8cb516f503cea7480f2860b1fdca8540f386be03cc19b80470f664a9c6598433060a1454372880106e643fc6dc86cb1c050dce18284330f661b9440090ff0d8e1b146da435f86be53a45b9435fa9d2011c1f78b9f254e32cc2198b61017e09744358268866f07ec02387b3066e0da4a7487fc866f07eca748b9c808f0cdc28e8046866f07ec19b923d06bd011e023923d066e33f41018b7c808f0dd419b83e5247a0dcc1c48d4b008e225443392a719d6097410b85151a710e261ba8203066d0dd619b923d06e632cc5df83e5008e225443380bf254e2daca06851517650dce0fd835f8e462eea19cc2e301fd0cdea7483370a2a0ce219bc1fb066e48f428e8e0e867307ec91e8e0e866f4a9c2198305247a34a45d08dd50dca38146dd8cb301e60cdc40090fe83f707ec75a421f86a2245448b924510f24f5c3e640e181c2087c36e833886b30244108d2d70e0a08421a0c2e905de33a214ec4110539084610881ee866732046da42d585aa0d0214cc5ed0aa60efc2a7410187ee0402108d2bf04210a361f28332847f0004146404787ca011a0eec1d703b908461ea8372805b0f94016420589620a62015c23f005507ee10881fb1cae0844a7482051625084672b94e918ae0844594425584aa073219dd23d1b110cde3658470806714a40198e0c80371da4214801a866710341c441718b4a49ca092c17102490cae0bb8012813f04ac490809e864b05145db409f871a1dc404f42d58eda1dc464e42bf98b253a4671429d881a346a145c4571d3e339202ac0551865095e1758b4a84971db46bf41319e3e04c412b828b049509fe1748d5884f323ec13c870d0e1e482213cd2130e22482a139c769123109c60b18ed284cf0fdc20a425580c2072a0b3c40102cd010602081c0848b03240638dac829f053ca5542438ee22e5a11fc5130009088e2d283d283e71d5c3d08915122e23244948266839f0c341f58895039e21e419541cf8f4e224c44a8887125209ca0bec3c52909052e00c8015031104ee02c846a825b02140c04125862604ec0924101873a0c3c77386ad06be1a4413e408b81164bf2058c7a9248a21b444382710f95027e2ca82be80cb0e5404f4047872a073a014cc03008e00a4a1b8065020202c458241018052019419281010c06179487585a10a321fc40c3800501460e2c35386c502fa09140a581f301d21254372812d066e411a0f9c4230a5216842f2860307f20bec13083df053a0f847aa827b06660d643a5417d8d8a179457a8af3060e249c4979245102a0abc358876905b60bcc056800d2571052e1c884a682030194192825500620b52032c18500ca31245f58b05188a45844078051005214640c380050d4e10ac04d84fd24de13ec2708c1880cb00a487587f1080216848b08127101e014405f81850bd2075428c8187000a10ac22684c709a213f493784fb00ca13840be81f30446052c2ef823f1836309c617838d020108fe122827911221242111cc2b18aa30c43ab822283e72c2c1ba8b0e829731445f98c1d0d4e026e37782e7047d00a628e81f301da00a46228b05188e026c058cbd103ee2faa04dc18508022fac6248c250eae0cec28c8c3e805307cc076809b18a202c462983250bbe10045f88029184d02c60c28324813709fc0f980b1180e2f7440780bf0d8a03b420085df071e127c8b0814b07f62f5c20f839f182a026c04883c1048646a21cfc0ed061612e4493438f95ea2bf4014c75707de00a2058c0b105ab179412a838b0b6e109430380d50fd61b14375861f0ed2163c2d5838f030e0fe435382d5088224341c38ec6872307dc5e5438f8dca03a424a90ec87172c345f981f717b10dd657a848f161907ce0f9827e864b2f54585427f95ee2f1c0fb8bdc84ab2c3c5ed81f717e9084e40787f10bce0ff43d5873d016e128a096c3f507e62f2204dce37013502c60c28c08808f011c28e8c028137177c46e88c71815017e36588dd095624ba023cc03008e2fec109844701362bd4177805f17e60fa413f405f8136111c02f8bf50c0a2bd417782590bd2)) (q (ReplayFast.packedGroup 6 0x80415494ff01d90d7659381f917450a0659987b30e123a3c5a084130fee145402184c1124e491497f828086b7329c0fb8d2686b334840fb8ca086a7083c101846718c108ce119855f0aba450a15bc2b722aa158c9074351a27e08cc2b0919c868b09841fc842307c10d068a891f50ac247fa047c08f030d084e28a8212867b1454014413f89ce2eaa060c0c1027d01962008064866745248df819d210907ae0f58dc4848b0914199433b873211ca10fc1d504172f34105821b966607d458e41bba532187c0dd94a2840f07341278028823f047c0918199838e06620e7d451043611aa071c5e701c5059e03d84f9059a12020a0c17d16a1038e0b3814101e502ee05d8206816b17fc0e74053872e16643b685fd043d00060008053051e038c0ec80b502250ce62948f54866f16b40144335866e48ac19a9236866f0cdc3c48795243d0cde916878b24210cd63c7921c86672c640648c92848b0914956428b851611b459b4199833200a20d1c445032e068a198d0bd2176157c85f41f38bfe055c2cc839703e5082e0ff820b16210c967de846a8647006c7474041861e10840204173a9d205ca18fc3f708f105060a08064862b01ac92982e8861b065482e43058c6616ba175c2eb060a356c6cb43058d8e1b146aa42eb854e35643658d9e83d709bc0f5832485af0b5c1ee42e98d0e508a172c1a1032a44aa171d05f031a41a216fc5a11c190b760648333018e328216bc27b00b23d62166c5e51059032e2d080ad02424a12064c0c9019631b215fd2b30ff507b60f691bc856f15742af915c8463348c1698d2a829f0ffc118814e85630ddc125c7710495086e338821a854f34dc153802903fa2d52153cd37054e080c5aa42a79c0634dca748cb703ee2d5214ec6070599098e1cb8262851b180c2d38370850343ac076426988764212131c5fd0eda16640f9425f8bca0cf212ec0f3048f08ac07d8243a9d20192115c0f3008f07f4023406580ca07dc02342278fe243aa0fdc59906a1068e2229125034507ae0a280c7197507a664286c7197103060608ce50d8e34e209fc46f1a6d04ae644845d196d03fe09c83b5025603fc364813e8287050c07941a799b607f45ac4173808e03cc0fb806482d34a9c1d591a882cb407c3da416388020152098c131030d03de07b818682b713e42eb40b380ea02cc03789e0805307ec014414383f60da209fc1fb177104ae0fd8bb081ff07ec5b340fb83f6300a07ac1fb1b39036695c80ac81a3187426240cf968231ac1078d2a817f02cc7354093812634a204fc12f28e9024e0fd8ba11c1e07f40fb8c3b195201fe2f4925d00a9007e00f84d102b501c603d848080cb07ec63c40558be6147400d81d30be60154032923d0b4e180c2f4861f0fee17a42d385291966236c15b831480cf019c20c83b723921e4c91440678eaa23a41db920f0f32472a032c5190be5015600d81d300aa006c0e985a9028607340e38179074d01560a182b119661694067805503d2071ca3780d902e5011e0fd8cd4805b07ec023401b880253a412185150486147400d802d254e48f4032806726c601c46878d0d1a0e0d041918d0480e34a9c00d802d247a0194101806780ce2e245c18b8716ba2e0426082eb24921ac2032d36316fe379c6ef8de51b5637741768322805b1464121401ba9d2006a010c38d02d1006e121851d0042090c91e92a7196602fc032801b072a1d5c0168203068201c420681a7068a177c28a8ce480e30e5407d82e319c100b60168b3116562cf42068262805b1d5c208802d025621fc494851502724ba2016c757072a03ec1f88b5e803701941218021196602fc0f583e3254e006c15381db0eae00b415f8b331a22349c50182ed0d8e2dec186838d0ee209a41dd825f124e24b4497887d10f620541ae835b285205940af8715048e089c140402d8bfe00b4038838d0ee2058c0f98595078501c607d8db305da1b1c134892f102a1c6c35385191be500b65c68b9f16c200b40954065848648f401080710b5a0a749538143072a019459f8d1b06820c343b8828d112621f41ae8153074e0722032c20308222e545df8b6b025622040324071848648f40108df91c2634a404f83c2805b03d443f4021848600842f4923d06090086121801b0ab60084016807f0b5a4a9c65980d1017e0c240388395012604fc07f82031a6d04fe1018ce881270e54177820305c6331a03fcd8700364a7c0168021048648f400d855b0b5a4a9c18480710dca354417686c72342165428c8d8080e307ac1e38cb3024a109c0f4809300fe1de4a10402d8676008491e820319b100861218021169601c409f8b3d16560e543ab826905d61b1c1158caf005904fe0108b4b00e22d0c208826316a901c691e8b568043090c00d855b03aa1014038813f036e00841ac4243a9d217ca0e7c76d083e50fa0d3c3ef08620d142dc81ce81ff0ba436580cb04562372079c1fb16a5017e0fd8d84808f0d8c1b4401ba9d2006c023833100be37245b7820319d9017ea7480470662006c02f80f301fe4a9c28a82031a0e2e3c66f40ff81e6017c0238331003603fc28a8dde81ff0cc49538b8f1b5503ce02f8047066248f400d8de70406343a02fc047066248f400d8b8916fe4a9c5ae805f1706148c28f8b8717021b1c3538cb305ba02fc16b88671269017e02383310036) (q (ReplayFast.packedGroup 6 0x1042ad80dd0002091c5aa87eb0fe20b6c1878421073a0fdc18c826f089e3494022809d02020f84132823f05121ddc0688755007e29a413e8f9b0aee04c201fc25b16aa4b1434d80b122ce47ac8ec90d7221e196c01f822f0d0a01b2058c0b121d2433c86d90c10d0a09dc036c06d01d502c626b8b21176e2ed45bb81d124b2077c37780b1124d02767ae8254808b03cc06e883904ce0004187839d07ee52ac14881e102ba001a020c30f073a0fdc02280fd00810116022839d01e620e4133809d0b56081a04ec39d07ee52ac187804d047607840eb809d28c651040e04041907203cc133804500820e741fb94ab01ba00041238b550fe20c3c05b81130522078469280d102bb3b7c7da8e8309ae15f2089c15d01e5011607982670fe220e4123830f073a0fdc0228285016e03f4089815d8dca04e40684113816e0a14002824716aa0c3c210839d07ee349408083e1047e1ddc2a38131235a3e6c03c81c082033f447da82b720563fa425e8e4a81fb4acc07e40d18c3a06e205bc2f104a9011628c80f28083091c08040018fd6091c1878421073a0fdc09780e9004e372c0008011008a113c8c5831f068602dc0898101008209942a685c30b92001414180d11eba09f42c0830502b9037606e80f2846708cc1a8435388022d1a0f4c12f004e06020dcc353037207a417291da86a7478c9048c4123ed024e049804380862d520f6d2b91e61010e02186c5164a0f0c59f409386a607b403286c50125030609581f70181059e002816687a307d463643cf99e207dc64643c78a0248621e1c1f917410efe30d8328876f0e2c3ab8460876b107c169439f9a4605546fa4377a5161b921afc19522b50d6e3b692ff23a21e721a2c34506b60b9407890a086b742640e191f6868b42a490482e923f90cc685a9205205647ca191c3172142424451290a8862f0c5c8f181c323d10c5e935818724110c36186909921420adc848430d861a478c17491da861b061c81591f683d306e48f4412b825631b436481e885430a840d0818d20cd0a861869128814f029c3ee421b979a086a142c2470d6509560e093fd04f908ae692832d0f4506f6131818d00a506e651282b723f903eea74822b01f504d619e80fa81eb0cf407a41338ab2387a094c133025215842b19110825304a48784133a22a44742af90f4822f42b45129092821b043488691111882445a086c10d22162894889410d856e0b9488740b9a14e42b4172909c80ab02e4a748115021e045c02a851d0a2a1464359820f20a2027c86040b9821a53a408a811700aa0b6c19181330c0a147428a805d05421acc10780b90662437ca43850306b502e609980bf266a29e412a80e9004e39340e3814b08460e8c1fc80b9068a04d414283170b050436a748115022e01540dc810d037a0a848d6851d06631acc10790448543146402a41bd80a2145499a410d80aa53a40dc8519022a043c08b805505b60c8c8d6903d021a06f4a2686b300760e8c2918731054203a20ded05105ca2894107904d20961fcc28093c90e8506e60dc94e9022a043c08b8055064617940de807b1c4640f40868e25025e147c27384f1073e0cb41af41bd864601542f2829d29d20454087811706ee1e040de833100ee0434826855d20a90cc6198812f0a46147c359820f03d50dde0bb8f72837b015416d80ed06be08047a880ab0846017c0de903d0dba04ba0dcd4e9022a045c02a832300ea01f404081cb0bca0a741db83b5207e41042af8f7303720ddc82443b78a2a04ba1acc35921be0d6e86d82b721ad0d661ac90d5188243621acc2e5144a434a121cf591e1612da02ac24300a90c8e19185ad04850c0600d81d285430c041fc83cf0541094e30e90ac841f0e3c69281f718f501961ad8203041d0156129806500a90c8e2d685a506460aa20f6c39903da0d621dac117022a410a05dc5e50a524a1405d85d685df1fdc84e90b90aba429a13fc27f05da0bbc6a8427f84fe361a107c20f18cd0e7e3018baa86f3013c235862f02cd07b621681ed00fe00a410a81ff166d07b663082031641079e0f381ed2372158c8e241ed8abe07b2123c2470a3a03ca123c51d048d0da68b98c6c863717a400d924f03a5092e364845e838b07fc01441bf898a04c202fc05f0a32063a0ddc7f107fa179c0dd41b986d20a6a0c7c1c50372017c11c81bf0746092c18d828d0c060e841bc818f07a24d447ac43798a52092a18dc5b7053a14042e0831a849708e41cf86b300be06e41d081c5065e03b41bc87eb05360cb41da824b241d0ed6196838f1a4a09c46bd43b19a4a2d521bcc1c506f2017a04ec1d903ae0272053c0a70fbd0c960278324873f147402f423984720bd21ccc043041e0d621cac3590406318217ac39505ea2c4c1018c7085eb07dc17a43959652333c1078c568723158486340378bca00da1c7cd2519ad08e603f805f80be0e842f94173860a51fa02fc17300be0e9c21680f30472094a0c3c493030d0e2e2cf81868683165c0c342e9891a061a172c48b030d0ade242818684230f5c10841eb856e0d020a2c14503d501061ce804085c70b9417140ff8d8603fa065c6030195087e0c5821e80d701ac17440e381c6100a1c4c05908d614e40028fac8163107405843758fce114a1b9c3610dd10da6154803101d90c762aa831d03990d8e91f802886bf) (ReplayFast.packedGroup 6 0xbe07992a7003a02441d482210142011c017840503aa1fdc30381b702d2394c0c181211bae4aaa070c905044a06c40cf906881b704740db40d782c2035c0c9906881af06a40ce912a81a7140416440cb835a4552050c0f3254e48fc0148047003a024411083a900c20aa40c18095812a045c830821509050256079818305520ea4110861d08ea4532040c51901e5011e07992a7010100ce079840516e900be00e92a7008e00bc030803313ca046c5d440618b4203ca019c033005f03cc01792a701220ea4110840501a602a4050807b0b5602ea023c04701e60254953801d01220ea411080e1080a034c03080bb8552060c3c081e680c303cc6488061122202b2030c0f3037e1464030409581e6146407992a7003a02441d4822101c200a42028c910f5617a40ea8061012a102c30281ed01760dfc91d40bb86660ec40479083144a41fa04ad2a70752088401487ab008e11fc07992a7080a17a40ea923b02d2022e95c934680c303cc20282b3039d011e079861d0a2100760238ba901e6109c130804700c2324400e808b02220b6200ec06105064a9c0238091075a077420282b3003a054453b80850a8e15340df4061808e0cfc0798047254e018404883ad01c200a41b2801d14ee151c0b480818a3202a2030cba9008f03cc20285e900c248ea022c081008e0112040c1af02d10186079806101b6211a030d23f00c101ce07986030b4202ea030c0f3254e00a404883ad03aa0984213840500d217a499c80d7003a0bf414a828f01020ecc08d817b00c20aa409682d9012a14640798261084e0b6404885e9000a2ebc03987d30fed025607985ab0a8e15143598677012901ce0798261084e0b6404892a700520d941d681d509f6032c30b854b022641ac8389081210e420c039907e8227044c0d68b4f16aa4704084c6c516ad032e0798365069e0bbc0d691c6810303cc0488365254e0eb40ea8261084e101403485e907020dec1898151010207bc08480a900f6032ca10845526bd042607981ef0d2e05a42d082110ef9020607984050bd24ce40488365254e0eb40938451058a020406582a9021218740b4c0471f0504260798109229a055c029401d81e610142f4933901ae0754130842700d24a9c16882cf003a142c1c0837b07b20c4c0a880810196508422a81910c3d0246079840504c207548b0880f05f6108c8c380d701b605a41f681b902de0bfc00e850b032e50841c28313012106e60798169101e035c2349160832f03cc2f481d50c0614a40bf85d682f30fdc1a441718842490c2dd416787724eea0aec757203e4ba20a1d385002a5202024c017002a012412841338386466a098c25d29d20cf40fe813104ba53a40998247027f0cf401680ed068203ec05486b3071e094c84f413382620974a74833d048e03ec09980a90d6604fc1c79065215a065c134413f83fa0cf2022c04520c504ce098825d22c23e6ca74833d0bd203ec0fe82470d66180c1c782530c3e427c21d81af210904c628c825c824b06cc09940fb81f6045ca74833c822f146404740539996336466d83ef0eae014a089c1ad021606ac8834047835a0902016c047048e00b41098142805b011c2fa83fb0f8608dc0164047a9d204d43f88046802703cc2d38179024a14a47198f730bca004c27c80050af20764008806f11b605c2080c06516a903f65a78399072900c613f803104ae2d52079c25d0be503be0e1818723dd03ae08b90a681b302d41238b54816b2d3c2f083f50d8a02d42928b28816b02d459440cd872e0eda05ac6ef0dd62d3c1fa86f1124e491442486c50e120abc05a876d16a102d60fa8029055e1da4079860503b62d3c28c85a7000a02d420d80d902a609d407784e1006203a437280cd000e43b430d822c81b303cc0fa80290b4e076c5a785890a06138401880e90dca033486581f1218502d60bc92ce80ff1db45ac403180422d8401880f2804303cc0108b5100fe089c5b5407f80422d4459580f30b42179403f829d16d901fe07990eb01e61fcc5aa80b516be03ac57c8519071601fc0ea83d080ff2d54692800501e6107c30085290bca180c1df80fd00fe1da406c407f81e6168430187cd127224ec494881300fe1e745b28755027e139427183cc81fb03cc2d085e5089903ae2d0860302f20e847b992cf0392072c03d869d00de12a40ec8166816b18048918939125203cc03f851516c901fe185830701d62d72010c07f16c203cc0108b5d016a32b457c8185162902d603f8b6100422d745b68b2b1e8a24e449480b515f207d4075c40118d902d6079801b074616b40a481c918da07340dd807716d649643aa826d048501fe079842d00632cac0fc8c6d00fe07fc57c402181e602d457c801b18da00845b585e50b5a0a745b6839b1655008605a8af901e62eb40188b5f16da008459540b5872e166407580f301fa2dac0188b6d016a2caa07ec3970b3203ac07980fd16da061406a827318d903f61f783970b32014ca3e836881d703cc3aa875700162daa058cbb5164a03345b5409d96922d1c5ac8b131c5e2d5a036c20b005101160cb9082808303fc3728002807f17942d585450a62150c1a3400187ee03cc1ce830f0002146407e400181e6146407982670fe220e4123830f07ee001414280010dca04e4089800704aa0aec7ae400181e6099c41c8285000a)))) (q (q (ReplayFast.packedGroup 6 0x64c053406ba25e06840c690852702452201dc07b058e515a01ac03500d600ec1a2813d244e03c4902403b807600d4186813d066102265a08b3f01b22c4201dc19f007606a40198545035a199c00382050176089c09682a080d700d40358125068901ae09e90b4806b00d40928459064601ac0038e51011206b405d84f903220862044c11d011101ae08e800724d640040358089810a083404a818b011501ae935835f041900d605d803500d640047dd8667033501ae01a800709f20224109800704424acc281850105e2050c0f5806a8113044401a86b323d101ae8b6912124424614911913700d649540444035800e00d48488e5103ca42c4110c19f09f24b220f2c1e50f2a42820f5c19f09f2152a0f2c1eb0aea07942a282198542089a0f2c1eb0ad6394400381e483d7394400381eb05e241cc728800725661514836905d033a150c298819f064242c42eb90530112141c4268315215d00d60038219006a06742988095833e13e41944035843200d40e18fef000e067c27c854b012a44ca01ac1c3041a0884178917f0a0602ec280911900524acc909830122d215bc42d8861256200e441088e7006a09bc07490e08443070c1068fef000e056e0d7819d0a52056a10cc6a3062e04f48f9420d8176089a0f5c53103c9039e0ce81d5069a4d5c27480e682ab05540ccc18b015105560aa838b009604f4903813d01e242e20aac38b241e04f491641338266426c17290aa82670ba40e191fe81df2f4c0aa8c9a812f025c07782e9026503be83b82e520f503ae07580ef242249ac8f3415582b20554631418f9ef60aba0a7c2eb001904b60308360824706a405440df80de02a2045c123011500c639a8030812f467c83c80f12331012e852920f01e247e2022c32d241d00f66928100806300c401e86e502de0c2201ec0310d66012c09e8097037e011409086c3000a4a9c096816f08760ee40e580df03da3ed47f48187007904b602292a705e900c6359804b027a025c02280db00624a9c17a8045027a1acc025809701b600c495386c3001a06fc090800502d205bc1fc85bb077201540f681cb07460272018c6e502de00c206dc0db232e467c0c3907a812f0114025813d0d860014771866d029e003404b86e50dc605bc3e086bf0259025e4448199040e19b40c784370f820ffc32087f7074e0dbc04b418fa79222249ab866d053e05bc17a414fa79222249ab820708760bd2096d451002a22240cc820701a604fc1d3814704a1034e1aa836681174ae40c04087810a022a022c029008a0e3c0fe83b0808b012c3598121027a0114043820d06ed021e014820b02d205bc1c5909f011e069c5ab80d916250116014804b0d66048409e86c3000a4f240df804504162c7c0b7838b001a0ee484f81ed032a032a022c6b3009604f49e481bf0a0213e42818029022e0754121811f008a1b9414a8219010e11f406982010682015c12c4045823e00a40b78401075a14a4096804480970d5c09e81eb00963e6c054818f100615543df88410a521b940a7822083d7012c7cd813d0152063c401812111b5012e054818f0d6604f408b81c9009646b4428807b004a096c70682010602037c0f582f502d205bc18286de84b7171c294852b0a765084033425986820ab45a24257835e067405142558802082e1058258849b1db4067423782c6024a110c07702960292101c19f033a054201dc19d00760542067c24d019e080c0fb8caa83b30a0459f413983b20a92095c13903ee04aa060c0c10271076ea74816281bf0bd4123820f076101be03780de824b044435940df835e06940ce8529077a236c11b8125014901be0d781a5077a521a00fc1d103b614a40d281af0656037c0378005003e0882128c1af04a1094e2948236813b02745944251833a0ce2126c35d1681059e397816683bf077c0ed81c1074e1a740b48748827f052c0c4811f006d03ce09f80f28127024c0794243877e03ca068c0d101e500fe01f80f284830c94079423f863603ca11dc37901e500de01b80f2846f5224079422f865e03ca116c29d01e5089e19b80f2844b0dd4079422185ae03ca109c2cd01e507960f280f284230a3407941f984be03ca0c2c18501e507c61a580f283df0be407941e786e203ca0f0c2c301e5077e17980f283bb0ae407940d581aa03ca056c0ad01e5076e13d80f283a33d64079400b801603ca0e7cbad01e5070687580f283772ebc07941b9894203ca0dbd38f01e506c628f80f2835f180c07941ad8c2a03ca0d4c5ad01e506962d380f2833f1814079419d8bca03ca0cbc7e701e5064e30380f282ff1f8c079417b8fe603ca0b7c7f101e505a63f580f282c3148c07941518c3e03ca09ec61d01e5048630d80f2823b186407941178c2e03ca089c5e901e503862f380f281b7036c8ca926b20f1036e0e18a2520e902ee28a80f28143086c12c4095834a0684850409182fe03ca041c12b041204e2020c141008101e62d580f2808f082416a403381e616ac002401d803a00be07984050bd20f0499c401da47e03cc9538033012200741268221074a01e40418087005e0aa420281d50052025415480bb01b6079a017c0f3080a17a491d80f3003a00bc04380830a520b7a017c0f3027a121a00ed2a706c603cc953801d01220ea40508047005e03848758182805f00bc088c51d01e5) (ReplayFast.packedGroup 6 0x13c02340218006021401084390405009e086810706b10086088800300421b9434b80770602009c21182bd0f021df403480c1000d009e03b811126a9008603b811105f64d52007c085001e01dc0088b5102222d540018781028208a40408044801f01dc5a88301039e021405d80010105000e03b80110602017c08880ab02de080402a8099000616ec1fc802116aa02ec5a786e501d203fc053809723420b8421a400381320444008805516aa01dc02f80ab040205a40b783010f02050405d8b4f0082022405391a5015a485c00780c50006009c362836b04e22e52056c70f0e1a483c0b38002814f020419640998022015402f860f00ee02ac100816902de0c04041404182d21e0402040459a4a0112041cb2916ae2c4c5ac839b168d015605d808300ee004402f80ab040205a4180802701d20fe42dd878100aa0dac11984af2311020e03b801100be02ac100816f060204440408031018a020c196809781824382041c0770022017c0558301022203241538d2500ee08041968169060205140b78083009a09143ab835b083e0a2a023c46b0ce2019a008c0ad014e067c02383a10b7607340e58a4f0796016408d817505960042023c04700ee1e04042c19d0459011e04680a700ee03540428081012e011c02a8140810b067c0f380bb015a029c04281c7012202640f54085816206d404280bb00ee020409f40b180ee07340e5811b010a0622056c0a7011a01dc0df80b102d2045c09080bb010213e401282f1015a0ca40e5811f27fa02140b881888163020405380ab011a06fc62780ad8222023405383a101b601541d88077053605048f690ab030e483a053c081033e079c03b808d014e0bc40ce8151087607340e5811b27fa021479881890c7618bc13e876700cd029e0ce80bb011a06fc0cf8077045a054421d81cd0276153404ec30500cd026608883df029d0236088808c80ef044403b808d81021aca03bc06f29d2023403b83a30742084404e8169038102361088077074602641d08055014e02c404691a720f64d3c08580ad0a0643f2046c21100ee0e8c04c83a100aa029c0588111011a41f42a6934f286202b424e820e811b044407d808c81631d5401580a700ba01dc04881a5033a07440da844c814f01dc21d81c0813301dc1d083a3034a06fc0ef8077034a06d4129408d8102083a03bc1a5039605dc04881af033a14a409c8222809b020400cc0bb011a08e4088819d035206ec0188137011a1fdc0a49257039201dc00c88db009a08d406f852b08b6030c3ad809880ef06a492b8149039201dc088819d037600c409b808d0fee045c00280370a5214ac2968011014e15543b280c304d6026604c836a814f17442e692c9057d02360d481490746495c0e48077014a0e8c1fb81490032013406f94ab06d5022e3ab83ef037901060b7817b01aa0102041c0b1010603240638cb8810702c40648dc280ff018412b406b887a2c72025c04b00d60b0486c406b8aba0e42025d0cd21c6157c86e40478266012a01fc25305ee3e6c0df4025804a00fc7f481871f6900fe0e1926b1f6100967258e47144a38fa00ac015035201e40548047004a005c01f8169189d00fe01f807902220ec402381a9041610041d6836d027a4732023c0170326018403c86b3032e1c94112808d095900fe10681fd042a333c00b81a900f205a401f86b303fa023c054838f215900fe41780178352018403c803f002e04d40fe8047048e03ca023c03f035204d410481fd18ad005e0d4820b027a00fc00b8079011e06a40548401075a0db4844401780c20aa400b81a900f2163c035804704aa0db2035c0291a4a058407a4047981217f43d18915248a3d145f48be6807f06a457b8017035201e4054806116b200fc023820b08020eb41b6908702e6421408883b0808f2d6401f801700d62d5c005854702de00540d480790152011c85c80f727fa0b8a035c06116a2005c59481f503e60d4c5894047835201e405480610d6605cc0bd90b8807f01845a88195165207fc0fa8b4b162650c42008547168e002c1318b56804b04f407b401780c2009400b4033964e07d45a040258352018401281d3049204d2012c76d035201846048209004a074c660402580f201840d48c09042a08240fe877118d63474695842102620fec079817b0885005e03f8b50802b04f40d48061026a151403c80a9035a00cc00a8161052e1acc0eb8e5f25d6060404783b125d900560308543007e002c0768545286206a409a853100f202a40ce92b300d6036400a839d07ee05e474c823d07ae0c440459239012a06dc0aa804702f900560888079035200fc03085430016151401981ad033a54040418dc10cda0ee43728017002a1b7c8c3810309020092041c0a9256601ac0538135001650c406c803501060fe40548035010603b417192b306de0d840f48d1f08d60a8c31783db03da05543b681a681b3091c22083f90dca020c01a406b826a1084752806a814f04d4054806b8756060c0d1403f835201ac01f83ad080201b2035c545035213bca37820a807f06b42a28531035201e4054819d005200fc0d1836d014e4cfc10f8329022201e42a281a9015200a40d1806106c201e426884fd0d6606a40548545005201ac07288730761029e01981ad0a8a14c40d4806100f206741e4832909a20d84073806c8117)) (q (ReplayFast.packedGroup 6 0x1fc01a400f822202ec003800300522d541c58d25024a01fc0234007833e044400782a90176001c0148075169e2d540ce81c10a5201840408031014600d436286c917422d8420386b3053201e40108bef00d9003e05d807500222c74003800f0051004608880bb000e00a400687c916aa100419d805500f60b4a007c1f51665001e088800d00ea02ec5a78b55000e006c58e800f00222e8471b8306802304440cf800f01762d3c03a800700362c742f081a9001a2d5407081510eda0204018832d1a4a4bfc1ad893912761d54422881311c2038c11583e3080e2dfc193804b03c5003e00687c900a9001e1548111001a01d45aa808100262ccc5c68d250ede0abc49d8813000e003c1c3879f0eaa007a003c19f022201d4599800d002203840408013171a2d5469280bb03520544018860101222d3c00386c916c2101c47087550c720e340a38b7e800f04440408031000e00d495c802704821acc0684011801a01d405d81db0102004c5c687c90ede0042006c11101762d3c026800d007205bc5e185df16aa1b140018029004a2e2c3ab839700f201ec0b24025809a003405d80dd000600940144039833e0134006806b0222067c0268b5501762d3c01c8b9700b22c9c183892d10260034001819d00520e4c0a881f90382163c69281410f45016602680bb169e177c006943101ba049c2328b8a807304440cf804d16aa02ec5a78017164e0c1c497881503f204440268b5501762d3c2ef86c5001a000c0148d2508be033416d8038802f067c00b81ee809b00340ce8015045900ce59281f5167d003603a8ba3001a00cc00680bb03ba01b2006c11100ea02ec5a78b551742020c58e8307125e20540268081022202ec5a78b5500ea2e84362838b08be0cb458082db05520034037806700690136088807517422d5405d8b4f0d8a021458081a9010234940438031009a00d4904927f00be009c02c408782221acc9084085831601d410d8083822201d405d8163005201e45a78b5517421b142008b7f0676057403dc0811a4901e6040838a80eb02ec03a802903fe2ca203bc0bb038a01d6216807182c60bd201fc03f008901ae5e18069802a079a015c1410015007e015801e80cf01841284063800605b201fc061007d016e0888c7a801f06a4007405983520c7202ac055083e10445d140559666104c5a0404b85ba01ac5a7400f801e072a021c19d045a00ec1ce824f060a02041428389008501260b180fc805b06a40c180790011002e005803b000601240ac815708ea34741048c5b005a346c200808b1a0101260e98b51041203ba005c00303061e04040803b0716455c09e800a807310fc5c5402380c2062c047838b1a4a01fc359909e8013080c09180150016049407580490046429c9088009242203c48fd8ff9000a088419a4009a14e03c48fd8ff9000a140c34e80bb02b6447c01492b305e21204280916b2306486401c8681056a0022011c049024a002c01180b903860ba49004023809603ac00280bb04424acc0f58055038641bc85b802320bd0156915916f004644e2025ce5f0386403a024c12501d6035c02c838b01d60444853921101e2023c8fd8b551e1200d438583c68077000c09a4009843a018c001823f055204bc8728105015e03e4004883502be523a005c0bb010202348af805522b206a4014800b22a603c40549068801704740d48f0f1e26025402586ed007650d40b59163009214cc012876d00150156046915f1e1e3c4c51282e50386453c8a9823b20d1013e0ce844c809741a404081c322b2012c05d82e3044d012e252854524d6453a01dc1930f5a50d401d87d8806706a40dc4025806607f41048c6a804303ac0188035022206fc2808b550042428c385909e804304440df85030a0203ac018803500960484012800524d6008401481a1032a44c404380ca804304440df85030a0203ac0188035009649ac5a78b550d92067c01284f90486001402781c71566008459584070a762382027c111037e140c0cf802509f2090c2808031006a012c935804f169e135c86f8b5504f204840f6857b27fa06d431d862f0602483c07480190aaa0a1c149876701a605fc0a0404fa37e081c0d5802903964ff429d8066809742348f0910d23ca042c3858b54808f427c0478b5502122d3a022c015008606fc054830105e9010e00a81bf000602a2005c2a9001603b2020c757118e42cc0fd403d89060e7a01bc0031852343c0fe8b88804f06cc007c081001d004600180cf0222040402181d9163a063c5d0400f802201bc1c181a90176003c03d93850602000c154803100060444080803d065a0114904824d02fe08da008c1a9033e000c0089285055100860018111046d004600d800305e9003e0d48202800706a41178081000602ec0074003a9c2000a007c11100ee03b400783010042009c00886e501920a9c1968d25051604ac90440118006004417d8956804f004401084fd0a0601d403b8301013e067c042809100be0d64027811908d64b2404e40218042004403b8301013e04440768085001e00dc013838300f6016c17880710772000c008805f00ee044405291ad0392052c210944506fa0b641e282a3060500de007801100ee013c235862f060a01c42e380370366012c08381288043004403b8301013e0444007805f0a02141401086b3004e) (q (ReplayFast.packedGroup 5 0x14402e83fb03aa000c007806117ae00bc00380328023000c0408001831600040154003800600340048169040205bc093805280130204008818b002607041b98008802700340c28043084207040054011802602040088545024a003401f80b70059004e04080610023012c1c590a7001f02040cc400b8562002a006c003003e004462e8025001a004c0078d2b0362000469284011a060e5c118841d006e33c2007c0130362003a009c0030022348404080030022009400f8c5d0002349420082a91a060e5c0078d2b04621db41dd83af083a08ac6788917003a219c01c8ce2801f000c008800d003e31742008d03072e009469280010812062c0f08125075200f40c19148801b00340d88003001a00446948025003e31741c58d25080248fc68182ab19c5003600180111a52009400f8c5d1a42177c0408d25019a11da003c07d00e5000e00181db004e04d2001c027009a006c0018077000e00ec15480a1035202ec07e80811a4a0cb400680e103e206ec6558031083e3d141ad893d0eaa2054470805f001e092a006cd2501fa02840d48ca90d8a06740dd8031024a4822003c081000600ec692800500ee028400980bb192e03f420b80070c021dbc3e6893d127e2054425800d0496117c361805900be23843aa8639071a051c647400d80ee02840d480bb05b60034020827502a6013a003c077017603f46928007019e0b6c00b800f03e24a7c3828c6d195200c439b81250d8a00d405f90e6800f349403b80a1019e06a40dc80bb19520064024400380ee000c02380070076028406781a9037202ec65480490102349400cc6f507de006464740478102349402340039796000c02b404d804e015400181db0099017e204840718d9010e02e929a8047067c021400180020444011405d8262000202cc1110125015e1e7800080ab044407a404d80020444032404b811e0002023c09b0001010602e80008073085c0004037833e02f2019c057000100ae0888c04804f07f400040258222349a010c19f0bad007e1048000803707dc0004017822a0002008c2150001003e1768000801b043c000400785ce0006040819f000e01a40078b51000e00343e480bb0022005c000802a802f044405d8007000600a40068b4f16aa005c05a85df00822c6200bc0070176000c0198028802304445aa8d25001e2d4400680070176000c01480dd002200dc59f83970769004608880bb000e00343e4800f002e00c41fd8bd701ba3ddca188b551a4a2d440018029169e1b142ef8041006a2cbca3180b3024a5332007c0610222001c05d800300522d54007838b0d663494908400f800e02ec0018031001e) (ReplayFast.packedGroup 2 0x2000c05d80710051000e01d80018102003c000800d002a50c41c5804b024a427c00f8d2500b500060028003001a00240b4800f01020e2c02580010016018c05b8285008a15147238022800b0534001c00d0006004408981d51eee01442948081000a00849378081000a0e2c00680111eee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34870 : (runProg 6 (evenMask 217) (s34870,get4 s34870 0) p34870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h64 h72 h79 h80 h84 h103 h104 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z6656,(R u1 Z3 1)⟩,⟨(R u16 Z784 16),(R Z4206 u79 79),(R Z7786 u64 64),(R u16 Z784 16)⟩,⟨(R u93 Z1532 93),(R (R Z4946 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),Z5720,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z127 65),Z3575,Z6830,(R u65 Z127 65)⟩,⟨Z1119,Z4422,Z1119,Z1119⟩,⟨Z1815,Z5091,Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6076,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3821,Z7114,(R u103 Z345 103)⟩,⟨Z1242,(R Z4740 u72 72),Z1242,Z1242⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5235 u79 79),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u103 Z2830 103),Z6260,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4047 u72 72),Z7614,(R Z560 u79 79)⟩,⟨Z1410,(R Z4828 u72 72),Z1410,Z1410⟩,⟨Z2235,(R (R Z5363 u20 20) u84 84),Z2235,Z2235⟩,⟨(R Z3048 u124 124),Z6480,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3357,Z6684,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4251 u79 79),Z7833,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z4980,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z5956,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3633,Z6864,(R (R Z188 u72 72) u84 84)⟩,⟨Z1145,Z4506,Z1145,Z1145⟩,⟨Z1847,Z5139,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6120,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3864,Z7158,(R u65 Z446 65)⟩,⟨Z1318,(R Z4759 u72 72),Z1318,Z1318⟩,⟨(R u104 Z2068 104),(R Z5259 u79 79),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2869 104),Z6366,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u16 Z576 16),Z4080,Z7668,(R u16 Z576 16)⟩,⟨Z1445,(R Z4857 u72 72),Z1445,Z1445⟩,⟨(R u106 Z2269 106),Z5418,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6522,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3424,Z6722,(R u1 Z42 1)⟩,⟨Z936,(R (R Z4296 u20 20) u84 84),Z936,Z936⟩,⟨(R Z1655 u80 80),Z5015,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z5992,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z249,Z3672,Z6895,Z249⟩,⟨Z1180,Z4568,Z1180,Z1180⟩,⟨(R u104 Z1863 104),Z5182,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2731,(R Z6166 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z497,Z3886,Z7336,Z497⟩,⟨Z1354,(R (R Z4783 u72 72) u79 79),Z1354,Z1354⟩,⟨(R u106 Z2175 106),(R Z5301 u79 79),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u104 Z2886 104),Z6404,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z606,(R (R Z4128 u20 20) u84 84),Z7713,Z606⟩,⟨(R u29 Z1483 29),(R Z4900 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z5476,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3199,Z6558,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,Z6768,(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z4335,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 Z1749 106),(R Z5064 u79 79),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2532 49),(R Z6028 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,Z3763,Z7017,Z293⟩,⟨Z1205,Z4696,Z1205,Z1205⟩,⟨(R Z1950 u40 40),(R Z5210 u79 79),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2782,Z6212,Z2782,Z2782⟩⟩,⟨⟨Z529,(R Z4002 u72 72),Z7390,Z529⟩,⟨Z1389,(R Z4802 u72 72),Z1389,Z1389⟩,⟨Z2199,(R (R Z5328 u20 20) u84 84),Z2199,Z2199⟩,⟨Z2990,Z6444,Z2990,Z2990⟩⟩,⟨⟨Z688,Z4170,Z7748,Z688⟩,⟨(R u93 Z1499 93),(R Z4923 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z5602,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,Z6594,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,Z6664,(R u1 Z9 1)⟩,⟨(R u16 Z788 16),(R Z4212 u79 79),Z7818,(R u16 Z788 16)⟩,⟨(R u93 Z1536 93),(R (R Z4951 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5739,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z139,Z3591,(R Z6838 u64 64),Z139⟩,⟨Z1125,Z4435,Z1125,Z1125⟩,⟨Z1822,Z5098,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z6084,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z356,Z3826,(R Z7127 u64 64),Z356⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4746 u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2016 103),(R Z5241 u79 79),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2840,Z6274,Z2840,Z2840⟩⟩,⟨⟨(R Z564 u79 79),(R Z4055 u79 79),Z7636,(R Z564 u79 79)⟩,⟨Z1414,(R Z4836 u72 72),Z1414,Z1414⟩,⟨Z2239,(R (R Z5371 u20 20) u84 84),Z2239,Z2239⟩,⟨(R u60 Z3054 60),Z6488,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,Z6692,(R u65 Z29 65)⟩,⟨(R Z904 u20 20),(R (R Z4262 u20 20) u84 84),Z7840,(R Z904 u20 20)⟩,⟨(R u93 Z1592 93),Z4989,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2497 49),Z5964,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3641,Z6869,(R (R Z192 u72 72) u84 84)⟩,⟨Z1154,Z4519,Z1154,Z1154⟩,⟨(R u104 Z1851 104),Z5146,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2651 u20 20),Z6134,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z460,Z3874,Z7183,Z460⟩,⟨Z1327,(R (R (R (R Z4768 u20 20) u72 72) u79 79) u84 84),Z1327,Z1327⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5266 u79 79),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u104 Z2874 104),Z6378,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z580,Z4099,Z7676,Z580⟩,⟨(R Z1462 u124 124),(R Z4863 u72 72),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2277,Z5430,Z2277,Z2277⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6530 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,Z6729,(R u65 Z62 65)⟩,⟨(R Z960 u20 20),(R (R Z4308 u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5028,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6004,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z262,Z3716,Z6925,Z262⟩,⟨Z1187,Z4587,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5194 u20 20) u79 79) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,Z6180,Z2750,Z2750⟩⟩,⟨⟨(R u106 Z501 106),(R Z3978 u72 72),Z7347,(R u106 Z501 106)⟩,⟨Z1358,(R (R (R Z4787 u20 20) u72 72) u84 84),Z1358,Z1358⟩,⟨(R u106 Z2179 106),(R Z5306 u79 79),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2921 113),Z6414,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4138,Z7720,(R Z614 u80 80)⟩,⟨(R u93 Z1487 93),Z4906,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z5510,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z6566 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3531,(R Z6778 u64 64),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z4356,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z1758 106),(R Z5071 u79 79),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2552 113),Z6038,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3773,Z7023,(R Z297 u72 72)⟩,⟨Z1215,Z4715,Z1215,Z1215⟩,⟨Z1957,(R Z5218 u79 79),Z1957,Z1957⟩,⟨Z2786,Z6220,Z2786,Z2786⟩⟩,⟨⟨Z534,(R Z4010 u72 72),Z7547,Z534⟩,⟨Z1393,(R Z4809 u72 72),Z1393,Z1393⟩,⟨Z2212,(R (R Z5336 u20 20) u84 84),Z2212,Z2212⟩,⟨Z2999,Z6452,Z2999,Z2999⟩⟩,⟨⟨(R Z719 u80 80),Z4175,Z7754,(R Z719 u80 80)⟩,⟨(R u29 Z1504 29),(R Z4927 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z5619,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3299,Z6630,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3328,(R Z6672 u64 64),(R u1 Z15 1)⟩,⟨(R u16 Z792 16),(R Z4234 u79 79),(R Z7822 u64 64),(R u16 Z792 16)⟩,⟨(R u29 Z1556 29),Z4962,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u16 Z2442 16),Z5746,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R Z162 u20 20),Z3613,Z6843,(R Z162 u20 20)⟩,⟨Z1134,Z4455,Z1134,Z1134⟩,⟨Z1832,Z5117,Z1832,Z1832⟩,⟨(R u113 Z2603 113),Z6092,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3830,Z7138,(R u16 Z364 16)⟩,⟨(R u93 Z1287 93),(R (R Z4751 u72 72) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2029 103),(R Z5247 u79 79),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2853,(R Z6291 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z568,Z4062,Z7641,Z568⟩,⟨(R u60 Z1420 60),(R Z4843 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2247,(R (R Z5378 u20 20) u84 84),Z2247,Z2247⟩,⟨(R u60 Z3061 60),Z6496,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R Z6700 u64 64),(R u65 Z34 65)⟩,⟨Z926,(R (R Z4273 u20 20) u84 84),Z7846,Z926⟩,⟨(R Z1628 u64 64),Z5001,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2507 113),Z5976,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3647,Z6875,(R u1 Z206 1)⟩,⟨Z1161,Z4535,Z1161,Z1161⟩,⟨(R u104 Z1855 104),Z5152,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6146,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z481 u42 42),Z3878,Z7272,(R Z481 u42 42)⟩,⟨Z1336,(R (R Z4772 u72 72) u79 79),Z1336,Z1336⟩,⟨(R u106 Z2164 106),(R Z5276 u79 79),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u104 Z2878 104),Z6386,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z585,Z4107,Z7683,Z585⟩,⟨(R u29 Z1469 29),(R Z4871 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2293 u124 124),Z5441,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6542,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,Z6742,(R u65 Z66 65)⟩,⟨(R Z983 u84 84),Z4314,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5052,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6012,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z269,Z3724,(R Z6991 u64 64),Z269⟩,⟨Z1196,Z4607,Z1196,Z1196⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5198 u20 20) u79 79) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,Z6192,Z2769,Z2769⟩⟩,⟨⟨Z506,(R (R Z3983 u72 72) u79 79),Z7364,Z506⟩,⟨Z1368,(R (R (R Z4793 u20 20) u72 72) u84 84),Z1368,Z1368⟩,⟨(R u106 Z2184 106),(R (R Z5316 u20 20) u84 84),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2939 113),Z6426,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4146,Z7725,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),Z4912,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z5537,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,Z6578,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,Z6807,(R u1 Z103 1)⟩,⟨Z1096,Z4370,Z1096,Z1096⟩,⟨(R Z1788 u39 39),(R (R Z5077 u20 20) u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),Z6052,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z302,Z3799,Z7059,Z302⟩,⟨(R Z1222 u20 20),Z4731,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u104 Z1966 104),(R Z5224 u79 79),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2808 u39 39),Z6242,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z541,(R Z4027 u72 72),Z7558,Z541⟩,⟨Z1400,(R Z4814 u72 72),Z1400,Z1400⟩,⟨Z2222,(R (R Z5342 u20 20) u84 84),Z2222,Z2222⟩,⟨(R u60 Z3009 60),Z6460,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z729 16),Z4187,Z7761,(R u16 Z729 16)⟩,⟨(R u29 Z1508 29),(R Z4933 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),Z5648,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3306,Z6638,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,Z6680,(R u65 Z21 65)⟩,⟨(R u16 Z797 16),(R Z4239 u79 79),(R Z7829 u64 64),(R u16 Z797 16)⟩,⟨(R u29 Z1566 29),Z4970,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u104 Z2472 104),Z5856,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R Z166 u20 20),Z3617,Z6851,(R Z166 u20 20)⟩,⟨Z1140,Z4467,Z1140,Z1140⟩,⟨(R Z1839 u40 40),Z5128,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2613 113),Z6102,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,Z7153,(R u1 Z408 1)⟩,⟨Z1307,(R Z4755 u72 72),Z1307,Z1307⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5254 u79 79),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6356,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z572 16),Z4074,Z7653,(R u16 Z572 16)⟩,⟨(R u60 Z1432 60),(R Z4849 u72 72),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2252 60),(R (R Z5404 u20 20) u84 84),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3068 60),Z6512,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R Z6710 u64 64),(R u1 Z38 1)⟩,⟨(R Z931 u84 84),(R (R Z4290 u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1647,Z5008,Z1647,Z1647⟩,⟨(R u113 Z2511 113),Z5984,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3653,(R Z6883 u64 64),(R u65 Z232 65)⟩,⟨Z1172,Z4547,Z1172,Z1172⟩,⟨Z1859,Z5163,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z6156,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z486,Z3882,(R Z7282 u64 64),Z486⟩,⟨Z1348,(R (R Z4778 u72 72) u79 79),Z1348,Z1348⟩,⟨(R u106 Z2171 106),(R Z5283 u79 79),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u104 Z2882 104),Z6396,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z599,(R Z4122 u79 79),Z7698,Z599⟩,⟨(R u29 Z1473 29),(R Z4894 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2301 45),Z5460,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3181 u64 64),Z6550,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,Z6753,(R u65 Z70 65)⟩,⟨Z988,Z4326,Z988,Z988⟩,⟨Z1712,(R Z5058 u79 79),Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6020,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z282,Z3738,Z7002,Z282⟩,⟨Z1200,Z4679,Z1200,Z1200⟩,⟨(R Z1945 u40 40),(R (R (R Z5206 u20 20) u79 79) u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2777,Z6200,Z2777,Z2777⟩⟩,⟨⟨Z522,(R Z3990 u72 72),(R Z7382 u64 64),Z522⟩,⟨Z1381,(R (R (R Z4798 u20 20) u72 72) u84 84),Z1381,Z1381⟩,⟨(R u106 Z2188 106),(R (R Z5323 u20 20) u84 84),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z2978 106),Z6434,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4152,Z7735,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),Z4919,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z5587,Z2329,Z2329⟩,⟨Z3258,Z6586,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,Z6822,(R u65 Z117 65)⟩,⟨Z1111,Z4387,Z1111,Z1111⟩,⟨(R u103 Z1798 103),(R (R Z5083 u20 20) u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2575,Z6064,Z2575,Z2575⟩⟩,⟨⟨(R Z323 u39 39),Z3813,Z7100,(R Z323 u39 39)⟩,⟨(R Z1227 u20 20),(R Z4736 u72 72),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5230 u79 79),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u103 Z2821 103),Z6252,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z548,(R Z4035 u72 72),Z7571,Z548⟩,⟨Z1406,(R Z4821 u72 72),Z1406,Z1406⟩,⟨Z2229,(R (R Z5358 u20 20) u84 84),Z2229,Z2229⟩,⟨Z3038,Z6472,Z3038,Z3038⟩⟩,⟨⟨(R u16 Z780 16),(R Z4194 u79 79),Z7780,(R u16 Z780 16)⟩,⟨(R u93 Z1528 93),(R (R Z4940 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z5661,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3313 u124 124),(R Z6650 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,Z6658,(R u1 Z4 1)⟩,⟨(R u16 Z785 16),(R Z4209 u79 79),Z7789,(R u16 Z785 16)⟩,⟨(R u93 Z1533 93),(R (R Z4947 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z5721,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3579,Z6832,(R u65 Z128 65)⟩,⟨Z1121,Z4427,Z1121,Z1121⟩,⟨Z1818,Z5092,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z6078,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3823,Z7116,(R (R Z347 u72 72) u79 79)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4741 u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5236 u79 79),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u103 Z2832 103),Z6268,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z561 u79 79),Z4051,(R Z7617 u64 64),(R Z561 u79 79)⟩,⟨Z1411,(R Z4829 u72 72),Z1411,Z1411⟩,⟨Z2236,(R (R Z5367 u20 20) u84 84),Z2236,Z2236⟩,⟨(R Z3049 u124 124),Z6482,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3359,(R Z6686 u64 64),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4254 u20 20) u84 84),Z7834,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z4981,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z5958,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3635,Z6865,(R Z189 u72 72)⟩,⟨Z1146,Z4510,Z1146,Z1146⟩,⟨Z1848,Z5142,Z1848,Z1848⟩,⟨Z2628,Z6122,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),Z3866,Z7165,(R u65 Z447 65)⟩,⟨Z1321,(R Z4763 u72 72),Z1321,Z1321⟩,⟨(R u104 Z2070 104),(R Z5262 u79 79),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2871,Z6368,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z577 16),Z4083,Z7669,(R u16 Z577 16)⟩,⟨Z1451,(R Z4858 u72 72),Z1451,Z1451⟩,⟨(R u106 Z2270 106),Z5420,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6524,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,Z6724,(R u1 Z43 1)⟩,⟨(R Z957 u20 20),(R (R Z4298 u20 20) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1656 u80 80),Z5023,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2516 113),Z5994,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,Z3674,Z6896,Z256⟩,⟨Z1181,Z4572,Z1181,Z1181⟩,⟨Z1864,Z5186,Z1864,Z1864⟩,⟨Z2734,(R Z6168 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u106 Z498 106),(R Z3974 u72 72),Z7341,(R u106 Z498 106)⟩,⟨Z1355,(R (R (R Z4784 u20 20) u72 72) u84 84),Z1355,Z1355⟩,⟨(R u106 Z2176 106),(R Z5302 u79 79),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2888,Z6408,Z2888,Z2888⟩⟩,⟨⟨Z607,Z4130,Z7715,Z607⟩,⟨(R u93 Z1484 93),(R Z4903 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z5479,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z6560,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3506,Z6772,(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z4336,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,(R Z5067 u79 79),Z1751,Z1751⟩,⟨(R u113 Z2549 113),Z6030,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3765,Z7020,(R Z294 u72 72)⟩,⟨Z1209,Z4702,Z1209,Z1209⟩,⟨(R u104 Z1951 104),(R Z5211 u79 79),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2783,Z6214,Z2783,Z2783⟩⟩,⟨⟨Z531,(R Z4006 u72 72),(R Z7397 u64 64),Z531⟩,⟨Z1390,(R Z4803 u72 72),Z1390,Z1390⟩,⟨Z2209,(R (R Z5329 u20 20) u84 84),Z2209,Z2209⟩,⟨(R u106 Z2991 106),(R Z6448 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z696,Z4171,Z7749,Z696⟩,⟨Z1500,(R Z4924 u79 79),Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z5603,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3293,Z6596,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3325,Z6666,(R u1 Z11 1)⟩,⟨(R u16 Z789 16),(R Z4215 u79 79),Z7819,(R u16 Z789 16)⟩,⟨Z1553,Z4953,Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z5741,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z141,Z3594,Z6839,Z141⟩,⟨Z1127,Z4448,Z1127,Z1127⟩,⟨Z1826,Z5101,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z6086,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3827,Z7128,(R u16 Z358 16)⟩,⟨Z1254,(R Z4747 u72 72),Z1254,Z1254⟩,⟨(R u103 Z2019 103),(R Z5242 u79 79),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2841,Z6278,Z2841,Z2841⟩⟩,⟨⟨Z565,(R Z4056 u79 79),Z7637,Z565⟩,⟨Z1416,(R Z4837 u72 72),Z1416,Z1416⟩,⟨Z2240,(R (R Z5373 u20 20) u84 84),Z2240,Z2240⟩,⟨(R u60 Z3055 60),(R Z6490 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,Z6694,(R u65 Z30 65)⟩,⟨(R Z906 u20 20),(R (R Z4265 u20 20) u84 84),(R Z7841 u64 64),(R Z906 u20 20)⟩,⟨(R u93 Z1594 93),Z4990,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2498 49),Z5966,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3642,Z6872,(R (R Z193 u72 72) u84 84)⟩,⟨Z1155,Z4530,Z1155,Z1155⟩,⟨Z1852,Z5147,Z1852,Z1852⟩,⟨(R Z2675 u124 124),Z6136,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z465,Z3875,(R Z7187 u64 64),Z465⟩,⟨Z1329,(R (R Z4769 u72 72) u79 79),Z1329,Z1329⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5267 u79 79),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2875,Z6380,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z582 16),Z4103,Z7679,(R u16 Z582 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z4864 u72 72),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u106 Z2279 106),Z5432,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6532 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z6738,(R u65 Z63 65)⟩,⟨Z962,(R (R Z4310 u20 20) u84 84),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5042,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6006,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3718,Z6927,Z263⟩,⟨Z1192,Z4588,Z1192,Z1192⟩,⟨(R u109 Z1905 109),(R (R (R Z5195 u20 20) u79 79) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z6184,Z2754,Z2754⟩⟩,⟨⟨(R u106 Z503 106),(R Z3979 u72 72),Z7351,(R u106 Z503 106)⟩,⟨Z1359,(R (R (R Z4788 u20 20) u72 72) u84 84),Z1359,Z1359⟩,⟨(R u106 Z2180 106),(R Z5308 u79 79),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2928 113),Z6416,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4139,Z7721,(R Z616 u80 80)⟩,⟨(R u93 Z1488 93),Z4907,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z5512,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3233 u64 64),(R Z6568 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3534,Z6795,(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z4362,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1761,(R Z5072 u79 79),Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z6046,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z298,Z3774,Z7029,Z298⟩,⟨Z1216,Z4718,Z1216,Z1216⟩,⟨(R u104 Z1961 104),(R Z5220 u79 79),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2787,Z6224,Z2787,Z2787⟩⟩,⟨⟨Z535,(R Z4011 u72 72),(R Z7551 u64 64),Z535⟩,⟨Z1394,(R Z4811 u72 72),Z1394,Z1394⟩,⟨Z2217,(R (R Z5339 u20 20) u84 84),Z2217,Z2217⟩,⟨(R u60 Z3000 60),Z6454,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4182,Z7755,(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),(R Z4928 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5621,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3300,Z6632,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,Z6674,(R u1 Z18 1)⟩,⟨(R u16 Z793 16),(R Z4235 u79 79),Z7823,(R u16 Z793 16)⟩,⟨(R u29 Z1557 29),Z4964,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5748,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z163,Z3614,(R Z6847 u64 64),Z163⟩,⟨Z1135,Z4462,Z1135,Z1135⟩,⟨Z1833,Z5118,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z6094,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z365,Z3854,Z7139,Z365⟩,⟨(R u93 Z1292 93),(R (R (R Z4752 u20 20) u72 72) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z5248 u79 79),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6292 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z569,Z4066,(R Z7642 u64 64),Z569⟩,⟨(R u60 Z1423 60),(R Z4845 u72 72),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2248 60),(R (R Z5380 u20 20) u84 84),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3062 60),Z6500,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨Z35,Z3386,Z6704,Z35⟩,⟨Z927,(R (R Z4274 u20 20) u84 84),(R Z7848 u64 64),Z927⟩,⟨Z1639,Z5002,Z1639,Z1639⟩,⟨(R u113 Z2508 113),Z5978,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,Z6876,(R u65 Z221 65)⟩,⟨Z1165,Z4536,Z1165,Z1165⟩,⟨(R u104 Z1856 104),Z5155,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6148,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z482 u42 42),Z3879,Z7273,(R Z482 u42 42)⟩,⟨Z1342,(R (R Z4773 u72 72) u79 79),Z1342,Z1342⟩,⟨(R u106 Z2165 106),(R Z5279 u79 79),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2879,Z6390,Z2879,Z2879⟩⟩,⟨⟨Z593,Z4114,(R Z7686 u64 64),Z593⟩,⟨(R u29 Z1470 29),(R Z4872 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z5443,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,Z6544,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z6743,(R u65 Z67 65)⟩,⟨(R Z984 u84 84),Z4315,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5053,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6014,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z270,Z3733,Z6992,Z270⟩,⟨Z1197,Z4614,Z1197,Z1197⟩,⟨(R u109 Z1917 109),(R (R (R Z5202 u20 20) u79 79) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2774,Z6194,Z2774,Z2774⟩⟩,⟨⟨Z512,(R (R Z3984 u72 72) u79 79),(R Z7369 u64 64),Z512⟩,⟨Z1369,(R (R (R Z4794 u20 20) u72 72) u84 84),Z1369,Z1369⟩,⟨(R u106 Z2185 106),(R (R Z5317 u20 20) u84 84),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2942,Z6428,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4147,Z7727,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),Z4915,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z5538,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3242,Z6580,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,Z6813,(R u1 Z104 1)⟩,⟨Z1102,Z4374,Z1102,Z1102⟩,⟨Z1789,(R (R Z5078 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6054,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z308,Z3800,Z7061,Z308⟩,⟨(R Z1223 u20 20),(R Z4733 u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1968,(R Z5225 u79 79),Z1968,Z1968⟩,⟨(R Z2810 u39 39),Z6244,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z542,(R Z4030 u72 72),Z7559,Z542⟩,⟨Z1401,(R Z4815 u72 72),Z1401,Z1401⟩,⟨Z2223,(R (R Z5352 u20 20) u84 84),Z2223,Z2223⟩,⟨Z3011,Z6466,Z3011,Z3011⟩⟩,⟨⟨Z750,(R (R (R Z4190 u20 20) u79 79) u84 84),(R Z7762 u64 64),Z750⟩,⟨(R u29 Z1509 29),(R Z4935 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),Z5653,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3310,Z6640,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z6681,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4246 u79 79),Z7830,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z4975,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u104 Z2475 104),Z5907,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R Z167 u20 20),Z3619,Z6854,(R Z167 u20 20)⟩,⟨Z1142,Z4468,Z1142,Z1142⟩,⟨(R Z1841 u40 40),Z5132,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2614 113),Z6106,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7154,(R u65 Z434 65)⟩,⟨Z1309,(R Z4756 u72 72),Z1309,Z1309⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5256 u79 79),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6358,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z573,Z4075,Z7654,Z573⟩,⟨(R Z1434 u20 20),(R Z4850 u72 72),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 Z2259 60),(R (R Z5407 u20 20) u84 84),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3072 60),Z6514,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R Z6712 u64 64),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),(R (R Z4291 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1650,Z5010,Z1650,Z1650⟩,⟨(R u113 Z2512 113),Z5986,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3654,Z6885,(R u65 Z233 65)⟩,⟨Z1175,Z4550,Z1175,Z1175⟩,⟨Z1860,Z5164,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z6158,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3883,Z7285,(R u106 Z489 106)⟩,⟨Z1349,(R (R Z4779 u72 72) u79 79),Z1349,Z1349⟩,⟨(R u106 Z2172 106),(R Z5284 u79 79),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u104 Z2883 104),(R Z6398 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z600,(R Z4123 u79 79),Z7699,Z600⟩,⟨(R u29 Z1474 29),(R Z4896 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z5462,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3182 u64 64),Z6552,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,Z6757,(R u65 Z71 65)⟩,⟨Z1042,Z4327,Z1042,Z1042⟩,⟨Z1735,(R Z5061 u79 79),Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6022,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3739,Z7003,Z290⟩,⟨Z1201,Z4687,Z1201,Z1201⟩,⟨(R Z1946 u40 40),(R (R (R Z5207 u20 20) u79 79) u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2778,Z6206,Z2778,Z2778⟩⟩,⟨⟨Z524,(R Z3992 u72 72),Z7383,Z524⟩,⟨Z1382,(R Z4799 u72 72),Z1382,Z1382⟩,⟨Z2189,(R (R Z5325 u20 20) u84 84),Z2189,Z2189⟩,⟨Z2979,Z6436,Z2979,Z2979⟩⟩,⟨⟨Z671,Z4155,Z7736,Z671⟩,⟨(R u93 Z1496 93),Z4920,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z5592,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3259,Z6588,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,Z6823,(R u65 Z118 65)⟩,⟨Z1114,Z4402,Z1114,Z1114⟩,⟨(R u103 Z1808 103),(R (R Z5084 u20 20) u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2576 49),Z6066,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3816,Z7111,(R Z324 u39 39)⟩,⟨Z1229,(R Z4737 u72 72),Z1229,Z1229⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5231 u79 79),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u103 Z2823 103),Z6254,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z554,(R Z4042 u72 72),Z7576,Z554⟩,⟨Z1407,(R Z4822 u72 72),Z1407,Z1407⟩,⟨Z2230,(R (R Z5359 u20 20) u84 84),Z2230,Z2230⟩,⟨Z3043,Z6474,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z781 16),(R Z4195 u79 79),(R Z7781 u64 64),(R u16 Z781 16)⟩,⟨(R u93 Z1529 93),(R (R Z4941 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z5666,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3315 u124 124),(R Z6651 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,Z6660,(R u1 Z5 1)⟩,⟨(R u16 Z786 16),(R Z4210 u79 79),(R Z7790 u64 64),(R u16 Z786 16)⟩,⟨(R u93 Z1534 93),(R (R Z4948 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5723,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3585,Z6833,(R u65 Z129 65)⟩,⟨Z1122,Z4432,Z1122,Z1122⟩,⟨Z1820,Z5093,Z1820,Z1820⟩,⟨(R u49 Z2587 49),Z6080,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z354,Z3824,(R Z7117 u64 64),Z354⟩,⟨(R Z1251 u72 72),(R Z4742 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5237 u79 79),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u103 Z2833 103),Z6270,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z562,Z4052,Z7618,Z562⟩,⟨Z1412,(R Z4833 u72 72),Z1412,Z1412⟩,⟨Z2237,(R (R Z5368 u20 20) u84 84),Z2237,Z2237⟩,⟨(R Z3050 u124 124),Z6484,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3372,(R Z6688 u64 64),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4256 u20 20) u84 84),Z7835,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z4982,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),Z5960,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3637,Z6867,(R (R Z190 u72 72) u84 84)⟩,⟨Z1147,Z4511,Z1147,Z1147⟩,⟨(R u104 Z1849 104),Z5143,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u60 Z2642 60),Z6130,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z455,Z3868,Z7177,Z455⟩,⟨Z1322,(R Z4766 u72 72),Z1322,Z1322⟩,⟨(R u104 Z2073 104),(R Z5263 u79 79),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2872 104),Z6374,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u16 Z578 16),Z4084,Z7671,(R u16 Z578 16)⟩,⟨(R Z1460 u84 84),(R Z4859 u72 72),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u106 Z2272 106),Z5426,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6525,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,Z6725,(R u1 Z44 1)⟩,⟨(R Z958 u20 20),(R (R Z4300 u20 20) u84 84),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1657 u80 80),Z5025,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2517 113),Z5996,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z257,Z3675,Z6911,Z257⟩,⟨Z1184,Z4583,Z1184,Z1184⟩,⟨Z1868,Z5188,Z1868,Z1868⟩,⟨Z2748,Z6170,Z2748,Z2748⟩⟩,⟨⟨Z499,(R Z3975 u72 72),Z7344,Z499⟩,⟨Z1356,(R (R (R Z4785 u20 20) u72 72) u84 84),Z1356,Z1356⟩,⟨(R u106 Z2177 106),(R Z5303 u79 79),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2893,Z6410,Z2893,Z2893⟩⟩,⟨⟨Z611,Z4132,Z7716,Z611⟩,⟨(R u93 Z1485 93),(R Z4904 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z5480,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z6562,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3527,Z6773,(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z4354,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z1753 106),(R Z5068 u79 79),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2550 113),Z6034,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3767,(R Z7021 u64 64),(R Z295 u72 72)⟩,⟨Z1210,Z4706,Z1210,Z1210⟩,⟨(R u104 Z1953 104),(R Z5213 u79 79),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2784,Z6216,Z2784,Z2784⟩⟩,⟨⟨Z532,(R Z4007 u72 72),Z7520,Z532⟩,⟨Z1391,(R Z4804 u72 72),Z1391,Z1391⟩,⟨Z2210,(R (R Z5330 u20 20) u84 84),Z2210,Z2210⟩,⟨(R u106 Z2992 106),Z6450,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z714,Z4172,Z7750,Z714⟩,⟨(R u29 Z1501 29),(R Z4925 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5604,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3294,(R Z6598 u64 64),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,Z6668,(R u1 Z12 1)⟩,⟨(R u16 Z790 16),(R Z4219 u79 79),Z7820,(R u16 Z790 16)⟩,⟨(R u29 Z1554 29),Z4955,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5743,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z150,Z3595,Z6841,Z150⟩,⟨Z1132,Z4450,Z1132,Z1132⟩,⟨Z1827,Z5104,Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z6088,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z359,Z3828,Z7130,Z359⟩,⟨(R u29 Z1255 29),(R Z4749 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),(R Z5243 u79 79),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2844,Z6280,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4058 u20 20) u84 84),Z7639,(R u16 Z566 16)⟩,⟨(R u60 Z1417 60),(R Z4838 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2241,(R (R Z5376 u20 20) u84 84),Z2241,Z2241⟩,⟨(R u60 Z3056 60),(R Z6492 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,Z6696,(R u65 Z31 65)⟩,⟨(R Z907 u20 20),(R (R Z4266 u20 20) u84 84),(R Z7842 u64 64),(R Z907 u20 20)⟩,⟨Z1606,Z4991,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z5968,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3644,(R Z6873 u64 64),Z194⟩,⟨Z1158,Z4531,Z1158,Z1158⟩,⟨Z1853,Z5148,Z1853,Z1853⟩,⟨(R (R Z2676 u84 84) u124 124),Z6142,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z471,Z3876,Z7241,Z471⟩,⟨Z1330,(R (R Z4770 u72 72) u79 79),Z1330,Z1330⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5271 u79 79),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u104 Z2876 104),Z6382,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u16 Z583 16),Z4104,Z7680,(R u16 Z583 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z4866 u72 72),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u106 Z2281 106),Z5434,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6534,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,Z6739,(R u65 Z64 65)⟩,⟨Z979,(R (R Z4311 u20 20) u84 84),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5045,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6008,Z2522,Z2522⟩⟩,⟨⟨Z267,Z3719,Z6930,Z267⟩,⟨Z1193,Z4599,Z1193,Z1193⟩,⟨(R u109 Z1906 109),(R (R (R Z5196 u20 20) u79 79) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z6186,Z2757,Z2757⟩⟩,⟨⟨(R u106 Z504 106),(R Z3980 u72 72),(R Z7352 u64 64),(R u106 Z504 106)⟩,⟨Z1360,(R (R (R Z4789 u20 20) u72 72) u84 84),Z1360,Z1360⟩,⟨(R u106 Z2182 106),(R (R Z5313 u20 20) u84 84),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2933 113),Z6422,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4142,(R Z7722 u64 64),(R Z617 u80 80)⟩,⟨(R u93 Z1489 93),Z4910,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z5526,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),Z6574,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,Z6801,(R u1 Z101 1)⟩,⟨Z1091,Z4363,Z1091,Z1091⟩,⟨Z1765,(R (R Z5073 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6048,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3793,(R Z7030 u64 64),(R Z299 u72 72)⟩,⟨Z1217,Z4719,Z1217,Z1217⟩,⟨(R u104 Z1962 104),(R Z5222 u79 79),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2792,(R Z6232 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z536,(R Z4012 u72 72),Z7552,Z536⟩,⟨Z1395,(R Z4812 u72 72),Z1395,Z1395⟩,⟨Z2219,(R (R Z5340 u20 20) u84 84),Z2219,Z2219⟩,⟨(R u60 Z3005 60),Z6456,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4183,Z7757,(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),(R Z4931 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5623,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3304,Z6634,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,Z6676,(R u65 Z19 65)⟩,⟨(R u16 Z794 16),(R Z4236 u79 79),Z7825,(R u16 Z794 16)⟩,⟨(R u29 Z1564 29),Z4966,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u104 Z2466 104),Z5784,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R Z164 u20 20),Z3615,Z6849,(R Z164 u20 20)⟩,⟨Z1137,Z4463,Z1137,Z1137⟩,⟨Z1834,Z5123,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R Z6098 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3858,Z7143,(R u16 Z367 16)⟩,⟨(R u93 Z1293 93),(R Z4753 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5252 u79 79),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R Z2862 u64 64),Z6350,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4070,Z7645,(R u16 Z570 16)⟩,⟨(R u60 Z1426 60),(R Z4847 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2250 60),(R (R Z5381 u20 20) u84 84),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3066 60),Z6508,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,(R Z6706 u64 64),(R u1 Z36 1)⟩,⟨Z929,(R (R Z4276 u20 20) u84 84),(R Z7851 u64 64),Z929⟩,⟨Z1641,Z5003,Z1641,Z1641⟩,⟨(R u113 Z2509 113),Z5980,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R Z6877 u64 64),(R u65 Z226 65)⟩,⟨Z1167,Z4538,Z1167,Z1167⟩,⟨(R u104 Z1857 104),Z5156,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6150,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z483 u42 42),Z3880,(R Z7277 u64 64),(R Z483 u42 42)⟩,⟨Z1344,(R (R Z4774 u72 72) u79 79),Z1344,Z1344⟩,⟨(R u106 Z2166 106),(R Z5280 u79 79),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u104 Z2880 104),Z6392,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z594,Z4115,Z7688,Z594⟩,⟨(R u29 Z1471 29),(R Z4874 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2298 45),Z5455,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3179 u64 64),Z6546,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,Z6746,(R u65 Z68 65)⟩,⟨(R Z985 u84 84),Z4316,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5056,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6016,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z273,Z3735,Z6994,Z273⟩,⟨Z1198,Z4615,Z1198,Z1198⟩,⟨Z1924,(R (R (R Z5203 u20 20) u79 79) u84 84),Z1924,Z1924⟩,⟨Z2775,Z6196,Z2775,Z2775⟩⟩,⟨⟨Z518,(R (R (R Z3986 u20 20) u72 72) u84 84),Z7377,Z518⟩,⟨Z1370,(R (R (R Z4795 u20 20) u72 72) u84 84),Z1370,Z1370⟩,⟨(R u106 Z2186 106),(R (R Z5318 u20 20) u84 84),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2946,Z6430,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4148,Z7730,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z4916,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z5540,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3246,Z6582,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,Z6819,(R u65 Z115 65)⟩,⟨Z1107,Z4375,Z1107,Z1107⟩,⟨(R Z1791 u39 39),(R (R Z5079 u20 20) u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),Z6056,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z321,Z3810,Z7066,Z321⟩,⟨(R Z1224 u20 20),(R (R Z4734 u72 72) u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1969,(R Z5226 u79 79),Z1969,Z1969⟩,⟨(R Z2811 u39 39),Z6246,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z546,(R Z4031 u72 72),(R Z7565 u64 64),Z546⟩,⟨Z1402,(R Z4816 u72 72),Z1402,Z1402⟩,⟨Z2224,(R (R Z5353 u20 20) u84 84),Z2224,Z2224⟩,⟨Z3018,Z6468,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z778 16),(R (R (R Z4191 u20 20) u79 79) u84 84),Z7776,(R u16 Z778 16)⟩,⟨(R u29 Z1510 29),(R Z4936 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z5657,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3311 u124 124),Z6644,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z6682,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4247 u79 79),(R Z7831 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),Z4977,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u104 Z2478 104),Z5935,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z176,Z3620,(R Z6855 u64 64),Z176⟩,⟨Z1143,Z4494,Z1143,Z1143⟩,⟨(R u104 Z1845 104),Z5137,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2615 113),Z6114,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3862,Z7156,(R u65 Z440 65)⟩,⟨Z1315,(R Z4757 u72 72),Z1315,Z1315⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z5257 u79 79),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2867,Z6360,Z2867,Z2867⟩⟩,⟨⟨Z574,Z4078,Z7658,Z574⟩,⟨Z1440,(R Z4854 u72 72),Z1440,Z1440⟩,⟨(R u60 Z2261 60),(R (R Z5408 u20 20) u84 84),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6516,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,Z6713,(R u1 Z40 1)⟩,⟨(R Z933 u84 84),(R (R Z4294 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1653 u80 80),Z5011,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2513 113),Z5988,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3656,Z6892,Z244⟩,⟨Z1178,Z4551,Z1178,Z1178⟩,⟨(R u104 Z1861 104),Z5178,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2713 113),Z6160,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3884,Z7330,(R u106 Z492 106)⟩,⟨Z1350,(R (R Z4780 u72 72) u79 79),Z1350,Z1350⟩,⟨(R u106 Z2173 106),(R Z5298 u79 79),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2884,(R Z6400 u64 64),Z2884,Z2884⟩⟩,⟨⟨Z601,(R Z4124 u79 79),Z7703,Z601⟩,⟨(R u29 Z1475 29),(R Z4897 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),Z5464,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3183,Z6554,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z87,Z3501,Z6759,Z87⟩,⟨(R u29 Z1044 29),Z4332,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1736 u42 42),(R Z5062 u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2530 49),Z6024,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z3756,Z7007,Z291⟩,⟨Z1203,Z4691,Z1203,Z1203⟩,⟨(R Z1947 u40 40),(R Z5208 u79 79),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2780,Z6208,Z2780,Z2780⟩⟩,⟨⟨Z525,(R Z3994 u72 72),Z7386,Z525⟩,⟨Z1383,(R Z4800 u72 72),Z1383,Z1383⟩,⟨Z2197,(R (R Z5326 u20 20) u84 84),Z2197,Z2197⟩,⟨(R u106 Z2982 106),Z6438,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u16 Z682 16),Z4167,Z7738,(R u16 Z682 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z4921 u20 20) u79 79) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z5598,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3260,Z6590,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,Z6826,(R u65 Z125 65)⟩,⟨Z1117,Z4414,Z1117,Z1117⟩,⟨(R u103 Z1809 103),Z5088,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2577 49),Z6068,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3818,Z7112,(R Z325 u39 39)⟩,⟨Z1231,(R Z4738 u72 72),Z1231,Z1231⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5233 u79 79),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u103 Z2827 103),Z6256,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z558,(R Z4043 u72 72),Z7585,Z558⟩,⟨Z1408,(R Z4824 u72 72),Z1408,Z1408⟩,⟨Z2232,(R (R Z5361 u20 20) u84 84),Z2232,Z2232⟩,⟨(R Z3046 u124 124),Z6476,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4202 u79 79),Z7782,(R u16 Z782 16)⟩,⟨(R u93 Z1530 93),(R (R Z4942 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2394 45),Z5711,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3316 u124 124),(R Z6652 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3321,Z6662,(R u1 Z8 1)⟩,⟨(R u16 Z787 16),(R Z4211 u79 79),(R Z7796 u64 64),(R u16 Z787 16)⟩,⟨(R u93 Z1535 93),(R (R Z4950 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),Z5738,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3589,Z6837,(R u65 Z130 65)⟩,⟨Z1124,Z4434,Z1124,Z1124⟩,⟨Z1821,Z5097,Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z6082,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3825,Z7121,(R u16 Z355 16)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4745 u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2015 103),(R Z5238 u79 79),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2835,Z6272,Z2835,Z2835⟩⟩,⟨⟨(R Z563 u79 79),(R Z4054 u79 79),Z7625,(R Z563 u79 79)⟩,⟨Z1413,(R Z4834 u72 72),Z1413,Z1413⟩,⟨Z2238,(R (R Z5369 u20 20) u84 84),Z2238,Z2238⟩,⟨Z3051,Z6486,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z6690,(R u65 Z28 65)⟩,⟨Z900,(R (R Z4258 u20 20) u84 84),(R Z7836 u64 64),Z900⟩,⟨(R u93 Z1590 93),Z4987,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),Z5962,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3639,(R Z6868 u64 64),(R Z191 u84 84)⟩,⟨Z1148,Z4515,Z1148,Z1148⟩,⟨(R u104 Z1850 104),Z5144,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u60 Z2645 60),Z6132,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z459,Z3873,Z7181,Z459⟩,⟨Z1323,(R Z4767 u72 72),Z1323,Z1323⟩,⟨(R u104 (R Z2082 u72 72) 104),(R Z5264 u79 79),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2873,Z6376,Z2873,Z2873⟩⟩,⟨⟨Z579,Z4087,Z7675,Z579⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z4862 u72 72),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2275,Z5427,Z2275,Z2275⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6528,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,Z6726,(R u1 Z45 1)⟩,⟨(R Z959 u20 20),(R (R Z4306 u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1658 u80 80),Z5027,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2518 113),Z6002,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z261,Z3677,Z6923,Z261⟩,⟨Z1186,Z4584,Z1186,Z1186⟩,⟨Z1871,(R (R (R Z5193 u20 20) u79 79) u84 84),Z1871,Z1871⟩,⟨Z2749,Z6178,Z2749,Z2749⟩⟩,⟨⟨(R u106 Z500 106),(R Z3976 u72 72),Z7346,(R u106 Z500 106)⟩,⟨Z1357,(R (R (R Z4786 u20 20) u72 72) u84 84),Z1357,Z1357⟩,⟨(R u106 Z2178 106),(R Z5305 u79 79),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u49 Z2895 49),Z6412,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z613 u80 80),Z4134,(R Z7717 u64 64),(R Z613 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z4905 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z5499,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z6564,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3528,Z6774,(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z4355,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z1756 106),(R Z5069 u79 79),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2551 113),Z6036,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3769,Z7022,(R Z296 u72 72)⟩,⟨Z1211,Z4714,Z1211,Z1211⟩,⟨(R u104 Z1954 104),(R Z5217 u79 79),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2785,Z6218,Z2785,Z2785⟩⟩,⟨⟨Z533,(R Z4008 u72 72),Z7525,Z533⟩,⟨Z1392,(R Z4808 u72 72),Z1392,Z1392⟩,⟨Z2211,(R (R Z5334 u20 20) u84 84),Z2211,Z2211⟩,⟨(R Z2994 u124 124),Z6451,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4174,(R Z7753 u64 64),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),(R Z4926 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z5606,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3298,(R Z6600 u64 64),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3327,(R Z6670 u64 64),(R u1 Z13 1)⟩,⟨(R u16 Z791 16),(R Z4231 u79 79),Z7821,(R u16 Z791 16)⟩,⟨(R u29 Z1555 29),Z4961,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z5745,Z2435,Z2435⟩⟩,⟨⟨Z159,Z3596,Z6842,Z159⟩,⟨Z1133,Z4454,Z1133,Z1133⟩,⟨Z1828,Z5116,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6090,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3829,Z7131,(R u16 Z361 16)⟩,⟨(R u93 Z1281 93),(R Z4750 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),(R Z5245 u79 79),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2847,(R Z6290 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z567,(R (R Z4060 u20 20) u84 84),Z7640,Z567⟩,⟨Z1419,(R Z4839 u72 72),Z1419,Z1419⟩,⟨Z2242,(R (R Z5377 u20 20) u84 84),Z2242,Z2242⟩,⟨(R u60 Z3060 60),Z6494,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R Z6698 u64 64),(R u65 Z32 65)⟩,⟨Z908,(R (R Z4270 u20 20) u84 84),Z7844,Z908⟩,⟨(R u16 Z1623 16),Z4998,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2506 113),Z5974,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,Z6874,(R u1 Z195 1)⟩,⟨Z1160,Z4534,Z1160,Z1160⟩,⟨Z1854,Z5151,Z1854,Z1854⟩,⟨(R Z2677 u84 84),Z6144,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z480,Z3877,Z7242,Z480⟩,⟨Z1335,(R (R Z4771 u72 72) u79 79),Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R Z5272 u79 79),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,Z6384,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z584 16),Z4106,(R Z7681 u64 64),(R u16 Z584 16)⟩,⟨(R u29 Z1468 29),(R Z4867 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2283 106),Z5439,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6536,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,Z6741,(R u65 Z65 65)⟩,⟨Z982,Z4313,Z982,Z982⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5050,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6010,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z268,Z3722,Z6953,Z268⟩,⟨Z1195,Z4606,Z1195,Z1195⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5197 u20 20) u79 79) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,Z6188,Z2768,Z2768⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z3982 u72 72) u79 79),(R Z7361 u64 64),(R u106 Z505 106)⟩,⟨Z1362,(R (R (R Z4790 u20 20) u72 72) u84 84),Z1362,Z1362⟩,⟨(R u106 Z2183 106),(R (R Z5314 u20 20) u84 84),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2934 113),Z6424,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,Z4143,Z7724,Z618⟩,⟨(R u93 Z1490 93),Z4911,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z5528,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),Z6576,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,(R Z6805 u64 64),(R u1 Z102 1)⟩,⟨Z1095,Z4367,Z1095,Z1095⟩,⟨(R Z1787 u39 39),(R (R Z5075 u20 20) u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2555 113),Z6050,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3794,Z7056,Z300⟩,⟨Z1221,Z4730,Z1221,Z1221⟩,⟨(R u104 Z1963 104),(R Z5223 u79 79),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2796,Z6238,Z2796,Z2796⟩⟩,⟨⟨Z537,(R Z4015 u72 72),(R Z7556 u64 64),Z537⟩,⟨Z1396,(R Z4813 u72 72),Z1396,Z1396⟩,⟨Z2220,(R (R Z5341 u20 20) u84 84),Z2220,Z2220⟩,⟨(R u60 Z3006 60),Z6458,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z722,Z4186,(R Z7758 u64 64),Z722⟩,⟨(R u29 Z1507 29),(R Z4932 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5639,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3305,Z6636,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z6678,(R u65 Z20 65)⟩,⟨(R u16 Z795 16),(R Z4238 u79 79),Z7828,(R u16 Z795 16)⟩,⟨(R u29 Z1565 29),Z4968,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u104 Z2469 104),Z5803,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z165 u20 20),Z3616,Z6850,(R Z165 u20 20)⟩,⟨Z1138,Z4466,Z1138,Z1138⟩,⟨Z1838,Z5127,Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R Z6100 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3859,Z7152,(R u16 Z370 16)⟩,⟨Z1304,(R Z4754 u72 72),Z1304,Z1304⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z5253 u79 79),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6354,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4071,Z7646,(R u16 Z571 16)⟩,⟨(R u60 Z1429 60),(R Z4848 u72 72),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2251,(R (R Z5388 u20 20) u84 84),Z2251,Z2251⟩,⟨(R u60 Z3067 60),Z6510,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R Z6708 u64 64),(R u1 Z37 1)⟩,⟨(R Z930 u84 84),(R (R Z4280 u20 20) u84 84),(R Z7852 u64 64),(R Z930 u84 84)⟩,⟨Z1645,Z5006,Z1645,Z1645⟩,⟨(R u113 Z2510 113),Z5982,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3652,(R Z6882 u64 64),(R u65 Z227 65)⟩,⟨Z1170,Z4539,Z1170,Z1170⟩,⟨Z1858,Z5161,Z1858,Z1858⟩,⟨Z2681,Z6154,Z2681,Z2681⟩⟩,⟨⟨(R Z485 u42 42),Z3881,Z7278,(R Z485 u42 42)⟩,⟨Z1347,(R (R Z4775 u72 72) u79 79),Z1347,Z1347⟩,⟨(R u106 Z2170 106),(R Z5281 u79 79),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2881,Z6394,Z2881,Z2881⟩⟩,⟨⟨Z595,Z4119,Z7691,Z595⟩,⟨(R u29 Z1472 29),(R Z4875 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),Z5459,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3180 u64 64),Z6548,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,Z6748,(R u65 Z69 65)⟩,⟨(R Z986 u84 84),Z4318,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5057 u20 20) u79 79) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6018,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z3737,Z6995,Z281⟩,⟨Z1199,Z4619,Z1199,Z1199⟩,⟨Z1943,(R (R (R Z5204 u20 20) u79 79) u84 84),Z1943,Z1943⟩,⟨Z2776,Z6198,Z2776,Z2776⟩⟩,⟨⟨Z519,(R (R (R Z3988 u20 20) u72 72) u84 84),Z7381,Z519⟩,⟨Z1380,(R (R (R Z4797 u20 20) u72 72) u84 84),Z1380,Z1380⟩,⟨(R u106 Z2187 106),(R (R Z5321 u20 20) u84 84),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z2959 60),Z6432,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4151,Z7734,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z4917,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z5547,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3254,Z6584,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,Z6820,(R u65 Z116 65)⟩,⟨Z1108,Z4385,Z1108,Z1108⟩,⟨(R u103 Z1796 103),(R (R Z5082 u20 20) u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2574,Z6062,Z2574,Z2574⟩⟩,⟨⟨(R Z322 u39 39),Z3811,Z7095,(R Z322 u39 39)⟩,⟨(R Z1226 u20 20),(R (R (R Z4735 u20 20) u72 72) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1975,(R Z5229 u79 79),Z1975,Z1975⟩,⟨(R Z2812 u39 39),Z6248,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z547,(R Z4034 u72 72),Z7567,Z547⟩,⟨Z1404,(R Z4817 u72 72),Z1404,Z1404⟩,⟨Z2225,(R (R Z5357 u20 20) u84 84),Z2225,Z2225⟩,⟨Z3037,Z6470,Z3037,Z3037⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R Z4192 u20 20) u79 79) u84 84),Z7777,(R u16 Z779 16)⟩,⟨(R u93 Z1527 93),(R (R Z4939 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z5659,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3312 u124 124),Z6648,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,Z6683,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4250 u79 79),(R Z7832 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),Z4979,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2484 u80 80),Z5954,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z182,Z3632,Z6863,Z182⟩,⟨Z1144,Z4498,Z1144,Z1144⟩,⟨Z1846,Z5138,Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z6118,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3863,(R Z7157 u64 64),(R u65 Z441 65)⟩,⟨Z1316,(R Z4758 u72 72),Z1316,Z1316⟩,⟨(R u104 Z2067 104),(R Z5258 u79 79),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2868,Z6362,Z2868,Z2868⟩⟩,⟨⟨Z575,Z4079,Z7667,Z575⟩,⟨Z1442,(R Z4855 u72 72),Z1442,Z1442⟩,⟨(R u60 Z2262 60),(R (R Z5413 u20 20) u84 84),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6520,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3422,Z6715,(R u1 Z41 1)⟩,⟨Z934,(R (R Z4295 u20 20) u84 84),Z934,Z934⟩,⟨Z1654,Z5012,Z1654,Z1654⟩,⟨(R u113 Z2514 113),Z5990,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3671,Z6894,Z247⟩,⟨Z1179,Z4555,Z1179,Z1179⟩,⟨(R u104 Z1862 104),Z5181,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2714 113),Z6162,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z496,Z3885,Z7334,Z496⟩,⟨Z1353,(R (R Z4782 u72 72) u79 79),Z1353,Z1353⟩,⟨(R u106 Z2174 106),(R Z5299 u79 79),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u104 Z2885 104),Z6402,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z605,(R (R Z4126 u20 20) u84 84),Z7712,Z605⟩,⟨(R u29 Z1477 29),(R Z4899 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),Z5475,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3195,Z6556,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z88,Z3503,(R Z6763 u64 64),Z88⟩,⟨(R u29 Z1050 29),Z4334,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1737 u42 42),(R Z5063 u79 79),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2531 49),(R Z6026 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z3758,Z7016,Z292⟩,⟨Z1204,Z4694,Z1204,Z1204⟩,⟨(R Z1948 u40 40),(R Z5209 u79 79),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2781,Z6210,Z2781,Z2781⟩⟩,⟨⟨Z528,(R Z3998 u72 72),(R Z7387 u64 64),Z528⟩,⟨Z1388,(R Z4801 u72 72),Z1388,Z1388⟩,⟨Z2198,(R (R Z5327 u20 20) u84 84),Z2198,Z2198⟩,⟨(R u106 Z2989 106),Z6440,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u16 Z685 16),Z4168,(R Z7740 u64 64),(R u16 Z685 16)⟩,⟨(R u93 Z1498 93),(R Z4922 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z5599,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3261,Z6592,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,Z6829,(R u65 Z126 65)⟩,⟨Z1118,Z4418,Z1118,Z1118⟩,⟨(R u103 Z1810 103),Z5089,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2578 49),Z6074,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3820,Z7113,(R u103 Z342 103)⟩,⟨Z1236,(R Z4739 u72 72),Z1236,Z1236⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5234 u79 79),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2829 103),Z6258,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4046 u72 72),Z7613,(R Z559 u79 79)⟩,⟨Z1409,(R Z4827 u72 72),Z1409,Z1409⟩,⟨Z2233,(R (R Z5362 u20 20) u84 84),Z2233,Z2233⟩,⟨(R Z3047 u124 124),Z6478,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4203 u79 79),Z7785,(R u16 Z783 16)⟩,⟨(R u93 Z1531 93),(R (R Z4943 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z5719,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3317,Z6654,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34870 ok34870)

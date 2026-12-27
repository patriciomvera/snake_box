import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s38529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 675616915825278988) (lf 57349)) (node (lf 1400875) (lf 112161125400640) (lf 8560226090190170095654) (lf 1400875)) (node (lf 114912455614661) (lf 7896161321232462676012) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 16644735060) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13355901063) (lf 3350935) (lf 828759097989333006) (lf 13355901063)) (node (lf 16174686383) (lf 2031811) (lf 1153049060304551992) (lf 16174686383)) (node (lf 62128917192721) (lf 9371900848231422787630) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995246) (lf 1130533258238197772) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1543675923) (lf 3408241) (lf 828743701202665492) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 900815587817930768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 12214337590) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936101521842143284) (lf 1130534359494672422) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 303139) (lf 94568939257900) (lf 747687704002871332) (lf 303139)) (node (lf 1597507) (lf 136353669611536) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 116554675683392) (lf 1876131) (lf 1876131)) (node (lf 141303956185273) (lf 140754334613612) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1204359) (lf 3522833) (lf 1153029266142167052) (lf 1204359)) (node (lf 11068532865973856059428) (lf 138549404860480) (lf 1107986675215024184) (lf 11068532865973856059428)) (node (lf 12175328511995280900106) (lf 9372026947921477763116) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449976939) (lf 17047683198) (lf 7449976939) (lf 7449976939))) (node (node (lf 1646729) (lf 3293511) (lf 1153022669206519822) (lf 1646729)) (node (lf 64324987412501) (lf 136353670258772) (lf 9002947964452679057476) (lf 64324987412501)) (node (lf 1744981) (lf 100067638165556) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 1130493676355878932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12147925139) (lf 3391869) (lf 792723704437309462) (lf 12147925139)) (node (lf 516157) (lf 1080962874132037648) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 8855355989767643299894) (lf 1827019) (lf 1827019)) (node (lf 134705544077493) (lf 1130512370469748792) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12148121765) (lf 11678277678) (lf 1153029267752779812) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 7379481350381815316524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1144052852273938496) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050675216444) (lf 675614716802023432) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 6051207674188580175886) (lf 2483200005)) (node (lf 130304812884109) (lf 1135017068199903304) (lf 140750777352262) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 1116992774823395374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429645) (lf 136355548889184) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9887797105876965343236) (lf 3293529) (lf 9076734911060837531662) (lf 9887797105876965343236)) (node (lf 103915996881045) (lf 16644333664) (lf 1107994367903858758) (lf 103915996881045)) (node (lf 134704470204565) (lf 1117002670830846004) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 138000521674774) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838659591) (lf 95668450738192) (lf 9002758787979561713686) (lf 5838659591)) (node (lf 4362575925) (lf 524304) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 1117010367546572854) (lf 16980353229) (lf 16980353229)) (node (lf 13798700558169410289718) (lf 1130533261996294212) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15503581351) (lf 918841538447507508) (lf 140748494929956) (lf 15503581351)) (node (lf 12027664485213765386246) (lf 7822239236948668891180) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 1117024662405906504) (lf 15369543845) (lf 15369543845)) (node (lf 141304358887647) (lf 1153022668803866632) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 7674584203072756809742) (lf 2617319431)) (node (lf 131403519221927) (lf 1144026463994478659) (lf 1108015262517346412) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 918829987938271278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 1130512367248523272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154239495) (lf 3342691) (lf 738671708655091732) (lf 3154239495)) (node (lf 30239992635415) (lf 1144052854756982908) (lf 1108015258624950360) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 7896161325630509187124) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679251) (lf 1130517866685792292) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220745) (lf 10939531280) (lf 1153029266813255702) (lf 1220745)) (node (lf 8523358271) (lf 13690830864) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 1144024264971190336) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 135805189939383) (lf 1130533262801600592) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12416589989) (lf 954863182198366262) (lf 7674728331454972461094) (lf 12416589989)) (node (lf 48933703852103) (lf 9298059827641410191404) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 9371900864724097204300) (lf 15638257831) (lf 15638257831)) (node (lf 141304291885304) (lf 8781587002582412951560) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 738667310608580620) (lf 155655)) (node (lf 90068884478223274941366282) (lf 1597504) (lf 9076734924254977064998) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 9298113870836938735660) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 131955757547606) (lf 15638257865) (lf 15638257865))) (node (node (lf 40133315338247) (lf 3473729) (lf 96766553423886) (lf 40133315338247)) (node (lf 3691421747) (lf 16913031292) (lf 1153055657374416952) (lf 3691421747)) (node (lf 131955422757064) (lf 9298122879135705120814) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192058031) (lf 1130484879860072462) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 3277173) (lf 882786896731209748) (lf 12013723795)) (node (lf 171528109367350) (lf 963865983540641808) (lf 171528109367350) (lf 171528109367350)) (node (lf 1549291054346977352) (lf 136351656181814) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104664576213) (lf 138001058758712) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351843) (lf 963864884029186092) (lf 936845490522816548) (lf 1351843)) (node (lf 680003) (lf 131948912312336) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1144030862041055296) (lf 1892515) (lf 1892515)) (node (lf 1121531563521933496) (lf 140754334679156) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1335435) (lf 3277077) (lf 1153035863212032012) (lf 1335435)) (node (lf 11068532865973856010252) (lf 918844288233209928) (lf 107763951403076) (lf 11068532865973856010252)) (node (lf 1053954476615417994) (lf 98967723868206) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726059) (lf 1144030862041153620) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3293515) (lf 8781532962685419290638) (lf 5033271307)) (node (lf 64325524299797) (lf 1144030864524427348) (lf 1098986069003272260) (lf 64325524299797)) (node (lf 51133264076869) (lf 1116992775226048564) (lf 51133264076869) (lf 51133264076869)) (node (lf 1657386792527921232) (lf 1130511268542185492) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1745045) (lf 3506557) (lf 7674584207470803320854) (lf 1745045)) (node (lf 11585104751533025017898) (lf 100059853537296) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056395) (lf 116560447045686) (lf 2056395) (lf 2056395)) (node (lf 9150688575524852891828) (lf 1130533261190987832) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15369412773) (lf 1080959579020197934) (lf 8707755005684329529380) (lf 15369412773)) (node (lf 125907840344261) (lf 783720899605282860) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 9371864833728054919240) (lf 7852564517) (lf 7852564517)) (node (lf 141304224522429) (lf 7674584199774221926408) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 7305586271203111387150) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 1144024269602144328) (lf 1071971072335528016) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 954858784151830574) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 1144052852273938528) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11610988683) (lf 3539291) (lf 9076861011850404134926) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 139648916504672) (lf 1153052359779008582) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 7896125296833490157620) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057660081) (lf 137998776336406) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429642899) (lf 10939269136) (lf 882802294054748182) (lf 14429642899)) (node (lf 8389107765) (lf 16643522576) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1135007169977778230) (lf 6510338135) (lf 6510338135)) (node (lf 136905775538359) (lf 140750642700356) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 127005875364007) (lf 98966986031156) (lf 891809494383247398) (lf 127005875364007)) (node (lf 118210990497927) (lf 9297978762848117375020) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 9372081006510169096264) (lf 7986815079) (lf 7986815079)) (node (lf 140203773386943) (lf 8560172030501967134728) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 1153011674090078222) (lf 4764852231)) (node (lf 96218744414351) (lf 14362001475) (lf 140753864360052) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 9371864819434403758126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 1130531058946473992) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95667109314694) (lf 3260777) (lf 7305658332095684329492) (lf 95667109314694)) (node (lf 93696104730988573316399126) (lf 94562295316496) (lf 9076870070726705397868) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 9298113875234985246772) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880275) (lf 1130534359360454692) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165137297544) (lf 131954482479120) (lf 8707754997987748134934) (lf 101165137297544)) (node (lf 8523341871) (lf 136353132675088) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 1080976068271767616) (lf 843877) (lf 843877)) (node (lf 9150697582724241866934) (lf 138004547862616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15637880997) (lf 107214598307894) (lf 8781532975879558823974) (lf 15637880997)) (node (lf 48933166964745) (lf 918828888426643500) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 1080976068271931468) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 1062924286098604040) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 936845488912203788) (lf 286739)) (node (lf 11745452171) (lf 10939531328) (lf 9076861025044543668262) (lf 11745452171)) (node (lf 1044949476249747652) (lf 1117010366875484204) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835899593) (lf 16107044960) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1188989884648439812) (lf 3195205) (lf 140749300678670) (lf 1188989884648439812)) (node (lf 16308936883) (lf 963886874261880899) (lf 8707755023276515573828) (lf 16308936883)) (node (lf 5839167571) (lf 1117024660661076014) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788374758) (lf 1130494775464869902) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46732801122323) (lf 3211639) (lf 1153030366190682132) (lf 46732801122323)) (node (lf 136901614297269) (lf 1144009971319816208) (lf 136901614297269) (lf 136901614297269)) (node (lf 778315) (lf 7896107283534492270646) (lf 778315) (lf 778315)) (node (lf 139104933028053) (lf 16845766744) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351717) (lf 1135001675037114412) (lf 140749300858916) (lf 1351717)) (node (lf 1728707) (lf 136355548889104) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1144031961552699456) (lf 1990851) (lf 1990851)) (node (lf 1040507) (lf 1152998479547695112) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 1153055654421626892) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 963880277192015907) (lf 1107993272284790852) (lf 130303739125901)) (node (lf 59928820162629) (lf 9371756733043346669614) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1135043459767304276) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3391829) (lf 8560181040999756775438) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 117660831187030) (lf 9076861041537218084932) (lf 93091568025198314593337364)) (node (lf 64327672045637) (lf 918833285130879028) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107185) (lf 1130531059751780372) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12147925125) (lf 3408255) (lf 792724803948953622) (lf 12147925125)) (node (lf 2056381) (lf 954863182198259728) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 16644489270) (lf 6510321741) (lf 6510321741)) (node (lf 69826975260759) (lf 140754334187576) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412526040113556504708) (lf 1135002774548742190) (lf 8707800041680603316260) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 7379508371979579588652) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 131954818023496) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513899808129212) (lf 936845488643768328) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 8781325797102559870990) (lf 13221601413)) (node (lf 61026049777679) (lf 954875282128011340) (lf 127555160834136) (lf 61026049777679)) (node (lf 130306155323589) (lf 1135002771931004974) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 1130481580922486792) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758472325) (lf 3473761) (lf 1153055654555844622) (lf 13758472325)) (node (lf 9002857885867424645268) (lf 136355548889155) (lf 1071971067906162768) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 9371864822732938641460) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303419117745) (lf 1130537656955863062) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118209782145171) (lf 112161125400592) (lf 1044931880640380950) (lf 118209782145171)) (node (lf 16980091061) (lf 13422362640) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 9372080996614564446262) (lf 778327) (lf 778327)) (node (lf 136905775440087) (lf 1130531063107223622) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11208532105) (lf 136351521988660) (lf 1071953479478394918) (lf 11208532105)) (node (lf 1035937878814244998) (lf 94564442964012) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 131955086458956) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099197104318) (lf 8560181037701221892104) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 7305658328797149446158) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 786499) (lf 882806687940509752) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 131953073193006) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 1130538755527983112) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361898509) (lf 3244397) (lf 936845489449074708) (lf 44531361898509)) (node (lf 135801968418967) (lf 954857684640038928) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951430) (lf 1080962874132398132) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 138000521805862) (lf 2007157) (lf 2007157))) (node (node (lf 1810573) (lf 138546786885648) (lf 936831191771381782) (lf 1810573)) (node (lf 17114325167) (lf 14362001424) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 14227767360) (lf 942183) (lf 942183)) (node (lf 136905775554793) (lf 17181925464) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15637815433) (lf 136351656992822) (lf 891803991590617126) (lf 15637815433)) (node (lf 44535120437257) (lf 9371864818334892130348) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 9298239989218691383372) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 140746615881736) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 7674674273965792755724) (lf 1204357)) (node (lf 24741897609229) (lf 16644333632) (lf 936849889374634040) (lf 24741897609229)) (node (lf 1044949476249731208) (lf 1135001672419639340) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712081641) (lf 16644964464) (lf 16712081641) (lf 16712081641))) (node (node (lf 13490004103) (lf 3342661) (lf 828740402667782158) (lf 13490004103)) (node (lf 8929043885775664726162) (lf 116561319559252) (lf 1153030369411907652) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 9372080992216517935150) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788341934) (lf 1130512367651176462) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10182981059645083369476) (lf 3449251) (lf 140747421188116) (lf 10182981059645083369476)) (node (lf 1515701) (lf 918833285130780688) (lf 1515701) (lf 1515701)) (node (lf 1810643) (lf 9371846809433940754486) (lf 1810643) (lf 1810643)) (node (lf 136905641074869) (lf 138005085290612) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10773132750418740527108) (lf 95661806960675) (lf 1153022670682914852) (lf 10773132750418740527108)) (node (lf 46734412128261) (lf 139654620758032) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 1135039055815114816) (lf 7315726437) (lf 7315726437)) (node (lf 2056427) (lf 666607517547266056) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 7231790287708884205582) (lf 2483101701)) (node (lf 103915728511117) (lf 109964249792584) (lf 1044943977013116998) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 100067235512366) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722662957) (lf 136353803927638) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 909820592747806859) (lf 3359063) (lf 1153030365788028942) (lf 909820592747806859)) (node (lf 134702322573461) (lf 136353804738646) (lf 8781587036667273412678) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 1144013269854847028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363537) (lf 1130538756333289492) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 1597475) (lf 747680007421476886) (lf 1237015)) (node (lf 1466539) (lf 1135007169977434128) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 1117009268034928694) (lf 8389369933) (lf 8389369933)) (node (lf 69826975031351) (lf 1130517868833275972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10847144907794593103878) (lf 98966985769012) (lf 1153035864822644772) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 9297969755648862617644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 7896161336625625464904) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544902398014) (lf 7305739390291907379208) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 792723703900438542) (lf 7231862348606289805445)) (node (lf 97318524510351) (lf 112156629106755) (lf 135251742343256) (lf 97318524510351)) (node (lf 130306155323533) (lf 8855337970971087274030) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 1130494775062216712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973579) (lf 3162467) (lf 792716007721582612) (lf 1140973579)) (node (lf 34638441930775) (lf 138555109433468) (lf 9076861048134287851600) (lf 34638441930775)) (node (lf 65426781003847) (lf 131953475846196) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445818464106941382832) (lf 138000521789476) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416376981) (lf 116553870237712) (lf 1107982275423682582) (lf 12416376981)) (node (lf 1564735) (lf 1080973869248479248) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 109957605818432) (lf 53332690018385) (lf 53332690018385)) (node (lf 140204310421687) (lf 1130538759688732742) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637815463) (lf 100066497396790) (lf 7674674288259443916838) (lf 15637815463)) (node (lf 44535120453701) (lf 1144008871808335916) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 954875277631717452) (lf 6912794663) (lf 6912794663)) (node (lf 141304358969585) (lf 1153030365385375752) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 10134610055) (lf 3309881) (lf 8707610878401625505806) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 16107044931) (lf 1153030368606601272) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 7896161322331974303790) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574823) (lf 138000521592844) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1225023080250851340) (lf 3285391) (lf 1071953478270435348) (lf 1225023080250851340)) (node (lf 9076653869361651925158) (lf 1135001672419213328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 9372026952319524274228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 64328208916533) (lf 1130517866820010022) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 157236471513110) (lf 783720904101576748) (lf 792724804888477732) (lf 157236471513110)) (node (lf 1441187619047702584) (lf 16912449552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 2031680) (lf 1892581) (lf 1892581)) (node (lf 136905775456441) (lf 1130538761970434152) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1044931881714614408) (lf 1144014371850010678) (lf 9002902911963730853926) (lf 1044931881714614408)) (node (lf 57730333810761) (lf 131952938975276) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621353597059760200) (lf 9372081008709192351820) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3318163) (lf 1153055654153191432) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 1153003977374351372) (lf 155653)) (node (lf 3154485291) (lf 524323) (lf 8707800042780114944038) (lf 3154485291)) (node (lf 128106595147973) (lf 954857685445673004) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 138552693194836) (lf 16175145191) (lf 16175145191))) (node (node (lf 13356032135) (lf 3375425) (lf 882802293517877262) (lf 13356032135)) (node (lf 16174686381) (lf 16912449571) (lf 9076861034940148318264) (lf 16174686381)) (node (lf 132505178579145) (lf 963865984212058158) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 1130537656284774412) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10109185075051545919507) (lf 3457393) (lf 1153022669609173012) (lf 10109185075051545919507)) (node (lf 1515577) (lf 918829986595848208) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 954863182198341686) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028083) (lf 1130537658029604902) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 319523) (lf 900827139401121836) (lf 1153012775078117412) (lf 319523)) (node (lf 565315) (lf 1135023662652096528) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1080980466318344256) (lf 1925351) (lf 1925351)) (node (lf 1153058410315284712) (lf 1130538762373087342) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1335431) (lf 3358995) (lf 1153030365653811212) (lf 1335431)) (node (lf 11068532857727317475340) (lf 139646432968739) (lf 140749837828152) (lf 11068532857727317475340)) (node (lf 15772262603) (lf 1135043457082949676) (lf 15772262603) (lf 15772262603)) (node (lf 7449960523) (lf 139654889193596) (lf 7449960523) (lf 7449960523))) (node (node (lf 1138699) (lf 3342663) (lf 7305793436785970806798) (lf 1138699)) (node (lf 31339638464533) (lf 136353669611587) (lf 1153035866970128452) (lf 31339638464533)) (node (lf 64327403610195) (lf 7822239241346715402292) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129856913489) (lf 1130494775867523092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408787) (lf 3416479) (lf 6789140491931134230550) (lf 14295408787)) (node (lf 499755) (lf 136351521865744) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 1117004869988352054) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 1130517868027969592) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11611185285) (lf 13087653934) (lf 7674737337554715590692) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 7527055302971760164908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 112163608428616) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050138345532) (lf 1153003977105915912) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 6124994650483552600078) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 1135017070347386952) (lf 114361021169744) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 9297978763947629002798) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429613) (lf 1135039055815114848) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81000834017446539126980612) (lf 3342681) (lf 1153035863346249742) (lf 81000834017446539126980612)) (node (lf 134702859460773) (lf 16644595808) (lf 140750776631366) (lf 134702859460773)) (node (lf 1098999269653364932) (lf 9371846808334429126708) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057856689) (lf 1130504671606538262) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838921751) (lf 98966985670672) (lf 9076545764274534137878) (lf 5838921751)) (node (lf 4362575917) (lf 116553870213136) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 9371909859828724056118) (lf 1810637) (lf 1810637)) (node (lf 13798732086115580952630) (lf 1130534361507938372) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 12282290311) (lf 954862087988478004) (lf 9076861023945032040484) (lf 12282290311)) (node (lf 12027736542807803314182) (lf 7896026213243641315372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 9298239987019668127816) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358887615) (lf 7305793433487435923464) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764803079) (lf 3506477) (lf 738668410120208398) (lf 4764803079)) (node (lf 105015240155279) (lf 14227767363) (lf 140753327489132) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 8855355985369596788782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 1130517864806744072) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448974183116652550) (lf 3539301) (lf 8560027921910960783380) (lf 9961448974183116652550)) (node (lf 65424633258007) (lf 783720896249823248) (lf 140753863868504) (lf 65424633258007)) (node (lf 135804116164807) (lf 954862083492184116) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 137999715860516) (lf 16577896691) (lf 16577896691))) (node (node (lf 1515669) (lf 13087014928) (lf 7674737329858134196246) (lf 1515669)) (node (lf 516151) (lf 954875276826345488) (lf 516151) (lf 516151)) (node (lf 1585320401457348688) (lf 13690830912) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968363734) (lf 1130537660848177232) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11879620745) (lf 954870335600754742) (lf 882796792335859750) (lf 11879620745)) (node (lf 57729796874311) (lf 112161729380396) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 8855401037858544992332) (lf 16577847527) (lf 16577847527)) (node (lf 141304291885296) (lf 9076734907762302648328) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 286727) (lf 3211529) (lf 1153011673955860492) (lf 286727)) (node (lf 11745468587) (lf 116559171977280) (lf 1153035864956862502) (lf 11745468587)) (node (lf 128107132035269) (lf 9371900847131911159852) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 16644751446) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1188959098322862084) (lf 3506497) (lf 1044931880103510030) (lf 1188959098322862084)) (node (lf 92487031301390908245950482) (lf 17046986878) (lf 7674737355146901635140) (lf 92487031301390908245950482)) (node (lf 16107839692) (lf 9371909855430677545006) (lf 16107839692) (lf 16107839692)) (node (lf 140203907735727) (lf 1130485979371716622) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161436819) (lf 3309941) (lf 1153029266679037972) (lf 14161436819)) (node (lf 171528109367348) (lf 1080959575597105168) (lf 171528109367348) (lf 171528109367348)) (node (lf 778333) (lf 1135007169977516086) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 138001864065092) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368227) (lf 94564442800163) (lf 96768029818916) (lf 1368227)) (node (lf 1614019) (lf 16643784720) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1080981565829988416) (lf 1990891) (lf 1990891)) (node (lf 1153058410315186360) (lf 140754334695542) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597579) (lf 3293461) (lf 140746884317196) (lf 1597579)) (node (lf 97318390292621) (lf 13422362691) (lf 1044942877501489220) (lf 97318390292621)) (node (lf 1679437) (lf 7896017207143898185774) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1117024663211212884) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3391821) (lf 9076680867865308987406) (lf 2885804043)) (node (lf 64324987297813) (lf 1144030862041055299) (lf 1107993268392230980) (lf 64324987297813)) (node (lf 64327403610181) (lf 9297978767246163886132) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 1130512368053829652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925125) (lf 3539325) (lf 738672808166719510) (lf 12147925125)) (node (lf 1564861) (lf 900819985864507408) (lf 1564861) (lf 1564861)) (node (lf 1126021967398977738) (lf 117659958689846) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9298262528114529304756) (lf 1130534360702631992) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99517413499013) (lf 136351119163427) (lf 1153030367264423972) (lf 99517413499013)) (node (lf 112713432342661) (lf 8855220876281263800364) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 116561655005256) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345131228) (lf 1153011673687425032) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 7674521152677973508110) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 13691543628) (lf 1098992670099800144) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 963865983540789294) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 1135043461646352496) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758472331) (lf 3318163) (lf 1153051256509267982) (lf 13758472331)) (node (lf 9002857885867424759956) (lf 139646433230915) (lf 1153055658313941062) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 8855355988668131672116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314385) (lf 1130531059885998102) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159239) (lf 4496818192) (lf 891809493309505558) (lf 12282159239)) (node (lf 8389107757) (lf 138546787123216) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 1144014369366736950) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672231) (lf 140754334285892) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8486322024707295297670) (lf 107214464090164) (lf 936845490657034278) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 11543248940) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 116561923440716) (lf 7047274567) (lf 7047274567)) (node (lf 9445881521099734106334) (lf 1153029265873731592) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617434119) (lf 3195187) (lf 792724803412082702) (lf 2617434119)) (node (lf 131403384971431) (lf 14362894422) (lf 140753998577782) (lf 131403384971431)) (node (lf 8707854109071898083468) (lf 116559910174766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 1130533257969762312) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11678113930) (lf 3309929) (lf 7674593213570546450452) (lf 11678113930)) (node (lf 135802102669479) (lf 900814488306286608) (lf 9076897092324469669996) (lf 135802102669479)) (node (lf 122609976533143) (lf 9371900851529957670964) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880243) (lf 1130537657895387172) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220749) (lf 16643285008) (lf 8781541974282720559126) (lf 1220749)) (node (lf 1040447) (lf 1135019264605519888) (lf 1040447) (lf 1040447)) (node (lf 942181) (lf 136353132675136) (lf 942181) (lf 942181)) (node (lf 9372063017957162926262) (lf 138004682096728) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15637717129) (lf 1080963977066709046) (lf 9076680881059448520742) (lf 15637717129)) (node (lf 57729259986953) (lf 8855355984270085161004) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1135019264605683788) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 1071931485487562760) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 96766419206156) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 13087014976) (lf 1153055656166457382) (lf 15772016811)) (node (lf 936859236700815496) (lf 9371909854331165917228) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712016101) (lf 2031712) (lf 16712016101) (lf 16712016101))) (node (node (lf 1188989885118226438) (lf 3227973) (lf 7231952417295469838350) (lf 1188989885118226438)) (node (lf 12282388627) (lf 963886881576763476) (lf 8781541999571487998020) (lf 12282388627)) (node (lf 14430150867) (lf 9298239972726016966702) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 138000521609230) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801122309) (lf 3252619) (lf 936830092259754004) (lf 46732801122309)) (node (lf 1515703) (lf 819754091852234768) (lf 1515703) (lf 1515703)) (node (lf 1007711) (lf 900819987475267638) (lf 1007711) (lf 1007711)) (node (lf 139104933028021) (lf 138004279984232) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29140078338053) (lf 1144008874291871788) (lf 7305739405685070168100) (lf 29140078338053)) (node (lf 1613893) (lf 1135039055815114768) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 131948912312384) (lf 1990819) (lf 1990819)) (node (lf 2072827) (lf 792711608869699592) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1089541) (lf 3359007) (lf 6051198666989325418510) (lf 1089541)) (node (lf 103915728511141) (lf 963880282359513160) (lf 140750643134532) (lf 103915728511141)) (node (lf 44535388872717) (lf 819750793988456494) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 1144050659022061652) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624254603) (lf 3424597) (lf 8707754993589701623822) (lf 13624254603)) (node (lf 134702591025331) (lf 1080981565829988419) (lf 1153055658179723332) (lf 134702591025331)) (node (lf 64327135043605) (lf 12080119860) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 1130533258775068692) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408773) (lf 3441023) (lf 7231871356900223533078) (lf 14295408773)) (node (lf 1564851) (lf 100062001020944) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 138550679928886) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260727) (lf 891820486613844036) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1368103) (lf 1144009973803499566) (lf 8781587017975575740452) (lf 1368103)) (node (lf 8412670172896167502018) (lf 98967589650476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 16644636744) (lf 15638241477) (lf 15638241477)) (node (lf 9335178535360133824700) (lf 96766150770696) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 9076473702282449567758) (lf 11074183301)) (node (lf 11142112669538808283150) (lf 954875276826345539) (lf 129754184122456) (lf 11142112669538808283150)) (node (lf 114912724033677) (lf 1144009971319963694) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 1130484879457419272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13758734477) (lf 3490145) (lf 1153056754067488782) (lf 13758734477)) (node (lf 1499191) (lf 1135039058432458864) (lf 1107999865461997648) (lf 1499191)) (node (lf 65426915254343) (lf 116560312827956) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464107210014928) (lf 1130538756467507222) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 963870385950048390) (lf 112163272884240) (lf 1062946279149895702) (lf 963870385950048390)) (node (lf 1548461) (lf 954873077803057168) (lf 1548461) (lf 1548461)) (node (lf 1040479) (lf 918844280247222336) (lf 1040479) (lf 1040479)) (node (lf 136905775440055) (lf 1130533262130511942) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15637733541) (lf 1135006073083625524) (lf 1107982276497424422) (lf 15637733541)) (node (lf 8486466154191170060422) (lf 1080958476085624876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 16644669516) (lf 7449927719) (lf 7449927719)) (node (lf 9408965512754617893054) (lf 8707754990291166740488) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3178809) (lf 7674593210272011567118) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 1597536) (lf 1153029269094957112) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 16644423726) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007367613317292) (lf 140754333794312) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 44531361898505) (lf 3162479) (lf 96766956077076) (lf 44531361898505)) (node (lf 135802505322663) (lf 94564442800144) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 1135006070466150452) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329415221) (lf 1130504672680280102) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1810621) (lf 138549404860432) (lf 1153035863883120662) (lf 1810621)) (node (lf 139650796011694) (lf 786448) (lf 139650796011694) (lf 139650796011694)) (node (lf 843843) (lf 14362001472) (lf 843843) (lf 843843)) (node (lf 136905775554745) (lf 1130533264412213352) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15637880969) (lf 136352529563702) (lf 8560181054193896308774) (lf 15637880969)) (node (lf 57730333745221) (lf 116559775957036) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 9372026965513663807564) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260675) (lf 1153049057083326472) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 828739303156154380) (lf 1335429)) (node (lf 59926403964965) (lf 16643547200) (lf 101166881636408) (lf 59926403964965)) (node (lf 1663051) (lf 1144008871808598060) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 138554572243056) (lf 16175145161) (lf 16175145161))) (node (node (lf 13490004103) (lf 3162439) (lf 8560117990604973473806) (lf 13490004103)) (node (lf 1482805) (lf 1080980466318344227) (lf 936856480538820676) (lf 1482805)) (node (lf 14430134419) (lf 819754092523339828) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 1130531059349127182) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220755) (lf 3187075) (lf 9076861015148939018260) (lf 1220755)) (node (lf 16711622837) (lf 12080021520) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 112162400469046) (lf 1810635) (lf 1810635)) (node (lf 139104664461525) (lf 138005219508342) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773348927599370608674) (lf 95668450885678) (lf 7305793448880598712356) (lf 10773348927599370608674)) (node (lf 55530505150469) (lf 1144052852273938448) (lf 55530505150469) (lf 55530505150469)) (node (lf 7852597349) (lf 1144046255204073536) (lf 7852597349) (lf 7852597349)) (node (lf 2072701) (lf 1153002877594271752) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 7305577264003856629774) (lf 4630585349)) (node (lf 130304007577741) (lf 1080973872671359048) (lf 1062958375522631750) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 7822239238048180518958) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 1117024663345430614) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 3178841) (lf 936826793724870670) (lf 1155085)) (node (lf 101716973625493) (lf 1135024766928781398) (lf 1153035867104346182) (lf 101716973625493)) (node (lf 117112149942421) (lf 109963242962996) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363505) (lf 140754333892628) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3691175955) (lf 131952334995523) (lf 8560036930209727168534) (lf 3691175955)) (node (lf 2056371) (lf 1144014369366392848) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 9298113876334496874550) (lf 14832804045) (lf 14832804045)) (node (lf 13798732086116386390102) (lf 107760394633284) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10847144912192639614982) (lf 900818892459933748) (lf 1044925280483475492) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 819749694476828716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1117010368754532424) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544365527102) (lf 7674674271766769500168) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3326251) (lf 6789140487533087719438) (lf 1105927)) (node (lf 131403519221931) (lf 112163273048140) (lf 17181311064) (lf 131403519221931)) (node (lf 130306960629957) (lf 112161863598126) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 138000521560072) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1140973575) (lf 3195235) (lf 792723704303091732) (lf 1140973575)) (node (lf 31339772698647) (lf 139654621061246) (lf 1153051260938453072) (lf 31339772698647)) (node (lf 65426781003799) (lf 16644472884) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445818463007429755056) (lf 1130504672546062372) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1237129) (lf 116561319460880) (lf 140749300744214) (lf 1237129)) (node (lf 4362592311) (lf 136352864206864) (lf 4362592311) (lf 4362592311)) (node (lf 53332555800657) (lf 1080973869248479296) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310323415) (lf 140754334302278) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12416508041) (lf 900819991971561526) (lf 9002839861568947552294) (lf 12416508041)) (node (lf 48933166964805) (lf 109962706092076) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 8855392030659290234956) (lf 16040927463) (lf 16040927463)) (node (lf 141304224751857) (lf 936823495189987336) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 8781397854696597929998) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 16107724912) (lf 8707800052675719594040) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 8855392014166615818286) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574767) (lf 1130504670935449612) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1225023080250851336) (lf 3309935) (lf 1098975076034707476) (lf 1225023080250851336)) (node (lf 9076653869361651925142) (lf 1144008871808172048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1135043457619820596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798452) (lf 137999850078246) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 157236471513102) (lf 810742501865848876) (lf 6789149506826970382372) (lf 157236471513102)) (node (lf 175926223028284) (lf 17046683664) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 16912449600) (lf 1925349) (lf 1925349)) (node (lf 141303956283625) (lf 140754334580840) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1044936279761125512) (lf 1144021519950659638) (lf 9076689888258703278118) (lf 1044936279761125512)) (node (lf 48933703852041) (lf 16644407340) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621357445551800392) (lf 117661971955796) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3326211) (lf 6051171644292049518604) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 7305649320498383061004) (lf 548869)) (node (lf 3020251147) (lf 1335360) (lf 8781587019075087368230) (lf 3020251147)) (node (lf 110514274869385) (lf 8855392013067104190508) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 139652204838996) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7305658333200028598407) (lf 3408193) (lf 891809492772634638) (lf 7305658333200028598407)) (node (lf 131953275027628) (lf 16912769148) (lf 1153051259327840312) (lf 131953275027628)) (node (lf 131955422757064) (lf 8855401021365870575662) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192090799) (lf 1130538755796418572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 3482023) (lf 7305793440084505690132) (lf 10134659219)) (node (lf 35737953558581) (lf 11677319184) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346977364) (lf 100062001102902) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905641320661) (lf 1130538757541249062) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 352291) (lf 954857684640038947) (lf 828759099465728036) (lf 352291)) (node (lf 581699) (lf 1144030862041055248) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 136353669611584) (lf 1990887) (lf 1990887)) (node (lf 9445854497302812360888) (lf 140754334629998) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597575) (lf 3178773) (lf 936825694213242892) (lf 1597575)) (node (lf 11068532865973856059404) (lf 139648916504640) (lf 891820490170613828) (lf 11068532865973856059404)) (node (lf 13758980235) (lf 1144050656337707052) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 9371909876321398472788) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3195211) (lf 882783598196326414) (lf 1006739467)) (node (lf 64325255864357) (lf 136353670520916) (lf 1044942872669519940) (lf 64325255864357)) (node (lf 48933972369429) (lf 7896026217641687826484) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129722695761) (lf 138000521658388) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220741) (lf 3441021) (lf 7231862349700968775702) (lf 1220741)) (node (lf 1007677) (lf 1135006070465789968) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 9298077847537477845046) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513076) (lf 138001058037816) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15369347237) (lf 95668451147822) (lf 891802892078989348) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 7822203208151649861676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 8855355999663247949896) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719085) (lf 7231862342004387381256) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 792716007318929422) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 1144024267454660680) (lf 1044949474571255888) (lf 8707709976289488486564)) (node (lf 130306155323595) (lf 918829986595995694) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 1144046255204073568) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797121270329483274) (lf 3359067) (lf 140747018534926) (lf 9887797121270329483274)) (node (lf 134702322458773) (lf 138549404860512) (lf 1153049061244076102) (lf 134702322458773)) (node (lf 990909030104334484) (lf 112162266251316) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419347153) (lf 1130511268676403222) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10256777044238822162438) (lf 100066497314832) (lf 1153012774138593302) (lf 10256777044238822162438)) (node (lf 8389140541) (lf 6442975248) (lf 8389140541) (lf 8389140541)) (node (lf 2072797) (lf 1080963973644025910) (lf 2072797) (lf 2072797)) (node (lf 140204444672243) (lf 1130537660042870852) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15503646887) (lf 954862082686738484) (lf 828759099599945766) (lf 15503646887)) (node (lf 98531217821732469624815622) (lf 819749696624312364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1135043458961997896) (lf 1892455) (lf 1892455)) (node (lf 140204310388959) (lf 7674728314962298044424) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1543626759) (lf 3522861) (lf 8560027918612425900046) (lf 1543626759)) (node (lf 131404458762415) (lf 14228676692) (lf 1108016362028974190) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 1117004869451481134) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 74775045799944) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95667109314694) (lf 3178857) (lf 792724803814735892) (lf 95667109314694)) (node (lf 65424633159703) (lf 810742494416699408) (lf 140753998102616) (lf 65424633159703)) (node (lf 118211661586583) (lf 8855392017465150701620) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 1130531060825522212) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416360585) (lf 131948911812624) (lf 891795195497594902) (lf 12416360585)) (node (lf 8523341879) (lf 112156629106704) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 954875276826345536) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372063017957968363702) (lf 140754334384208) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15637815461) (lf 963877534855512118) (lf 8560172046994641551398) (lf 15637815461)) (node (lf 44535120453641) (lf 7822338316140471222316) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 1117010369022967884) (lf 16040911047) (lf 16040911047)) (node (lf 141304291852528) (lf 1153035862943596552) (lf 141304291852528) (lf 141304291852528))))) (node (node (node (node (lf 548871) (lf 3227913) (lf 6789149493632830849036) (lf 548871)) (node (lf 11611234443) (lf 116553870237760) (lf 1044926379995103270) (lf 11611234443)) (node (lf 114912455598217) (lf 963864884700430380) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 138552827412566) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9740205138888510980100) (lf 3522881) (lf 1062946278613024782) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 17046683715) (lf 891820484265033796) (lf 12282405043)) (node (lf 16107839688) (lf 1080959575597514798) (lf 16107839688) (lf 16107839688)) (node (lf 140203773485231) (lf 738668412469018638) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 945853788350218387) (lf 3342709) (lf 7674737328758622568468) (lf 945853788350218387)) (node (lf 12416639157) (lf 136351119163408) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 1144014369366474806) (lf 761931) (lf 761931)) (node (lf 134706483601589) (lf 138001998282822) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1400995) (lf 94568939520044) (lf 1044931881579905060) (lf 1400995)) (node (lf 1630403) (lf 138546787385360) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 136353803845696) (lf 1925315) (lf 1925315)) (node (lf 1153058410180968632) (lf 792710509358055432) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1335443) (lf 3162391) (lf 9076861010750892507148) (lf 1335443)) (node (lf 95119232770189) (lf 13423370312) (lf 1062957276011003972) (lf 95119232770189)) (node (lf 59928820162635) (lf 810743596881182766) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 9298239993616737894484) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 3457357) (lf 7674737325460087685134) (lf 5033287691)) (node (lf 93089501971846011145191444) (lf 117658683703382) (lf 140750642413636) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 9371765743541136310324) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363565) (lf 1130517865612050452) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295408773) (lf 3359103) (lf 8560027923010472411158) (lf 14295408773)) (node (lf 1548467) (lf 918834384642424848) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 12214599734) (lf 1810525) (lf 1810525)) (node (lf 9298276040562678857908) (lf 1130537659237564472) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 125906229502117) (lf 136351120121902) (lf 936838888352776228) (lf 125906229502117)) (node (lf 125908377215173) (lf 9297942734051098345516) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304034852) (lf 117661166649416) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 9445872513900345131196) (lf 7305658325498614562824) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 8559964868217642598414) (lf 10000375941)) (node (lf 1433647) (lf 13690830915) (lf 1107999869354557520) (lf 1433647)) (node (lf 130305886871693) (lf 1080959575597252654) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 1144050660901109872) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835723) (lf 3375457) (lf 9076870019049658892302) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 139651063988320) (lf 1044949469739286608) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 1117004869854134324) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419314353) (lf 1130533258909286422) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14429642887) (lf 109964249595920) (lf 936845489583292438) (lf 14429642887)) (node (lf 12685058221) (lf 139646432968720) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 9372026953419035902006) (lf 794719) (lf 794719)) (node (lf 140204444672215) (lf 1130517868967493702) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11879637157) (lf 1080971125033140276) (lf 96768164036646) (lf 11879637157)) (node (lf 1035945575462789314) (lf 954857684640202796) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 117661435084876) (lf 7047274535) (lf 7047274535)) (node (lf 9445881521099734106302) (lf 7674737322161552801800) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 6789149494732342476814) (lf 4764917767)) (node (lf 105015105872015) (lf 786467) (lf 7305793459875714990136) (lf 105015105872015)) (node (lf 1712209) (lf 117659421818926) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 1130534357481406472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11678113926) (lf 3342697) (lf 8560036929110215540756) (lf 11678113926)) (node (lf 135802102669463) (lf 918828887084204048) (lf 1153056760375722092) (lf 135802102669463)) (node (lf 135804653068439) (lf 8855401024664405458996) (lf 135804653068439) (lf 135804653068439)) (node (lf 16309182643) (lf 1130538757407031332) (lf 16309182643) (lf 16309182643))) (node (node (lf 1548437) (lf 16644333584) (lf 9076689879462610255894) (lf 1548437)) (node (lf 12819292335) (lf 1144026463994478608) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1135019264605519936) (lf 827459) (lf 827459)) (node (lf 9372058511608756486326) (lf 138005084799064) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12416589961) (lf 1080971125167358006) (lf 1153029267886997542) (lf 12416589961)) (node (lf 48933703852101) (lf 1117004869317263404) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 1144026463994642508) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 1098953083654438920) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 140749300662284) (lf 1106053)) (node (lf 8633859947400709554314) (lf 131952334995520) (lf 882806693846089784) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 1080958476085887020) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 16912449632) (lf 15638241481) (lf 15638241481))) (node (node (lf 1188989885118226436) (lf 3260741) (lf 7305739393590442262542) (lf 1188989885118226436)) (node (lf 16308953267) (lf 116559172075604) (lf 9002902928456405270596) (lf 16308953267)) (node (lf 16309199059) (lf 9372026949020989390894) (lf 16309199059) (lf 16309199059)) (node (lf 1080995317913796782) (lf 1130504671069667342) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1243022085866012676) (lf 3277175) (lf 9002947938064399990804) (lf 1243022085866012676)) (node (lf 16711622839) (lf 98960341893136) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844770111562) (lf 1117002670965063734) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905641205973) (lf 138004548419692) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 55528894341157) (lf 810743601377476654) (lf 7674674287159932289060) (lf 55528894341157)) (node (lf 46734412161093) (lf 1144046255204073488) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 139646433230912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089211) (lf 7674485120582419595272) (lf 2089211) (lf 2089211)))) (node (node (node (lf 872488965) (lf 3408159) (lf 6124985643284297842702) (lf 872488965)) (node (lf 97318390243469) (lf 963880277192015939) (lf 936857585956028486) (lf 97318390243469)) (node (lf 51132458639373) (lf 7379517380278345973806) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792478765) (lf 9372081013107238862932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476787339) (lf 3473749) (lf 8781541969884674048014) (lf 11476787339)) (node (lf 99517816152213) (lf 1080981571400237142) (lf 936857580050448454) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 98962489475124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 1130534358286712852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295670933) (lf 3506559) (lf 7305658333195195957270) (lf 14295670933)) (node (lf 1564843) (lf 1080963973643681808) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 139650191573046) (lf 6241820749) (lf 6241820749)) (node (lf 69826975162455) (lf 1130512371275055172) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10846928735012479320070) (lf 819754091852234787) (lf 9002947946860493013028) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 7896017206044386557996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 138551887888456) (lf 15638241445) (lf 15638241445)) (node (lf 2089087) (lf 140749300629512) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 1153003977508569102) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 963882476215304259) (lf 130853695766616) (lf 11142328850567594852390)) (node (lf 130306960662733) (lf 7527172397661583638574) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091621) (lf 1130485978969063432) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891447050372) (lf 3514795) (lf 6051207677487115059220) (lf 918828891447050372)) (node (lf 31339772796967) (lf 1144046257687216240) (lf 140751447720016) (lf 31339772796967)) (node (lf 48934106488855) (lf 117659824472116) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107210014896) (lf 140754333909014) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237141) (lf 1335312) (lf 1071953478404653078) (lf 1237141)) (node (lf 16980091053) (lf 963880277192015888) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 13422362688) (lf 17114587351) (lf 17114587351)) (node (lf 136905775308983) (lf 1130534361642156102) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12416589991) (lf 1144013272338382900) (lf 140749300875302) (lf 12416589991)) (node (lf 1035945575395639430) (lf 136350985093164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 138552156323916) (lf 7986798663) (lf 7986798663)) (node (lf 141304359002361) (lf 9002902895471056437256) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 747675609374965774) (lf 11208302727)) (node (lf 8781442908838841073806) (lf 16107044899) (lf 7674737348549831868472) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 138550143057966) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1130484879725854732) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 3211631) (lf 1044931880506163220) (lf 44531361882121)) (node (lf 135801968320663) (lf 1080958476085461008) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1144013269855109172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329300533) (lf 1130511269750145062) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 120958896734348) (lf 139648916504592) (lf 140747555405846) (lf 120958896734348)) (node (lf 1441187619047702584) (lf 16107044880) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942147) (lf 786496) (lf 942147) (lf 942147)) (node (lf 141303956300009) (lf 1130534363923857512) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 828759099600830600) (lf 1135007169977434147) (lf 8707755006783841157158) (lf 828759099600830600)) (node (lf 48933166948361) (lf 117659287601196) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621357445551800420) (lf 1135043459230433356) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3285391) (lf 9076861008551869251592) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 9002839847275296391180) (lf 1597573)) (node (lf 59926403915789) (lf 16644595776) (lf 1062950678941237304) (lf 59926403915789)) (node (lf 7181279307) (lf 1117024660526858284) (lf 7181279307) (lf 7181279307)) (node (lf 16712016073) (lf 139654083887216) (lf 16712016073) (lf 16712016073))) (node (node (lf 1122437) (lf 3211591) (lf 9002839848374808018958) (lf 1122437)) (node (lf 31339638579237) (lf 1080980466318344259) (lf 8560226106682844512324) (lf 31339638579237)) (node (lf 16309182611) (lf 7379517383576880857140) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 140754333843470) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 3219847) (lf 1153055654958497812) (lf 12147925139)) (node (lf 16711622837) (lf 954862082686615568) (lf 16711622837) (lf 16711622837)) (node (lf 2056413) (lf 7822338321638029361206) (lf 2056413) (lf 2056413)) (node (lf 139104664461493) (lf 17181925552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10773348923200854310916) (lf 900815587817930787) (lf 7674728330355460833316) (lf 10773348923200854310916)) (node (lf 55531042021381) (lf 6715398563727063498796) (lf 55531042021381) (lf 55531042021381)) (node (lf 7047258181) (lf 138555109113920) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347548) (lf 6124994647185017716744) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 7674512145478718750734) (lf 1409392645)) (node (lf 130304812884133) (lf 1080973874818842696) (lf 1071965574777389126) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 7896026214343152943150) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930605) (lf 9372026971011221946454) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217707533) (lf 3211609) (lf 8560226076996030562318) (lf 42334217707533)) (node (lf 134702591025317) (lf 131952334995552) (lf 1044943972181147718) (lf 134702591025317)) (node (lf 134705007206597) (lf 7896107282434980642868) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507191877809) (lf 1130493676490096662) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838659603) (lf 94568939094032) (lf 8707610882799672016918) (lf 5838659603)) (node (lf 2056363) (lf 109955995140112) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 963870382258569270) (lf 16980353237) (lf 16980353237)) (node (lf 13798732086116386390070) (lf 138001863344196) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12282355879) (lf 900827139937992756) (lf 1062939679261392932) (lf 12282355879)) (node (lf 1630279) (lf 7527091331768779194412) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 9298122893429356281928) (lf 16443547845) (lf 16443547845)) (node (lf 141304358953199) (lf 828737104132898824) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1006706695) (lf 3375405) (lf 7231862345302922264590) (lf 1006706695)) (node (lf 105015240155303) (lf 1080976068271767587) (lf 140753059053672) (lf 105015240155303)) (node (lf 121509793800333) (lf 7822338317239982850094) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 1130504670667014152) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3154255887) (lf 3228003) (lf 7305649324896429572116) (lf 3154255887)) (node (lf 65424767508519) (lf 139654620758083) (lf 1153055658985029712) (lf 65424767508519)) (node (lf 65426780905495) (lf 138550545711156) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 1130511269615927332) (lf 1990771) (lf 1990771))) (node (node (lf 1515671) (lf 117653516083216) (lf 1153022669743390742) (lf 1515671)) (node (lf 4362592303) (lf 1135017065582231568) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 136352864206912) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310323383) (lf 138002668650576) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15637880999) (lf 900827140072210486) (lf 1153022670817132582) (lf 15637880999)) (node (lf 57729259987013) (lf 900814489917128748) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1117009269511323724) (lf 16577798375) (lf 16577798375)) (node (lf 1157564759124410608) (lf 8560226073697495678984) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 9076545759876487626766) (lf 13355835527)) (node (lf 11879702701) (lf 2031779) (lf 1153035866164822072) (lf 11879702701)) (node (lf 53331750363153) (lf 1117009267498057774) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324271) (lf 1130512367516958732) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1225023080250834952) (lf 3342703) (lf 1107982275289464852) (lf 1225023080250834952)) (node (lf 9076626847213796245654) (lf 819750793317302288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 9372080995515052818484) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936101522781667380) (lf 1130531060959739942) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1288081174635397134) (lf 878300894926897196) (lf 7305658340891777351716) (lf 1288081174635397134)) (node (lf 175926223028280) (lf 116554675683344) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 17046683712) (lf 1990885) (lf 1990885)) (node (lf 141303956283577) (lf 1130534364192292972) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1044936280432230536) (lf 109962102112320) (lf 1153030367398641702) (lf 1044936280432230536)) (node (lf 57729796874249) (lf 138550008840236) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621357445551784008) (lf 14227865684) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3350935) (lf 792711609138135052) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 7674584201973245181964) (lf 90119)) (node (lf 7181017131) (lf 548928) (lf 9002947947960004640806) (lf 7181017131)) (node (lf 128107132035271) (lf 1117009267363840044) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016103) (lf 14362083414) (lf 16712016103) (lf 16712016103))) (node (node (lf 1122313) (lf 3440961) (lf 936845489046421518) (lf 1122313)) (node (lf 1466419) (lf 16912449603) (lf 1153052358839484472) (lf 1466419)) (node (lf 14027423944) (lf 1117010367009701934) (lf 14027423944) (lf 14027423944)) (node (lf 140203907735783) (lf 140754333827084) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013707411) (lf 3195253) (lf 7674728321559367811092) (lf 12013707411)) (node (lf 171527639580724) (lf 954858784151683088) (lf 171527639580724) (lf 171527639580724)) (node (lf 1549287205854937160) (lf 1080963973643763766) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 136905641320629) (lf 140754334040102) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 417827) (lf 954857689941966892) (lf 891809494249029668) (lf 417827)) (node (lf 614467) (lf 136353803845648) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1135023662652096576) (lf 1892547) (lf 1892547)) (node (lf 1153058410315284664) (lf 1130538762775740532) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1204363) (lf 3195157) (lf 9076734909961325903884) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 139646432993344) (lf 936856486444400708) (lf 90673421238057828838834188)) (node (lf 15772246155) (lf 9372080991117006307372) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 1080980466318442580) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3244363) (lf 8560172033800502018062) (lf 2885787659)) (node (lf 64325255864341) (lf 1144030862041055267) (lf 1071964470836396100) (lf 64325255864341)) (node (lf 64327135158341) (lf 819754094670823476) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657386792662171728) (lf 1130504671472320532) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1482901) (lf 3473789) (lf 7305649325995941199894) (lf 1482901)) (node (lf 516139) (lf 1144013269854748688) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 9371864823832450269238) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618382004) (lf 1130531062167699512) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12148056197) (lf 107214061436974) (lf 8560181053094384680996) (lf 12148056197)) (node (lf 117111747322053) (lf 7895990184446622285868) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1117004871196311624) (lf 7852564549) (lf 7852564549)) (node (lf 141304224719069) (lf 7305649318299359805448) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 7231799294908138962958) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1144024264971190339) (lf 1062963873080770640) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 11677466670) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016382146554406048989228) (lf 139654620758112) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121270128132100) (lf 3391835) (lf 1153049057485979662) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 138551552344160) (lf 9076861042636729712710) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 7822338320538517733428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419347121) (lf 1130512368188047382) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12282159251) (lf 4295254032) (lf 828759098526203926) (lf 12282159251)) (node (lf 4094074925) (lf 131948912050192) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 136351656443958) (lf 1826911) (lf 1826911)) (node (lf 136905775538391) (lf 1130538759554515012) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100617059360903) (lf 963877534721294388) (lf 882802295128490022) (lf 100617059360903)) (node (lf 127008023060679) (lf 1116992774689177644) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1144050658216755272) (lf 7449944167) (lf 7449944167)) (node (lf 140204310388927) (lf 882780299661443080) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 9076536752677232869390) (lf 2617368583)) (node (lf 131403519221903) (lf 14362001443) (lf 140753461706862) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 9298077843139431333934) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 137997836812296) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597698182) (lf 3211625) (lf 6789149498030877360148) (lf 9597698182)) (node (lf 93696104730989123407855638) (lf 819749693805658128) (lf 9076861061328427384936) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1117009267900710964) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662515) (lf 1130533259848810532) (lf 16443662515) (lf 16443662515))) (node (node (lf 1515657) (lf 131952334995472) (lf 8560181045397803286550) (lf 1515657)) (node (lf 516143) (lf 1080976068271767568) (lf 516143) (lf 516143)) (node (lf 1585320401323098192) (lf 112156629106752) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957968232630) (lf 138004279394392) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12416491657) (lf 100066497658934) (lf 8707745999584586399782) (lf 12416491657)) (node (lf 57730333745223) (lf 7896125292435443646508) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 9371909871923351961676) (lf 16040911015) (lf 16040911015)) (node (lf 141304157634800) (lf 1044909887320686600) (lf 141304157634800) (lf 141304157634800))))) (node (node (node (node (lf 155659) (lf 3260681) (lf 1153012773467504652) (lf 155659)) (node (lf 15772000427) (lf 116561319460928) (lf 140748629147686) (lf 15772000427)) (node (lf 128106595131529) (lf 8855401020266358947884) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 139652339056726) (lf 16175145189) (lf 16175145189))) (node (node (lf 9740205138888510980100) (lf 3547567) (lf 1107982274886811662) (lf 9740205138888510980100)) (node (lf 12148170899) (lf 17047249022) (lf 8560181070686570725444) (lf 12148170899)) (node (lf 131955422757064) (lf 1144009971320225838) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203773452463) (lf 1130493675953225742) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 3162487) (lf 891794095985967124) (lf 1220629)) (node (lf 12416639157) (lf 1135002771930857488) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 109963377180726) (lf 1007709) (lf 1007709)) (node (lf 139104933028069) (lf 138002669371472) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1466531) (lf 107213927219244) (lf 1062946280089419812) (lf 1466531)) (node (lf 1663171) (lf 139646433230864) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1135024762163740736) (lf 1925283) (lf 1925283)) (node (lf 1024123) (lf 630578720528236552) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597587) (lf 3277079) (lf 1153051256375050252) (lf 1597587)) (node (lf 130303739125925) (lf 954873085252239432) (lf 1071964475265761348) (lf 130303739125925)) (node (lf 42336231399437) (lf 9297969756748374245422) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 9372026969911710318676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3539277) (lf 891790797451083790) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 117654187327555) (lf 1153049061109858372) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 900818886352961588) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107217) (lf 137998642118676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295670933) (lf 3383707) (lf 8707601875600417259542) (lf 14295670933)) (node (lf 1548459) (lf 12214255632) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 131953610063926) (lf 6510321749) (lf 6510321749)) (node (lf 2023543) (lf 1130538758749208632) (lf 2023543) (lf 2023543))) (node (node (lf 125905692565637) (lf 1135002771930857507) (lf 8560226089090658467876) (lf 125905692565637)) (node (lf 125908377247941) (lf 9371729710346070769708) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 13422559304) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345000124) (lf 1153012773199069192) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074117765) (lf 3260711) (lf 8707538820807587446798) (lf 11074117765)) (node (lf 61026049810447) (lf 954875276826345507) (lf 140751448440912) (lf 61026049810447)) (node (lf 121510062301381) (lf 136351119310894) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 9372081028500401651824) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11610988677) (lf 3408225) (lf 1153052356020912142) (lf 11610988677)) (node (lf 9002857884217955877012) (lf 136355549306992) (lf 1062963868517204048) (lf 9002857884217955877012)) (node (lf 1761367) (lf 9298077846437966217268) (lf 1761367) (lf 1761367)) (node (lf 132506789224625) (lf 1130534358420930582) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429905047) (lf 112155286593552) (lf 96767090294806) (lf 14429905047)) (node (lf 1548469) (lf 918844280247222288) (lf 1548469) (lf 1548469)) (node (lf 8523604055) (lf 1135043457754038326) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672183) (lf 138001997561926) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12416508069) (lf 136351522775092) (lf 1044931881714122790) (lf 12416508069)) (node (lf 963880284776317062) (lf 963864884029161516) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 13690994764) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099733975230) (lf 891787498916200456) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 7231871352502177021966) (lf 4765048839)) (node (lf 131403384938639) (lf 1335392) (lf 7674728341350577111096) (lf 131403384938639)) (node (lf 53331750395977) (lf 11677728814) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 1130537656016338952) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9346855575561) (lf 3195245) (lf 891809493175287828) (lf 9346855575561)) (node (lf 135801968418983) (lf 11543085072) (lf 1153055660998295662) (lf 135801968418983)) (node (lf 135804116066455) (lf 9298122882434240004148) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 140754334023716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1548429) (lf 16643547152) (lf 1153030366324899862) (lf 1548429)) (node (lf 17114325175) (lf 14227767312) (lf 17114325175) (lf 17114325175)) (node (lf 827427) (lf 1144026463994478656) (lf 827427) (lf 827427)) (node (lf 141303956300021) (lf 138005219033176) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15637881009) (lf 136351656099875) (lf 7674737338654227218470) (lf 15637881009)) (node (lf 57729796874309) (lf 9298077842039919706156) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1117024662674341964) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 1107960283043397640) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 7231952416195958210572) (lf 1138821)) (node (lf 1417261) (lf 131948912074816) (lf 891813893100847160) (lf 1417261)) (node (lf 1044949476249747592) (lf 136350985355308) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803273) (lf 17046683744) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1122439) (lf 3293509) (lf 7674674275065304383502) (lf 1122439)) (node (lf 16308920467) (lf 116554675683395) (lf 9076689904751377694788) (lf 16308920467)) (node (lf 14295916691) (lf 1144050656471924782) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374702) (lf 1130511268139532302) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1243039678052057092) (lf 3342711) (lf 1153035863748902932) (lf 1243039678052057092)) (node (lf 16711622839) (lf 900818886352863248) (lf 16711622839) (lf 16711622839)) (node (lf 1827037) (lf 9298059833138968330294) (lf 1827037) (lf 1827037)) (node (lf 136905641205941) (lf 138004682637422) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 55528357404677) (lf 819750800632234030) (lf 828752497295687716) (lf 55528357404677)) (node (lf 55531042086981) (lf 138555109113872) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 136355548889152) (lf 1876069) (lf 1876069)) (node (lf 2056435) (lf 1152999579059339272) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 792714907807285262) (lf 1409359877)) (node (lf 130304007577765) (lf 963880284506996808) (lf 108863463030854) (lf 130304007577765)) (node (lf 59928551661581) (lf 7527091332868290822190) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662989) (lf 1080981565830070358) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13624270987) (lf 3539285) (lf 9076689875064563744782) (lf 13624270987)) (node (lf 134702322573477) (lf 136353803845699) (lf 8560226107782356140102) (lf 134702322573477)) (node (lf 102762089264516544363790356) (lf 1080962874132135988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074417) (lf 1130537656821645332) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117110136283269) (lf 3539327) (lf 7674593214670058078230) (lf 117110136283269)) (node (lf 2056383) (lf 136351656099856) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 954863183003811894) (lf 8389369941) (lf 8389369941)) (node (lf 69826975162423) (lf 936856482887630916) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10847144912193109418018) (lf 819754099167117364) (lf 9076734923155465437220) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 810742497369554988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 139651399532616) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544902529086) (lf 7231952413996934955016) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 6125057700878335901710) (lf 13221798021)) (node (lf 97318524510375) (lf 963882483530252364) (lf 134152230699096) (lf 97318524510375)) (node (lf 121510062301325) (lf 7822320302841473335342) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057823949) (lf 1130493675550572552) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 3539297) (lf 6124994653782087483412) (lf 1171471)) (node (lf 34638441930791) (lf 1144046255204073539) (lf 1153049061915164752) (lf 34638441930791)) (node (lf 65426915254295) (lf 12080382004) (lf 65426915254295) (lf 65426915254295)) (node (lf 8892402629997261095088) (lf 1130494776941264932) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10134659209) (lf 548880) (lf 1098975076168925206) (lf 10134659209)) (node (lf 2072765) (lf 109957605818384) (lf 2072765) (lf 2072765)) (node (lf 17047478486) (lf 954873077803057216) (lf 17047478486) (lf 17047478486)) (node (lf 140204310421719) (lf 1130537660177088582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11879637129) (lf 100059853537315) (lf 7305739406784581795878) (lf 11879637129)) (node (lf 1646665) (lf 1135001672419377196) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 139651667968076) (lf 7986798631) (lf 7986798631)) (node (lf 141304359002353) (lf 9076689871766028861448) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355786375) (lf 3277113) (lf 8560036925811680657422) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 16107462768) (lf 891813887195267128) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 139649654702126) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574827) (lf 1130494775330652172) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1224988445433233416) (lf 3244399) (lf 1062946279015677972) (lf 1224988445433233416)) (node (lf 7010591510958326464662) (lf 136350984929296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 9298239976024551850036) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329169461) (lf 1130512369261789222) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 157234323701774) (lf 139646432993296) (lf 9076861016248450646038) (lf 157234323701774)) (node (lf 1441187619047702584) (lf 2031632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 16107044928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956299961) (lf 1130537662458789992) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1044936280432230564) (lf 1135007172595253302) (lf 8781541983078813581350) (lf 1044936280432230564)) (node (lf 57729259970569) (lf 11543511084) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 1144050658485190732) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293443) (lf 1153051256106614792) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 1153022669072302092) (lf 1138823)) (node (lf 11068316684945203691532) (lf 138546787123235) (lf 1098979475960266808) (lf 11068316684945203691532)) (node (lf 5167996939) (lf 9298239971626505338924) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052579048063176) (lf 16913465468) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13490004101) (lf 3260743) (lf 9076626824669780443150) (lf 13490004101)) (node (lf 64324987412517) (lf 1080980471888609364) (lf 8707800059272789360708) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 7527091336166825705524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 1130485979774369812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408787) (lf 3375485) (lf 6125057705276382412822) (lf 14295408787)) (node (lf 2039993) (lf 98962489376784) (lf 2039993) (lf 2039993)) (node (lf 1827027) (lf 918834385984782390) (lf 1827027) (lf 1827027)) (node (lf 139104664330421) (lf 1130511270958104632) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10773348927598900822020) (lf 918829992434565166) (lf 882795692824231972) (lf 10773348927598900822020)) (node (lf 97926090784102505085681668) (lf 783720897457799212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 139654620758080) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675347516) (lf 7305586267904576503816) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 8559955861018387841038) (lf 2483134469)) (node (lf 130303739076749) (lf 136352864952392) (lf 1107994371796418630) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 819750796135940142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 1144050659156279382) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887652990688889487364) (lf 3277145) (lf 8781587005880947834894) (lf 9887652990688889487364)) (node (lf 134702591025301) (lf 131954482479200) (lf 1098987168514900038) (lf 134702591025301)) (node (lf 121510330671253) (lf 900818887963639860) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347177) (lf 1130494776001740822) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691175943) (lf 95660598910992) (lf 8781397859094644441110) (lf 3691175943)) (node (lf 1126004373065187498) (lf 112155286831120) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810645) (lf 8855401025763917086774) (lf 1810645) (lf 1810645)) (node (lf 13798732086116386258998) (lf 1130531062973005892) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 11745419399) (lf 918833290969448500) (lf 1098968476817227812) (lf 11745419399)) (node (lf 12027736550504451858498) (lf 100067101294636) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 1144024264971386952) (lf 16443547813) (lf 16443547813)) (node (lf 141304358953151) (lf 9002839845076273135624) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 7305649321597894688782) (lf 1543577607)) (node (lf 97318524477583) (lf 1080976071694614604) (lf 1099008063262589036) (lf 97318524477583)) (node (lf 130305886822541) (lf 7896125293534955274286) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 1130511267736879112) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3154239499) (lf 3309923) (lf 7674584206371291693076) (lf 3154239499)) (node (lf 65424767508503) (lf 139654621323390) (lf 140753058463832) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 139650057355316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 1130512369127571492) (lf 7986913395) (lf 7986913395))) (node (node (lf 12416376969) (lf 117660831105040) (lf 7305793441184017317910) (lf 12416376969)) (node (lf 532543) (lf 1144024264971190288) (lf 532543) (lf 532543)) (node (lf 12986944728738600517712) (lf 1135017065582231616) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310192311) (lf 1130531063778312272) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15637733513) (lf 954863187500105782) (lf 7305793449980110340134) (lf 15637733513)) (node (lf 40136939708425) (lf 1117002670293975084) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 9298113888429124780108) (lf 15638257863) (lf 15638257863)) (node (lf 1157564759124410608) (lf 8707800026287440527368) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 1153012773601722382) (lf 11208417415)) (node (lf 132503030849709) (lf 2031683) (lf 140749837107256) (lf 132503030849709)) (node (lf 62127843385361) (lf 9298113871936450363438) (lf 62127843385361) (lf 62127843385361)) (node (lf 110621361578709332567834670) (lf 1130531059214909452) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1204243) (lf 3375473) (lf 140749300727828) (lf 1204243)) (node (lf 9076653869361651826838) (lf 95661806960656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 918834384642506806) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724904574675183108148) (lf 1130533259983028262) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1335331) (lf 819749701120606252) (lf 7674593222366639472676) (lf 1335331)) (node (lf 175926223011896) (lf 1080980466318344208) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 963886874261880896) (lf 1876163) (lf 1876163)) (node (lf 136905641238713) (lf 1130537662727225452) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1044936280432214152) (lf 109964249595968) (lf 936839987864404006) (lf 1044936280432214152)) (node (lf 57730333745161) (lf 139649520484396) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803303) (lf 131955623329876) (lf 136905372803303) (lf 136905372803303)) (node (lf 3416479) (lf 6051207673089068548108) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p38529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49962ce90cd8bf24cdc1d1509b872603d40448061010e016c00480010832104c2ef838d07aa133c0ec90eb23fe12b4847c507117a24744138116886b0e4c02f806100c6021c02d800d000248d48a691cb071a05542f690f12486224c1ea84ad0832133c0e991890b564992003c435000e423a81fc261219a4e3c84d9349207d43369bd93552199423e140848a886b001c243805b00ba001c169808900be01840318435229644c48228407031609b4073826f04d2453c8a8802722aa171c847532b91d243ee47c88bea11f1674760800d0002122c34e85f711ce1fbc44883a3095a12ac86c915702da049c19f908b8dce0a6244ac0b701cd10d60aa82d301120184031805d00b610d483591c921ca47340738407095a009c8e78153099e4caa21ac00709161a740aa839306c60b4c04480bb00ba021c02d81c10c3610541c683d5099e13bc44a8437017a10d48479089206e422c256932aa11f0e4c043805b0c3610540e0838d07aa139427784eb0292133c0ae81ff0316055402e805f04da039c1378269002e02dc876851d02e614fc847833f264a4cb414c86c50dce1e2c92e90fb243643cc92b84b3054e339a87dd32b095a12ac87d532b8b3a00340009265a67e0e8a876c52b066205d2847c51d0a8a05cc29f87d3067e499487690f324a612cc2dd908f24ad49965e68c0b181205dc3c883450f4620ce9a58832a1db12b425590f721f616dc847c2b703612256876889504de423a876d0f524a212b49a04895801a00042ce83a111221fbc47385f70b8e17249324829871a0f3a3f8d04b04be44da003c0f50176001c10b839301120184031805d00b6150c3f8889508c6109407390ad20e617b44148892912b4e4c21582d30112017c030806300ba20a444a91352086101c133913b26aa44fa44ac54308560e4c044806100c6021c0aa815d02ea0cc41a7889521d210548eb934927212256043805b071a101c0fd8189112a0f540a98579003206c244ac54308560224030805d00b613ac27784e50a561094073907726f641f2414c42b0726022402f805d010e016c0c5826104be07640e681c1105241349aa90509053150c0aa817500b21054198838d07aa052427584e5265600c23f8c5430856017c030806300b64e0c414848d102e05540ba832b065e225444986890fe122560068009000243bc44a923691270e341e848298856017c030806300ba20a48a59131208a101c137915126aa4552414c54302aa05740ba833108560e4c030806300ba021c9bf81c12716150c215805b071a101c1ea84eb09de1394295842501ce4e0240bd14b071a4dd23f8c5ed04e5001e21580f5011202ec00680070002150c0639359102e1fc444983a10b3a16ac876835302ea055413e805f00c2018c02d9383229644c44149373871a4dca876c42b00be0184031805d00b643b49c18bdb1053017c414938d080e05548a850ed8a860e4c8768463084a039c9c79072a1db4e4c8768155271e4e4489d539385021232876d38f21da4e46203920d83ca45f2876d20d095a43b29c7c25f039a0764832538d9052101c87a84ad24a14e2e90b841521de074c8c3934985464d229c4c54d17ed4e1e0138152a6d74dac41953858cea09da403c807106520a61c9805f00c2018c043800b001200048a591c902aa43bc20a9237095a045c0e98829230e1fd42d5884503391e763c7879ca70700340048001229a0554878889524854e06847908aa6ff4dfc8e5508fa6f6423a9bfc1fd080e47229bec6250d214dee2e49338a6f30d4c1218175034a015c2a1853f07754dde12f9046a6eb452c89893738bda0f429b8c18b03954dbe105827d04ed4db629f812902e94dae49788cca6d3047c0968030a6cf082c13b5359801a001c00080c726b20e7a9b2c53b09894d8e1c683d4a6c34d342b1535f871a17b41ea535d831617b40e5535b9122247443a535991264d5e4898816a6ab171c99c535391f220a2478c91311e14cf699e8826a6a31e4c3d8534f923a224245cc92f1171217e491885e900f201c4668562a69b4c14467534b925e247a44ac4ad073e22543fa8829022d4d26006800b000216ac1d0819f268f225c4658846a68b18c435453438c3a10629a0c00d00020e7c99fc50711224cf648e88bca67718743c547cd8f2a1f3299cc00d000216741d085f9266f224448e88e691ff189433546a791fe1a9a437c86f1232249299ac20b04e524b62c2858b0d21240e2f1876491ff24b449788fe90032004481533386024cc619c827aa65f06340c7833ea65b082c124532b884a14aa994c79306aa199c3d9531586b64c52993c801103a03e240fd31706ed200e401881ea64b06841a68242a6470d141a18be0a6432214436c92310d94c7e1c783910a554c7631e8224a6370a3498cc20b069a0cfa98bd30511094c5614482e6a62716f41dc5311907e4c3e48d884a8d3302ec07c46978d2e160c34c40eb81d6007c076530d91060dda985c937111b0ddc402c805111921a64828868a6130dc43ef4867925e219a983c493098d240635387a312024c164918920a6070d7c980c37b25ff05ec97ec88325f724bc41952f982f64bde49a883b91aa20ea97ac92f12594bce472891b11b10dfe1bd837d925a24bc441432186fe0c841be52f18a9a0d7c0bc4567a5e238622b2c5670a161592978c4751ba5) (ReplayFast.packedGroup 6 0x43fa123c25d21f9001e16980f50112017c030806300ba016c0058001000e091c36791632092457c8a5913504be062c0e585790b0617142f081cd22ce449c2cf85f911ce1fbc420819d042e087484a91688d9f0b4c02f806100ba016c367914d226e1fc49ae46cf85a6017c030805d00b6115489991312086100444985e50bd244fc8a190f1227a03b4030805f00b64d2489d8089049a236222ac05f00ba016c2f6935d27064ddc8a4424785a603d4044806100c6017402d8455048e42b491a91ef04be062c0e585e70bc207340ea815525724adc8d1927523d24432123c45500c2018c02e824720e203ac030806308aa091c8e4800723be0184031805d20e2099c8fb824d05a6022402d80e7004e054c48584ed23f6479c8fa88d923e61b3c916c40b0919479e22886c90915242e169805b00c2018c02e907101ce009c0a9815d002e225413391f704c609341c58ef70112242c8f9922d09ce124c8fd88d923ce47d2916c90b071613c4295844f09161b443e8853f077615e42be85bd0f1a1d92851c06100c60174838825904c609f4851490b8716102c2d9890b07724826249852aa14701840318ef70112021c0fd85c103620a6c85484af23f20adc161833e848f115400382d30112018c02e805b001600040c58247039615e42c185c50bc203ac85190852162073482f859f0bf2239c3f78841033a085c10e90b3212b1144364866c848f1154031805d048e421402e806304c242d481dc06300ba05540ae903b212a0224031805d03b20734858905f23d30a8c8f4424784be09bc134824d048d481e08c882710e947ae228862ea3d3002c00085c70b3e4e32123c06308aa057490b815521de001c912838b247a3c340c582d3011202ec02d80e7112a005c013815323d2102c2d985e112160edc1dc84510926131c0e9923b0c5e461c1238595054608743868bb0a3d3133c031923702ba0e2c78680872472171c8f491e509da48fc46c923b0b72114424583bb0d3a12842fd932b0a0d47968f2852aa3d30e2c2738493247e236491d91e78b7211441dd51e5899e0e2c227848b0d3a17ec0ff88e90b821fd41dd88bf0942141a22ac00705a603d4030805d00b611549ae91e501d641ca8f2c2d326ba03ac8378e91238f10041c68893079e15e42c184eb09ca242c29584430852005c1db490b889e121a22ac90b049a001c07a808900c201740aa815d08aa47848e5907321d647648ff8267240a3be41c682d300b6039c44a8017004e054c26784eb09de1394904852b097a41e490188d920fb480483dc403268141e62dc845b077512f625084bd21520a9c9034455849a0224030805d00b641ac22a906f08020224030805d00b64d2444990770bca17a483d907d11b241e4878c4510d92122222ac24d071a0b4c02d826701ce22549a48017004e054c27584ef09ca115420088930af20edc228844f0a563c0477e8f0511b23bfa22ad1e91dea47948f5852b11b2479c3648455091541ae1c691c720d63bc420080e7112a224c1e780170af213ac27283b7077214ec29550a7a71617e282ec401214d242e00380f501120174043800b000205540ae905d1216421c81e909704c207640e690bf217a41842e3938e9217016c2f6825f244e43c4921890b248a42ae2018892a1530024000933c904f2474413490b84be09bc92492190bda09342f881ff0b82015c787838d00b60f5444a84cf09d613bc272924d0a562364923845b0776128425e850724962304153859b0dbe1bfc3fc890aa0bb016c2f6800701120174916825f03b241749c190a6a0bb17b40448007245a073412f826102ba055402e9039871a016c005800111260f5420084ef207242a4849905d2156173c9c7c59f05464e362fc819f27174e04473522d80b617b402e922d21064e0e2008892a6ff170402b83b6a45b016c2f6824d071a09bc9a4889511260f5420084eb09de1394785922f245648c429588d9245a115424586c5246523662e7800d0016166434f86210bf223943f588d911e615dc399867e912f232c44b537580c2017c02d80f5226e4d2489d838d011212b4847909b099e44fc857c5e507a9001e00382d301ea017c030806300b642bc9ba916326ba44da9bac0f501120184031805b02aa4dd491a91ef256a062c0e585e70bc2073495c937f256d4dd607a808900c2017402d935d20e647fc87580e5004e054c267908ea15f001c169808900be0184031805b215e4dd48a591350316072c2f385e1039a45ac8b38849224d4dd61698007215e017c030805d00b64d740759042a15f05549ba80eb215d423e25680090002423a99ec119267a141a9c0c91d10814dfe84d8849095a4372857c08900c2018c02e805b20e242bc81d818b039612b42f385e1216a426c858537580b64d741c6808900c2017402d800d00024d240759075206a41dc256859d21360e8c83d88910bca1fbc1ea88bd26b3133c283535582e60cfa9a5c08900be018484d9355109212ac21b911f228244f40c480530b7608dc16281b0a693101c9a0c5df112521262e3859d001600049aa85f9017a23b40ce87fd8ffa2122866d07b04bb12b484d425784ba095c19f509b801a00042ce85c72199001e00380f50112017c030806300ba10d43f8815521364d04856825f23dd4d0602d800d0002224c2e285ed0bbe43ac8ff9201095a)) (q (ReplayFast.packedGroup 6 0x34119805f00b6017482193492276171c8988089049a098c003824704ba44cc20090f1112644f42f486210d3e166421a91430bfa1b7c47291410fd623cc33f87b5228a1b4422ac77d0fc9097602f80612262022442481e1223d091e030805f00b64d2489d913105fe17a44498401227244cc9a5937521ad001e0068233048e018402f805b269244ec89880070112078488f88492266100418f8d14848f016c119805f00c200349a491310502091c89984010919091e02f8061227244ec8988087269605a2006c00d0bda0e34119808900be017402d824704ba4d740ec845520a2413435e826907aa224c34a875f080218948299047209e10dc9bd4455848e08cc006805b00ba017c12e80ec84d31af434b425d84be09848284247801a08cc02f91550466017c02e904500b609bc076400d801a091c0e681d90466022402f805d0016000412e904d2082171c2cf85f911ce1fbc420819d042e087414286c9209d097602d80ed048f003412f81bd001a08cc044805f00ba11540ec81cd209a2124820400d8bda0e34119805f00c2018c02e805b208a205c9a483d508024544267914f229203b4119805f00ba4114044826904da171c760818b26720034424908f086e12ac89090d922a6455c02982c50b6e06c40de823d067e041c845423381ea0184031805d00b6091c11990ad246a1fd48f74233848e0184031805d0dba4724838823323ee096613380ea8467091c030806300ba1b74838805b01da091c03080630dba08cc0ae91d68467018403182470dba472443b800701120184031805d20e2016c073806300c2055487491f1046647cc906802b002e0184031903f054640d48ef42338052005c030806304ba47a48ef917d0b821394030806300ba41c412c836d1dee0a6c146890b067e12bc11991f890ef091c03080630dba05748eb887700b601740318061048e1b74076907090ef0c0c123806100c6017436e90712392022402d80e7002e009c014815502a643a48f884cf211e477c2678281245a428a36ec24700c6017402d818b0dba421443b90b504c2179c0ec81cb21620bd485b85c900c6017484281d9216202240058001039a417c2cf85f911ce1fbc420819d042e087414286c9216521de123806300ba1b7481d90848dbb1b7443b50359216102c2d984a1077121de02d80eb01ce009c0de81528dbb016c36e87f584be03b205ac0b504d2039236ec4cf048e001c04480bb00c605540ae814f21de48dc847922501d609a4137805b01ce225400b86dd0816345430c848c8dbb018c91e921721de021c91c91e9230e170491e92390b8e0e2c91b92171e1a133c0c581c10dba4794276923f0fea0c1c14d937903611fd643988770fd61fd448788e911b31d042b585f88dbb0e2c24c84930b2a47ac1dd44bd804e039a006c00d00024992123c24701ea0224030805d11b240d4839815d02aa43ac25e86dca0d70a5419f46dda3b20e3402d80eb07aa039c13182670af216242f485df002e009c902920102a647a417c917f051a139613e81b0897b47fc0ae91d902aa43ac267908f23c2139427584cf1df20e3402d80eb01ce225412c8267002e00a42959205097a41e4901862f20fa0e348f4843522fe1b742e08595078e0ee281ac24700ba0184835907502aa40d484d906ea0ef1c643c4506f80ba0184748838d0112016c9a491c707aa41dc83785e52199426e123805d00c241ac83a8155206a3a44044805b099e423c8e3906ea0d7016c0738029002e2364075826326920574123838d010e07ec140827d20ba41ac0a783d50af217a40d89095851a0be2835c05b01ce009c44a81550176054c27584e521d941762a1848a91b30554123838d01ea0224030805d00b6472c87291cd20d612b49a491cf2136423c8e884cf215d0b0e1a2837a846716f402b8233058606c2123c2470bda23623d3d38110e910d62e3800d0016188434f85990aee4bcc2fd4247886a091c07a808900ba016c9ae825f04c207640e681d5212e42fc85e906102aa47a481e44358bda236412380f5086a489c02e90870bda0224043805b26ba09bc13690ab02ba07fc02b924302ba491492485c71e1e0e341ea8895099e13ac27784e50a561e9c34e86d70bf641e447484a1117f1fd445f85068f4f3c3c29587d3249e1f943f187a70f11242e0048001240e0c1a21ac24701ea022421a4247848e242a81cc2170509242e2f6805b26ba23661c6805b029e0f52123c2470bda07540e681d904c2242c46c808900ba055402d889320724172485c5ed071a016c48583d4a07f16ac0068001095a0a8c1d1935b060d242e277824711b2016c9a4890b029e4d72485c08900ba242a3e9c7950fa5242e14081d502aa40fc215848a91b3097c075424780ba016c1238e9311b2471c84148d980ba091c2f68089071a016c1ea9089099e05548479036848f17b40c5838d000e022402d80eb112a224c1ea826f04d209b420084cf09d613bc2728247246248bc785852b029e4d2491585cf1e16039c013815d242a150c245869d0bf6239447487eb0fea243c43b8741060e1b7414d829926a91b3e47c8876848f016c2f6838d07aa03ac13784ef099e016c9a4808902aa1b3c1239255211e43e2367d0f5211e4942123c5c7048e4ce421584370916494c362925a848f091c9bd842b086e423c24590f70d8a) (q (ReplayFast.packedGroup 6 0x17640318385276246549d7803721be46b485f84d527514ece35585db0d294ec68d185d900c64ddc894923d275f176484753a1a35e4ebc8d18063235a024c409888111464cac9d053afa35e17841d085af245b021c91693a50c3d4eb691d87a504164c9433953ab8dc61e9439153a58d7e46e29a5c76905ea44a21d0d1af23624d2c8d6921722fe01841d0919501264e5c405891d11224e949a08403233a0e0c01d83a3095a4e3c86f91b705ca4ea60ac9128a74f07bc8c4538f87064e3a9d2c0610306202c408891d1196224442881bb0ae6175c8db9341080646749c7c03b074648c4256876b236a0afc86f43a180c246b42ef838d0126202c408891d1196224442883a1274a0b6c16e9129236e13bc9c753a5830606ec9d1c5d727434bcc8db43a180c2024c405891d11220e829cfc2d305b64e4c9cec4ef22514e6e0c181bb036a174c12691b30d661ef434b539983ba46529cbc7812371248625584af233a248486f539584260cfa9c9c5df071a0f4c3b484030dc646749c691b4a72346743a1c40307a11cfe3a185710e7d4e3e3b883d3236a100c8ce938d807648c21d0d1ad270646741c1803b07460e84256843721be05ac803538388062d6a3b5c03b074648c425091b50b621daa9bdc5cf0d014d2e9a591aea6f3060c2ec81baa6ef060c16d935b83764d6c4255375870a060c2ec81bb078a0b4c2678768a17f42fc1e25373a34646b403191b7217e4caa9adc91b1012024a9aac8a124aa06e29a5d1a3242e4cf68bf806301264ce64098881114642ca995c3850baa134c1e2531380aa05a2979c77523714b461ff91aca3e747cc42952cf806e4ae604892759026220447685f8a4cb173416d91cb2136493211cc8131102228c1e1422b847208ac19f525591962142926c5990bf1492e2f1876d0b161a6a923c5f9247f414c472523d806e055486f523b8f4a19ac2c58722a4630e0c2d3922f89560e8a916c417242f07648c4520d870a227c1e05079a19a418227cc38d080a41e227bc4f70a3e13e2903c08326e5481624984f4a4071b8c2de8594a403058486f51fb895a0e8a8fcc38b262547de02f8145000602428fac2e5239547ce44088ed0be947be01c8035200d47ae8aa889ea3d3175426e83c4a3cb450c03191d991d602448ebc8cb10210bfe2f4807707a50bf617e833305fd474603280a5002541260c09048a39f1c8c1488672a397060c8b551c983060b740dd909b0bf5471e0c181b922db428c048516b8b9a01ac0dd51698dc61dcc3b45167871a0f328b1c18302020b6c0dd814522af213c8aac8f9105d0b4603e83d0826f069c09b82cd85a20cb41665153a5ee05e28a8c1290a7e131a8a6c34506820d0c5dc514b8a3a145c1b787ce8e5b1d3c044472786be153481d46738e5a15f4393466f8ce615ec33751498f1e14e405e88f30c8a08948a2c92710c324144304865911e21928a1c5cb0bf145063b791b8a27f17040d8513d897614aa89dc6e30e4944e637185bd0e4944ce1c585c10362048409a803101960eea886c36d05ed43f62dc845f0ce543e624084791b9d43de96892cd0d3e4b3a0cec181007e08740ce50f5826a0b2a878c0af01c943be05780d4a1d71e543c987e08ed71b8c39447678ece16143b550e9a48e492434f9244a1cb062c499c5eb039524664998871923221c286cc7650ec60bd427950d7892a1bba483c91d120d433605780e6841b06341068030a17f4214049508f80c6423a85bc2dd037542d60118594a16717641e1c385078542c61c2806f078942be422890991f22422856c28d067d42ae0c585e70b29428e98788089083210448e880aa1374c3c472508f870a0f0c845c08f210b226c48d8808897b008425e507d87fa0f8c7304eb79e5a0a8c75b48b3923222ca480c78f120141e602583b88dd316543cb86e90a55248602a83b88fff24843ff88cf0ac141d61a2879e8f3b14cc3ce507187060e82837c385077d414e48d889aa0a306040ce479f8f1e1e7a827c78f06921e7a825c797209541361c1859d07de0e82825c6e50a554126151859f0082067a823c59d07e617e2822c3071096246c43950438e3e1eba81fc47701f140ee2868560a06b1e542aa875f0f9d0b0e1ae82c292171c6c384859491e70d2c32287a290ef0d1429985491093158c286c37b0883234c46a888a887b10f42868440905714bc281855c902f1e4c29e87110f651fe629c863b12011ec62a087b08fe31e4c3d787b10dc616dc2ca47ef90161fae00987ef0fd91b76315842884bb020412e467f8f2a1d143e7851f0ddd13962b187bb086b4bd4466425d871a13bc2f483d484670dc43e940ed8b660eca005c59f0339001e119805f000e018c030913522960174824825f03b2459c076916b01ea458c134800b0b9245b43de916e81db08cc02f800700c6018489a914b03b2459c2e3800a81130dbc3e6400b8466017c003806300c244d48a5805d2092097c0ec916701ea458c044800b00020734893859f0bf2239c3f78841033a085c10e82850d9245a2003c23301ea017c030805d00b6001c8a6904b0fe203b2006c7f91055001e119808900be018402e805b001a44c482193492276001c89f85e504ce1af413488930d2a10043129133227a10dc9bd91430f7a4512003c061001a08cc02f805b00ba410c00380ec848f1b44246400780c2) (ReplayFast.packedGroup 6 0x4e9c041917f00fa418403b8fa9010244a402d8025232a07749d1882e879b177c1e6484b8c261652417c2db0306177c0dd884b109e246c47c8809105e02448fb803b099e467420183cc83bb45fc8ca912905b646240ee85d70ba646dc8d986b71122467401d80911022232c428939b237122462ef937283bb0b6c0c19377037603bc4259007123620244484073800646bc039816703b94ee608084ad008604629dbc4af0a0d07768d781dd00054e961a7833ea11f1b8c3b141dd80e605740ee917f00e6016c8948fa9234617641c291ad09aa0f1444d891b10124d2a0eec1dd00e7468c847807522fe17648ca807322520b6c1c2805b27494d6e26a935aa42f17441e1508fa346016c90b807f00f245fc7d4906102aa176486f8037238e037484753b58b161a529adc38526b5485e90b91a2a75b0d441635217a25246541c2805b235a135490b917f26b717649ad857385b64de2001d1af00063ea49d68572a76301ac2eb9162905b1e948dc457380063ea48d78167234615cc8ca806d10594eb61c685df08120f42917c9210dbe1d049178852899b1d5417e44c989921464266533980de4ce29d2d1ad09aa0f1444f88f9105e05140809200a7331d5427b538787160ee29add25507894bce2bd8694a0f3149429084f0905b0e140ef917f0306176416d93a5037515ce0ad91288127246c4164003a35e024c9d380028adf4e1c0724003a32a41e4001935b0bbe0e342b9856f0ad2485c8bf8061012220444658851124206ec8db92f30ee20f4c8da84030b4e467283cc00326b615cc83c9007000e485c048917f1022232c428939f124244a49cc91b6a0f34eb402e9078a75b15cc00193b122524e648db935b01222044465885112424eb29ccd35b0bbe0e342b7856909de0f4c201919d0b4e46d4371876905a60bd48bf806127314ec62b9800326b6017c0488811119621449cf93ada42e45fa9cfc56f0ad24e7616d81baa6eb0e2c02893748007000c8d15397849a03aa99cd32b24aa2482984c063216f4ce40484879895e1bfa2b9c57310f24c22490c183216d22460488037272d21e68c485730c26187430381d922fe060c030887923460e341e992f326b6024440588131022247444088cb1122230c42881bb0bae46dc3b891ad124246d2979c2dd05b64e748db4879a31207648bf80610ae64bcc8db8879273d4cf699e80eaa7571884323487990f2214a9d2c8531102228c1e284d52359483608081448ae715cc02e800720c243348034573a42e45fc90691a30ae646dc9ad918922da4e7e2eb818303760b740f79194a73345b40dd535b8bbe0e349ad520da41a00dc8f7939782d6437a906c57300c648340485393870a0b948f4937924ab4954450520da36e204c43cc88111460bcc8d64573a31207648bf81ef232a000c8d188790ae5000e8c481ef232a07648bf806126724e44001923d241a46b29c8c06101214e3e448891d2707202c048537588be0eda43cc38d0bba3b84019803b23de46742d9840307a60edc27184e90ed71174225852a8ae746b403080911016204448e88cb1122214443c939f00c2060c2ee81bb060e15cc2e9829b23661dac35b919d26e716cc9cc535b80764e429acc4e30a554d2e0b18091006e437a906d20d22514cf612691c6a41b018416d84d5028a20bc47c920ca47709340744231923a22449184093a35e024c118522d82b2437a049c56f0ad2024c91691b7242e45fc984806105ba4d6a916d2f301251d0e3a2859485e7018c99540938ade15a417991b7242e45fc03080931022232c42881bb05ba48ea179c5690e8646b42b7921722fe0184049880b10222474465889110a206ec16993a727264654277937722510bbe17782f3067d1d0e9ac91a30e86165c916933c8e8746c42d1919d07164d2c2ef8742a697468c9a593598bba4dca9a5c063236216848da91ad012a204c44088a3265646dc371856d0ad2204c40888811196228c42883c526ea133c26a934b22fd48be4408916a17f247446d8576921f246c48742bf89820afc39443a180060512118d1af074242fc118922f26134e5c8ca522f846246b42d780951016204c408891d1102232c44888c310a2485c8bf818300c224848da8771216e46da490c5df1242100c8ce8383007648ba490c38d07a64d642508920846308c491dd3a7232908c69c191b7012a20444658851046245fc8e7c18300c242de2eb90b6846346b404a880b123a22442ef85af1dc24e3c169935d03b2224c9d28403233a0e0c01d9231074646d4250823123710906312866c84634eb491d87a5048208c48e79309067d0256049800101294e3e2ef85af1016204448e88cb112221e4183829b274a187c9c78403070646729c7c5df0b5e187c201919d007648c41d191b5094246e43d28672a70746b42ef838d270645fc03080931016204448e88cb1122214443c93ab232a4e3c9c853aba73e01840c185df0b5e0c1c0dd829b0ae6174c3b591b3233a1aac9ccc4030c3d4e0e9cc91ad2706000402f80952252202c27782f5123a22449c95383a35a177c2d780931016204c48e88811122230c9c19393099e141c9d284a10c3e100c8ce803b246246d49d591b8a70746b40498811119621e4405891d11220b4c183829b270646741c1876aa7430e0c01d83a2a17f4e8485f917ea75f189434a50bfa346)))) (q (q (ReplayFast.packedGroup 6 0x10a20d8c18903610ed61c583b487770e2c1dd462f8f3218ba3d7c7930f5d1eb63c987ac8f571e4c3d543d3871a0f4a14cc18f0531127e1c8849e8f671e4c3d943b787160eda1d9c38b076523de2f488f691db0dbc81a48c381064d72429c38b26fd20c62a09328902345f48cd85cd0e750efe22983b68397172c1c29247077d000e0e5815b00051cee1f988108be71f9438887e2837717340c1873b0375000e0e5800303ae462227cc4051125000e4188002879f1a7c2f943b980d6060c906915722d505161c684cf079d000e0e5912922fe01ac1dc80030b9a465427c83d7235a05141c690df039513e68d6912907720e340e58003232a41848bf81830b9a0b6c8b588531102230c47690470bf246742cb840509f2128428390df899e135c17f91b6a0c346240eb81caa00f01dc44947a980861ea27d4c5e511253b862dc9374922f0db498d48b19102214a1dcc1cb02c20ee244dd09b0bed20c60b381ca905b155411943b9a346000c8d683e721be172c1c281cb105a44a426a83c51136246c45d8507094212bc25691b5233a16f41c5804b01420ee2416c15b039520460219047266e1ea23f6c9210e77426c2fc456da47e17da0e5cfa900064b440e544558106224a1eac4b5057f233c11cc9231161072e7d4883122fe01840e5823921be4ea411c90df1f5246b40e5883122fe000c2e69189277a46741ea85f90bf649342cd869d236246d441691ef01222044465885123ea46dc3b982be87ab08e48e590de84733ea48d6823903960f54418917f0006173426793731026220446188ed122e4edc2fc85fb236a15ac34e856d225213bc8db873b0f6a11548dc456da3123ea48d6823907aa20c48bf80030b9a4ef48ce93731026220447685f90bf61a7426788c3276e46d492691b1105a401c0c18811119621440dc824d0ada202c48e87ed006e040400991d10146418446cc07d01c920c69df81ca8f530e0c2ce91fa89d700ec04841cb8472133c8c48fa900060f54275805b00c2017c02e917f225241840c585ed09de097c8db81cb05a623644408813012a001c878900689d713ac0aa83d5000617c43d4808303f51ea611c8003235a46541ea8fa9225220c48db91690bd2138c27484eb071a462477091cb228215a42e385cd0bfa46cc8bf869d04c2072c3aa875f0d2618b431582ef0a5646e43d487dea283000c9de91412339472e7d488eb11962044048816b23dd45a600185f121fb062c0fd44eba32a0f548d68fa9000608e4267918921be4dcc40988111102232c46188ed122e21449db91b502d213bc2758081236e172449088d90bf249342fd917f05a615ac8d8869d031617b40e593bb046646e43d287e287ab46b47d480030472133c2f891a3082e0e142e58063078a4ef4450889b233a232c48d88eb101217e492680910b2e46c49ba91ee847348f48e58159247a46247d481d522fe01848e58fa9235a08e48db90df22d2468c040838d0006172491e9373277a204c8ce888111da17e492685fb0b2e166c8d8869d236a0f541e785850b0646e43d2877d0cd20e9c391482d905a43f28b4c063265642149b94239a39648f4916923d23960bb48c48fa9000608e48d185e922d207548da917f0b36173403092ce8473018c11c9372a39744a491e922f22fe3ea48d6805f2696000c2e688131022220446588ed10a217e48fa859b236e472c8da53bf83aa46228e5c003277e45fc2e688131022220446588a310a2472c16991690bd2468c9afc38526bd4efe2f582eb22d14ef601d91d9208d4eee0c582610c4a072c34982d30f6a1cf287ec23b21f948f600185f1245e07ea418c4d7106148be917923ca27b12fc89e514180aa000c2fc924d0b2e166c8d891b50dc6130490183bb0c9e4504391523d9f52468c03193bb225248f411cc0030b9608e29ddd1a3000617c420b91ad274f13546d6483185be20c446cc5c911b10e8e1c183a2a747060c0dd539d830617349ce53558306485c1289354a73703bc047493380fe062c17a893291b323b448b88d890632204409883123ed4dde2cd9142a6e700dc048523da47a02429afc4d507890afe37185bd057d4d6631287bd0d2148be041935ea35f428c045516389d24d62001d1af274e000a488c38d26e523de1c6808109de0f4a46dc62107a31a042bb88f5123a236a1e6c06b22c5077629d84c6800707748d785df00060f5c1c683cd00ee0f421e6c8f722fe46540ee838d00060f5c8d78fa900c2244400a808122520b6c1e691b70bae46b426b83f52402458c8ce91b521be16cc26083b8879b24440118015245e3ea48d781dd0bbe0e3400183d71dc246b41fa919d0b660ee41db853b079a138c27487470a56108c2ca43cd83ba0e348d7800307ae0f329b9c3d707a148be7d48003235e48bc2d9919d07ea46b2917d1951f5207744888081225223dc8bf82db00fa41840308183235e177c00183d70c3e07d434e86b70d8646cc8d885d304a218840dd8853110223f4340520180c2175c917491183ba000c1eb9341235d23de8d781dd0bbe0e3400183d701060f42272c54b09c900462e7801091df0a9c43d4891923a23ba43dc2dd208a2482417c91311ed07768d18003235e46b41f48fa903e246220a2d163240101ce497887b0651004631087411222245c48e888111b620c42bb80110289000e8d7800300e6) (ReplayFast.packedGroup 6 0x4b841fa92b100a243528d4c1ed1fea4b648d392e903b248442e981ed1fea01840f291c3007207bc94192d92346432405791a901222024987917d22ee01e40725039a07206628d4c1ed1fea093448951a787f64b828d1c5d300c203cc8cbc251011e428c0dc5193a56207b47fa83f525c1463620382d0a30f07b47fa83e925c1461620183b68adb15b41e1518180860a8c0cf517d80d60b6c9d15179808a0f740cf938b2285455e146836d05f544ce28b84f4a25f0d34996512d825e4c1a895c1490219449e02285ab223e0a8c892c8990ffa067a88fc4ad074507b60f69260a1ab16cc1df41ed83da447a45fd06709aa1ea645f889e83db1ea40b0911b03e207b40f192e72506470c2e6904927164352890c19f23851ea61eb87a92192019c0b0911b25c207c497383e70b9a4b1c03b81ed03c64a0c8e19049107e4c3c0dc82511f524ba2009c0430706040400993b8a1bb01dc9a050db8d764bb23d4c1f125ce437495890db21ba1ea495850dd8142012c0f191c303e24b9c86e902d007e167c0f6928303ae4844890911b233a055c9759177054a01ac0cf9311273944860f6928303e24b9c97081e32386167c89090492702239c86a85f507f21a7424692d8a2474d4c42247a98f5207c497351218b9a447e0eb92108f53075c0f681e323864844941911f2236412442388970f524b8288fc15722ee01ac408c2db10214376057807101cd436e1f992e0a1ab078c8e1859f0bf1423e2e681b888d701849b9446588ca146c235439f80860e7a837c5d900de4c3c91d81b8970f2e1c5c584fd170128c6518906ea0cf01b49af50658e061652831c8cd0ac1417e2b0905b90d6233a82bc28d058d413614a85a4a083084c2ca503389820eea7ffc77523213fee2408e089d1b10c4826439f895a0e7a5aac36f067d28c687d889e924701ac9ce40a9814202a2408c59d0375156e2cd85f88783012c2d983b6815320a4491815b01520f04820906320be1354036816102ce40cc0ef905b20ae0b6c2ec920d23d60f121e0c0a91052248c0ad816102ce077c2ad88112242462c03484d50782227c8aa918522f2436c16d920c902307c4054455b83e2461a054c8291246056c00180a920824194831905f0b96135403683c5113e414c87d88e50a122d5424085fc815302a4414892302b6000c0eb91872242462c03484d516aa0f0444f9053231a43ec47285fd09021422054c1671052248c054815b02c2156c8919193274e465a2adc55b1b5a20448c0917c90230b6c89991a7234a437493291571021156e895912721aa44b488f85cd206a1cec829912511ca3b84926912e8ab30b6c89942ff8bba1dc484742d9898a149423140a982b63ffc7fd89230006418c054906503e24162054d0411d1a0bfc82f838500da13542e58a31078a227444f915521f614242ac855b02c2059c819905b020200f490687eb05b2141c054817b094a20f428a42ffa08201dc17f83d320ce415c17284d71a2236ec18b82fca00b0edc1da85bd098d3ffe414892302b63ffc00145fd8bfa15a42fd4fff9b5a40148d18fff09aa4022802d005234703c45a8518189aa46028cec4c123f120a603b8828a32b36ec0a18d14a2d301dc48e4923812e45a4491891d0006461c1f0918aa2d307c4491c00322d201dc4915189884a02e28bfcedf0a5545ae1b69332a2d3000c4148922a2af3b848d45149a5f605e28a0c5cb078544fe2ce85f6a26740d4894d2552165437e3c686e30f1543662dc83b69247248c8d283e32375410e28f84c6925f24bc8d283d9233d24be1f683e12335004e9a9801292470fe41f091a687a717b41e9491d8bbe0f4a48dc5eb21b124562e691c8922701848e3490587d6479247cc18922651fe63c787f88fdb17343f645d18ba24d52479c06110f523be037935a91c70d2c8a448e186964c721dfc38b077d237e1f3937691bb0b7490048d580c223ba469c06b273d232e1c59202919301bc9c948c7870a47a22b9c06f0ae5002e0c0800a918b1e3c47948c18f26410a0cdc181033506660c08198833f06040cf439f87060e7a1d2c3830749223e1829314836b060c0da43c5870a0f120dcc183037106de0c181b68f6f1e443db47b98f221ee23d0c78f0f410f061c283c08f471e3c3d147bb8f221eea3d4c3f30f5120f6447883c9043223c410488191aa234a3f9c8810fe51fee44087fa902722044094859919621623fbc8cb0fed22b646588c09143232c450481b9196206a455c90511592076482881c90d7248c43548579246215a454c923115521f6497887c820724bc08148a791f22452210c91308412156489885490b7247442d428b923a0a2a411c91d1045205648e88148fd3246c3f445ad91c616b22bbc8e10aed229646f857690ff23742bb45159192145243ec8c50a2921ae46385148843229c210485b914a108242cc8a908410ca643f832890af21f4194428b90d60a2a104c8590411215642b82089047215410447f390b60822081c8230205004e3f980128fd31fa400947f78fee004a3fdc7fb0025435e0349216a16701bc9bc42ff871a0bfa179c3e905e50b461c682d0a0c3062489f45a58f2e435a0cec5a5033940d603790b28dbb0e3c36e47b18f261ec2076c38b01d902d603d80b48ddf1e5c3774215831a08523e5c7950f951f3e3ca87ce8fa31e543e84429871e)) (q (ReplayFast.packedGroup 6 0xfa4060908b232d030605f92e103da3fd425f92c707d216cc86480ef014a00d402a83b7085617ec4058815018112fe2d980bf00fe176c02a8403270e12ec25f85212682459c81cc08109e912fe05f85b300aa100c9c384bf230a01fc05d84670d6a12320ccc03707ea447a05fd11b03da3fd48f2928308aa484401b90c900ba44842b4903925b203cc045880b10124e0498781b924c2093486d8285042e02fc0cc91c2a1b7436c03f40bf83da3fd488d803721920174079808b1016205410b8235205a029405f5039a24215a488d81ed1fea47949418455242200dc864805d234e498481c80911226202c126881527020a1410b819923f6470a86ac88306f506661518198a073498488d91a703da3fd48f29283006e43248f492e721aa202c40481e527024c3c8e191ef0546093481c5121a23607b47fa8037219201748d492e722424724048512188aa48448d492e722424b64930911b234e07b47fa91e5250600dc864805d1016202440a9381261e412484791c3049a0a1410b91fb846a40b405280ef017d46a689092d924c2446c8d381ed1fea4794941803721924354405880927024c3c8fc824d23dd43560f68ff500ba46a404880ef07ae435481651ef88aa48440f68ff5219201740dc81b50bb20b6c9639177080e471a8d3c07f0d7a4982890d11b03da3fd422a9211006e432402e807f01e6022c8eb88eb22421a7493086b725ce17341fe85f6a24349840f68ff5234e47949418455242207b47fa911b006e432402e80f301162024987880b270247bc97391f9049a06d4829934f206a4b1c970911f2562100c59e81e5060a44828fcc28503ca085c82891c2a3df07b47fa911b006e115490890c900ba03cc04591d711d617341fe85f8a3cb07b47fa911b006e115490890c900ba479497385cd24c24b841ff846b101620248eb9381261e23ac847824d23de17dc34e828503c2085c00591c2a3df167c0f091c2a3d717048fc51e583de49828ecc6e70531465e0f68ff500ba0f5c20183c3258d461e367830688ab115493049118b82015c1dd458b81661b7222ac45503b24b9a22ac07f0bce43240f68ff50b1624441eb83eb08aa4b1a488c1ed1fea01740e691c3114700e4048458b8b1607348e1458b80fe179c2cf88a3258e020c488807f21b601fc13081ed1fea179c2cf803910164e040cf829b03aa4a0c8d792eb11464b1c4618083101e43ec03f93630d2a1a5c267858b0af623b4970850709421ca43ea872a9147475c47581ed1fea0fac8a147f58b1615ec394407fa30e4b9c97491eb00fe470c2cf85c70bf247ac451902d03da3fd447591d7000e07b47fa88a3205a47ac8ec45fb806a01749cd407fa5c207b47fa92e900fe484403091eb114640b48cb90c923de2024987918725ce4e5c847407fa3de202482991e522ee47ac8c392e725d201fc2fd86a325b21fd48fd90c921ae4b1a2fdd1ef23ae23ac8f592e9230e4b9c2e385fa8feb47948bb807f0fea49828f7d1eb114640b40f68ff523de001e0038094a3df47ac0f68ff5114640b401a8090a3cb47ac0f68ff5114640b401a805f012247ac974918725ce171c8eb88eb23ca4b6435185faa3cb2024829930f23de470c0f68ff500be47ac974918725ce171c9709067258e47948fdd201256210048fd5201a3ae23ac974918725ce171c82351fb901e43ec2e08057270e12848f581450a0d47e602b9386a3b300d48ec51efa30e4b9c2cf81ed1fea017c8f588a3205a00d497485c7257147ae8c392e723d307b48e48ff4a3cb461c97392e9010601f490891d12191228e8c392e703da3fd445191c987fe4b82891d123033d228e93081ed1fea228c02e90c900c2484402d825f21e1228e8c392e71146470c2cf91c925d2171c0f692b91fe9472e1268284914747240f68ff51146432402e8091114643248f292609147228c8e592c6a3cb07b47fa805d230e4b9c9748809261e073490891d184a2423a8e4c1ed23923fd28e5c07d219946d620083be914707b47fa806325d2461c97385c7114600cc028804f009a4ac48e1911b0b3a46d48ec85f6a36b07b47fa8063236a475c9b951b5a30e4b9c930869d0b3a2144423918100164a0c10b828503aa09348479210914707b47fa806325d246d486485d121ae484445188a1102623ac04892e92192461c97381ed1fea00e48e591c325b21a8c0798b75039a1b5a8e5d18725ce07b47fa8039007600dc8e192b12236170422983bb09824b8446f92eaa39300dc0b5911aa36b02bc0f68ff500c64ba48c392e70b8e05ac88d9373101246d4908807b01cd15b62e386a30ad9461e8c39260881716cc20583bea37301548ce43bf80a20efa8dbc5b3230941ee041907aa35f0a948dc51ad8b621dec30f51a983da022c7fa5187a5d207b47fa91ad235240b401a81d92422174c8db9187219203bc12891af0371471e0409340a30f07b47fa9187258e46348d392d8a36f4ba40ec92110ba607b47fa91a9205a00d48d69197236d46ee2d59070a31b177c8c651978ba600d40779196a37316a40cf51b7a67a43228dad30f272e06e28d9c4230c5d1e9e3d38306a35b07b47fa806103b24842891d123023146a697481d92422174c0f68ff500c207948e181ef250646a48d681b922fa09341289177219246c603c90f0a35b07b47fa803910a2475c04883d721ab) (q (ReplayFast.packedGroup 6 0x50ce13e944ca847154ca22517786ca45da9c6c351286546ee02291baa05b01bc81652d98a8a4b62932c53724c9231e1fa938c80db01b4463504f903e413a15cc5bb2845041e15c8106a06716f4819538b8a8a4e2a1e0c40f07810f4e04183d2a0c3015c830544f8f260d5c3d986610c9e14ac24c8594a89b0dc434781c12669512e0ba939da3724e72a24c53108ea158a099c13302e94d66146813526b1511e4958805058551161b587b8a8870d44097871f059551060de910ca2ef153c8bb53b58766150c9da543f8aa64bec97a817905be1ee2a1ec54b0ac150ee0bd8f9f01f550e62b09437886a1ee288fc36d223d50d628b851f24231c6490854338e261eb2a18c339065a068412251c384e609dc05791c2a30b0d3418d81a1230a4792a17c33506560a0c32f8248a85b1d343c3542b80aa44f491d54298cce1ec2a13c3710d161f323a1c74b0e8550961ad820306ea0ca416a8252a847013c11f81b088b7112422d852aa84300ec2ce8904a83f0dc4075541d8072167c4824119895e0aac08c4107820e4762847c061211d40ce02a9032879f16641e750dd881e4372a0dc5e50d215066155819ea82f01bc2b65415802a224a44dc89b0371504e348874d2325504616d81baa81f1c443d7540d88a219a22e8c06f0ba1502e02285ab20a142d601290b4a30316ac8c053eb88024faaa04c4012809501e31285e50d5e1a529b0d3610f4550162288852a8070f2427946c38d8616bc33654018bc61a52891c5a90556448a406d35710194ffe9889050a7fb154c0bd53fb8b3217da9fcc86111114c3697d930ca7ef1d3427848ef87d223ba9fac4d521094f9e2ec83cc905313d4414440d8b72012c20693e6a7e71f543d753c78e061bba9acc3110595257e02993c692b7257c27e895a8d5b1ab42f19358800f00d400353f180c60f129f7c62521554fb61c5838d08294fae2dc93e6a7d317242fc53e788a20eda9f2c06301214f8e2c18670a7c31ff42bb53df89a6421205fc0bf03394f7602f808aa7b710dc1fb9070a7b315349cf53d786be0de2460c53d06a223023d4c4d30f524caa9eac1bf03824d8a9e9c1bd062607f29e8c31902d1195e2818b5a8c97192c32b8594a79f0e441c684f2a45b14cc91652d98fb64b62443c7db06ae15149c593510e064f0a438c37910e2221a9e6c7990c5614aa9e5c18d031609c29e4c483075610629e3c2c526f14f161c5838f08c14f0e32a86490b294f06385871d0b294efe2c285790e514ef632d84689043208446b53bb82ea46e423253b98c020f1c20853b58b7a46e49c393a981a205d29d3c5250a4213d29cfc17b04534dac2b0422384520c8c111539385024e4a9cec48d08c94e6e94e8fdd07be4ada7f9c3f107de3fca9cbd2a31f960ff49575393837a09d29c5c3570f5d4e162a292d8a6ff049c16652e186864b829bcc5bf03614dde0df81f484f31d342aa87ce84eb09e419a8274a6eb196c230535f837a0bf29aec68b26954c763af931ca6b733041828d14a6ab04a4262534b86e21f429a3c37d0f714cfe4338252a67b064411053338406238a492c49b021922ce4598924a65319ec98d531d829e0bea98dc36b0aa61eea98bc127058d4c5605d821e8d4f11d435352f98a721e8a976c6eb0bf54bae06b9384a5d31d3c3e752e78b7e16ec3d952e18406089296cc35726a1231629c88c4a5a31f64345872ca59f043c25b52c78e261eba120c5b7048122ce45984b8a573071c88652b18fee2292941c6590c9a165293ac3610f7149961a486f70f41498633d87baa48f1484233523da62e1e8291dc5b9270d48be397813905f948b61bb9217a62e1e8a48cc9190f71484609784c6a41b0a24437c34910de1e8241bc871106d480e2de83b6a4031a2c1b8827300f609da8fdd2f50f7547e624b810ca3df4c143d051e9824e0b2a8f2c1a10591472624984f2a38701ec01851a98cf61a9a8d3c4790ff1467632e9350925324a4440855c8d4f1a9c3dd519786d64be43dc51938bd2459a71dc7391c7521be43782b0a30b0ce412251778e721ee28b4c5e9200d44d6214852aa24304e439782faa23f06f4138503f817a03740bd903f1f3f207441c4f9da23e3e7c037806d1f393e7e88f8fad00d63e7a88fc05f00c2018c89a508580c20fa42ec8091210a0f1288dc4ad00864cfc1d14409881245a2864d1af054a1e9a845c045235e4d1c918502d8bb206e27fac24d05a6133c25f45fb820e0a622b7c24d097f01e42b740bf908e475c003c007012101fe03f80bf097e099c93044bf81d602fa22ac07d1f51030601d938f246102fe05f8163018109a6126826883db173482340c1a50612fc0f68ff52192017406092b1007617ec0478809261e202c9c08455242201fc816917705b64e7446981b525ce093493086b723f140b60aa80be8bf74b8403f81ed1fea432493080f325b21af405f84bf01824ac401d8455242201740488809261e058c0aa928322ee23bc9ce92c725ce101c24644bfa3260306060902d02d602fa060c0bf00aa115490890c903da3fd406092e70b9a12fc8ce92eb0b364b841ff92750bf512fe22a921103da3fd406092e70b9a43241eb85fb10124c3c02e93a3211612fc94150db8b0a4ed2845c455242202fc16d815522ed12fe0b180be818343240f68ff501de00d422a921100ba4b8425f92c70bb2) (ReplayFast.packedGroup 6 0x3054a648d4511c60ea41ad837b110a4c1471385370f4618c40d485c2a9a30ce48f4548782aa0b2aa3cd1b3091643e48744c17868a3054a648abd1a8a238c109842306b618bc1bd8631110a4c1460b8e26a24b0d141af837b110a4c147088e41a5b6300e378871918052afe5398abf1bb316042bd9486982f14dc3d14abf86e21f341af8a73269614841a28795157e0dec3a18885042618bc98286310f3e2406378946c8ff32b3466b94ad07ae1fe42158dd90fce24042cb83a9182e44940d4861528f1305e1d4859708560f5ca6849018fce1a34347946f06e21e5433589010522390460b825b2749305e60b9262a24b16ec2d79124a9a70a4437754d18b7e16c4892d12504c252fe05081fa98071e7c3d0863d0a6e300a6eccacd19ae52b46ec87bd29a2184630894bea9a32b3466b94ad1bb21ef4346868f28de0dc43ca94d129a64b6c1a286f10e0e535431e879f157e24ac2ca880513d20d6c1bd54d5931a263c2ca54d3a8ea0dc43de828d05f2062c346870714e651caa68c68d0d1e2af438387bd25b718743c45125a32248cc8dd8045224937661b894c50d1a1a3c48086110e2e1e3255fc34f265d2af655e8abf0b2924065398a6f0b291fe633a946f068a19bc96d87e70f7a532487c87f917d218f448085371bb2187483b52db89160d14a6490f90ff24b6ca66c63d17d153266f488e31829531614887070cfd51bea3794cd29a21f9ca6486650ca618c41a294c50c0a1d2c1af837b110a4c143cf86f10f115346105834d06e20d143ca934b0f9a155448b932f14e60d7ca6486530cca1d0ca6085eb04f60dec06b888325f6351aa67c7a328bf517c49554cd86be0d14708837b110a4c1497c8dcea9970d3409a853f02ea08fc166482d8e9a20b2a43c717290d52d6245949d296a0eeaa63c28f006151bea3783710f2a532c33294c6a9971a3434794c4a9930dc43ca94c784160d342a180d32632092c15a8174a98b0dc43ca8a73298152fe38b8788a8df1a34a5f946f0cd208dc2db937ea8df29cca3794c3035a16c49bf54c38d1a1a3c1b8879529830d3498c932f05221652a37ca730d1a1a3c1a68371068a1e5498c932f06be0a442ca81ad28de4dfc378837b110a4c143d085390a6e3762a5fc68d0d1e0dc43ca94bf0cd216dc0d6937ea97f082c1a68245031206b498c829114e616529e4c53b074e4f2426154bd84a60b840bb54bba5f605eaa5cc54302e952de05d8174a9231d74a4854b5a93a00540259363082d200e401888aa9630d3c14694b0a967050c0bc54b186e21e543ae875920834cbc820833e8d331a640ba54af81d6528c84854a986ba52a2a56c31919ad4f3e9e78594a9570eec20c54a986b630faa53d0b50b2a00ac074536786e24d9a71cc0dd02f5351e6a38e39294b050c0bb546f875a1c842e142cfa8de0b3aa51c0dd18dd528602883baa93f1164245549d8832104403b93629c4f37a4a3e8e26a937122c87c924ea9330e9c23054978752122a60bc63d182d525609a8174a9271a3c2ca54918eb21652a47c1bd014207f2a46c51f0fa5522e0508418a913083c8d954878f1a1e1c3088742a9070d6c40f546b8c360a0436b545b8aa205ea8c2c35f02f536562a18d949c930d4c06982489c8f1a348d94d9586a6034c0b1817499eb1a2c13f86d4959b33d47238e49159a521c296851d1b2a0d148c286310f46249c4958861100a51ac30b82c306f6323c193835b29060a046a58c1b037a08840c881f6a30b39245668d9528b6461460d948911c70d1446288e312560c9ca2fc80506f546166ca945f2309516e6ca8e490fc63914a458c1b0c7a05c42a1945b205d522e28e834529060dec442930525f252262a18deca90f0c747235485841e18baa41c35d06b6323c48b8d4a959b2b34723545d8c365172a40c303064151fe0a1855102f151ee1a681a1050650c416753c98a4a118299ec34d026a034c0ba52f98c764be2714c12f09912b367248d95068a51ac30b831d159a18c4a2f8e290f46249c4958861100a0b0c1bd8c8f064e0d6c1408d4b051a06f48f281f7267a306a714c5390a6e37b4a3e8e28959b0c7430b8d95068a2b34564945f230a306ca3d80a11a960d6c1bd8885260a23146f6834f23d2049c24193c9051e05d40b4841701960204018547d826a51da8c2c283230951eea2f9474a8f30ea42e15477874e1322a35ce490fc60c74a355475851a47a2a39c59528c6072417c547183521652a37c339049551aea35946d8c3a1e32a35cd9528bf0d14a2f892b100a51a61af837aa8cf124ca29545f8de21c64a2f87a0a8cb064411154638e921d4c2ca546190ce220aa2fc5371c51517614180a1034207faa2cc34d28b1516e05e8deca8b309fc0d6945784160912a2ac6850d1216529ddc543277540fe1b3903ea3530da48d444e58f22139208cc0410231505e1f19416a7f717349fd522d868a48b29f2c3e927c902fe01f80be8adb0f8c2b651798b5645e247cc05511f14d6638c9358a76b16f49da526186d24982a29c53f24210f3e2e383cea8a3166c9f454198b52506298ec36f263951362499354a88b00dc9ee53bd8a824ef28cbc553232d47a61a791e8a3cb0d348f2446b87fe11aa8e8c06123a10a2e0c3828a8413061410447f3830a1fca42ac18510a9208e0c2882288430e1c210485b870e216a42cc38710b1))))) (q (q (q (ReplayFast.packedGroup 6 0xdec44192fb1005219e1a28c8f18360b0c4718203110a37b442f834f024e4c52170cc8305c111763cc845c835b0d340d6871705911fce97d8867297a01ca170d4a904020d141bd888325f60b8464794a327f90b863f98201294652a41a2837b11064bec9fe834506f6220c97d878f1a960b8460d48038aa638e207dc80301f51fcea548201068a40dc6478c3f0fe623f648f892b111b50fc44647f38aa6049c841817b01b20d3447f8c610a72085c34e83450f1e1e8c3d086330de247a41bd8287110601cc97a87f32636508c47e937aa1070d144d35037868a0b0c60bc885260a049c34c46ab8c2e1e2234cc34d05060684a1842018d6e1a64146836f0f2a0d141af837b1106221497d885f260a0d3c09391e9067e0b1c378820103221e84296850b02ea02ec10f817b01ba2ea234cd4a90d6e1aac1a2837b110a217c9828699069e049c70892f901ba2ea4630863d0a861e7c0ba86f101762f76a32937e8d3352a4355834506f6222440e8885260a1adc3cd829b0f6a09541a78127182e4be434c863d0f46142c981469997ba2fa423f85430d31305ea54834506f6220c97d878f191a351460a82e182ee080c1708c168d6f1adc641d4a3051a0d7c1a2837b1106221497d930523d24e246ec48ff81a652e235bc127294652a41a2837b1106221497d930527121e8437886b583420b32355cc6f0d560a3498e947a8d5731bc64188ff1c261f6407594a30f360a6c3da8255069e049c69693a526e2133c3c587870d561adc35a8719276a40dc841908d2112421c2d183ed22354dc6a519370a74b528c3a69371a8f250926a3c88506f523fe47f8c83024e0d3434386831c264c049b883331a8d4dc63ec94c5216a4dc4a1a5301835a1c5c1664c83a74a528c146931d06be0d14a3d8c830aa24c02a3dc35f068a51e41bd546f8fb21cb29d2d4a3274a51bc6965315858e150c0c8931502e951bea54834528de0dea993d327107151bea3794a9068a220c44292fb260a05ec2a3850b0fa60ccc6ec91e8a8df51ec7098c6f0e9a50961a2878f28de20e441d8869284a2fdaa3dd4a911064bec709874d28f65294641547b9c261d34a3cc88325f651be2be8e0685c30b840395431858e170e16694310de2170aa30c37528b74bf40bc54358c320a0c0d081f6a7ab1bc49d4c49322a14e96a5194a9068a0dec442930511064bec09393890f461e8431886f128f54e26285817aa6c70a1c039533f86ce05ea98bd3050f454bce1479318a47b482c8b982db24f9480609893a8a3cb1f643c55125829a05a2566c191058d15f606e836728b50956a568cd7159a09542be8e130c2e1f643c6878b0e320284093816904ba24cc20a841703f6120c4884e4180ee05a26ecc6f10f4123fe1a6828d11fd351e0d082c6982f0d741618203267e220a606c723059504860908131006115f62be8e129807145c0ba4abf8c360a04a4749a7a5f643523b4c34f21e9170e318879e8afb095456694ad19ae0a043ec868b269620b430b83710db21b54241857d286a1e3438b8671042609cc05093d5082a24440ff457d8d16082c9b39201219a4c9212ace130afa52b466b8acd04aa1da42e18775134e0a1405081fd1266049c0b449a78b861dbc3fcc1a126fd170e1a28e110ff252a41bd8885260a170c3e983331c820d3447fc1a1262d1fe61a2836f0b861f4a3b4c3450e5a52a41bd8885260a170c3e887cb06661da43b891e88ed31da43c645c38a8e528c98142558afa095422bc57925e509565668cd7295a15f422b87c30f7a1e542e182551c2218741a294a906f622149828c030f11095633a828d05f206cc0c585e70c3a09543c483450e0e300c49588050586269c2ca862d2749095660a8c8d06ba080c161946104a9170e3e187bd0f2a170c30e834529520dec44293050f121da637887190f4214dc6fe45c3869a0a3417d82f90342479430e82c70e0e170c0ab93ec8b87179c0c5859508bb083c19f445788ae15fc6ec4457868a115c14288ff1c22498c31e8ba901ba4e2498144578c3a1e34383878b0f8e1f143a685e3069a1e5499783450de21c6422b8595134e4c7c161852d2479115e1a687950c4a083c315833f296a0a3c15b849f049614ac22e8457293915f6a568cd7159a0dc43fc85c30fce4d2c3e68555157e15f42bc8769051a305c2d885b51819305e2bc83710f9a4d2c2aa857d0ed20a348f4857906e21f349a585550afa1da42df81bd297d30361a782c8957f1f9c9a5855514e60dc43e6946f068a2afca58835f06f6220c97d8c0d0ed217aca68827b01ae351a606c29123d12afe9a585550a8e29cc1b887cd068a1bc455f875d06be0dec441888525f64c14708879f0c7a2f14a598c0c957f0dc43e686e326961554a5887688b871fe45668cd7295a51bc8928abf28de0d143a7835f06f6222440e874b0eea1dbc4168371182e170c71381a92992535c9b19497010e075c13d80d701f611b487c91e78752527260bca73157e1d3c3a2874b0eea1dbca3783710f2a305ca3c94d923ce4dfaa6cc339065e4102a6bc1bf013607ea8f3c74b105a0dc40c481e3039a1d0c13d94d700fa105420b848b23ce46caa6bd363112a105420b91e70c5d51e641680a103fe07f40c493d50e86105420b821309161144a3c5497882a525c20b54c986720cbc1644e27835202840ff45c3868a) (ReplayFast.packedGroup 6 0x347c6a292f91a9134de6a492651a6d0dd6144830506e955161828d48aa87068caa0c09d03fd54fe0c4818b03ed54f60d2872aaa77078c0b4540f8a7a503aa9cce1718de19ec708553785260beaa89d513110554d60bc82e5284554a697d92f527fa4c6c06b9528aa6702840b4553187d2176448955278a82549aa97c3051a8954b60fb81fd00924de43c6552b8e221e1a8b5c3610aa64c0c1bd80d711064bec97a817928464c6c09c872f0cea45aaa94c67504f5549e33095258e1e1eaa6a3c36f1a8d41962a087b10f5e193c3309064aa47177c2ca5521865a0beaa8fc7110f55547697e9320aa37546c88f531785864c0c442850b262d086e10d82aeaa370ce4a20551985265102a8bc7950e9e1cb412d833f052a524c3c385b10f1554562f8878aaa274bec9fe488f8de21e1a438c871111d51fe38a878c8b870dac2e1532186c651fa873c5dd0ed920de15590e685cf050c2a882e7106e05e21bac37526420abaa88c5b10e49543e38a85948e030e441c584c2809b013c02682c68dfb1c042b586fca9271a34a49550d839a09ea812d0bb204a03bc7ed550b94e600c2a84c55306d605e2a83c3510e3e14f43d9550586d650fa9fec36b27f9540e708847f1b5d54063228de8a9ff08440659188a9fb0d6c1ba54fb81aa05d2a7cc21b0f3d53de2da85b1059953d622c866ea9e751fc70354f18cea035c13a54ef892653b61d39364a6174c2c3dd54eb831a062c139407b84ee09cc03d90cca797039c9e554e98b7619aaa39c1c104e91c1e14687170e0e51ca9cac79927294fcea6c827685c70d942a9942305c605e2904c16103f94806026804f059940461a8871327e53e3629d920881e303c47c680ef01e640426dfc543069e4802098c34f026236faa73c37d29cb0d0c1bd54e38312063c16454e18e321da25d4c55306d64bec97a8ba8a5d30dbc9745479858e16fc165447388e636ba401c13928f10ca61948802a8e304d43b482cd052251c2194c83b06513e7e06e919681ef3e7c07b54df8a82196c3d954dd86c20dea10fc203043d536e3a782faa9a3185c3c64431886246ea3f7c7ef0121532628b84c48ea71d4c3c554c5841609f4122543b86c650eaa5fc07100ea09c295cc14b257152f61a682c5047e05d2a5cc3bb122201441215431869a06aca1854b58bce1a4a60bc72f0272305aa59c0c9017152c607580b8a95b17fc3c554a989321d1c38394d2a94b1dec3ee549d82b6456a100c2011ae937b61a68deca92f24c43dc549587ba3f32844c36b21114e9614682f69ffb4e947da4fb1923e4bd48bb4f9382b607d27c6cf931ffa03d484340f19f263e340788fb08e471c8c164533d8a7e4cf298cd319203d523e2ee8764a8f7127c2955479810e05a28a9c55106d645dc0a19152a8eb0d9ca2c42b5856a0cfaa35d0a105b64152a32c28d0e9e0be297bc61d03f542261058271266a035c33a92f727f9404e0b082c69f67404c7d980ef2111516633d880325ef4bdc98d54358a9e498232cc65928b150c60678242a71314fca4a41ad851a06b448b87972711509685786fea62b0d143d04d478ebe1f4a5eec71304ab1f6c9c5420184aa4c546a3836104020dec1a18bf684034c5410083510a8a221442f8e130e264e2c3d98bdd17ed4f1632e87db27194e9680a80ef21214e26146891706da1e64a39537b8e324dc609782cca6c7178c3b6531981de3f026a3ce13063a0804389835125d64c5460d83430a8a4e2c3d98bdd06be351a98ac20106a2384c389831d024e15149bf8175047e1eca975c7130faa4e2a100c2011c29491e38b81a90599448697083431a8f217c6a3511b80f201c40b44bdd824e0d3c2a28175017618c43d28bdc8fe743e470845138fe6144c0bd508d8aa24c0a81bd31f0fe136fe0d382c6991f1c7ca3b42ff8cb61ec2100c20104ab0c74709420184aa0804093834f068a0d7c1bd888510be4c145fb88c51b9e150c0ba8e11017618f46df42018402323c3da9037051a0db48f48281037a510417c814f05fe056c9e94dbf8f3e36fc1115037840240dc647828106c20d141bd888325f64bd469691771c0e154c9fe9423263605e406b872f0cea04e413a920709ed40de12a8bf711c640dc2a18dcea06f049c1a781750176080412a82810142186c0ff81a703fa06fc0c881891c4e323c1b087b5068a1e6c1bd888510be2fdc47182231b9e18c424180cb0db64f14a3587e100621a14855828f0e0e47a2722c14d079213da71cc3950879323e10082551c2e049c1a782810d162fdc4718dcf0a8605d46478e130c321b6422c86d49b7f0644378937e991f1f647094c17a2a6508a5d4d423224205e247ec5190a4a11a2433c6190da90b860c794c684ab09541708361068a0dec1a6812711fe221498283451b9e4be470846b786c223f22e1d31b25d64ff2170c255068a0d8460b837a84ab0d34100879b0536095417085c31b7e1f8c722847f024e23fc247827d249d170e093820106e21e5498c83450d6e0d7c1bd8885260a170a35bc27d0401170e0d085c28d33145c92342e1824e0d14a348885260a1a62100c3450f36080417087e30d6e0a149118867191e32345d483610c7a0dec4418885260a50fc3cf8c3f0de251d2433c2010d6e0d74161888325f6200c1ae83450f1e306c433820326c537b609388fe9a970d14641c36118c3)) (q (ReplayFast.packedGroup 6 0x428c23540098012384a12dc5bf0e49073e29f944c816b02d4177402faabe529a004c00904b618b41b893cb0c564e2c3878703039e1f34346868f292642d4015801d005e542a0e7c62b27161c0c387938500124bac316837104f2096c3a7874b0ee61dc43e280a103fa4fb40e793ef26de0ac20e7d38b0ee21dcc3a7938506ae4bac0fe81ff27da0ae40e782b08f8b1234a8191672486486491a924507ce344c6ac8305197d18ae315825b063e4cecaa5462b80121d2c3a2874f0e5e18b41b8827904b64f2c3ca8201063e34b43e2954b28da028430e81ff27da18ac2df949327e518ae12d949b10e218ac1a9902f11fd21c612d925d063e18b40df826f01ce499caa7801700561a7caa492630fe716ec0d8462d84b652ba315c31f2a590ac63a5874506e21e54975862c84b70024158837104f209f46f582010c561f3412d87f306e21e541ab938b0e1e1c0c997833f0f0a524a315c2b100120dc413c8deb04fa1cbc3ca82010e8a1d2c315862d0fe734b46ba914d06be0dec44192fb29e51f1671b8cf08c5b0d5c2a2938b0e1e4cbc8329041178a041c013801929f518ae4c78a1313d22ac44e5835f02860d1c43842f1a182491c84b42b1a9460bc41588675063e0a141a98deb01d618ac85090d30f161e1c30e81d903e241fc7cb82dd11e635146828c3f1a920d2468f931701a6150c318944a8c570c7c14293850ca24ecc3c542f1801237ac142835304020c7c15887950e961f143e39401275e18b4315845d05e204245e2824b023654ea158c201050a37ac00482b10f961f342a3941f29461fcc6828ca7191b0d0498147f3a946434c18f90a105be1fcc82a42b1a94637ac14280090e8a1d2c158874d063e323469e80eb28d641fc0ec81d7039a230c8638f9720d2507485c502f863e0584094878d2a7a07ea71bc1431c6d34f66f5828500121d143a582b10e9a1cbc18f820106a604e4499815502b633c447f84bf219e34f430e848f2a06430a69ec1fb218e08d411b869f205d32366828d49068a34f23f9d4a3063e0d4c0aa88ff0f1632343f9848b03b24304923c2dd20e50ac618f83531a6e4e2c9c28651056242d43b8823702c243940fd42b186a6151415893849bd700243a7872d062a37ac1b782612ace063c1968a732a2d37ae14283530012528c39682590e9e37ac47f87f3234f122c8614cf3aa8a33ca865c31b248d390e29f84c49a3f34146a491a71a3d33c66a28d931c860d1467842f182e208ac295810b178904261788108a05f3fdc81780ef219545ae98c90a099e3364c678835b10e1422622e94009a6f198c38787ac991b528c24587f3212d31860fb955103e9305e2aa934a821304245e2c6eb05310b9e144836305cd2ede29e84c291770a8c8c84827828e54623dbc71921e91e7e1a988fe8a0b059c20a41338a7e0d4c0678132856308ec0ba411784a24752004ce131c2e35d410090890012335c1828d2c801300248448c611aea045c1008cd706824e2c13e83610de23844190888510da2224400888325ea4bec18f850505120ac4087855302f2508c09c82e502d2075c8ee4505863e4e1431889e913ce4c6ca11872f0a0a347c23c95150d51141618f938527160d5c2a290650c0e070494095710d4605d422c927c801342246ba8201001214143cf8341068a33ca3cfc35306c20dec4418885287e4c146538d37182e551a282cc8d06060d848a6837b1106221497a9305287e508c6a48bc50e5e18f4447879e8013002408bc31f244500266ba908918c20d84100827d06424534441888525f64bd49828e1122d600246798bb70c7a1e7ca1186f10e5e0c7c3c34009863e09348ee80090942045a004c009022f34dc2a9953480131edc094927f220634b48bb8505117a22ec413930f037200040048116a50f49946fe516b84fa098412f81d503b2075c94390a125023f0435180ef0d3e49f480f94f5250942266308d75037a0db48b5827d211145ae100916b2b030d041a18bb6a2d706f48b5557fa9ba55f61b681bd062a220c14f83392a511ede2e985d70f6d54be11d828498c331846ba4c2d985a0c1461f51a7868a469a646d52f19e13186630947518dd31861b0820119e232341a08c60aaf70d041bd5579868a1e8a6f5c31502aa37ac3c555778e8e126427855758e8e1d4494146e98bd21ba2ab9c65f1c9155c60b0895f03f555be0b08174aa03181c3c554cd812e07eaa14c3c70919305e09488fe853f0db40de836b0aa6510460b82f88443217c42b829f044137ae0ec82fc9833412c3954c15982a37ac60c863f1c85305660a863b29993056a808c14a11b0d54a144d3da11a34f2373c6e7292555b61aa87030f5d4c36182930ca79700a401193caaad74bf4a7e556986aa0cfaab3c31505f121c61828870aacb16f43945563834a07daab0c31f0c3207f2aafc02900460392aaec74d2409556e3a787d28e7b229c39e55598ebe4812aabc6ed09360a62aaac27d037a0db484442af85120aba0e7c27d04164cb412186510cc606243c9826d067e1e140e7555384fa06f41b69334a6170d84985449d893a1bbaaa8c0a10c3d553e0ff80a12a971234a81924eaa9306940c4827d2a92552aaa6c16703f1552e24587f3249d552610581c104de165432991b28f0b16440178298839f07040e981cf0b2a1c0c37587848b874bec97a85c2aa8f) (q (ReplayFast.packedGroup 6 0x4ab244cc3db07d23f2a40ac3db2465204e40992ad07b24b52409c3bd07c256c225dd5a52381103e16d87a6833b4374920408d811a0f5c40987790ee21dd4944927f0c26067402a805700a2012c88191991f8250641f4884724f2475c47b84bb288a45720ced5b71f820fec1f4927d24f246d49f5918d203e12ec94290a1006a0174045880b27020674add408d8ef21dd40468fc12b6a1dd43bc8813011a3f0486e92790c2649fc3b89289081e40d40ef91dd0bb222fa046c7750ef2205480f80070eea1de493f889922ba023493c84d510261dc49448613101e43ec283861d206920563ba877924fe22648ae808d24f213543b89289244607648ee90b1113e43ec9db816b220502363ba877910261774201808d0976102c93e80f305a2428225dc087203e45ac07a918d24f902363ba87791026021c44c915d262646dc215805f0c2612ec93e91b527d6463480f9285214200d4052808d10162054061821d2b7746640f2922289771dd42ee87710ef2184c40988990806021c98991b708da56ec9c38f310976112cadf913c8977204c30984030eea1dc43bc808711324c4c9c385dd236e56ec25d853b1e6256f422d95bf89d2459aadec6130bba119c8c9934108461d1c85a55bb810e4c4c9c3853b2b734c1c8b35035894212bc9c380552205226640987790eea226493c840311ed22663ba8779206a22648ee50358ef21dd40ec922291331de43ba889910123efe82990349133018c9b981552205204e3bc877524461dd43bc927324fe1dc494495b91f82231c44c881300763efc0ec939123b956e63ba87792b6f07c491150b18bb242c2adac15b22b93efe3bc877524e649fc2ee83d71f7d56ce93c83db24e556c695183db257556be93992b3234245848f682db054a0c1aad6c6ff0ae245f2857d0af033d4d2693b926d07ea3ee290fc0772691485690f84ab242956ae29b86f71bd54d1e1b0854f268e52ba817c54b205e49d27dfc3db07ea3f0480392789f6f3edc2558fbe9f4f47f41ed91ec886b15342b1843528453e967d283db1f4d2d66ad58b5908de2d9aad5c47d08ee3692a1bc54b286d56a623d8481169d569e00192dd054a49f2ad2d1ab07b64682827c3410c7a413aa89d513064143d6146830f21e9485e1a2863d242e5392ad1c7132a8d56861b887ccab3f1f6c43851b38c9e46caacec6610e361eca459d2650dee22caacdc36b02f956661b4944ca8cb0c44a32447388ee11caacbc31f28d9323e0978c8ea6ab14fc9aa4abf86262afaacac71928f94f9601c93e49a6f0d5469b48278626209a723c2131c8d564e1a79358a8330104a0c449d852e1272a75c0390005513e2a2944ea38753ac8e153618a664d82ac8d447118947ee2a591fb0ac1563e2d98403270d56367e383ef1fcd562e8dc82c6ab130d2c3d04a518a6214bc5285399829e4e62ac3c76d0f11434e5498a3709fa28ba0d5c1ab21a54dee18e937a952714042818a92a25704748954d1381ba344aa1cc54d06d650e2ac2cc3318a6454c625533f81ba4cfaac1d0c70ac555c62f68594991331fc27e8c889b1f361c27e8d8eaaa32eec8a98bceaa9f131c26287212a9701441db514f88be453a167c2cf076953d67e394f51fcd55262dc8418aa8f0d443d9502fa05e24d2a1bd4370ac547ee8fd88ccaa8b152c93a553d86660cac164553b8a960d8442455358aca1104190552d804e006406a551f85221692a81c1892a0554662a287b2aa2f0d842725389869e4e22a8ac1ab00b14dae148936aaa1f0fdc94d550b8cba541a11fc23f26fd254e4a9846f129953cea7992a507be4af2a81c18d048953eea798fc729eb0f747e754f387d60fdc94654dd8a6214bc6b254c78a6214bc62e54af868a5372a53d20121dd44ae24d912aa94714c42978b6285670d443c98545067e0acc3d953a5829e4e926d3c47d08ee369a9f9d3f316b55286299852f1b0d246639c8d8c85d32464174549ba5fa5392a3dc3611bd551ae46181fa859f015c1674e3f9c7e13f4719545f86a24f043d9544d8a9650e2170c54108c10a3e147833b052251ea090c34f05c20b2c16481890241512e2a18460a8031f8487585450a5543f60c490fca48f062492353f388de2da29f1c3b7003616528cac50123294ece146836f05ed44ae147912aa75f15e49f14b0995fa4c84584539f8e420b229b5c70d0b494c66299853116d54bfe00b801501c94a0611c84b4a4bb342c9908d8ea48f062c0fa5245a56a4b341f58fda876716e41d9514f8b725282869c12b00b1433e0a18228a18f4dac0bc42298a9a08a40bc50a386be4bfa5aac795051a2d5284cc5490ac10b3e1a6805100aa0b3a61fcc3f1b1926461a18345132141fe9908b28a0d314cc2988d6ca0ab0d3c99794c7067d40be44085629f7b195c5c047238312063c3914e378de237ae1a2945f26291c8e2c985810e45352623b8bee9a8b15341af8d3d8ac64dac0bd4d1f9b0a140c6ae4d1386ce4f62682d1cd05b6453a678c5d30799315623e847718a9329e29985310a5e377a61fc4fd1b0930362a6835f273d1b8e16586e328f23032509c8810ac9263e1a1834515f1137e2a484de91ff42647de80ef20351c16382950e90e314f4a8f4241a71609049c247c58b6e19b23c2c53d12161eba373c8c309ed18b60a581c705f918ae976833e85df1e1437342b1a11e) (ReplayFast.packedGroup 6 0xf5c2918527105115d61f983f91e7115c61f38f108ad315a41ee83e71e7915a67a783f31e6912260f181eb1e25113e0f581e31e26113c0f381e303a21222276c5e909de1db225dcf2100de3bca244cef1261e3c24491815b1d81113e0f381e303a207ac0c488e51e263bc4784844f1e363c442e6855b1e321e640f68f0b0bfa49344658f150bc6103478b86a31e1d113e2e685fd0bf249342ce8f151e16102c2068f111e1e4ce4221c6a31e1a179478b440b8f321e5c0c4838b0b8216521dbc5cb0b9a3bda1d2cf511e7e0f7c73443a188ea18ec9b0430b86162e4c3228b66861718fc31e8b6a85af16741ee914285ab12ac2d386fe843b17342fc419d8b9a226a081c67b09c900fe24080dd007d03ee1af854d1091029e1a5863d26c100fe2a685331a7900360808041022a2094006930f108e234c0cf400f811a1de43b8877507ae1864007803f014e03ec0f581df241647b4909920f2306169c2558045235e211c44b83a50856123a07dc775001e046405380fb0206076490783f51f5d046644c8fc11fb1040e3ba83d7001e029c07d9035240e3eba07dd1ed03b248ca061c841235d029e3ba8771011a003c1eb80a7256648cc0f881e511323f2c8d09299007223dc86482db22c1029e3ba8771011a003c05383d707ea0f6c06188f71fb207c440a40c38eea1dc4046800f014e0fd407d80c303d607947da40fb8eea1dc4046800f0ef200fc05383db07ea4b2c96e921f1ff1030e3ba8771011a003c05383db0956030c25d916f054a040a061c7750ee2023400780a709560fd406182a502063e8c0f8915a81871dd41eb85dd200e3eaa053c3d7255a4b8c05388991fe24b0c01d88f722ea0b6c81a90c903ca4702053c1f124b500fe1eb846d117e204c0f581f103be102447b84cf007e496c1f692b3234256bc8b0887305b601ac04983a1219100fe8f683ed241d003e3ba800f007e030c053920e8187030c1f080fb223a077c8fe40fba1ba0fec83d8fae8187482c053c1df20f6447201fc00f07ae023430987790ee21dd401f911d009607ac9c380a72b4e4b74250810302b645ca053c775001e00fc88e81f124b6003c3ba803f223a07c41f0819c807f1dd43b8800f007e046405383d711ee03ec04686130bba08748e0818923d6214c2508103054e030c88c421d8eea1dc4007803f0232029c1eb88f701f6023430985dd043a0fec001818923d6214c2508103054e445c061d1670716030a10ec03f21ba1dd43b8800f0232029c1eb88f701f60e2c04686130bba3eac0c491eb10a6128408182a71f36459c061c74709d2030c2ca410385b60c1c4398103261e234a08cd2e325ba0fec86e8ff8814f02343ba800f07ae23dc07d82db0c260a942d480a7270e1284183810390ea21cc483930f2b5903ee8b9917507f643747d140c3884644f2053c033219100fe007838b07ae023430987790ee217743ba83310f2e1e647b88f891eca16541fd83e10312062ca718e731eb63bbc783840911ee0a943aa8ed505b626da007c38b0c320f5c30985dd0eea102c007918d014e00fc19b83310f2e0cf43cc8e9d282616549f18f850312062c228824b1dde3c1c13d8f81043a09444bc403f87ae003c01f800f07ae1774a0a40a7801e102c3ba80a720f6403a053c40b0eea02341eb800f11ee400c3b890311d0e0b6c01f803300ae4324805403f807e184c3b885dd270e0edc2278443227a56e201fc4e92325003e2058775001e07c480a800f03e21dd48cc91d5001e07ac0f88775014e00fc8c840a7801e07c43ba8771011a029c93490c905b65272053c1eb03e23ffa007c7750ee2023420591ab001e03ec01a80a709da2132053c00f0eea102c07d87710c26023430c91990186018408180a705a61d3c85993a3036a174c12686972591040e01a80c300c246ac1eb938723d601548818119054a16a48d78845108e24248eb808b01de040c12681b9205a15c443c92c28207040c1f492ff2171040e97f90c4814f003c3ba840b01f61dc404686192332030c063844f23561284244810f006a01840c1915d03ca440c15285a9235e432441f884505aa0b5c16d86cf12120c2c37e86ff0f1e0d142ba86e106f6220c08187e9014e01ca244c4a1006a1dd43b891ab011a4c1c08c82a7108615a42b886ff121a1ff42444843806a01848be81b9049a3e5c1f4916f1086022c07784bf21713e5e01a91751086022c07784bf2189210e01a880b09db4e04244d1af220607948ae4119a2320fa488840fba0560fa481140c787ae1222061d20f07d247f2007c7750ee246ac309808d0c32466420583d71fe23e447d78fd91f6a079488182a50b5200fc822819f05a60b6c41f8843108a3e8c987935726a61b3c484902d0616122401f842b08a23fdc10e800f014a031a007c4511fee0874221842b049a39cc2368f97001e3e6c02a9387227a13b425f400f807e12bc08c86fd001e0b0c07d80c2a08b4114859519983be07648cc51aba5c63fe41f492caa3333ed48aed24107d2496a88ed11d22ba4b0c1f292d4a2bb0fa41fd92baa23b3fc47f283e11fb1440e7d591c107d246aa409c81325764a641f692c2a1430a8c152911c902b496c40a9240a06b0fd492d4fc1a5320fd496148bf917e3f2c7f883ed1fc922fe45f83fb07ea4a8a45fd2ad07e24b5244fc0392191226644c8ff107be)))) (q (q (ReplayFast.packedGroup 6 0x17043748f210dc2239482990671e491b862918189071614743cc85290b821ba479081e71cba079479384fb0b9a1bf479686e1046e493479446fd91be3c92370c52303120e2c28e87990a5217043748f2112be3a9c01b93f51e4913ee1fb83eb1e3e3c842f4840a828b079c0458e5d1de60184761827303ca3c9c8fa8851261e475c472814505ae5144796895f26e63a9a183c59d07ee17e20a2c27303ca022c79381e71cba0a0c11b8f29028a0b5e1ff8f24828b16647798ec323ea4c3c472872f0b9a1bf42fb86e10d3e3caa049c0350b324f6a045c27303ca079c27d82d701263bf476580610bae473c42891d7060e3cfc01d809107ae0e94479829b028a022c9bc81b11eee15e446e84cf22cd051600a80531d6205141e6430783ca3bf48e7885123ae2054045c1e51dfa018411a827d1cfe00d404580ef01d63a6a049c27309f60b5c3fe83070ab220a477f85990d3e024c1ff8efa90530c1c2ac85c905ae01848e78851261e475c472881311e60a6c41484eb1e8120a62ac9061046a3a0400383ff1ed10c1e2e482d70d3a0a0c18385fd0bea0ff41fb83eb0b32204440a8f390da23d2a40ac82920c1204677c8ef51dee502477f430791ca23a4475930f0d9e475c8e78ebf00be0b7c18384eb0536418477a47fd89f609cc16b88110ffa3c0435d8f068ffb2054030891507fe0fdc3fe4829853623ca408c8150ab220a42cc88111dfd20a62e485f511ca4c3c04991cf10523c02049c5c90bea024c03087ec812723ac8eb88e501263afc16f91f709ae3bea40ac5c90d3a15644088eff1d7e3c042cc88290bf22394829806d102920a61f588158dc23bda2acc7990f261562408c06112424c3c472885123ae1724479829b10221fb40488007249a165c01981b1046e08d4740481180c2248442891d709d60ffc3fec3eb0ad51b863cc8795283515ae7a78f3d1ed6179420542d783ca079c7348e591caa0b5c2b5855b1cda179473088c907ce399a2b5d1f5261e239442788a705ba17340f385f50ad61d0426b8e668ab71e643c9869d0d3e39ac2acc23729d10b5e8fa930f11ca17340f387990f2e1e540c4840b1cbe167416b85f51cc21a741c685950b7639ac34f86911cd913ee13981e503ce13ec2ac8e691cb2395473885cd124617a4987840b11ca397c8238e668ab30e343cc85290a4614740c485591dfa3afc782805f0bd21ba420585bf1dea3c0c2758efb0dc2202a2acc0610ab617142f48f791da6248c428930f23ae23942ac83ff1edd13ae1fb84ea8ab701841c687990f2e062420585950b2e16fc2ad87fd0b9a0184a0885f91d8a3b4476486e111cd1ff62ad8f3f1eee00ec048880b1ece1b869a788c68ab7156c79f857387ea3d9a2adc3ff07ee3cf227dc27303ca0cec19b82f703ce13ec20585711f3a1b842ad8e691cb2204472f455b8dc215cc2ad46e18f2e1e547658ed31d8e3b141db876d099e0f1491f82d68ae70b6c370857312463d42370c7970f2a213c428915523ae47dc04884cf00761db47a3455b9dfa3bdca108ef489f7079c7ce827303ca171427d8efd1cb23afc77b83eb0ab61b84404455b87d6001c0488e77006e08d4751895f1e06156c47286e1a0a6419c77d44fb8b8a079c7ce827303ca13ec2f18f791ce23b4c7ac83eb1246214498791d711ca156600380910ab63a1401b8f87046a257c75c44fb8b8a079c7ce827303ca0cec19b82f70f2a17bc27d82db1caa3b2c76383eb0dc21d9c2ac877991ca414c8a046e18a46149c27944fb8a46149c27985c527464c3c472884f0d9e15e40f281e70f321e4c3ca87670ffa13ec126827d050219ac37087791cd239b473588138b321a7c2fa46e18b8a079c3708e69249a39aa370c5790b8a244c37083068ffb17140f38f510ffa156c7ad876f1ead1ff673086ff87fe3d3a27dc7950ece17149d1930f11ca21448eb884f0d9e45542bc81e503ce156427d869d05061bfc3bc8e6907ce113a3bcc1e707d60c1c1d2829b20c11bfe0f385fd1cd20c1c04886e1853600cc0d845599caa3b2c1f5855b1daa1dbc76844fb89f60f5c2ac44fb8f2a1e4c37084fb1cda3dd41f591f70612345c9a38d1889f71e5437f8d4309f6346237fc67b1a5d1b8661a8c3d09f71354227cf6707d6399a139c33b066e0bdc0f385230a4e06240fe85b5089e1b8430386030bb6177c27d82731ce23cbc7828ed31eb223bc7b74273866e0cec17b8f091e1a0cf419b82730f2a1bfc75f8f0105be13746208d430cf634fa37fcec105ba13746a046e183120cec19b82f703ce07f42da844f0f321e5c20586e10b291bf67798ec31e42232479746e1871a0cec19b82f70ae21b8430e86ff1cba3bcc7618f251e421bf478f46ff8a46149c1c684fb0dfe3afc77b8efb1e0a134c16f89e48dff0e342b886ff1da63b2499c8ec68dff0b6c4f946fd80764fd2370c5230a4e0e3427d833b066e0bdc3ca89dd146e292439c8f2f1e0a0b6c76945718912399c7a783df1e7912262448e5f07d23cd2244c3db07ea3982227c7990f2e148c3ca85dd279e1db20f3c1e3089e0f5c24481e722d215c22bac5751e7a0fbc7ae45718ae23c322b4cf2507ce3c820f3c15b0912113c0f381e303a207ac37085230a4e13ec1db833b066e0bdc1eb85690ae23d3c8f58f211dee3b1c7ac82db09ae0f346a08eab09821e22370c15b089e) (q (ReplayFast.packedGroup 6 0x1ce42788a3684d31e541348adf0a46149c39c84f1157109a619d833705f227ca12ec0f307be1474293825d0eea1dc430e84c3145e3dc42558f8884bb1e5c3ca81ed8ec6053c3b241b7a25242c2079c7970f2a3bd42ec80f31e8e06dc3b18765099e0b4c2b890b324aa4fc20dbc7751e9503ce77a91cf10a222841798f3c812b01fc0f38e6903ca396a049c7990f2e0e34a91407f828a022c0f38337067617c40fe807f0126396472f85cd0b3a025473080f30002019c728825d05f239c416e81b7043a17d41eb855b08aa39b20dbc1e71ce216742e687970f26239c472934f261e243c0db824d097e133c3a08e670dbe0fcc39d8e6f0746394c2df82c481e7079c04a8e610b9a1e5c3ca80f311ca4c3c49093a31ce20b4c27640f383ce03ca04ac1e7012a03ce0f68e66812b0f740378778812701fc0f385f103fa0514045809328420fac03185cb1dea02547a3826901e617f2134c3eb00c6172c3ca88e5261e414c0dc93a3078a093416984cf24963d0c2e884bf1d2d02568e7909b04d1024e03f81e70be207f40a2808b0312024c77a8061012a473c98788e504d20ffc79e42698b9a2454079d24d0d3a15647a040959e6a1e5c3ca8f47012a13bc2f488f70b2e1db41eb82d30375024e0a2808b0b3a0fdc049827301e64d3c47385f9043a0edc12e8f0481e7051404983f70b3a03cc8eb88eb043a09a2079c145012603cc134427387ee16742e485f911ce23949a7930f239e09a678188c71df5024e1fb859d00761e643cb87930b7e09a42e485f911ce2394475934f261e475c9d09071239e1284215872b034e06843388eff0126024473b805d21de3a42134c5bf07ee16743cc85290f2e148c28e818904d20e342ca86e90b8a17e447591d704e50b1625082c50e5509a61fb859d00763bdc10e88eb23ae09a47a742739e0a03ce03084ea812b1e6429485230a3a3d1c79a838d0dd101fe0a281e70be207f403f809505ae03cc1f582730ad600d435285990b363dfc1de93908d4b00d448242d781e6130416b456b83ce17c40fe856b08161e4c2cc859b1d063dfc11a845f275d15ae0a281e70be207f403f809501e609cc1f586e1043909ce1f5806308163bec13980351cee08d4830895f1e06166c46f88e520a60bcc78285e31e02435c2b68e911df2114ca53427384e6241411b859b12be3c0a079c3eb00c603cc751803726e609cc1ded1d70ab223ac183c69d0bf903ce1f58063077a102c2f881e7060e105c85b83eb006e03cc7578ead1dc24ce47598eb90b32178ca0b8eb4860f0fac2058057060e00dc0798eaf046a114c99c90ef1d723a242f185d11d690c1e1f5930885af0fac1de840b0b8a170402b85f103ce1e5c3c983bb23d61cac20b848303420b14229845101e609cc8e5891284e73bfc2cc890481e700d401b8e74812b01fc0f385f103fa05140458e5900de079c20585c51cce0f9c99c8e710bc639b42ad85d10bfa3944472930f20a642cc0dc8ff5078901fe20585c10716079c2f881fd028a1e642948523066e147419d818900fe396473086e90bca0be47388e6d05ba156c7398d2f081617140f382830d8e4184735829b1026461c474407f83ce17c40fe809500fe3d4c2ac86c71eb501fe04a814503ce17c40fe82730b820e2c3cc85290a4614740c486e900fe08dc2ac90610d8e0a6c78388f31f1501fe77f807f1ed201841ff8914812b05140f385f103fa09cc04583070816148c2e08189071614743cc85290dd202042cc85c50ad60b5c2fa8efb11d60ffc8eb8007012a39dc8da8ef901e64334748456b881617147828f6f07fe493447591d708d6001c75c84fb1d090c1e2cc814503ce17c40fe8273081617140458ef705ae3d642f18f55060e2394475930f23ae474474c80791e9e0ffc23580071d5639f427dc23511f10c1e37f93fa85af47cc8e7427388160e4c34e855904e63bdc7a980610b321a7c7aa85e305ae3d62139c40b0b820e2c3cc85290a4614740c486e90bca09cc7c1869f00fd09ce20585e5072609cc7be8f010b32018416bc7ed07fe15aa139c5c107261a7c35188111ec2473c8da88511d02475c01a8f6904d30ffc9c841458116079c72e8ef3028a3c7c20582691e42177c2f281fd1e4e3cac183840b0bca3cac2ef8f270102015c1c5818904e62394475930f23ae474474a8f2507fe11ac7538105006202bc27d42738816177c79382d70d4909a613482731e4d09a60a28f1f0816079c72e8ef300c217c41f581fd04d21a94370cfbf11c91a969fd8f290ab21b1c79844fb800e39ea134c5c50f2a1a742ac8f290d3e1a947958f23249a23949878269037105160a28f2104e63c9c0f394211cb909ce0f28f08828b1e643cb8189071a051479385b52a45051677981890116079c72e8061028a3cbc2eb838d0be20fdc0fe82730bca3cac3fe913f060f1a7434f85591e5109ce2ce85d703ce397401d838300c2060c3cc87970f2a06242ca85bb0b7e3ca479683070dbe239c47290bf269e4c3c3108e8d03723cac791824d0d7a1a4a0a2c38d0f3214a43cb85230a3a1e5447b84ef0bd21ba41eb876d0ec6165c30982d303763c9a045c1e704e607940458e5d1de63c9c76180610b9a051479784fb0dc23c7c37ec6fd0b3a17e23fec0610dfb23ac8eb84ea8dc3079c72e81e51e4e13ec2e687990a52148c28e81890716) (ReplayFast.packedGroup 6 0x5d212dc71f21e908de1a5863d0a661e8a118c045074507b62f488ca83d3135476a41e7a0ce3b0a0dac5230a4e13c472c8e711cc2399c16e84d31a21066623b8dee83070f3c7aa41538d424eaa0a2c6d10129041636887e280af481c02b406980d2450207ac4d321521ea2079c6bd011d02be3cb87950bd60bac3b240958f261e543f1408f8f321e5413094b480ff01fc7308f4d07f63d3a03fc07f1cc60f84733407f87ca0fa47ae4079a0fa398c1f58f4c80db0fe41f08f5080af1e643ca85e500fe1af43484005800a015c1eb9207015d015e036809500ae01e400281cd03a606242f6808b0b7616fc78980f3011e3c52079c03b1e3217f4788823111cd023e3cc87950d3a1a7c3488f1680af015c0368005039a062404740af80da025600281cd1e19023e2e08f0d01171e643cb838d2ae101e600281cd03ce396a036c005039a079c72d8005039a074c7898005039a1e643cb85cb07d601e41c585c1215601b492685fd0d3a022c3cc87931e2a5034787408b8d463c5a036c00500f2102c2f581c503821e643cb85c1071642ac1f585cb039a239482993f1099e3c6c78b806d21ae3b0425f8e9280f3508402bc005039a3c2a003c7970f2a17ac17a876c800b015c0f08ef103ce001402b81e11cb5001604a8005261e2394003805703c2022c1f58f0b011e01e2045c095000e001498788e510a2475c02b81e1011601e603c8f18811717043cb8793057a1cac12d84c10efa03d47b84007800a4c3c472885123ae21349a780950b9a015c0f0808b015e001c07940f588d63aea079c40b01ea03ca045c08b015f02bc7858f11118e3c62057c7970f260af42df872b04b612843be8f4b0b3a0fdc9d0408b88da022c00380ae8117001c2e68105011610047864105a80a0f5c2fc408b8b820cf4198851d0a4e47ac1df84c70492022a07ac59b1e3103ce78783fd088617da002c09500ae078400283ff1e2102be2cc859b1efe3d8ca048f56811f00ec047400580ae078404a80050b9a018437e8f0a811f16743cb8793057a16fc39584a107464cdc10e4005812a015c0f481e10f3214a43cb85230a3a1e4c0c4838b0b82001404786e91e36514478c82bd04b61df478e408f800a102c847824d0f2e1e4c78680791e320af412d80070ee603cc2f7407991be3c42003c5c10f2e1e4c15e872b09823a942358f10800b102c4729053000a3c5c2f285e31e1a3c6c1798f10800b423c12691d11d26001c78786a30009001e47591d711ca173403c80071cf101e682985c1236a02bc7888f0d20ce41bc03c8ec0800b23ac8eb88e7112217041c580610b9a060c3cc85290a4614740c4810520c2085c07a808f000a00d401b8e791d4a0ae478a85990c4215b432390bf1e1a10ac37490331e361b7c78c40f581ea39e415c80af1e2a16642b688d91e19041615d93731d4903ce3ca91d711d60c1c34b409580ae07a40f08f1281170aec830407f8f320cf419b87950bca1154138869a80af079c045814500fe025407981fd1dfa07b40828f79036a015c11b819902a63ac211bcf79239e21448eb8283046a39fc01a823723d61e543c485f30f1508de1eb9390836b041479f803b1ef2473c42891d700c215cc048419992be1e220a9c8d511e63ddc14d9378820b148c0da81890a3a1e6429481991e7e0e2c3748f51076e066479f840b0bc63dd429181b5031214743cc852907161ba47a8875128c608dc2e88e9b00f204140a942379ece174474d8eb1006e15bca984199836a079c1c9803b074a0ef47b3939110164d3c11b8f730b4609cc0cc895f1d6108de3cc8793046e19c44af842b073e3ac21dec1e707260e9401d81b50f3214a428e8793077a3dcc11b85590d6219c414086c91eea3d7c23191a323623a6a1d2c3d711ee0e921decf770b4e06d4198833b04e6521c3188f77072614a428e85270362014c0278eb1099639fc23482a7096610dc66342738076018411a8e7f086e4e3c83841b580c2079c3cb87950af216fc2e08f3f007606d47a883a50bb209cc9d182d30eda133c8428f66836b3cfc03087990f2e1e5447b84ef07ae1db41698273274606d42e9824d1eea1a4c35d959684e700ec8b641ed81e6025403f814501161e643cb8795031209cc2058f3f070607b41c685950b2e16ec2df81a51ee63ddc1de84ef0ec50ef677e8183066e1e4c19d82f91ef2175c16e91cf0dbe22c46a78bc70c6a15da0f6c0f300fe09cc2058efd03ce3d441d281ed05af1e5c3ca87630eca133c16981b684e7025403f80f31dfa01840f381fd01161e542e285870af207b42f485e31ea23dd4139876705a64e8c42891d705ae39fc00383b787d23d9a16bcf751ea2079c16b8e9b0ba20f5c1f283a5077e3d7a16bc04f031201e405784bd006109ce2678f6707d242142e8803b006a00dc74d8f3f1cfe3ac403c84fa83db01fc0798efd028a0cdc19d82f91ef20b7469840f3812a148c19b833b0a4e06240f285b5012603cc30386030bba182417c827309e207b43ca8d151b8e36ec39c8f8a858b4d6c6ae4273831216d40498f0d07d23dc40f6c7930f2a1f72079c1890b6a024c0f28095028a022c0f387990f2e102c2ca80f31e6a00ec2b887970f2a09cc0f687751eb509ce77b8f5904d3473c428825da3ae4e42079c523066e1e5419d852701e60f7c12e82f91e3609a430e8a4913ba))) (q (ReplayFast.packedGroup 6 0xe341c595b283c70094267838b0722390c27f41d3804a133c01d838b072213fc0b08e4281d300941c6838b15862ae428182731549031e1c6838b018e4a3c1fc928a818f0f9c1f0929c804b00ec1c581e3004a031c0f881d2804b00ec01281f303be07c40f1921b239a03a441f930f2166056c68240e9871600ec01281f1245207ac8c580450746494c2d181f3243603a42bf8591230246bc0cf90f324ae0a6c9c281290e5503a601d802503e6077c0f581f103c60f5c2c3857f07161b2c8d6861f0eea48a490d918b239a495c92c804500de13ec490402587b2009407486d124a103a696f802583c60f741c5803b07b20094852922903ae1af414091e3073e4a9a012c3d9004a078c1c5802b01d20a04179802b004a03a4140925087470e8c1ec86c90d8249421ecc3d709190e8e0f183d707160f7491486c90919078e1c6803b03c647c40eb923683c70e3401d81e302ce49da0f1c38d03c6469401d923703e24af40ad816122ca443c49193112091078e1c6803b03c648da179c3dd2451074e92183d9245104661c6838b125e000a063c0c725360f7496640c787c60f64952403b87160e34063840b0746129c1c5838d018e102c2bf858707ae187c2b584dd098646b43ba803b0f6a074c0ec8119018e0e341c5922907be48da0e9c119018e0e341c582f325824afc8f886df239e0b742eb81d285e70f7c95592a923c6175436f91cf05ba074e39e884e80770e2c1c680c7081615fc2c383d70c3e130c01d84850fc500ee1c5838d018e102c2bf858707ae187c2618775235a15ac26e82f302321f8c3cd803b03a60f7c96092bf0dbe15bc8d281e5246d074e08c838b071a031c20583a308da4a3495592a90dbe15bc8cf81d30ada478c15382dd11ba278c2a484d90a5e20ac15f84b68adf00e48d785a9054a211448486fa80770e2c1c680c7081615fc2c383d70c3e130c3ba91ad0ad6137408c82d300764aa42b7889f233d15be1c592a903a60bf42b682a702aa442201dc2d307160e34063840b0afe161c1eb861f09861dd48d6856b09ba046401d83df25824afc86491a503a60bf48f888d502aa443a2b6d2ab11e6478a2b5c57f07160e34063840b0b0e0f5c2b642f38afe0e2c1c680c70816161c1eb861f05e615ac26ec119018e0e341c5927707be49c2179c11907160e34063840b07ae161c26e83df05e64aac2b981d903ca478c8cf91cf007221349c091af255246b42b745738232031c26e83df071648a2179c0c70afe161c1c5838d08160f5c17944dd8afe0e2c1c680c70816161c1eb861f001e0e2c1c680c70816161c1eb811909ba16d495f44dd871a046496080c707164a3401d840b246e07640f291f1234a13ec8e7411987160e34063840b07ae161c2bf83e907ea137430f85732692046400791ad252e4a5453986df07ea0fa41c6838b0a02140c46e91df03a6466c01c85a9235e0a94a12457387160e34063840b07ae15fc2c384dd0adb187c2b5c781023113761c5838d018e0e8c20584a78d960462205d4f307d20ffc1fa928e818f0e8c06384c30d96129c20544c387160e3408c44b18aaa14aa253c38d071615b41ed83e71f91121638884b087470e8c2b5440b871a0e2ca7a40c787ae161c1c6838b018e102ca7d85b51fcd102e063857307160e341eb858707b60fcc2da8fd0818f15cc2c685870afe0e342c880c7099e12141ed850109fe2af420584b114b619a4563863b1fa51216253848508162992242c3d7090a15aa258c38b07222eda253c38b071a04647f6857309663e641eb857f0b0e0e2c1c694fb1fce187c06387751fde0e347e784dd02aa3e821c0d53d2129031e53584c30b0e17041c6856b08da3fb47e78e650ae616341c880c70856166c7f784f109ee151c2aa81390d223fac5398a650dbe17542d384a7096229ec54783810cee20ac49c88a5119a4bec43e959b015a21622cdc5c107160e34a7d8fe707ae15fc2c382f2898715fc2c383d70b820e2c1c694fb1fce187c2c683910816130c28b853d0cd23fa42e8859a8b8315cc2c6857f071a0e2c1c883db0b8213fc20584c30a7a19a42cd8fd28b8315fc2c383d7071a15cc1ed83f31fa2187c7ea838b0722170426185170ba3003c27845c18afe161c1eb838d0ae60f6c1f98fd10c3e12ac18f93991f72278c507838d07b60fcc7e8838b060a003c7eb86df05ba0b547d681d31f4913fe5498ab109fe2a622dad1ad023116760aa84f28b37295c55a863b157510de2aa84368ae70f5c1c58fc7091a0e8a2b7c00912c515b67e183f31fa115ae1c6838b0ad63f1c7e783d91fb515ae1c6838b0ad60f941f8928c8ad70e341c5929b07be4ad22adc54d06c6560a2acc617082113ee98891ae89df27344f6953d051a559a260c3a3071a0e2c94583f3256e07c491a43a387460e341c584c089db0fdca4a44eb86be37aa260c4c11f860f847e244c187da0f6c7e643a387ea0e8a25fc30f274911ae467856488ab06140c38856807f0d9c01f444384fe44ba21bc38d07224fda205c53b0e010efe1c6838b0c3a028420a43bd915610e21dbc9630402272a1d2c3b7074a2ad21dbc4fd153e0e96240895a87470e341c583fb07d24a2a1cfc25113450c1e3bf872485eb15e42c1866c85e7003c30f42d58b52011485782d4857b017c45142bb8b3e17da139c49329924722130d14f2066) (q (ReplayFast.packedGroup 6 0x165404985e11eb64f7c7834309874a3e2c10a8e731e623dc418480051dde062c78382dd11e6276c15183f51d7646e47a543a5803a0c2479880051dde1e643cb8331067617741cf86130ee2003c2ca8f8905920a944dd4309842a39cc2608f7b074a062c1df8f5b011600147778f3100720b4c8648f890b7a3d2c1fb83d3099e0cdc3c987950676053c76a82fb057a1d544078f711b8e371436790fb061214242b5c53328f513061d2818b077e3d6c0458f31000a3bbc10a8e73007216c42d98f891e9646bc4238897118e3dc21dfc3a5077e3dec0ec8f1c877f00147778215283a39ca1d2c2d3000a3bbc10a8e73066e0cec78382f905ee23dc7ad90b310a2475c9f28f70842b085478e439f8f2e1e54a47438d8bc61e5c3ca89030eda133c1e283e7001e3dea10acf31000a3bbc10a839f03ae3c1c0f88f7b0b9a025c7b883e707e63d6c7a58fa9081a3e147c0838d10250e7e1d2839f03e23dea1cfc39f1e610856798821503e23dec1cf83a583ae3c1a1cfc0051dde167c2e685f9071b239c4729381261e41244918ebb02ae3b521c5c5dd05ad08567b281f11ef60fe47b841e389022122012d14f2aca1eca00ec025003a2a02074c34101f500ae1879156804b2a041df81e3119a00941d284c10a9a0e2c517852f0ac6085423680e90b82290c015856a83c70e3426083a5151e4bd4aa2872f25f64bc409c84f703c6155c1cf8a888d230d0481d46718e264dfa323c1810b560114958461f86c25392304c4812a6915fe1b0854b0a6615fa2fec4810ac917de1a2872685d30a2417445ef8a9649822ecc4810bab0da40814117a122045c93345d38a96074a2e8c5332b110ca63c8836b0651171e3ff87a28b4f0cf42d345c192a611dc23e8a2886fb0df4a5745b586be53922d3c0050489168e1b591fa8b373fcc9cb459186a24b1a2c6d32702f5161e1a292f88aff0d1481d4573860a0d04ab593208adf0c549af44dd8a6613722b6c48b25a900761df801c84e70d0429880fa803b0e2c0f18025003a28f45218a2f0faa09ca2b5c56b12d211f451e456b890211ec4a6455996b211d4ad443eb87d63f121f1c7d521190f3618b83cc803b2a043ec802503c60f8c544835705fe00721f1c3e3145913fe2af84fb91562342277c47701f50f7e1b883de89bb0d1407d44d988820de2260c4c11439130e32d938489830efc01289fe894f3e4c17b44858e3238a21c5c129071510de32e92d8881f196c96c440b86aa19743d640c786aa4672015c541018d007600e802b0a8a0d5c96c865d01aa55ba1f1c61727d90f86094879e87bf1a2c13b43918cba515a1c5c38b0722390a1eec35702e90f6e38983d986a20b2a1e6c28d06de536a1dbc7e500110e960128a39077e2b0a1d1c349103e49921cfc7930a8a4c7a1c7c31b0d690e061b491fa85e70d84a2642739412078c01283bf1472290c297938b04e61c4c1a089bc84e7253424080fa83e712042b141e39412078c1a2838f07160e440f989cb0a6603a44e393550a92085446793050f4618c413989cd074218f44e0897d0a86034c234427383e600944de89cb0a660d141c6838b0c2e104423680fa83e70efc012838b072228e407493550a6607cc5178247919e4c1493242158ac209cc2b141e3868a03a410a85330722514c123854d03c603ec139d0d3071a0e2c23685590749078e1af85330ac208a446b8143100a078a123c025077e28da10ac29b076d07ce51b90d32131078e18e81e3295e0a34012858d00560efc524834f024e07cc5aa82c7034206f410a41f386de51920f1c0e9068a0e2c1c889e913ca14cc9aa89e302cb13f439340e9868a0e3421b939901d227ec1b0837b071a4e644f48165110503a621b802503e603a40f141f3804a0efc51c40e9804a03a40f98305077e26f20f9c54b068a0e340f940e98a960d141c680e903e753f44418119a5f64bd408c40e98a660d1407487a30c624c54378831d0a960d6c012838f07160efc9bf81a1130650fc32288cd1452158c236944a83a711dc2b140e9871a4e6421b8025123e24ac40280e902ca074c0f1c3bf1491074e1ad943e82cb4bd497d838d273210dc4fd854b023349d439784f702724bc2074d4fd06f20d844fd40c7871e0e2c9ba403b8e561e32012c02501d20f841238119018e0e2c01d81f1244d046601280e907ce091c139838b02320f64368922a823309cc36583d881d30e2c123838d023249b401d815f02ca0c7c0f180e882330e2c123838d03e64a3c08c827300760bcc34e86c50d724a4494985990b8e17d447381d302c24e048ef910503a241248cd42f387ae123408c41d38716091c1c681f3251e173401d815b03a6457c1e68161220907ce123803b071a0e2c0f892248233091c139802500760f5c2c3857f071a0e2c063928b03e649b4179861f235a07ac0ef8775252a04648ef9297054a0b74277847b13960e044f442f38716091c1c6803b04e6009406381f324da1acc94981df02b605848ef915f220a078c6784247804a0f6c1f684c1048e09cc01283f307b60f5c1c692390d961232123c02507da0fcc1ed827300760f5c1c681f1048e4ada139c03b02ce00940e98273004a00ec1c6838b05e64a641f9815b02c24b148b7911103d6077cad28fa70546103c8c042f3871a0e2c1ed83e7255e056c0b081df22c2442c9f38fa684e7) (ReplayFast.packedGroup 6 0x39640028e571cba1e643cb8331066e0cec37882a50592018c73887750bba017c66089cf0b2a16cc2b84063803a1cbc16e82f9136e01e46544057801a03cc00581b703b200140318ee300ae051403f8eea80af001476b8edb067a0cdc19d83fb07ea0fa40018edd1dbe463402b85b300be024c747827b1dd20be4776825105ba265a03fc0051dae018476d85290a46147429380c11dba16cc03f917f267206e4776407f800a3b5c76d83370676017c04982f91dda0b744ed4063801a03cc00581b703b200e403f814500c6017c0ed808b1e5e06ec782408b8072018c02f81db06760cdc17c800506620b240458f251df60a9416e8c9c8117177c002833b06620b2404581d5054a23ca0edcf2d1e0609a47c3405f866e0cec47b82f700bd075678182a5211626ec77a85b30125022e01c86cd1e5a3bcc0309383003a16a43cc87970f264d3c9c0923120a23c7c10b85b3011616547948a3b0c7a2902031c03903aa018c7908ef3097642da0eac0391e4a3db47a78efb235e3efc41f40638072018c7ab8ef7037746bc420939080c700e403193e5101620249c09053235e4cac7818f8703731dd41c54145801a03cc00586cd0f261e54a52407f81e6002c3c9879500fe0034079800b036e1b343c987950fbe1b342ef91ad03b21e643cb85230a3a149c3ba8613012642d400d891d099e13d40a2938702aa131a0a2c1b9028a0fd47a28f4711ba3bd20a2cf6d1ede237477d407f820a01fa079c00d01e606dc0a287970f3200749238078828b1e4c00581b70f2a051430787dc83733c9478f83f51cb9051600e80050f321e5c92385950bc207d2079c00d036e002c002879706620cdc3c9833b02b6058416381df05ee017c079809101eb1deca8840f38a4e148c27a800506760cc41638f091e220cdc19d82f71d823c6c16f84d71949024600280911db63bac1538ea081233adc15282ab1d4d022e2d786bf0cd501e6303884a80db001477682a31d71017e3ba839e801b3c4c00281b7001600340fd801d000a3b9473480391e4e1e643cb87930f2a062c0368ecb00be01e415e880b10124d3c9c09053020a46bc7af8f770122022c2ca8f510b8a0f0a048c0051dca16f42db8f3f08623dca03cce69028a3d7c1fd8f6680db062c0028ee51cd200e4793818106620cec03688f701163de42cb8f6700f20fd41fd8f3f1ebe16f42dc80f305923ddc3c48f731eea0a948d786df13a2173c31093e080f33c9c7b380051dca0cc419d80791e7e16f41648f770f120a946604079800a3b9489381551d6101b60028ee51cd200e479387931ea2018c0368091101620249a7938120a646bc7bb80791e7e16ac9d0819f09420a6c3398f670ede4cac7bc4079803a062c0028ee51e4e1e643cb83310f260cec8dc85bd058e3ac42ca872b054617ac2508f7901ea3d9a036c7930f2a041403c400d800a3b940db8f2700160cc419d81451ebe05840ad82c71d623b2c151806d240e0032036cf671d96148c293806d1ea213cc26a8cbc801b003477e419d84a2019c0ce41b780160c7c875407980f23d7c73483e51ea1056628e8527200902be77c83f91df5002e0058f7b042a07bc78e400b83723d6c0028eef0b3e3dc41f3800b1f1601be26981ca801706e47ad8f7107ce08543ca8159015e3c1c16b857900161d9c16982ed03d206da005c1b91eb601bc7c28f7107ce001477785cb042a148c29384cf09e642c40af800b007239ca0acc3e70b960014777859f0ee617e47c488e711ca4e04829941920ce3aec0ac8ed480df06e47ad8f7107ce172c10a87970a461e54293806f1e0e179c0dd891b05d6076c3b9876d1ce63e2426793f1247e237a0ddc01d0f2e1e640dc8f5b1ee201bc78390ab0bce062c1f385f1042a0c0c29187930a4e3e2c27884d31b7a36ec3c187170de21c142de8cbd1b723d2c25484ad10de0a2418a8d1080df0f9c0028eef0b3e01bc0dd8f8b27d248fc99541bb80de001477783e70b96167c10e81bb11ca0b4c829838c8017001477787990f262274450938111d6002c15d82170d3a1a7c3358f8083733dc416a8f8b0a460cdc19d852703723d2c0ea8ed509ea135c1e98f0706020b9468883f307ea3dec2048e7283ab06e416a8f8b03aa471c7bd41d59e9608542e4873b02b23aea0dcc2d5037217b42ef8f7b03aa09741ff815b1ce5097616a81b90bda177c0ea8f0704ba0efc73941d59f163dec7838523066e0cec2938ed509ea0c0426b82e51a820ee4184878283730b547c580051dde148c29383a51ef6167c0dc93e911ca4c3c0ea8ed509ea47d41e98f0683ab0b541d281b9042a0efc739825d1e0e075478e425d800a3bbc7c58f7b0b3e4fa401c825d11d50efe0af821483730b547c583a51ef6172410a83ff07f239cc7b280771f5210341688f851f023a7440981db11ca3c1c987825100ce06e21d2c7990f2e16cc85a889285ab085418182d51ef60234189839e85ab17a416a90071ce50b567b888f71daa0014777803907fe017c04891d711d6167c10e92071e0d08560028eef05aa3dec10a8e73074a481ca0e8f5a874b0b54002821503f50c268dc8eba85ab3cc40028eef042a39cc198833b1ee20e947c583091f120b243c382a50dbe33044e788f305aa0fa47838f4b1eb616cc0454309803a0e947c582151ce63dc40028eef00721e643cb85b10612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c3e9440d8e3e44b2204cb5107d311f423d8b7487cf06f484a43e589022fe2185c30b15da2bd431d8af8815f09dc057827087a71e7c0ba85450cd10f3e02f81e70bb610421e2c48510a64dea1e1c28d061e0b2a1dfc6671c910ee61af89a7267d0e9610991b2873f151408d8174871b1c7ca6595068717140423e856486cb14c427743378a620d7c32282ec866315240ec4309804e008400e43018eb61d5c02f42f98a9a4cfa176c345299d0bae2a5852f0ffe4992174c4fd0922157c16ec2bf09710b5e318881685ab13ec21c42bb8aaa1f2a11ec545270a4e2c10687c480c300e403093ff274508be117823d067d0aae2ee86eb00bd09a616f82db23a509768ac82dd226108c60048960843b027c04c8030842b1ebc28b87cf265e0302106c3552ada34dc9a8865100bd07a62f193510c4a019a0f3c6250bca017a0edc34528d10766297856083af0eac068846283ab49fc97282dd241d072e2a690c70abd0486028914f077616f43d940b38c4e02cc214401d803a04820e2c01d28bd06ee00e9054837300743c241b7803a1c120dac01d2ae906ce00e9064835b0074383419f803a524a0cec01d28e1066e00e94c283070074a604159803a41020abc01d29b1051600e81ac81eb0074a4840f3803a470a060c01d0e8502be00e93ee815300749414095803a513a049c01d28a9024600e9462811f0074443408b803a4f0a03fc01d0c9501e600e93c080e300749b4406f803a0832036c01d215501a600e890a80cf00743f8405f803a1652018c01d0061015e2aa874d0f95011603b84f8801b167c8539048801714cc2a585c6800f124429b88b28003015c903801d008a002c0348057031600342f881b7000a1e6429487970a461474293800122fe172c003805f0536019c2f585951196165c048914311ca414c83393f11d7a055c72b40678a4e14a400285230a3a45fc00387970f2613c46dd87890b7a1cac2508a310a0d017e02b80450002149c29480050a4614748bf8007036e003400580690be20cc419d805f0e5e13c46dd8cbd2b161e2202fc01d00ae011400085270a520014291851d22fe001c006806903161e643cb8eed0bd616542cb81ca800f001426784d309aa3bb40038ebc800300740db800d00ae002c034818b000a1e643cb83310a461e5419d85270b3e00042de91b90b2a0b1c2e285eb0bf213c4473938100be330c65e819f038a010464e87391d71017e00e800d0b3e06dc02b80690f2e1e640c5800b000216f42ca91b90bd6011402f806f1e420a8c755405f80da3cba000c01d001a167c0db8057008a002c034818b036617c400287990f2e0cc429187950676149c16480010b7216542e285eb0bf213c43c488e51b76371c66090530a9e071402f90671a2a134c1b282e88003001419d8331036e0b24006859f00ae011403485f100ce3ca47a98f7f0b96450c15288e711ca33049c090530f12067c83380011d9a0f14267800680cf06dc006859f008a01a4033805f0122172c8a188e511d6414c8eb906700e205547614071854a4f9476881571cdd019e002833b066206dc164800d0b3e015c03485f119821e24397806703362ec49c085a70506239c04791430305019e3ca8069198632fc657854b00c70d84a739274808b002c0348057001a06dc0028ee31e4a167c0388f4f2286239c9c090491d5e46e47b691af0072019c733400b80d2015c00681b7001601e479e9207000a3b8c022859f0f2e1e4c7a7917922860a6c03188e7269e4e0411891bb2816128439585b71ed23a3431f86451e2202547ae407980d2015c00681b7001601c403c859f00fe3c7c79a85cb2286239c47288eb2702414c8eb904920ce4f947548ec502ae397a03fc07f1e42172c2cf942122861cec72e88e51d4e055c82981e680ff167c3cb85230f2a149c845807f012650847ab808b008a167c3cb8793269e4e0411891bb2816067c250829b0e5616dc7a98e8d0c7e19147868f4d012b1b446e140938b3e1e5c29187930a4e3984737917922860a6c473934f270208c48dd940b09421cac33985b70ede39ac2788e710c8a134c6de408b91ce4fa47ac876f123501fe893816103ae3a9203cc0050a52148c28e85271dba45fca108e5703ae3b62038d20700ad01a6006805700d2481c7a785f100ce113a034c3ff07ce481c73081d71e19019e0eb8f1080af00342f881b7000a07ec29485230a3a149c02b808b0502019c0b090ed00e243c2033c00b036e003402b808b00f21aec363869d000a019c7798ed71dfe3c041e788e72702412403f4067800a019c7748ee71d1e16640ce40678b9a0aec47388e527024c3c0338e952092248c74481571d15019e2e682bb11ca414c987859f00ce06749d18f2b05ba0b6c0348f831d9e23dc7aa40798da215d402582810d8e14a428e807900e205840ac90f108cd01e600e833b0a3a148c36885750096056c05785cd0d8e01e42cc869d000a0cc429385f511ce239404b816127024c3c0ac810d02ea032c0188589112613cc2b480a92092248c74f408b836e001400685f103ed01fe0b08ea280f33da41fc8f6080af0254005400d801a03cc0f8805680c73c941528f6c80bf3d5c1528f2080af003400580f3036e015c7338e5d0d9a00143cb8331066e1e4c19d81d900be39bc07a91ad058e17742ef91b905f212240da405f803a) (ReplayFast.packedGroup 6 0x49c339880529010a76298802300c6292a0b7c54d0ac6235c40288cd10920c841a089d5287e26da014c02300c60d6400d8355031a06241b9816f0cba092c05d816b00520a744d2899b133e1b3c4ca429d853a0b6c50084770d6500b623b802c85b7153435983b906821c1a14ec9c914221bf4564416f8036163c2c485810b261b840b789a51592516455e416f8046018c36381d5054604a40938a5102de03746a241d58d8e02ec0b580290d6605be4cf89a9132a153429881178682078a014c30f0ce5006e01183550f26160400d818d031e0cfc2a2836f06e2557c031816f27164e1432e82310d8e07548088571077600a4151816102c6055487e861d091e0b6c86180ef1fc900a61188a510d8e0dc4aaf8359031602eca97821905ee493c0148117132a1534016c341109100a61b8802d0b2600a43e487c70dba501c14e852a85ef056c0ae924683ab06340c7833f06e2163c2c0859305ee1ca409481d507a50bde09383190ce50866359899a82df008c1aa8063031a1e4c0c7833f06e20dbc3eb87d502de075605d86b5158105be0118063031a0d54aaf818904960a8c318816102c6049c87e85f10916281437d8321111220040b790970d5216620b7c58f0b1216042c986c721f22af2031c355031a062433380d30495008e046801b0052075406a816f0a3a018c14282ff0d9a1f6c3eb865b06b205ac0b885890316008c1b983130dfe43f410c815b01420bdc17e8893239212a439785470652220ca728a0486534bd43dc8a8a80c7006c01481d50a3a0d6406a816b02e205bc05d836d06e20a041948a050316062437f850f094e021c1bd81fb111217c41db8063100218c453b86c90d51143e50284a706f6222440e80fd0d9229ba244c34307710ede3d887b30ef61f92031c98d139228441188ac9076e279c1a083050ef6154c031946105ca19aa10cc5810b261ca41ab87b283ab1b0c2c0859306ae0a8c094812703aa0864a6f87db0e51086653781d50546049c094815502c6043c28e835903160624244850f0432260450589b9142a1534512852f068e0a242408791086a156c2b182e505be233480685c122f5143e1b887bf050a097210cc359094e0dec4428883043215341ac81e314ed086643692f525f6129c0c5850f0a5e261c55489c3287e4bc41719423055a215c17282192019122628e83590e46129c1bd888b1102122469789df0e83120439ec54d0e7714bc2b1448989120232391c35913b20db41b786e083ab0a8c093812902c605841ab86c30a821ebc17f81d5011916a62a6930283ab00242c085930e5214741ac818b09120a1487e826306e218743b8916b0b52075439d83050e46275239dca0b0a0627f2391c4a706f650fc44145a993b227e44bf89df0b520d0c297953a85b7062c80f9003201e3e44810902b05b60fd44ed46c38e02023415181630252049c87e83570a8a163c2c085930d864e143d9877b0e511c1e4e48477137d1c162a6903e8e03058415146ff831e06249d646fd8682320a37dc9f1060a273a375c36106ba26ca374ca15133619ec51241038902040a370c99b12922854a2c8a248d9f0d041b246c9890229da35ac6b512da1b1e23b848114bd1ad64b689ad0d670be406e93268d6314cc17646a589fa08a2339c18f03120d3416344cd862e1332335c18b031245ec41b91da8c97055427b43e7861a0f9a2e4c18f031217222bac31f0ae917e647a86808beb0c142f3c34529061e822f1c18b031e0dbcab345e18a664c522efd3fd29e24c6a2cac5330ac1129e1a0834312f50f762a587ba811b0234194c31f14f90a7627b849e81cb14cc6f5408d8316008c0c781890052491c046816102b602841ee8595094e0bf4a2082f706560dbc07282c712da12a41a189ad15b6273c101832901ba416414e90808b2b25b40ad80870b12062c2c98a3f13e209743b28ac108fa1534a1d80dd0b2a26b22e0c21900e50f760468a18854715141ee408daa7e02343bd87750c3a18649238087031606240b0815b059a0bf412e82a3136e27644bf89450b52279c1a385c10faa27e41b0854b06f6078c444852d103a03f41ab94b68b8325fc2c78581031219ac2e0925f231e0a9490e408daa7e1874923816102b60232151c18b05fa09744f5406ba446062c0c4915b23aa464487f806b05b60a8c020887b219249ac3b89268811b062c04687712446456c92d91d524d643fc26b93b0811b062416687870312023400789bb214246422e6c34b074109762e6826904ba451a134c2e504d247122e6d22104d245622e5c48329311726163812f0e45171e3dd86a10ac517064fb863d13d516ae56c89cf0dee2a822d4c9db08fa279a2d3c66706aa540a2cfc305064116664b380dd135116561b893ca862b0c5496d45758c3254fa2b8c58f0b02503c43883550cd915a605092f6899b053c26645378e224c1a291c5552ab90e4613f83908a3b1e4c1ab932e85ef16240c58593031e0bdc17e836f0ec512263c9835709124cba284c2a30f4e412227cca41148a27f49a38a3289df2b6456d8d4b13591356441850b2291134e3f29350898315342a98e168977428c19044a98e5e062c0c7931d029e264c8868f9f12f112261b6828485cf0c14173447b8c9211ec3e885170a424d44197862e88f70cac19a93510a3618ba044c0f50111113e3ad82ba8863)) (q (ReplayFast.packedGroup 6 0x220c97a83610a9614cc2e386b083db18c42f141e9a68a178a017c63b005d079e2db86270081003e0078570836f003c0db41d5801e1662044c00f01110716007821c8373003c0f341b5801e0c020d9c00f079d06b600781e8833f003c106419d801e08f20c7c00f03d9063600781c48317003c0dc4189801e06d20bfc00f036505be00781ac82db003c0cf4145801e067207ac00f0289030600780f48153003c3354095801e0302049c00f015102460078094811f003c049408d801e0242045c00f011d01fe007808a80f3003c03f4071801e01e2035c00f00e101a600788ca80cf003c034405f801e019a020c00f00bd00c60078030803713b429294ec801f003c2c9818902da006c035815d02c60c643a1830724d243fc8c8915b24b612bc02086fc80d7062c0c4800f03ea05840ad801b02da01ac007808d031606240fa81610ce6006c0bf89ce82db003c0c581892a9a54fa00dc00f011a0d4c007808d031a063c00d932f06521e54875816d0fc5006e0078189031a023412180bb2a06062c1ac816f02ce0c7c0fc86bf0fca1f9c1b8801b0b4e1ad44b0416f8c62003c2c48581031606240fb81f50d7e056c630877505fa09744f38945003605ba0bfc00f0312488c45d90fe82ef14c40b9c3412a7505be4ec86b113ed05b60078574820714c42ad4063a72e166c96b83f71fc900be29c82ec801f003c140802f0e862a12017c02f129200bc50a8063001e09f44c0854d014d00be031800f049a040c3ca83710f0a29dc0b6893d0c7a00ba0b6c48109b9040e1a2853306be040c4ba8ad50a9a078a081c34506f6220c97a853305da37ac2d0817f0a9654ec3dd95450c421a842e786df12760f42031c231031e16243a187e30f2a16042c9800f06e205644b0820113922b1450883450fce163c55e81730f0a05b4a6a853713ce0c141ad83a3209e2a54378930702de2ab2017c94906be1d92007c7430f32003c3f18231005e018c081897313622b84a3a8ad282071bac29983450d6237ac1bd86f111064bd4545854b2a8a54ec3dd872f0d421e1c5674063801e1e643a187e3046200bc375830303de0c84441888525ea4c14031922d0bc21bc4081831f15b5040e1a285330a965514a9d87bb0e5e1a843c18ace805f1e640078a25005e28544a4899b06d214cc081406393622b842f78ad2805f1d0c510400f8f321e043a1858f0b02003c18f8d950fce19a4118876b01761ad2007c7810f2a1e141ac85930b02163c2c4802f001e1e643a1818b00c61efc12881d512c2269450889e713920374182906d02ee427a0eac1d504310946093867283ab094426e86c912a9018e3c087950f0a0d643cc87430462018c87e81d501a637b43b5863104321ac4128ca15129200fc4cd42198a9a25cc51089b113a607c606e8c8c83ab163c2c086690ed602ec35a861d0ab2075426e89730d6626c20eac2191291018e3cc82310f02062c0c481f10142056c0b0879f091e1564001927d222e48f428492d6801f1e0400787850b1e16243cc83530e461a4c3a187e300023e1437483530e461bac3f182310b1e16242c08593005e0c4c05082510c3a43f2007c78106a61c8c16987990e8616042c983592abe1f8c031823104a2003c0ea8129024e1caa0eac79f03aa25cc4b389510c761d92007c31306a61c8c3f1823105a6018c0c781892b2e0b24007879f091e15640ea95a71285003e0c584cd062605543bc82fd001e1cbc27c41d58b1e160433481d50ed509462c7858906a61c8c34982db04a225b42d583e10a7e04a40ea817484a316042c987250316484c86892ef04a213bc4a047238f2a0dbc997406380c61c8c3ca87848f330a0c3c0478586a64cba3c0ca050e86264453789550a9a0ee44d04779831606240b0816303f51dc62a683b88e934bd497d85530e9205e2053c481014d1db6299892924c90b6e1a782da8ed706340c4835304951d9635889608ec74bec97a95090e9348bca11474380362552383c1a529891bfe2a087b28db31b6431286da809307f402481f6857b0a4c49240c381860af237ec10122451bee3a4829505f51b86309947e8dbb1554249876b039d1b363c3800f0f191b1e38882548d8709fc99645e386ae546226ac35f29ca135490b45cb8d721f8a0afc4f702be10521bac5550bc506de3ec946f062e1d3c3418687036e1e1a188c34106e906b618881ac89db14ec2e5422f800a08ba0ebc54303ad0c1e2d8830687df0fbc27645e3829e55622e0c6150b8114de3a785e288f71f5c23d42ab831e0aaa218c53d0a6d0c261b8843080330064184425b86a2096a226c5412b39055e19a81568167113405946a98ca65222110c347044119ae3c990368b93133c8ca42ef831e0bba1bac35b06e906b61b681ac87670d7489042cf87660b3a0a2c3110289170618c8e26867b0c743db4157867a055a2ccc55504660e9418045718aaa0c043e7451d8e224ea2287c129054513663ea940e89531f5c17f44a78e220d5c094881728ee132477082a287a7082cab943b789b215821c8c4770ab50ca63c9956885ef0dc419f42db8632172214ed2fd25e105de190888325f612ec0bb854d05ca279a0b7c35f261a4c82031c6e106ce266a014c3550721006e00d851c8047152c8d4401b86b200a41b68a6f140a008c031818906aa0e44363801b0a9a0a742b1816f11ae) (q (ReplayFast.packedGroup 6 0x12643d284f5093a143a0cec3570faa015c0bf808b0c4a06720dcc387070a15543eb86490caa4e2c0da82bb0bca06e444986e520710e161c280550a9a0e0a1c2c38706ae12a4330864f070a003e0da800f05760dc42f28694870f4e141c2c7d514fd0e0e1c1855d09160e8c79b82618ac601e4467409186ae0a8c1cf8125006101561ab812100aa0eac2008091270a1f5413085550792063c212844b073e00c20c7c5450f26119c295849b01a1024602a81210892063c3ea87a504c215541e38090831f453c15181210c9e112402a83a90a8a4e2c0c783850aaa0f1c8258040870b0154201826102c61e2a0d9c357036609843ea938b270a0e140908451276a05fc302874b0f16059c20b438587060e1494c41b383660e1c02ac35700aa4ed420682a2870f0fdc1ab8387095206cc1c183850a124a2a1fbc357070e12a40d9848c870f06cc0908383070a121c94585090fae4a620d9c5350aaa0e1c09083f70faa55dc9c5938500ae1c3c31281b30d5e122a1fbc385070614d41c381211e66157450d854d06be0fdc09c84f7014215141ab81ad082a104c16a848b08f606d229ac555093605242794387870e1d3428784f6870f15541c4850f09e613dc29283868a1f053406884e782aa0a8a1c3c7930aaa151429584990eb6139c048838708d6114c20a816b05aa05a418c872888d70a8c09387290cc216f447e438981320344380438788260ea4394812727a1034606580d1006106b63de81ac85ab16c42d785e2857f076c53f82bf150e0d5c40b863109b21b1c56b84a714c2153416a42bf94fe076c15f8a8685ab0e0c1c3853108ea0b54a2442bf8a9604a425382a312ae293405d8383070e14c423b843b09f6158a0edc54d0f1e14cc1c3838910fa220c0ed8a0684c32adc27e8aa28037120c00d41d984c229c40ec857f140d015602a91b92476178a0ecca0714e209843c881d906c211ac15f850f0252298a15fc95d15220afc2988a5507c226241a1837b111622042b285fd08da11f4559801b1469143e5438a63086229fa270c47d145511ae2a587910b3510e63ed808b0ea252b2206d14f0bc509861308a7e877b1e4c36e850e864b1514206426183b2098454384e114e10afe1c483870a9a417a130c261077a1f543ed82bf14c22b5c19284a715550c96565835f0a9a14bc2c0832503c625da1dec26106ae0e0c1c493852716503c37883bd15962984555852f0cb612d456b8239119e2b2c2fe8976877b4e2c3788357281e09841c18389140e0ef45578a9114aa14bc25a908d116e11e44c443bda7161c0c9c285b706ae503c2cc874d00ae453c0dc864b05450afe3ea8a2684c3153c1ab8383070e09843ea8acb15ae14c423a82bf1556205c31883bd08710afe298838307120e1c1de84390c62178c37884b5057e15921dec8a908d509862a7842b06ae15149c2938b281e18c437882610a6a0ef42cc8aaf0a9a164a1dec42b0a6a0e0c1c4838715962aac56b84b508ea0ef445a45998e0616dc1c1838500ae06e4946454f88560e0c1c4838725b21b1c12a808b0fb618c409085350de2166425a88b5115610e42a78aaf09fe2b2a2ccca9109fe2aaa2a7c46d08de29a427f93b9148d13fe343805689c3153427041d994e2076452681d912ae15242a784770a6213fc094812107060e241c3855f1e76416a27fc53107060e1c27f82a28a9f2a1c2cc8a710a92153a2ccc5330a72296229ac55d152e14d452c455d8a5e14c4529454f8f1e16020ecc1d914e2152454384e1870e0e243c7853310d6233c2ca41d983b229c226fc317098706f43a441d983b2252c2618a0d094e286a261c52f0986289c50d84df081e285a26fc549090215742a788cc898714bc2a4835707060e242548a17090215744678239096a1bc49c587d5143507662a484df09c2169c261854906ae0e0c1c48a9d15ae14bc0ec8599119e1f5411c84f92715169e2a4879109862a742cdc52f0b01130e1ab83830712130ca6f87db0de22a8c29783d50ac113862538a7e89bf15241ab854307120e1426f8129094e05d405d896f090218242b28303119a234445c881d09c2200c07e44df86be166c2a483830712137c4bb896f12b21f5429781d92716233c378928089bf15241c48385070e12043048565119a235c45c880509be13841bd813905be0c941a0887d0a5e2a8c4f08aab079a27122cdc54907120e1c3c88a7f094e298c297905e8b332b742548ad08b270e0c1c483871e92417a2c7c48114f116263f1800882430d5c2a281210546015481983bb0b72178a2c0c389070e417a27fc0bb09fe10ea284c9570a1229e22bac1392a41153e1c483870f22153c43e406b80d600c41d884c48ae31c7c418453789ae508a284c47f145513e637884b489df0a34187931c89db1bc43d18631279111e640285b487ef0e241c38515107a05e21ecc34527ad0f3e26b93468747293453c847912ad0da640281da860f037463840458bd20112180c283034a183c0ff42db8de2562216cd3050bc108b611680d485a708045c642c984160cb414982450d86013c018425d851a0f62128c27f011e219a11ec65d0fae4e1203cc387071221aa00dc3a70a7604a49aa801b05b2125c24a8079019607143008418846309f488f421d8a9a158a10cc35d1091083629885d283f30d0ca9d41f586664cc20f7c88b1102) (ReplayFast.packedGroup 6 0x383a0bbcbe702ee2ed2171c34106c20dec44192f528464beca84888510da0b8c37c81950621008e0118e0685f70db418b862d05f50b5e0678030804738247058b7107a20b5c0118d730902163c25385f10b3214bc6fd45f1982638941a186b48b1f12042c785990b6f14c46e645998a9a0d7c1ab81f92a7610d42b18341119a235c5da92fb100a049c389817906420f0c16f8bc28b1f304c1128de685c74bd498d85cf0e6604ec1718577022617622c0c639032a088a171c34725ea4c6c2e792fb0e665414171813b055a08ee0c981950d25008e01182d707a21e4c5b883bf047638f46f1820d119a4bd4a118581122e08fc37545818eca362a11dc3d100460efc6b9858f047614c46f2423b96e20f4416b8023077e35cc7fd858f0fca4e141af854d0f26158c2c088cd11ae049c48b92fb100a0a8c3b38179064208ec93582df1a55163e5b883d1047e16042988cc906821aba2c0cb7106be15340f1834119a90bee04882fb019e0a4c01845098e6604ec349444582c61e220f4c5f10ef607a211fc545024e1c4c18e95a3047e0a8a011c2d707a22dc42c085f3050a1dc42c08545090214242cc80230fca4e2c9c2924f0b6e111422c82a30252049c39485572095008e2a6848106ae163c01184a70a5e0d0c1dc8c788be738245b883d11ff60b5c2c085090b3237b43918c6c8a131604298858f0a1116666f3947518bd163e2a6858f03c6158c1a088cd11ae4bec402832106060be46458c2b2a0a049c1ed828d18790b5e5b88ffb05ad041e2f9810685af0f4416b85991c16041e1b883570f264bac3ea851127164e14381870f05ea05b40ac872d020e0a64a9682a28a230d5c3ea938b2a4e05fc38185108b5306f49d9459996e20b5c6b98bf50b320d0c2d44771981e32143b5c3430ee11d0e6a280fb01ba0d0c5d342d787a20b5c2a28e0b0be71f5469b819f2ada14460b6874b2b410b5e6b982d716e216642a685111a8a4c0c6e6852f06820f846f68ce08a2314c4284cd4501ba321a16bc3d116e21f54846859901d6469a011cc130a122e9c297802305ae3002193cc1106861d0a091c497024508961a184810a6202f431f83272892144421f88af100a219411243278686233c46b885f100a0896112832729c916066c58d910902312c2c080230a5e18c46bf93850be6178a112c0bd0c7e08923b2cde30d9e33b23a1c3651bc91c96331865100811c8e7078cd50a961c061a0837e8dfb50cc34583710c321f6467a87cd0e8a024a375ce3d1c7634fa374c1bf012e5582364c619063e550a35fc0930da9074e17c92fb119a153429881d28d6b14bc07d43d19c1a381c29986b5049a2dc46b983450d9215341af81e30d7e1ba45fa8e0f14ce0f42374c3d30d5d1b266b98b710d920d7c1a286b101ca18c437886af09ba11b423e8dad279237ec37b8cd51c160c74372c7d929a11b76049807b0d851b266b98b710d7f3fec26e46b58d6a381a2c7c3610b1d1ad66b98b71068a0d7c1bd888325f60be463646af86ca373234cd14511c11a5642c85ae8d27169c2d744438d160dc413f820b00f6110a339c5330ac64d34462466b90664992323c2832ac5190642a85b0859b06840fd877b059918ce2a6880705f1154e2a9835f005e14e41a282ed1bd60dec320863311064bd493a931b0b9e1b7c313c681105e16c2307c79720d51806105827d1c9117be47885b0801f003c32345e9801e1fba2ecc00f0ff5171e00787e88023003c00845b1801e21fa2d7c00f114916ae00790be8aef003c2bb45a7801e1fda2d2c00f0fd5166e1a280dd262d166606e8c6c8b27197c069869884434c143c7822120e90f4e13f83d28b1f0d7464545819b22312c2ec8d8a8abb186483b454f88ee373229ac349074114266098ba70baa303a1e8c00f0a660d7ca5782ed1bd6220c2d0863525ea551498d86df0b9e0f42276c4ed0f4113861a2877088a353fc01842c981260b22225c31d26010dfe1b0837f24c11126047827688271bdc072440d86d61e4497d92f505c601ca14fc28d061a0a7a1dfc20b04fa0efa0f7c00f0aa60dac1a0837b11064bd43dd87b90b9e039435881ef0de61bd446d4123824653b21fbc1ef295d04fe2a9879106be0d04144930b27ae518433b8883027e4bec03993fd0156038c40d82088753126402043a38e260d441e143878a7a019c3d543858e9e4ba428f838522961cb4343868300fe54940204385852a4f1a1c1d4a9271a1c4c18e807f0ea21e1a10ac79320224e341a887130a32145c32a8649042a025419986ef0f961a1c03f42bf863a1c6430c878c84c31d443a3804083b71bc41e141d98a7a1ebc3d5832d0cc2193c06080890b4a05b20dcc49929a502a63ca87d1065602a4295862726a106ce341847a80f3198c3d9400f801e29c202ac09d104e025c018400f83b20afc02a82bf001e14bc531400f801e255c0d9854b0f2201e446784e1043906ce53f81db001e255c54381b9078e06cc045858e83730afc007895703b62a1c130858f0371098620786170872048428241b98a96158c5038119119906ce2a5879104c1003e54681d903b60afc543800f036506763ea8057270a17940ce400f801e015653484fd14c5003e02a83570a8a15541c381b9078e153400787d70c9201fc9c5805f0932412c27a80b309cd003e2aa83830cc2193c020800f036a)))) (q (q (ReplayFast.packedGroup 6 0x9b46ca812502361f8c018842504fa00048b187870f1646e48c6846284fb034c2a1835304fa00148b1933a855700b45bb427d901603aa136c3d301d508be7de8b49172e14cc60640b58f3e05546f680d7005a0d4c6ca83e102c213dc075820b101e00140d2827d1c92194c130822f016a09b4315422f8c6209f40d2854d03fa0aac1178359170252ec297891f169255e45cb480f81a60d4c405c20b04fa090a404c7131061201e246880388c650ac23347fd890211dc6e8442780fa13da167c353276a0b3a15ac00505690fbe05c93a7084e09821f5d39b07de0fac94547fb88fa36da3fbc7470ede1daa3f8c4771bad1fbe2b2882101f91fae32f848c8fbb11b420c47ab9fca430c07790288f0b4f34354478180de46223bac47d08ee368a285c5e30cc61944130850b00811dae39285e28ddf1eac6b8450b89321bba013c027093644d2016c50b005a35f2357c4810d6500b60168ded0a161abc11f8dd71c461ca623b84dc8d5f3884285c02d1bda142c29985310d5e0c946ea46af805a37b43f6850b805a37b4357850b0e524bec17c8c468e5323341068d628d5f00b46f684cf0d5e08fc2188729041a1f741a28dd48e53133c46688cf11ae4bec97a9305100a0be49fe931b01b61dac63a46af8a1600b46f687850cd723342e9d2fb05f231ca285c02d086344ac0d0c20b04fa4c940d094310f01068618c827d0342025c9bb402d8ba600b429985310a160f840948df9086237da285c52f0a66142c36e8e351b1233ac1a083b9077e3202016c5d30cd60f846be854d06be375c0168cde8cd7174c6be85d31c4215343358729186203741dc8d45068a1204357472986be15341a083b903c6320464a84370e523262335c35f0a9a174c33583d3077e1dd43f4ccf90f9233f23bac35f0a9a0d040f18e2f1c9e1ca61b492648cd7174c7108cdf06be15341a081e30cd50da61b4892a8cd738146eb8e1d08ee10dc2b182471c45174e2e9866b0a621ca41f08dd28e5319ac29785d31c011b3e298852f1bb919ae2e9866b0e520f8466d86cf1ba51ca62e9866b099e1ca43f4854b19b607c463947298f0a233446788d725f64bd4982880505f24ff498d80db0ed61dd470f872918e51dd666d859f1a61174e3ba83e1025210c42e985330fbf14c46ea4599829a16622e9c77507c24ea4378866b099e1f7c2e9834128f61faa3bac7750a5a14cc29787ed0f3e05543f783bf1c051fbe0698e03086e423433388310d2e1c0c387876f0d524e9c27b80412852119a3f6c5310ef314bc6e547758cd61dd43bc87e9849a0f4c1df83610a961fa466e81171c351fa61b0854b068a078c66c8a7503dd1de61b0854b0fd21fb41a087788fdb0ee40f18c75086e31c23f4cd4b18521f1463547758fd21dd42e947718902332a2e9c20b099e331423b85d31a8a1dc446688d701ae337497d92f5100a4bc4a1181390e5e4e9c1909505194252cc17d4775899e0d043ba87eb86c2152c0f187eb086e0d946e847eb86c2152c0f1820b1baa386c2e9827f119a235c2e192fb25ea20141b692f128460de416f8d328fd3133c3ef47758a960d041dc877108ee1dd23efc54b0fba0d041a287799852337421b87788fbb0d842a583b903c6316c6388477086e1dc463a47c9868a078a3e2c6f728f51ede2978d708cd719ac6bc47b182aa1ea60ba82d781920b5a394c35304160db430787a90fca4e2c9c286630e511ea632e80290bc616fc39447998cba1b0a335c66b07c204a49d484310de21bac834854b0ac632cc3cc8d7a8cd71ec43d4866b196635c43d8836b045204e4a2691fb27b2037406c80db01ae0bac39793a70b9e1bac6b18a031af6311c21b81210416122c6bb929b0cee0e641cb83951aaa39143d3816b0192444c17d81111a02169c39985ae8f6314cc29794dd1b0e10dc1df8d8328ea31223d4c7a90cd732cc2a58d710cd635dc24085d50ac6311c46783bf260a1eae9328d7a8cd70f4c2078c471af619ac99f47a999660dac2a586eb1ae2158c2728503119a233c33a8d5525f64bd498282f927fa5424a119265188e035c09c872f1af6082c72293a70f4e05ac06480cf0062126c086833326dd1e9e05c80908f33233c1a491ee8dbb14bc36e479785260ca23c2c20d1ba51e0606480308ef351d41dc834119b11046a5c84108eeb0dac07281ef0dee293a3b8c54d2a2e158c6a288cd119e235c06d9305100a1dae97a942325f64bc42f0957907b21b7c2d0950500211d966b68d6524ca32c23a1c707011d1cb69c585e30cba1f92391c3452a751be6105827f04851bae23b8d628dbb14c46f046b588ee374a357ccf9086e33f231cc3050dee179a2f9c4930a7648422f8c27f041615541b8868b06121d5c3ad86dc8b6f1a2c4164599829200c22c7c06f067d06763a6819d09ed03de17c80dd01ed041e2a281068b07023c14080f28a9f0d54a0740238046381a128c7db0cba102c69b870304a111ee345847b26ba145ca13874b0e8a17c403f952489f734dc04a43278a62140c1ca855f02ef13ec21e402382ee008c1e8840f1c1505de6b98023064e160c1e88b710b6e153c0fc817717ba30422c1c02307a210dc70543279ae6008c2c78b710b320c9c1e887db0116095438785830d12383c2f8c0952b4116662cc84770be116662cc85f197ce1dac62f45998a621d0a2c7c3d1047a) (q (ReplayFast.packedGroup 6 0x16fc034832904ce082c46184f3082a11ac3ba8487248a0b12159c2a3047a1554a0f80eb04160efc194848b0ffa490c12c8d4725da1f4a00fc0ab0a8a095c0a681270002155400f84f5274e13dc24c83cb00ee1c940c68169270a083c15987c30c5d007e2a28257029a007c89581270aaa0d4c3ab875b035a1c940c69385041e1efc31782b30a4a05a427981c522d108d611a800284cf06d416a81fa816b19443fa85e2815700042aa8353015614fc09983e1039e04a49d48035075a05d40648599240a472489d83c904ad02ae0008353016a02ac2f88ca70cd604262a686b50ac502ae05a80ab0002150c069879f07a6197c0aa8127024a046c0b0826d0f02042413382fb07ae0bac68f42fb8aaa0bec07884670d7614946a384f307920b1217dc55509061ae46a382c485d7140c71884e118f9099e1e98d790642174c4414109816a0004136879f024a034c08d878102c2049c0aa8d950cbe150c2aa88ed04ce0424236847d08ce0b1429294028213034c08487ab0d7a3ff2084c0d30aaa50bc3e840b580021f9c47685550f2a0d4c175848b016a082c1b8934b0d1a1a3c19f87cf036a0bec0848bc50042126c27988930e0e1854050954885f700043f382eb086202d66538d79016a1534335856285d715541a9854301a61e7c6f6812502360554175837126961a3430087cf0cca06d2175c8ed0aaa1e54075878105d60cd417d87c71c8a4e9c40342fb8d520aec22781b50eae194c0d2824a85d71f3c3e892ed2111099e8b5941f01d6488c13387d0833312040cc40ab80020d4c17585f105f6329c33580aa85f70bac069879f04da05841418fb285d700043f382eb05f502d6240847701690bee3fe856c85d71554069879f02c240ac7f880ef218a496c12c934b01d502d66f884e118c502ae2a68560805b120423b8d68800300b400080b516da14c45a680ab173208fc21b8b27172a0d04155c47501f504fe2988b68816b02ac1558437005a00042a58b61027e00b427180ab055610dc1bc823f06c2152c1a98217119a4bd43dd82eb049a082c05a814f062e4e64266836d05f64e9c2f686fb019202e4392825f04910de62a287510fee067a09fd44916e902d605a8b1b165e0c1409f40b59a5e02d459042eb96ea19ec58240b586820eda055c001005a02ac1bc82eb16da2d7c23780b5164e2e6c5c285030a9a1db2175c37901560aac01680010b3a02d498c82eb16d62c945ae846f02e50bae1758423a732481c26642eb85d60df423283450a961adc1db856308de2d4c9328b16876f0d84466888d11ad0bae1a283610a9650f41db842316620bac589459d8a960de4055802d00024c645a58b3d162a2cfc1a4846f0ac6233c98283ab0b274f543d0437981560aac01680012632519c1bc8b4d17362e145af83450a061c9a211d50511990de60168001055602aca3382cf090e0de4127cb8316d62d741ca8503049d0de6155802d000202aca3383790afe108c1be44659662140c595442396a211bc26e437d96c6140c5a74379815600041559467005a4c645a18b3d167e0dac281846f0396513409c872f024e0c7427b80c502d201dc12b424f88de4a6a055c0ab005a2dea055c2ab005a000410b859316f24c645a0859d06c202ac18b8e37084502ae5a0859d26320df41a283610a96119459786b705be1ccc39b85e12af20de498585a11106188497d840d27fa061412780ab0c81167639787552a8a24dc402837d164a167c59c437d86fa55122c9c2ab005a138c2c98e4504ae031409c846516f1164e3979545126e2014a578b7889d307140b444e3805a2d02232c3610a960d14a849461106a0c0c98285e10de2108e3c487870c2e1f8a1d5cb431696499458a4035806a073a12bc353024e44ac3d440c58a3244ca05ac1cf026600d690193a88003034c3cf80b5000220c401a80c5086e1c0c38783bf0d2e049408d86a90f020f2c02040c5806a20c4333908d0f3e034c1a987e5018a481c9dd86d10d96365490440c5806a42343f288310cce034c2a183c9078e120c2338465084a108c1d58069006205249d34035906242343cf80350fca1dbc32540359062199c3cf80d3006a46e49de88fd0a42167201ac6670f3e034c2a184830b26119c292859c800302d43cf80d30a8610ac0168353042e36541f0812502c2055408d878100020f2c1e48035018a1f8c32f8257274e11a423393b50d96111212bc7e30a8613a427187470f0a2042062c217005a10ac0698d9507c21e7c0b08155000202d4092811b0f02020c1e480350796150c062822fa74e1e1c8dc84630fd611a2062c4e909c61d1c3c280410c261e34052c5bf03f500d63f08fbd045e3fc48ba902b006a4f74052880d0189000606980b50f3e049408d878102aa05846ca8ded06a613dc04285eb0c564e643a392ed0ca6202c000825706e6203c22e87e310230c04020425786a6095c996480f8bd61d1c3298ded0f3e4bb40b08d9501a60d4c1b9845d0082184c180939d0f19202e3cf815509ee4e649768161037e202c30e87e30906105a329c6650ca60102405d3990bd60d4c1b9845d2b2e187403484148f031e04018462b8f3e055408d8161024a02d431594ff006206fc042462b805a37b45a483e117022e5c5918b0d288e499213ec5330a5e2e0a05ac0b5077e03aa05ac79f01a6150c05a807d0556) (ReplayFast.packedGroup 6 0x12ac256816122290bbe9508161095e441a077c8ff1f6e0bbc255909d01de4072177d01701de424a175c8c321ca13da0afc3c702be1e2a01dd0df00750b962df826085ab09843c54249849216ec12142cf8a4e555c19f40b980620b5c05c42cd8a6614c463342c5890211dc63142bb84c22f1422e42b38c320c7c32342b187fe0fcc7e2426785f23132131c4750ba9095e23e8d54849f12046bb42338aaa4d72117c31b0ab9020624984f101024812022c0450f1108ae2a0818c83ab05b40ea41c3892615543a685230fb2070c15d41e781ba311a0f0c4f5038713c40a68fa88357149417040cd87d212046d840a588ee37da03cc4770c6501861aa870f00f101161aa86050ef61c943d94035a65a098c194401f8f020334018400186a600043ca8555003e0184249853f02660f840e781290a5600d41c98175083602ec0648599240a13cc02283c9080202cc0b48257060602940d5853116c106ae0d7854d03562d020d7cb7508ea2d820d5c563119e235c454880508764f5c1a08b1881cf0d0410c40bf8632517205ac5670ac50186030801f16ed02ae3ca820b05ed018e1a9803105ae018a054c35305ae01bc031c12502e901860008063029e13340e1806080c700043a6855506a602ac2f887d901d613fc02b82790d060cd405f80b500c602a43cf8486817f1f643a68e450c2e01840ae878a80c7000405587d904f20cd402b868309fe0d4c2f880eb047a1d3400f8555016a13dc27a806100ee126400a90b50c161e2c3c183030de2365413e8b41076a093c03185e7165502d61a9814d02920b5c7d490792aee02e404980410b3206bc12540ab80021d3405a80ab091a122c722879f02aa018205ac74d0aaa52a4093912b1bda112c18e80e7029a056c12b82d70a32146c27880bf078e010410780b5033608ca05ac0eb016a02e4a8a8598817f039c16780be81cf0c74093874d09ee390403040bfa25605340ad825705ae06ac05f40ab80021d340558e4500c2052416b85550f2a0d4c0aa815b02ba1e7c0ba851909e2039c1058371067e04268ec92da81cf4d0c05ac911080651aa055c0010e9a15543ca80ab0a86034c3cf8155274e200a055c00106a602d41da80bf015605340a487b08157007c20480010e9a067427b824f240e02ac969917123fe0b9459740bf8e9a155428c851b02e20314278814d029216647d4806f105a52c205ac74d0aaa0d4c00b8015024a033c048806102ea057428c84f111264d042c285790e561e22055c55904fa0df42a68563119e235c9828805075655e41ec863b1a5e0c1459040a58c360a0c36d87bd0dad009e247855925a9007e0008353003e009c29f81330a4604a42cc80c902e901a62a68d3c804f007c0008027046a0672013c001003e1d342aa835300d2009c0a6814902aa0b5c0ba851902ba056c2789207238e224c3c587890b0a15e4166872a804f007c000874d09ee018403b802700fb0c7c0b440278002007c3a684f700c201f41e5807700b600542aa84f5093201a490393a7018a133c05481270f2a1ed410b816302d6200c3ba83b50f561f6405291ad015602d407881e50006009c41f940a816b4a848f08fc511ba49ba013c0ab261e243c39f82f1004e0b7c49091368157409c7f180ef218102960b18445014a1caa054c74d018a121c24680d31b2a1f641174069803e00043a685550f2a0d4c7228061029e052416b81550f3e05d40ae815b0a3213c4034891108061e242de946b04160dc4119819b05de0cfa034c001003e1d34722806102920b5c1a9815502ea05742aa851909e201a40ad934280d3417420391e480c31d342aa879506a6031427a93a704ae126424d82d702ea0494018806f0172507c07587d3067e09bc26685fa804f3eec0779018803f00042aa879506a602ac2a2823d046a007c902849302660f840e7812927520dd43ab875b035a14ac2798035080a46dc20082a303ce02a41e48169017603243df87fd0062039c07f936f1186009c03081e1017d01861eb8401080a018418380b501b201a205acfdd1fc21a7c7ef40698006060402e94eb0bd1018681e90731f2a42f435982b0804f43dc18390ba803f02ac00f80b5046a00042a285550f2a018403480d3004e0b5c11584f71c8a01dc68f810902d605a2084c3030642222c44087ed021108ae3ca85550a8a02d406480d3085214ac24c8027047a1ff424583530ebe1d6c0d681b5178a1c9402f82d50f7e08ac194820b01d602fe8748307210d01a605a82350aaa0d4c151839f024a058c0b0806909ea4e9c27b8499017e099c03787a684cf0f2c04187250082178c16a80a4817f507c07587d30d1e0964392932c80d30a8c0b08163024a0d4c1cf80b5046a15142aa875f0eae1d6c0da8bc50e4a017c16a85e30f7e16fc034832904ce01bc04184f3082a0bac3ba8d1f090e0fac9ad80031f76406405f927a846b05340a482d709cd0186055801f016a000411e85450aaa1e5410b82b30192034c24587fd004e10a416b852b093245c496a82c509ee4b4c03b83cb01063f6c02091ff2486165c2eb82e500c208d2162c7950aaa151429584990ebe1efc14c822b24850ace11e85550546058415982c509ea1264175848b0ffa4092175c46b10610b16151816302c20acc47f80b50a8a15541a9875f0eae1d6c0da92ed0e4a017c16a85e30f7e))) (q (ReplayFast.packedGroup 6 0x47ec25a887d0b9e1cc4311844a844731cc111959328ce008c1348bdd057e310c8a98c9884d3564c1128c4326424bec4418736844b1c6418e876905224e24a339593069e121426c9507094e3b8417a861d2b0d088e639822317ba31d2111c285024e0d3c18e822318fe31243ab8b0718f6089438982a325d60e8c44184810dfe11646408c3b2a0a4862111c285024e0c742978223175a2e7c5718bab25d60e8c2408baf173a40bc8a9855b0e5e09a401181390dcd088e2978285024e153418e875b0e26149c15192eb0746178c0c880bb0c62453c111885d10c6217c44088850ac21c2490a83632a0a5394629475b8a9a31445878c9306be0d0c0f1475986be03923abc5b51749175635385d48e2f2e7438b8c3a88832014384422d8bfa02c622085b4809b0c3c1468351024e0a8c5aa82c7009a02c4116422598922c1c62e822517491cfe2aa86ca8e6f31442da8bac8e131c2461947258286156a391cb11175e32540538c988e3714cc2978c7e8e2f0d0c387c52f0e4d1c262da8b9c8bef14cc2fb46ed8dda0a62375c4770ee11b4e2408cd8809307dc02487f28d5b2c6c23e8cba8d4f1f5c4604689891602e4927460d8c1a479a343c1a9273d19fe5a08d771af6029c5e5467b9b1a14046ae4667ab2a356a32ac4fd0a02355a324c47d0abd179e27e8ce68bcb152c33d863f0d4d17561a885d48bbb0d3426945db8a82199c115421f8686087a2eac71f1182537c3f245a1890231c22c8cc070a062f7a289cb9715ee100c5b443eb8a9614cc6f586b1295e0fac37885a1110611f497a87bb2a8a188439785cf0dbe1a0435588f5133a16aa269c31d0e320cf487a878d0f0e0a44873444f868a17521c7c929089d04d638c8135071d132e3ed85410b210d6e2a5835b068a14cc91694fd0bce4c2c2d088830c424bd4aa286df0e6e189a263c289068e2214263886d055d01ae29d806a898f1e3c441888500e64c14a7c446586de1d3c18b845b828e54da1fdc31702d10fe622d82b187da0ac41fa43ed87da0fe41fd8fc888b756347ed4457a1b6115c39543878fa21f3428f85170ee6131a195c599274d06ce32d87d7036612a41c3832b0d0e1f342ee86d285271794449411f8526047c8fc405f8fae017a03fc7d703661a2403f41d98d5a547c0b6408988b6076432786610e1205b4044422b86a2568c26941d58a820c3c115954703aa0f9a115c35106e21c74115445b9c8e07641c3871b0d1e0222196c7d52a4e13643888871065a0cac33f864f012a01043e685db0f0508ae38580c102da42541d281c900e1062ea4d817880cf11342a087930d1a1a3c0b6818b00ce12543e086ff08b6132a0d6c2030a2503062a081ad074a03020eac64f0cc203020dcc3710aaa11943e9868f0d1a08ac038866103720752232c3570a8a1d5c3ad81ad03aa0e94330822a809f0d5c2a292e7009d017e9c593bf0366509c9ae851700bd061e18b959f0c9254aa03fc1b30fae0e1c0338655030e01fa1f9c1b30fae11948a5875d07e5069630981a503fd1ba61b7955a825711c471c411d823a04ac0184513a5f6144a27dc7d5271a1c4c18e865109f61e1a36dd51d0b69061e060904c830b06140c380728da33ec446246cb8fb24ba2364c73905cd0fd694e92cd07ea3f7235ec20b06da1e5a2f2c5e5240e09d21ecc30307b11ad61a980aa8d532cb42408d208d3f318c633823717450b161628b0288cb1f5c0d984650d1315e434443f38eb2030403f83f28d131a1c04442dba60a0b6a205c1b3018e102c69b84fb0a2e1a22349c30716151a2638187cb0d0e0102184c517061119c69908bba8bf708442fd466b8de217822f8c339065e0b2a217c0bb085e17c2332c9191a11192632a86490119197630c878a8ca70d0c1a08ae48c970d141d0464789324f1a320c34306c918ae23b86728c2b0a0434494728c03003c11145fb86da42b22f8d2cf054517b60f4878885e3001417845d7923e23122eac343184d08ce3eb82328ba711d423b8b0a8b4f11bc23b8b508b3b11bc23b8aea8b2f11dc5bc458f9726231457a42bd857a13c2174c343068a2fba05cc6eb168101be03780b884d31cbc13442c18a920ba2066c0cd081106be3fe81ae856b0b0415a44fb8faa13ea083c47b020d15b614086e88abb0a0c364450f86321fe21c1c7db07050cc627e8330857f1f6415f40c38292143a01cc0390185149e18e867089ff0d543cc447b8faa11ea273c001004508563ea821489c71f6427f43858fae0e12118c20b04610f9e1b683e685d314bc17444b186be518208cc54b023112ae1aa865d0f6511ae3f88b7a88cb0d4403887ae88bb35dc23a8d62889f18ecabc42bb8eaa0aea225c399072e1a4a21dcc43079a30ba201c35d080510c640283fe885304e41e644078faa015a201c6450d610ffe1ae94e4836306c45a043f386a21c743d643eb8a661c8a1f4cb75160a19ec5bd41b19af6358c9998bca80a752a438b8040809f06c4029804f05450bc610582f086370b3c18d404b80960eea131c53104c50eb65e2858e873f0b5c0b5892486fb2e4c9948b9a867f2e5423a8b6c866b0374639432981b603642d342f1838e0a5419f42c983920bc214ac29503920b2218dc79509610bee19c810d00dd0bde2aa8d4685e31d8417e42bd926613ca0a8c2d702d6054415e42e58f160b943c642ef85de) (q (ReplayFast.packedGroup 6 0x2baa337c79108a90cbe3ec83df284e0ce4197821328f20252330c30f051a08a49ec813901ae455c1ef832f0dc5014e18e94a90e9a20b4347868d02da014ca7b87888c2352a43a6882d0c2205b225fc1bd097d19263248c108caf14cc6ce464f8cf6006c6ce862b1ad5192627e8c0684130ca410446079846180e36d8d4e8be717dc5e445e59a06343429786652871174e299852f05d117360a184b08b8f38fc27e91531a710c2618481748b630a041ef45418eea4fca224c2810891135e26b802287ab14bc198849107a9135e8ad925b09ae49aa1add4af06b6541444144218ac2233497d88cf06d647eca2693fd2a12115431085cf0e62136c2d8905f015a1082228c48116f10ade0538b2e84d724b49be82b702b1097e12f81c708a106ee13581bf037509c60e0860703f905be29987ff0f3905169ca816e80db18541a784cb04e209dc342806d0e420512265c3390d0e055a229c3510cb6537c2a0871d0e16023c1d286d70c06063204dd01303fd02160df809b01090c36186951a856f0adcaa3438f89022dea192c475071d0ba671a91531a75089e1ae83ff079e516a111cd83286a3622080c8c50696191408041b184061a6411b4101923e249c0398861050e2b341134043804604040218391044606c4174853100f20e0c273832487132e6c19b8afa864b2de4ac88aee83630e0c00081b085d3358c1c1854d09ce0ba41dc8b608447088c1c48390857b230c15e422382020e446b5800116921c145ea41018046010c19284e71b7e150ca33834f0446132c1c8810100b6114c895831d024e05d405d80cb0b3205a404381c501ee2dbc2818b5088a715342b088d7100a0ffc5ff857f17f9088e02183250722132ca3394a11b7e150c1a78d7122560c74093822302ea140c065859902d207146aa443b9c66140c6e343259af20e44273832487130004192c54d16ee12245fd426186861c9a111cd13168104063ec843a8087008c0218391020235dc1928261047e0a1424581af01d6088c84343258722010c0808d7703d60982183c5330a5e38b2130c54d06ba0004111817b25f6220c1ff82c3183d088e1838b748203010c1c8832504460004a33835d020206bc02d86330711040618e871302021a5c11f828501d6122c0d79249210e03741f4422386ba0c742f9822300b60fac273805b0711088ea5483510e261bfc330864f04c2088c020438995de485c5bc432580860e441c4854d00020c9483483eb15d22cfc2e68b4a864b000418e83670e260c9408094dd07d62ba459f85e516990e261c4804287d712043194389800204540f5c3510e261bfc330864f04c2049c061831d0a4e05a40f58788822b153433f41018faa50b202dc5330a5e380a021c39100460004142804300b619bc3f392630616037484892ff21de4e2465386490c65016e0938325054602ec0d783670a9a000435994a307d62d02021c127069e008c89585431b7e05d406580d10b320e243f38043039e53bc22980cd249d010e3f3915b21fe016c0118001008619245a0827d131e1c9c7de809927a1010e08080bb06ce1acc927827d08a601a491980df00860454412896b0b8d0e2600083250ba619245a08b6f06ce14bc34a8dbf069e049c2a1817501961664895865707124f4234ac54d000240ec1a18aee8c93153499f848125f6220c6cb85b51839174e192834f024e150c0ba80bb06ce153400086b316820fac2978b8087d721241a18af68723072c61442c58a061922134c5d30589072e63981cb04d20fac34a834d024e0e441e186f10eb10e4629984e7024e1e7c61c915302862c441c88c688d2b0d342a6869518921c6487a94672b091a56629836b133214cc3c7831d15fe139c00084fd06621244ac2944d23f608a49ec88cf20be0a3439887350c46050409e80d90472049c3cf91e9188a18d63788485889612d21f5cc73039609a41f58c4688df13f486743eb87d60afc635846109cd0fae273835f068a1534299872709fa04d42428b0684d3072c63983eb063a14cc1348c4706be1c64237822f0e5e519c011934718ed11be3cd87e328da1b345d0921718b111861a2853302c90fae63981cb04d211846238c77063a1a741af83eb16091186623835f0a6611843cd87e306be153439182850afe0394257812721fd0bb6299854d0c560dac3c784fd0922002ca2693d920be190c31a87310e6a036434a426988de09a438c82bf06be14cc26e82ed08da174c31882c52792033232ec7d90abf1d3c32e4461974a485c63d426988de14cc18e82690fb210ec011846109fa140462b83690cd65342230c35f045204e40a183cd0e2d09a6237835f068a153429984dd06f60bb4072846d0ba6220c31886f1058a4bec9788139079a11840118b0904d212160f18c7a88c30c743a684f70f124e9c062846708c24804ac7446f8a9a2e7c2378c49057e31340538afe88df2e7c2a6853315fe029c62687d90876008c19888cd119e4bec982834f024e4c84ac481db186511061af850c88770c74271942d00ae1a0c029432788de0c9a134c4fd066208a446b81430881088e30387888397088c0e5813518e5072e11184e70a9200041a68c73024e08fc3cf89af18a22c3c63f871b1912319c1af849108ee157c0e588cd119e04e40a1813d02824bec97a8239188610ec0bd83c31932036437887912846) (ReplayFast.packedGroup 6 0x433460140af80a6004c093834f015e14b40ba86cf00b60a041a784a90cb60bfca6f84530e161ae42238557074a50040c6849f097a1852057c01305020c64029802300e2049c1a78d790db6069c2a180af02ea0dc434584a900f60ce437183e704c213f469c41a79af20d7c009828100a601c42a681a703722e1a0d3c07104c235e2057c07100a635e41a185c70e4d014e057801300a601c4a5481a725f6220c2da41a7863a0d7c2a68127069e4bc40da817a815f0c6405780b30d9d02be0098281063201c4029835f0a9a02bc05981a703723ef45cb8b690c3617040508673013a0eec3ee41b986320d0c424846d1b4e186c2e080a1013a52aa0d3c319015e02cc25f807100a60d0c009823302420b7c0d38b371f7a0edc30d80a10fba08720d3c1f908da369c30d948a815f01c4130805380e2004c6bc83832942014c5a0801307060c74895854d024e0d3c0578d710a86140c0ba8d5501a2032c0e29124815f35ec3158d62813b069caa04053824e014c0518383063a44ac2a6834f0ac2233c982809d16962ca45a6958906c65134378872f0c321e2204ec54d0ac2233497d8d7d06d65134a84872f027213dc062816902ea021c03b80bb01a202e43f7407180e2128c0578023013a028c5e5835f0d0a13f45f9409d815e008c03884a30026153409386490502158446692fb26422f541af809d0cc22f1a057cbfb01462efc009807109462feca548127063a2f2c0dc835f0a9a0a0430c90cb0166023c05780d71a8a05ec23688350dae4c1431895791a922be2057c1272196004c30c8281063a128c1a78615015e055c0b481ff089204e4488833325e2156c8f4883508da0fb4378930508324c545f041b986be0c74093834f181a08a40dac0d7027205a4057c281219618540ab808f089209d419981d1058d0276251854d046e30942b0829f18460d141db8bc680e3004c5ee8071004619245ea809b06be0a04606822901ae04e40a1830d178d01c6038809b8a5e2fca038c0130466049c0098bdd046e2f541af8229027215342b088cd05020c641a78169184a4bd497d831900e2177c19981d103be026a009c1b50146004c0dc80af004602740dd85330a5e06fe36d8d3a83770d7c2a6826109fa051436d8d2e828b0d0c90b81e3170502760da80af0372028c0098023013a0d7c2a684a3028a13f43088c090f9230120a2c35f0452050c2f9409d813a174c1af826109fa0ba490b8d2f22a638ba04ec35f0a9a128c04e80268147049c1a7828d06da05141e1409da2a6084c2f94013837206d4057831d002602cc6538343009706bc07d4013837206d4057812700a61f8c2518012804f113c57d81e31841004e14d912b063a049c86580b3035e0d7c013854d1a8a158c46692fb25e204e40328169013a028404b804b091e00c49519117014612b44c28012804f08a409c81690142009a0dcc1b5015e0452059d12b024e0d3c6df854302ea032c06885990b2102be18e8127069e1e4c2a292eb05461c4c29383db2b4617c419982910b7602cc0dc81eb294e0bd4057826b2a1906e62ab828e836b06fc116839d03722fec3f3854d036a2e1c01184fd1c56029c70f41b586320dc43ca8127069e44ac2778555182e0bcc3e7868d1b7e150c0da8175035253dc06580d1037653320dcc39d045a06fc09381d506322fec17981b9004613f470042f38d9e11747de80a102d204e41798b3688bb0d0c1af854d03c60d946f7439d8a9a2f5422c822d037e049c0ea8c3f1a3e342418c80a1037205a4a6e813908ba156a116cd79045a19ec1ce422d873a35e430081bf03aa008c130852f0db62cc41168d2e873b35e41af8601037e0e7425182290272008c18c81430b522f1a1cecd790c0206fc0ea8023073a0d7c342c22902862efa0eac1d5009918060df8d7917f6180433dc05b04c118060dc85e58d9e098221dc31903524dfa15bc2b71a1506fe0df843b0b8f0b7c011829f0b8d10ee0df82df046e049c1a7912b06320a7c21d83430bca150c0ba80d1029a16422f2c6cf06d615342f28d2f03c62cda2f2c3b70ace08722c8c09702d110ee0df82df053e08dc2a6843b08b3365c6ce80a7169110ee18c81271a3e342405081690272030ca6e82f38ace156a16fc237024e10ec18c80a102d2367c14ec139053a16d211bc127069e19242c8912b15ee0c64050816917aa04e40a692f125f62334612820d17da150c0688174837f0bcc0df8023046e0b7c130829f22a614bc69c42378046367c14f91530bc906fe17981bf08b208da2d6c5330a5e38d211bc54d2942158446793051b3a08dc6cb41bf85e606fc22cc2610a5e380216fc2610a5e2e141168e2e837f1f942a2822b063218c409382a3229e02ec8958d9f053e0b7c29794dd1b062d0c68180c301a2116424081bf24790b7e3f28d010a9a1584467885f06d64f64114806523f651342e7813b05be1ccc6cb8b4924e619dc06c8600894714cc2978c0885e72f54612829f05e60e762978c0685e70d7c1148c1d177e0bcc16f860915ed084e27e91531781081660584fd182507065e684fd179d065eaa88bd8823b4bd4a11879100ca103409d8733040a038c40c885b0b4a16ac28a839d032e128c2d64071a5ea4bec2e185df0422084c0e081bf00e204742f844bf86da12fa338c671179d18465788af709fa140c18e8b710c22))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c316836d08b600c20d3c1ab26c901ae29d852b084a01aa0c8c6c91a450636094853f22a2131438a954a825b2c6459286d11625027e5a586c91671011e29d8017002a04b41d8806b02d21494023809f091a118a0c5c563090234ba09bc6d3163504062808b5a81ab2c1c059cba518ba18ac63f40af88ee372a04dc31326bd001e6d08d9109fa001a029c48115dd004e04d829b0026010c2a481cb013a0d3c09380530a5a14cc2988175031602ec9bd95930352064409b819716960afc35984811b31014e06a80af00a60a6c093809d0136004c02184cf01660a6c02184fd03960d9c18e854902020d0c1ff81450772220c5bf92fb0cba4c84598410189fa14042678b431b1e15f41f5883505b6069a057c0530536049c1a7809d0136004c02185490396035428084fd015e080c093834f06ce0c74267871926f6564c9c494e109a6064405d82870fc604dc117872f032e1e3c1a5810110ae525c0c641979b42454c68540af89fa152426780af0afa20d497d930511060ffc6c781b503b65622029c19700a60a6c009804309fa049c04e809b099e072c0d880b38e32564c15f80b28363070460484e115e1014e0cb829b0026072c1b3809b008608a409c83cd00a5065e14d8013008606c427e809b099e072c0dc81bb2b26065c2708afb22a62b9a0ddc2050382352c57841b98536004c02181b109fa140404e809b0396302457c8c2717c2564c03c91532b2a2ef20d8c29b013a004c0e58d1315f62ba42bf8af8834f355c3728d82831b36246b7947d1ac102be5c18b85044e2d0a029c36700a5027604d829b0026010c0e58713024e0a8c9758bdd0bc60e8c05d80af0c620274297818d07662d0c3578d82831b2bc43578c04813b063427e809d076604ba098cddb24c23782097c1a71a05027626782130409026e14d80130086027428081310136152426781cb271202ec09781b9036206ec270851316b6006c5c841bb9692193c22c41b99b3a12245cb412f98462f542708af6813b04c414d809b025e004c0218549039602742998531069e4e2405d81a903720c3c82b8191026e2d2c83486b308fa12046af801b1b3106e63018d9c83532be45eb8bef07721acc23e84812646006c60f41318136541c318829b0026072c9c480bb026214c403c8b4907662bda098c09b271202eca8386310536004c0e5813107662d246b586b3191e11f46ae413181364e2405d829b0026072c57b8bed0d661754098418d86ce152468985610452233c0a1885f16524b84573409b81360a6c00980430a92133c0e5818b013a2e1c27e8c3f09c238c20c5c4a32942122413e409d8536004c0e580430a92158468988d7169220141ff8af681370a6c00980430a92133c0e5809b0c922e1c2448c3e81370d4414d80130086072c04e830f01aa14bc04d81270546415c05d81911b0a04de1ff93f9043d026e04d80d58536004c0e580430a92158468988d7100a2bbc1ff8b40813b152404e852f180e035459884891a05035636d8d84813b0d9c2a482290ac2344c04e814311ae10c459440cb86ce08a40a18b2e813b0d9c267864900a7344c114814315cd004e009812f013a014c18e871926f604dc2f881a92b264e24a29946729c2006424a83330b0602ce011854d00da02cc2b18533022a2ff42da888325f64c8469940b38046233446b92fb100a4c8405985b5177d02ce01193211a5e153415b867080db06bca3b80cc80a70274009812f063206e402980b30046035403680cb0a66181a065c35f0a9a158c2b085010196062c09c95330b91032e57b8bdf08ee006c5f6406d81aa0d7c0598023002604bc029834f03720a0418c809d0a9a233446788d725f64c14402932102f6035c30a80cb0b621d9c9b5806d066647a437885e10b6a2f2206ac0b3002606e404e854d01aa195c2b08bd50c9e2d2206ac0b30046004c0978053119a4bec9908d088167004c9c480bb025e14fc0dc8281063202742a68493039e4ea4059818d0726014437887210e1a0354877954f0272023c108861500da0f7c30d804106b21f8436a86d902f218c4236883511524c1421e879d1be906e604e8013025e014c0dc81bb037e073401181d10a66180a0e8c34306be153413085630a0211b42b381d1242e37041b484ec83a32e5c0f18e4a839b0a740c641bf813a06e42a681bf0a66308a0dfc1310ac506ee2a6845917ae2ba45e9853303e506e646688d7100a06e42da809d022906e697d8013025e014c04e854d17960d7c9788139031a008c9908d2f17922b9c29987c8831b4e2429f8319025e124c05981690142553a029c34f0632014c002c00520ad04c660e848115ed032e265870d0be10276009809d015f1b1c112409d80264e2438f812f063210eca2185f106660a4404e85d5294e112204ec0130632510c38f812f0be210ec9c493710666541c46087e503b201ec0e681f522364332038c31d024e15b4140818c80a70c641a7828d104e17ec95c8131006100763ec935c8027004c0388053004602bc5ee80a3003a14cc29781bf2941007600980af01462f7418e8053004601c4093834f050215b430c809d031a06d436d81b90a8605d4065801d0de2098427e84eb05d106e62a6826109fa0ba468e862b166106d60d38d0b1a06275c5948d0d06960bb20d3c36322a6050c3528d88831b0d3c3ec832f26ba) (ReplayFast.packedGroup 6 0x222029c01311ae20141af80528113004c8a6835f06f62214982808917f902462a683e50e762fca044cbb324ca2fca036c35f11ae2014033c013229a0dea029d57b176500de012801315ca2bc42a6835f0a5e019c57d80370662158c0118af700a62bd4207873f15f218e4573406795e214bc2a6801315ca019c2b18af700da1f1457c406d881e014c57a406786be00de00986530a19009600983430a9a0d7c01b802500da16d41dc888311164bec440809100ce14cc90b81eb09b9019e2a6835f02f6022470f812906ae0ef42268023264214046988c731b660dbc03380c1291a53b2044c5fd0aca11b423e80a7077a06cc04480230ae63362053cdb50036386a044c46d025206cc34980cd1a5e0e9ca3b80890f4a069a048c5b5110a4c1401b80130122336c9328e008123009403685b51116220401b8e1f06ae12a470087411c3100c61ab84a8804b00dc1af80250a66485c5bb85b51106137407285f725f611f437892f100624ea401183cf023900c62da888325f64bc42fb8031099e0044710403180460f3c71f4025806e150c03685b51106029c012812929de387c1ab81db26a21f947108119240e16d444192fb25ea0d0c2a683b918e60a042ef402580da16d444192fb25e204e401b80a725ea3884aa2872f274e15341af85b511064bec0bd80d725e204e4445888106860ee401b85430026380470f8c730a5e0b1439e835729fe078c6d9846d1c3239140eb865b031e024401882e10a3e046c08682970049029e2da888325f6222c44092f50046029c71081b50bfa15940f5c47d1c32006c6d9411d9c9a006c6e340a78b6a222c440833111064bec990854d06be05ec06b92f506860ee405381b507ba17f463e8e2b1a7219d49c940a786623812036c03716ed01ae1a18b870e1e2e0201bc35f0a9a0d0c009803700d616d41dc8883110a222c97d930511024bc409c811d008e14cc05384dd01ca1ac4236847d0de218c40f581290a4613b4011932100da06dc68741eba5e204e42a181eb004615543a684f5274e126c23380d11c8a32ec9328daa83d74c84198812398d637fc9688d28808f15341af817b01ae4bc409c83b90246148c011932118ea34cca7f81b7062e047c3a780470351048e2a683b906be048c011805b18ea078c2db8e1a82470cc4701411d86be01ac009811d0046048c07286f1275207ac008c35f0d62190c1a185b511061e3c0c280e50a9a029c97d817b01b64bc497a83b92a8a0f741ad86df002107ae70286f719bd048e08e802300d615341af85b511064bec0bd80db01b24bc497a80370686004c091812929de4ea47118cdd1506108c378954507ba34cc18885cf081a04ec39982070475048e08e802300d600dc009854d06be16d444192fb02f6036c06c80d725e204e4445888125ea0d0c1dc8e2319ba016c7018a8318ea55140fc82c529fe1cbc2368db5274e075c0d481ff1a6504762a6835f00d616d444192fb25e2222c4408885260a0d0c1dc8037023a048c29988770bee11b41e784ed0ff5048e97d93210a9a0d7c0bd80d725e204e497a81230bfa159423e81eb003636d20f5ce4f1926137c697412382524c8428081b51b92354464c8123062e53fc274411d8b6a222c440833111064bec97880371c0617dc1e78e0480d704743ca81eb0aaa1d340f98523092602040a4806a83e7004c01b8b7916360d7c07286f716dd07ae0098037023a2de4011846116de07ac00d853308c22dbc0db820503e5084697d88830b3d08162b98b2e83e71ab43928b1283d700dc5bc802308c22dbc09481ab86be137407286f100d906560d88b3883270d0c0c5c27d02ca2e0a08ec037023a008c0c5819327521bc42b58b788327004c13e8b7928f62dbc37b8b1a83170474011803700262c9c5cd853303162e1409494ef2752108c37885f51675062e0098b2706be104a08ec03716f60d7ca72888325f64bd40da857f16f103fe1238330806f004c02781eb023a15341af85b511064bec0bd80d901ae4bc4032888b11022224400881d110a217c97a83430772129c207835703e6008c0c58cd3035638146358dff2a8a0f7408c94ff090217f433c8677032a0f5c1e483c70a0e0244068817f117a22b405d80ff023607a42d288eb0b0203f40c9803727d2438a0cac48d0846000c6948193032a14220c5c54d06be16d444192fb02f6036406b92f100ca04e4445888125ea0d0c1dc852f058a03ec0f18db108da16843698a751c3a53fcaa2872f274e075c0d4818b03ff103410382e283e70cc47028dff036a17f20f5c40f06ae0d7c28887d5050a05fca72874b11064bec9788139033a135a08ec4a716de07ac01180c3081e14bc1af854d068610aca72872701f6220c402846d08124bec97a92f102f6035c0f987912a8a0f740c2872f07d2173c5ba93a7049a53fc35086770d46075c08e81a9165d07ce1c78b9483d7129c207835f0a9a0d0c2da888311164bec440932106622cc45bf8b85062e0dfc3a481bd160d077e27e826083b704a40e7845f054507669d4802283ab187418f94d6830f0dac1b38c52828f051c6fc8ddf036e34920a3c47b0fb637840c38d26823f051c08f41d1926220d446781b50ac10736322891f0372002a0e0c317029605a20dfc74f035106ee1a0844083734bec97a81b58a6e54220d8c3050b9906ae3378aa68353)) (q (ReplayFast.packedGroup 6 0xcdc5c9405380460d7c2a68025006e01441a1801b00a60dec44192fb2642017c0db8c3707722cb202fc34306be0dec44293050a9a004c34f83b904062c645b5830b0441014e1af8025006e014409484a10f6a006c00980530fb20074a13851f0e5e454437880e5199e0b9c0a3405383563752028c35709b100de011801b00a2329c01b805304c213f45c388e31c61014e65381df1bb9014601180510a620d0c01b854d00a6098427e8b87077231aa029c05106ae00dc012801b0026017c298805308ba2e1a029c53104c1014601b801b1bca006c2f2804789fa377201bc025006e008c29883430a9a006c023805103be03541dc95910325014600980530a620d0c155824d00a201b43ec94270e5e0b9c091406d8a620d0c1558e2d11c62dfa029c53106be15341a180530722564481d806b89fa33a2029c53106860aac669835f09fa11841148cf702864b4465540478a620d0c155854d008e041c0288053070a15cc694405396fe0ee463d40518a62077a023c5310026098427e8cd2806f0094011801b006e329c0ef8dca806f0d7c2a68343003600dc083837b0ae6220c97d804702f6528c06e94c6808f212481d81af09fa0e1468e40378686004c663852f02c900961a1801b0a9a009401185b507720d9444192fb25ea4bc49908139006e011caa2872f18ca026c691404780360d0c1b28dd6806f009400d854d004600dc2da888325f64c84445888106860d941dc8047037217f42ca80510d8e3752028cd2f004e318a023c0250026006c2a68023006e16d444192fb25e204e4445888107160d0c1b2812900da36a405083fa806f00940118343003616d41b2888b11020cc46e540258a9a0d0c00d8023006e011c0588b9922a62da429882ab0ac600942a08b91166e2afc58640478686006c028931900a6454c012806b055602440868047004a0d0c58787270a022afc5ae410da632004c130812d013e06e42eb40918b1e2c2c59a8027123d01ae00d9319004a004c58c894f03de2daa029c01b07122db2028c1290686006c1ab86c70e22205c15184c90c6202ec2dc8051076619b487786250c52014c8a9806b0a620aac5858b3506da06f413d406b96062cb4abe85b480a70d0c5b68053172900de03580230a9a0d0c00d803701220434023818a821b2e142308b9a81232dac2308b62806f0d0c00d94a3006e0aac048915302ca2cc45bf83170fb6022c2ff875281230d0c0b28b84806f528c01b406d9a4e06c466840538a620aaa023c1cd118900961a183ff004a1c9a01bc0b10ac20cc46f085b5004b06e4441401b804a2f2c02380250026014c018801b023a00dc2aa80131ae235ec6bc8cb306961f64365801d24ca09e46808c4703ce247c1ac81ac8037011c029803100da00940118091003603341c58d54819b15245a58b3d0a6614042b040918122008a029c025022a00940368053008e0ef4061819d1692093c39e8d8480a7009401185490cfe01b40118047004a014c1988b43094e2d22036c047004a004c46688cf25f64c140368031019a043408c811d8aaa00c43ca801b2752073c7c681c3076244e4212832a8233153499f8555002635e400e8cb318924994628410d962a2d2c1d583470a66164a066c023119a4bec0098025008e233c982806d006203342a4933f0a8604346bc92d1188d04369908549267e342c6598c330a660d2c3d080ff0de2340c684812920860072066c3ab26422ca40db8b4880db00940368114818352843d086f71b05029e07f8d9881131d3c2b7406d804a011c01b80539af214443ea828501d6079c8484047804a2f2c012854d0026011c5a0805300da029c00d82570112158a053c0a7002600942a680471682014c03694a10ac61584236847d1af2528434e842b1afa1e441b58d55196635ec6b892650dee247c97d92f5267e05eca8494232636311c06b80d902721cbc2e794ff274e019c0eb887d0352129468095052419029e00980250a9a011c5a0805300da008c1c580a70036357c29980c0814f029c01140c18036095c2b140a7804a011c009805300da02461988d7080db2d0434e854d0856233446792fb25ea4c146be933f27fa508c98d80d90b9e019c036809127521bc42e88d7a81234bd497d950928461e4401184db10d602262998d7a80db4c143778cb280cf188c340885911f5014e023840f00a5011e0238053804a35e2023c0470a9a009433f4047806e00942a680471aee129c24087b70ac5011e0128d77119a4bec01b80250026120402380231afa4ff406c80db03ce030c46692f528461cbc27b931b0cee173c97d9509119e21b4253804f004e35c46598a031a020d1c144813b2a0a1ccc11d82ad055e000c25984af091a10048cf4047806e009446692fb264235f446692fb27fa0094680802703cd00de0128b40804f0dac26f4025804a2fec0138053006e0094009832d229a01b4033801b036e02240238bb904222f22033c06d002600dc013832d229a014c2a6835f004a019c44192fb008e14cc0f18bf8804f00945fd806d00a600dc012802700360244044c54d0a66158c23e8bda804f009401b806d094e0d7c2a680891106221497d92f5260a024429985950bc2009c0da86f103b102460128037094e2ff2044c35f00cd01b60128bfb006e129c0364053804a2bba01bc025006e2fec0298091081e) (q (ReplayFast.packedGroup 6 0x3a2018c19500be00c40d3834102f615240d58b91001a0ee41df8c90835706ac2408b76835700342a48831077e1e7c378810f05822e0419a9302834f00c45a48d85001a365c240852f077e18cc627419580be0654006823d1c31066611e800c832b1a742b38d7906821b3c07d41938de207b421e418f87c200320c3c0010019017e00680010046387c1a480ff030e063c0c9805f032a0d946ee419580be003470f83490002008c07f8187031e064c1a9853302524db40c587e7016a066446788d709164c1440291170f420a9c190418b84160dc40c5405f801a387c1a48001004603fc0c3818f03260d4c35a83710a922da45c0853526da06c45c880c9166e1a2c02f41938a9214cc1f083d3170238ac1af81e2831f0d4c10583710002008c07f85491b0a0f849b68d6b0a6a365c0c5c68b04fe01ea0c3c1871c3e2ddc2708c72830f387c0068001004603fc6c28b49189e0f840c0c1d31ad5017e02f813a82ff41a41f094a0816b152405a417b89ce00320bbc2f91a264bec29988cd0bfa33da0afc0dd16350566298852f198d055e18f9500828f4e141ab848b091a527c0bf80250e9618143c5414588ee346a09dc27f266904b63a6878a821700ec0968d6480af015c34184e30aaa185c30583a9021504b62bc84830c19048e2cb8dd4823b0c5c2af411988ea086208acd8309fa362a086cd970a6a3672029c0530e4d042e3a681e100ad035629980e8804f181401340b389fa0f52058c539064902be0578b6e80bf071c02f40a786be061a04dc7db081502563a386468123085c00640438536010a03fc10b0dd901e614d81ca80d70d4c3cf81750a7e2444121405f84fe0a5200ed2fb06d64ff4104807280370a640ac401180d633ba006c0111af200445e580110036007400680b90a9a19ca006c00d002235ea02ec5491ae5003e0538d82801b0034011851d006e003a013c75102bd00960b182a2801f00446b880130036004400e80250a9a0d5c2a28531168211dc2b188cd119e21b400786310c7e1ecc65b8d9b00fe1bc41a38289081a541410d400f8022006c2a6801d0a62003c0908b4108ee158c468881d064e122c6aa80fd010e4d0a007c0bd1681003600e85310022152400786c704aa1bc402e800d168611dc03c8563189223340838d89004e04ba006c2550de2022c2ff85c525b218c43ed85490026013c298833109fa124419388cf047212e48e092df001a0c7c93f405d817602f41518b43021e13f41ea84330581003e2a48357003a004400d8025001e04a438888170546132431880bb072600e45a38d9b041a454c03f88cc807311d40bb9448801f006c0088025003a14c40078b431b1204bc03c836b041a0c5c62484c31199009608387d5050a1a22007c331119a4bec99088d1103a233c45484fd002200740128013009e14c403f863f08ea04ac21e843f0732107420f8039096601741b594370b4619e4a848731027a050400791c1237a1e948df405d969a32e451181110fde03e402e85e880730cc446788a9025608e424884fd0a6212e402f803880ff4bec0088b471a0e366c013826680bf0cc4467823909fa124429884b707320e5c25c88cd25f64c844548475087e107420f816b21c2060402f8d0d19720c5c152910080bf0daca1b85a30cf254243988577027a05042ec4039854640240b0815502c63e3c8008039203500962a48531017602f41518b43168e043c19884fd092211d416088cd119e1bc411c938b085e1f5443e87911699007600d8d63002300942a680110a6200740dd805e804b0094008801b17d900962a6801100362f8c298802500bf158c23b8aee80a706e486a4025802600948a68440804b1534008801d0682009429880530046017c04584390ea20c0c25893d70272222c27b8881078e16742b1405f804a00741a0835f0a9a0044286853100fd014e01285310a9a004402986c700be01fea24856308ee2bd202fc1bb0039014e00e8341004a0044029836515e1014e00e8341004a14c40b24025804a008c28e80250046006c0088aed003a0d041af854d17ca00dc29781e317d50096008801b0a9a00741a08aed07722e8c0838bf106be06c45de802721a90076008801317650046008864116ee0044320801d004a16d44429305118a2de2012c53106861534012808b08721d4418184b127ae04e444584f711020f1c2d38562804b1904298834305562dd2008c01d00224ea4378801b004a0d7c0728dd48023004c00d8025002233342da8ddd110a014c16c8df48023009400d8ca7003a0d7c2a684cf0686017c6ef8b63028a0ee40088ddb016616dc6f0405f8026006c00e802500be006c012835f0826375202fc35f0a9a133c1a18ccf1632485c1dc801119960e442db8cd080a71bdc6fa402580a6007428e801b003a00dc012404b880e1f541204037863e10e2012c3430ef2012a00ec02500be00743208337172d009602f8531003a00dc01283430026008c1558641164615241a181b1166e01fc5c8405f803a014e00d8dd2803b008c029864106be1534012803700a20d0c009801d00be06dc0368645080648b41c8830515f90076029864106be1534012803700a204a41a1801306e2017c3ec92d1003a1a2ca138521070e1d143a586e102ae0254317863100da48b458d8305165d01b60ca8b2480bf190429883430556) (ReplayFast.packedGroup 6 0x20e440e80dd03a600446fc8df307d6120400686dd01f20d54044403d8a9a00f40268391161614d4581404d809a00f2046c01116da2c9c29a8b94809b061c5b8805d0a661e6c2a6801100621f8c1a2809b16360dfc0d880fb288e2cd42ac85e1062e240201ec18716e21534008804d162224fc5878b0b160609a43c8836b001a0d54a24853100d250dc27288cd119e1cc439a867725f606e411c9509028204f426d905f083e038c40c85a50b5618dc1cd8039017600f425b936d160d0136026805d00621534008808d16da2c643808b66811b00341aa818716e21534298809b04c6454c590834102ca03ec5bf8559102e1c443288b350cc6023418a409b80222c9c19f80e680bb00445cc8b9104c62da2026c01117362e4c1318b6a806300445a68b47167e098c57f4011809a004c1a680110f2a00c41b8868b08861964105827f0276193403d81830df217ac15a8308806301340098ded00620e4402e809b09c2027402e809b0a6600c41c8835d009a004c2738011015e0afc06584fd16dd02be00984e7166e050c11480bf02010276008804d061e19745bb409b80620e4404d804d0026139c00881d305f24bec4668331015e4f1404e40af9bea1a9c6ee409b80620e4402e835d009a004c2738011013602bc9e282bf26322ce42378b82815f2e5c02680130002139c00882150d4e04fc5c390cf166d026e026801107e62de202ec04d002637b40188391009a004c27385490022017404d853300be0afc0ca88cd25f60be483f409b80620e4402680130022017c9e28b4b03a635b202fc181169101760188391009a004c00883f302fe02e43198b40809b013402f800d002209fc345936701ae1bf402e84e700620f4c1a9818b26da329c2f38c0c80ff0d4c16b932c80bf003402e80310722013402f803109c2337202ec23d00230174009879500220dc497981a10025017602e804d006204dc26e8cdc80bb0044083803119b501360188cb280230134018839100ba0034273807f0022026c27082f903a64bec46683311bda027609a8dde813700340088ded00220d3403f84e7009a00c41c8805d263202745b38b930f1e15341ae809b05861ac42fb8883100a10b497d851509a205e204ed31906ba026c23a8b6b210617dc072932109fa1bc459690f516c5026e2a684dd0ac6233497d932102f210a459c401180fe000402e803107222c6c27081d302ee333c1f0801080ff013401883910faa0f8c07581af0916430c27d815e809b00c41c8805d001a013403f8ded1646138467d407f801a139c03f80b50a6214cc6fa407f8722003427388cd11ae4bec402857d05862e5a026c04d006201fc66d404d80ba00c402685311bde0e4400683550a9a0d7404d813f01ba12ec181838d0d9d026e298854d1632056406e84810b1a022605d936c809b003427380b500620e4446692fb001a139c2be805f119a4bec27393210afa013459b405f80622c6a02ec05f001a05fc02e817b099e35e4018839116820fac6898cb70a02199c08a405d8062017c1c89069028e0fac02e8b4a80bf017c6bc407f9bda027202ec031072200fc5a0405b8a5e0146198849109fa0b72018c00d09ce152402d803100fe014402e83410362022427086fd036e30e2044c05b006201fc02e81b709ce15241a081b1165d0146006807f0062016c028805d0dfa139c2a4803106820a6c04483b918e902260db806c80ff003402d805d07c201fc0d784dc80ff016c00080230a920f84018805100ba386c3ef808880b7061c006803100ba016c3ec80230a92026c37e80eb00fe1e7c0698161023a02bc07f8549068206c463584e1166102be1a0829b00da0a0c7fe407f8a9201fc07f80af01a901fe018809b194e0d04091835f1091016e011805b01fe37fc02e835f01fe14cc2a4834103c62dba02dc00d0062008c03f80e90a92017470d805b011311441af834103c608640858b0e80ff00342a4805d0182329c03f80ff06be02246ff407f835e0d0403f8549194e042e2b188d7100a167c6a28d3301ae08c2060c0310faa15140cf874b02ad02261a081e30a6a2d8a03fcca70a920d7c03f8b930772324a03fc1e316d60464587405d830e01fc02e8023011214fc0188051001a04a41f0835302fe04cc0ba80b90ac6032446692fb01821bf40df93211a5d030602e80b9001a05fc2b188cf260a233497d803101d6051c5a081b70fb2079c92e90c306921e8424386f12b2d01fe02e80890a7e00c4028829b001a04a41f0835302fe04cc0ba80c10172032408585630d6a233446792fb260a06fc03f925d22a20d246ec4147968e313401686328217051c29a83eb188903065a58535167d02260c3803100be008c0cc854d0182528400683530f3e034c6ca81250236055408583d3049e158c46688cf25f64c140448d8706921e8c99086311a064cb43a7825f05f9022601880ff01124972085c023033203042158031053603ac0f381a7001e1f6486284fd0caa185c08541a7a942051c07f83eb189106665a580ff16850306006829b2942061c02e8195119e4c141d58765004600c405c8d7b069203fc29a80c10dfa18cc6244195830e008c1988563168611dc6b2414787d6314202fc05f01d30f8c006405f820e03ac3ea80b91682079c8618199028d00c6018818f00be35e4006823d01d214c46e940e98ace)))) (q (q (ReplayFast.packedGroup 6 0x54ea01fc011169a0cfc1398b6c807b152c1b08116806315340e84013807e00f4009869d00620e4429f854d002200340c7812909ce0d4c16680a702ea010c0648045008e454c028800b041a158c61b811f05ae07040e28c5480170d243c8854d119a233c97a81b9030a4c143dd87b900161e8439a87310c421bd43134051831e0b341c88c6718a211dc0b940478022063c1c88c9918a631a41a48364808b00341a980430a7e04a40ba80c909ce15340088b1122a62bf418b811f05ae07040e2807516021d8c2809062806305ec006803d007e0f84018835306ce15349b680bb008a0be40e980dd008e20e497d919722a621a4466838b00a20ee4a8980f706460d04479825280a30d4c9b680c9025233fc0288d52808b00c498c804522a6016c0298341068a0172029c36700a5017659c95931649016e8a9835326da03240948b29062e047c16b81c1038a01d406687631199014608f82d7038a0702018c03103a6011c6b58d4b1be9011e0e980111bf213846b7403186a64db40648129263200c48a98b49172e2cdc1a280fb023e1c9c2a082d7037207140a5888307b205a201fc03d00261b1c01f80438722063c5868c4f06820d94632403f807a004c01f81d30d8e1534006818f2a16017c0f88ccc807f00f400986c716ed00f601e8013007e0144023869d001a139c0218c6a80a300f401f82f925f6233400684e70662380c2708d70808f004402383911932320407f817a808f0be497d88cd1106004400684e7066236241618e0280870e4406584fd01fe02bc628403f801a00f401f84e71bda2de458d80ff16dd00fe0c383d1007e010c1c88b0701fe2c3a021c18707a20dac13e804316862e0c1a28052808700341a9818707a2454c1b5879104fa1534198849109fa233c82f93d9045256648fd8239260a02b43118065027a1cd43988043024e01442fb8b6b12e2011c59c4051967e2ca44a380478c6a0f0a021c27d075617dc3938341164900fe0c383d104fa00445c28b111736003407f833109fa0d9c1a98b27119e08a4093930502862cec1e1866b169900f601e80130cb6103c2f186f1001a139c3cf810f00b6380201ec187004615142a680130022003421b84ab014e1bc401e8791007e010c1c894c718fa31944d58c4f09fa1244059805108ee303481791fb20be0e5c1cc81110e6a1cc431183290b5d010e0e980dd008e1b3c9ec403f8022029c0c394a3170e4f64114944d23f62c345b48b8112d6019409e87350e6219f406f80b8807b061c00886dd1c7e00c46898c96806300445cc40138a9a00f40098079008600fc01882f903a64bec41d88cd126a0cc4026915300ba4cf42a681d305f220ec49a92fb119a0cc4026915300ba004c0088e2b101238b4270822280bb004c1a680111a4204c49ac8dee809b004c0088df3267a38ba018c03f007a01e402180130062013499e8b7e809b00440098331119a235c5c892f5100a20241be82c3168d00c60218011172a454c59a828d061e259403c836700260d345b3853100ba0cf45bf833109fa124446788d72b320e049ec82290472201439887350cfa038406f813d089600c425a84b705861bc4087825d172500fe01e8079013651d41f5803f0a5e0274026409b80f2010c009854d013602c48a9826324c224d4440933d002602fc1a69319165a4d6405a40bf84b615c459640b18136010c009854d002202c45cd933d00222db41d08345006102c6009801104b615c459d8b6d067e050c081409b808601e42a6809b04c6498449a888106622d8c0588b8307ee2d0a04dc079008600445c2833111ae201404d80b117360b0c5a640b1802600442ed409b8022010c27e854d16da026c5cd80b10061026e00880430a5e01e41b384fd0452050c59d8089851a0c3c009834d0022049c2a291e920ae52f4115403d807a026c05f8089018205ec21580cb031e31ea065c36b0f22153429784fd092251349ec91fb20be1cd406c8066818300f40c78089013602fc060852f18d503061b583910a9a045c6234089817e004401e809b192a02240c78c80811314bc04440bf813602fc01e818f05f251d497d88cd001a139c1988dfe817f02fc0088e1c817f026c01e83eb0a5e02760c780111c09026e582817b008a00f45ba854d24c224d44408331001a0f845b7404580222dea01ec54d030e00f4022839104d2026c3c7879b0a660d241e88563119a233c98287a10f461bd4379809d06d650dc27281b908aa173c31084210b5614d42fc409d8722004463485351929026e04d8c5b030e008c10688cd25f65424134836b0a6201a427294370b9e1cbc39884db013902e622580b2813b083446681b901b2036c1c880af013a3142057c53106d61534348409d8122454c10688cd25f6542409c8c4f1866027418b871102521e2426483c107f50276298854d041a23340dc879120be107497d9509027a233c11c83911332312422584b70166044c15082a90039026e0088c69192a14c4044c3910a9a0044053811718a501160c3801105f2074c06e883510764c1449a80450f3614cc01f83d10c6637cc6658a5d232e4c6c1a480910e621cd433e87a10f461bd42f78152808b0be441d893525f6233406e81d30a9a00440269475232e37c46f1872f0e720cc41c5800d1a4237bc0988da506aa0c5ca0787110a7a4134022404d85f2) (q (ReplayFast.packedGroup 6 0x44429305250d00fe1a484c706ed00f62a18317050215b441381bd0c324f4c06881f70092015483094ff016e11a201cd553037a0acc047402f800a00b40178005068200acabf800a805f00ac017803380023852017c02f001500c60638008805f041c0008e16805b00041a08551036234b2015c0011c2500767d887a080170004005801d0402001a014c0010032004c9758b33003f454c5c7401d8002335a00cc00105a5004e0008200802300041008b8a801f49945be400d85061afa005c00b000231ba005c005068215441dc800780022dca002cd750003004c006817b003200146ca818f1bda1e7c1e983bf021e049408d800106d6002c003852f0a660c1c6748481068200741bd400782f6063c009800d1bda0f4c1df879f021e00048a9811b024a36540038d2f07ee00f46554007885605ec009824d000e032c6728e2d153607ba005c17b22a60034008817f0016001c64d812f01fe065a005c00f196d001e1b5800d0026120421a80690e5e035c316801e80030034000817b0022001c1af85ad0a9200443f485490022045c72780ff1c5d001e0088d89000e32e2002c17b001a006400285310a5e14cc0059153005234746928cff00561b1ca858191193d00ae0bd800b22a600142988cff0a6634941b5800d0d520074691837b047e0d0464f4029803200ac005401d9106222c0dc8a128017001429880111bad00160bd85490026003410583530122093400880050f220dac8a980310472007434e827f005a00a401780330072545c8178d450ac6002c33a85cf0e62035c06c88cd04ee4bec0dc83332a1204f426d887d0c46019c34088f50516208c0398345195627d4093831d29c216ac16582e9072e13e201cc02d02f600148a98144801705ec8a9836b0a92004c1268563119a002c0dc80af1a4900ce0178029005a05ec00291531a461ca46a7402f805200b400e817b000a00c411c88a922a61e442a4800d086e348c23b820d2a2e40bc6a288cd0b9e1cc406d80d925f606e4a84813d09b621f431180af005d00a6016800d0026007413f869d02f60014018823906d6454c3c885490416093400880290066275c67f819708ee0834034943709ca233400580db01b21cd439892fb0372170c64d950906660c7409e84db29c247a443e812f0de2188c242403382f6454c6844029886e342200ec17b000a00c411c88a922a61e442a4800d0002004400e802d1a5e12041fb803d086a545c6a285630e5e1cd4398867701b6036446692fb03725424304813d09b60c0c43e80290fc627d46a78d2519561774174844b111e02ca014c17b0a92158c4688801001a00bc11f8c9f136a00a4651854f0e2217b2017c17b001a00443968d2313de32a438f80291a7100b6002802b80265554006401d82f6001401882391152454c1b587910a9200340008011003a34bc24084350ac601a4272872f0cca1cd439889d719fe233406d80d90cee4bec0dc9509027a136c43e802b0fc6065c29a863b193605bc18e888e805705ec2a4800d06a60044014812f02524db43888817017613243188393007100a6225842f032602ca00ec00502f60dac2a48013005a158ca1b88cd0e5e4beca848139005632cc009800d000a0dac016806901ae082c1b6817b0a92158c4669529038e1e44a1b92fb2a12136c43e841b00521394311872f027200ac09e81b90e621cd406c80db00624c1411c8091049a00bc0288317001e1d945d4845b0a6a0a1c0378a1f1b0e00cc225801d01660aa425b402f821a35aa014c5450d7a005e031801700dd001601f8005002211ac26e8e22800b0014006817b002210dc0148143014a156a014c013001a0d4c27f80c90052151425585bf005e004469a402f84160db4307808f0085001601f835f02f615240228005008e014c01781430452156c27e848108ee0132017c0111aa2349c3258d4c800b011401f835f002600341a9801100b600bc0938917061e0012017ccf919a200bc67e405b80220d7c0bd85490682045c1b28df2808b00fc1af817b0a9200340088045008e014c11f8e2080a7004437587251959011e1af854900220d0408b81b11a990116008808919be045c70e404384fe082c1b6860f027607241788093048900fe0088d7c80332ddc0228013001a05ec01f804706c2010c1058353000200448a98053031e4db4099805d26320fdc0288d2f162609fc18e8719078a0cf400c86ab06660a449b180f280a705ec02291530026003401f8047008609f402d80f51672014c598405b84fa2c9458e8053868a0592023cb1501ea454c59440458086004c006803f02f600445938b9b1bda03d42998b3b028611ac2ad4043801a00fc11f8b1a807f004c0bd80450682152401f829b00860d84023818f263201440368791049a00c422a81ee80a300341a9936d019204cc094818f0a7e004c105836d023e06a4031872f038250dca5f809904fe1562023c27d02f60d841a0879100260934018845503de05ec00680132aaa027a022c043007e00340bd805b0331010e01f829b02f61524009800d04160d4c0088b9b069203fc5c2853f031e04a49b68b4d011a03240d8827f16760db408f8063297e070201fc29b002600341a982510a8a0efc5a0803f0e2204a49b68133102e132406491510572436424b81d500c500fe0068013077e528c01f8341035e) (ReplayFast.packedGroup 6 0xaea006c00d02ce008400a800b004600ac3aa801706e601543cf801e801b008400a800b004600ac3aa801706e60154022801b001e1d44397800d02d2401c00084f30a8e004441d89352846385a010c0010056002c01180150036005c3aa800f0b1215b4015831f0002005401583530042002c01180170eaa0dcc15d801b001e162404b8300802b000400b800d0036002c011802b06a60054211800f0b1200a413f802d02ba056c0a482d700fe1be4078864d0d821b14172402d852613da014c0010036005c00580230056003400a8423001e16241a9802902aa052416b81750a36157403740298016008c00a802b001a108c00b8373008a006c1a984f7274e0314017934111261e7c0ba85850af2007c0c6872b02ce1e2200ac001002e003400d800b004600ac00a814d09ee4e9c06280770846003c2c480290ada007a014c3531b2a034c1f0865f08d24ed49c385b30f11007e000801b002e00ac006800b0046108c0078589090e007c0b5828301e1007e0b48303007a001200bc00d0016008c01583530aaa1d3400f8029002e05740ad815502921e7c16b936d02ea146428d84f100de00b40f0882c805b230c0d1805901da07ea014c00b004600ac01487d900ae0c7c09640298002006c00580230056007c3a685550102053427b84f52aae1ad4003849900ee0f2c06293a7002a1e54006835300121234002807d02d6058c40180f1076a00a4309877b03ca0104107824b0c6200040168c2d0b360004679402d80020c8407780330086338a014c78928d616fc60c401f8e9a15540a784cd2732020c00b400d8002006c01583530016008c006801f005a1d543a38031001e162413f81890d8601fc0b5802902922492014c20b06660c7c05083010891003e0008b1f168a2e3c599802906821adc1f0800e806305341e48084805b000400f800d0036002c011802b06a63914016814f02ba056c0aa81490f3e0b5c014858904fe185c36180f10d8a1e2a016c0010016008c722801f001a082c00d835309ee4e9c06283c7005e05d43cf8151073e0b5c19982970052162413f80930e8601ea014c0010016008c58f8b45171a2e3c5998b6506821adc29c800f27aa4c5200fc00d0016008c0158353015615543a68e45002e053c0ae8149021100360058023001a053c015815d06a6006c00f802d06e601140aa814905ae05d428b8028801b002c01183530056006c00f802d00721d543a8874706e600c430b804d00aa014401d800c807b130401e403b86a64db434d857b063e00ea02ac353024a046c017852907590136005802300561d541b980450c2e1d1c3a880cf02d60e7c17d833b009a0034028c7772a6501360b580d3019e05c400580230056185c3a8869b0b1615ec8b1804d00a24ea43b9953280a30eec282803a809b185c1a9876f0d76172c9d48410808b0d4c28c849b01520b3a01cc00b00460d4c015801b003e00b400b84f7274e031428f83c7005e05d40678151073e0b5c17d82eb052e00c404980390c5e0acc020403d8642220c97d8010801f000458f800f171900e60058023005613dc1e38353018a05d4067879f0d3615ec01c81cf080a01f201cc61707761cac355878302ce172c20c403180021624003402f824a046c037402d804239141e480990eaa0dcc15d831f0c3a069420b8415020a16f4a36401f8036002c011802b06a615543a68e45003e005c0ae815502920b5c0ba85190053146c15e806f034615a200bc4f5274e031424d8016803f1d3417b8375062a1cfc22b401b8016008c015823506f2067427b93a7003e108c014820b00363ea490381f5073e1e9a00dc54500c200841e5808300ee067c00d81f5003a142a00dc545033e018421b879306a624b43b5801b0efa1dec13281fc8053000421b9539000e00141af84c1002220ec49a87bb1c2d007e0058023005608d41bc93a709ee06742a280610a3a10dc1e3819f003e1dec00e8697077e0484245948a803f08d41bc84f7078e39142a280610ed6025424e833905ae0fbc031401d8e061e94a42804080330004018401180024cfc637400b800200b41008001005a002c00880a31666007c000802d001600440518b3302862d1400e8af3003213540388b88803b00040168201000200b4093879f0016006400880a3168a2d9459983450a7200a45c7801d0de2143a014c001005a002c5a2835f0022028c59981430aa20064093879f16ca00a40be80d7063a4c041b8819b26dd00a6000883510764c1449a858717121bf48bb8b8e803300a400c802c805300b4005801101461e6c0144011802200b60008cd7000a00b4015800b008a00bc1e9803c805f002c0158005008a00bc003803900024b4402688e31b9d0136000824d17d2262c2a98c1a80730db41a9820b0c1e00e2022c00100560c5c005836d000a00bc3cd8045009a1624232874f0c5a0344028855106be014c2da888325f6010c0bc857526d9014e0008bf680a300043cd85890e9e1e7c0aa856e809b000418b800b0f362e240268af300a21bc437b8b7d025251dc26481dd16ae0ebc28f84950d9a1f8c0b686e880a318f483a847912550136000835f07c256ac5be4045800200ac18b800b000a00bc3cd80070b1211943a7862d008a30540239579009314e46e74047800224ac40285b517ed01161a982d726da0d241af837b0087))) (q (ReplayFast.packedGroup 4 0xd7c1bd80010012048400e86310bc61dec00a8dae803b000444288a900a636bc7088dfd1b9e02f409540198016008c01580190142122c9a1401b8982461200cc7db004e022a00bc305007d00561fc82b1002a0fd41f892a4802b0ff4a87400f80025602006c0010016008c0158353001a006c00a874d06f21d54007858903121b0c2b690cc802b006c105800d0016008c0158353002a005c13f801d02ba056c0aa814905ae01fc124817500d6193428c8517003213c200ec27f04da002c011801504160d4c27b80c5097a433403f936d0df209240ba864d1222058c0b0801984e2186416882d50d8a106200bc0010056003400d800b0046005400b80190b122e3caaa800e8033082c1a9800b00460dc437e882d097a433444a868d04b209bc03f8249099a19a42a1831a802f002c011802b001a005400d820b06a6151411a84370a3a0efc27b93a70916048425e90cd02ea00940b080070032005c9a182d12682161422282990f4a00d200bc54500c208d4266836d059209bc37d8016803703ac0064017803a1daa00ac14d084d0036000802b06a6002c011801b002e00543aa8747001e16240c48021001a082c13f86c300fe05ac0a4892506661c1c224400d8002008400d80170016008c01580150eaa003c2c4835306e6439400681490566) (q (ReplayFast.packedGroup 3 0x4c6c33b82e309be34b2001c02b001a002c0118003275214740008d75229a1bc40198001008e01243d040038006003400280098002011c70a928719ad000e000800b004600ac00681210032000c5a28b5716fa002412a84390efe059c2438014801300045ab8b65072a2bcc0058023091e012c5c48b8f08e218fc30f92a3253e4a6c44487a510020bbc0f480148007002c011802b006e00040908019001a013c015848f001200745e88cb51b0235646c98d67072a11fc31f831f24de000c94f82a50f4a4a8200ec00d0056048400c800f003a00040b082a30176021c007835f06f6222440e80fd08e643e46f4401d891e) (ReplayFast.packedGroup 2 0x2004c0034001800a003c001802b001a002c011800902524ea4a7786f108460d7c0008bf70002385466b80171a590026007800d0011003e0008b73000200ac00580230006030c0ce840f0a3a00346ba835f0002003c1bd888325ea4bec26080110036014c5368e111c2e335c6fe80d901b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38529 : (runProg 6 (evenMask 217) (s38529,get4 s38529 0) p38529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,(R Z6925 u108 108),(R u1 Z3 1)⟩,⟨Z1042,(R Z4518 u96 96),Z7606,Z1042⟩,⟨Z1845,Z5488,Z1845,Z1845⟩,⟨Z2660,(R (R (R Z5820 u39 39) u60 60) u103 103),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z129 65),Z3613,(R Z7107 u24 24),(R u65 Z129 65)⟩,⟨(R u84 Z1234 84),(R (R (R Z4640 u39 39) u60 60) u103 103),(R Z7722 u64 64),(R u84 Z1234 84)⟩,⟨Z2050,Z5571,Z2050,Z2050⟩,⟨(R Z2810 u39 39),Z6084,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),Z3827,(R Z7241 u108 108),(R u1 Z408 1)⟩,⟨Z1412,(R Z4816 u72 72),Z1412,Z1412⟩,⟨Z2247,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2247,Z2247⟩,⟨(R Z2972 u60 60),Z6436,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4326 u96 96),(R Z7494 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,(R (R Z4886 u60 60) u72 72),Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R (R Z5733 u96 96) u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3096,(R Z6688 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3399,(R Z7000 u64 64),(R u65 Z25 65)⟩,⟨(R Z1117 u24 24),(R Z4546 u96 96),(R Z7641 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1894 u39 39),Z5505,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2682 49),(R (R (R Z5836 u39 39) u60 60) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3649,(R Z7127 u64 64),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1317,(R Z4662 u60 60),Z7745,Z1317⟩,⟨Z2136,(R (R Z5590 u39 39) u103 103),Z2136,Z2136⟩,⟨Z2843,Z6180,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z491 78),Z3874,(R Z7308 u24 24),(R u78 Z491 78)⟩,⟨(R u29 Z1468 29),(R Z4834 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z5676,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2992,Z6500,Z2992,Z2992⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4390 u39 39) u103 103),(R Z7530 u64 64),(R u84 Z920 84)⟩,⟨Z1735,Z5421,Z1735,Z1735⟩,⟨(R u49 Z2527 49),(R Z5752 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3181 u64 64),(R Z6772 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z7054,(R u1 Z43 1)⟩,⟨Z1141,Z4582,(R (R Z7659 u24 24) u64 64),Z1141⟩,⟨Z1950,(R Z5529 u60 60),Z1950,Z1950⟩,⟨Z2751,(R (R Z5863 u60 60) u112 112),Z2751,Z2751⟩⟩,⟨⟨(R Z269 u14 14),Z3730,Z7150,(R Z269 u14 14)⟩,⟨Z1350,(R (R Z4698 u60 60) u112 112),(R Z7780 u108 108),Z1350⟩,⟨Z2182,(R Z5614 u60 60),Z2182,Z2182⟩,⟨Z2878,(R Z6248 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z530 15),(R Z3994 u72 72),Z7329,(R u15 Z530 15)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),(R Z5695 u60 60),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3023 u60 60),Z6552,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z969 84),Z4436,(R (R Z7551 u64 64) u108 108),(R u84 Z969 84)⟩,⟨(R Z1787 u39 39),Z5447,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),(R Z5783 u60 60),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3245,(R Z6838 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,Z7087,(R u1 Z91 1)⟩,⟨Z1181,Z4619,(R Z7680 u24 24),Z1181⟩,⟨Z1971,(R Z5554 u112 112),Z1971,Z1971⟩,⟨Z2777,Z5996,Z2777,Z2777⟩⟩,⟨⟨(R u15 Z317 15),Z3774,(R Z7208 u108 108),(R u15 Z317 15)⟩,⟨Z1374,Z4730,(R Z7825 u108 108),Z1374⟩,⟨Z2211,Z5632,Z2211,Z2211⟩,⟨(R u49 Z2901 49),Z6372,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4030 u72 72) u112 112),(R Z7361 u64 64),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5716 u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3045,Z6612,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1026 84),Z4487,Z7589,(R u84 Z1026 84)⟩,⟨Z1823,Z5471,Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z5801,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R (R Z3313 u96 96) u112 112),Z6859,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R Z6952 u108 108),(R u1 Z9 1)⟩,⟨Z1065,(R (R (R Z4524 u39 39) u96 96) u103 103),Z7610,Z1065⟩,⟨Z1854,Z5492,Z1854,Z1854⟩,⟨(R u84 Z2664 84),(R (R Z5824 u39 39) u103 103),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z148,Z3617,(R (R Z7111 u24 24) u108 108),Z148⟩,⟨(R u29 Z1255 29),(R (R Z4644 u39 39) u103 103),(R Z7731 u64 64),(R u29 Z1255 29)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5575,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2820,Z6104,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R Z7250 u108 108),(R u65 Z446 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z4820 u72 72),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5660 u60 60) u96 96),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2978,(R Z6452 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4347,(R Z7504 u24 24),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4894 u72 72) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z5737 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3102 u108 108),(R Z6708 u64 64),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R Z7015 u64 64),(R u65 Z29 65)⟩,⟨(R Z1121 u24 24),Z4556,(R (R Z7645 u24 24) u108 108),(R Z1121 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z5513 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2714 113),(R Z5846 u112 112),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3668,Z7133,(R u1 Z201 1)⟩,⟨Z1326,Z4670,(R Z7751 u108 108),Z1326⟩,⟨Z2147,(R Z5595 u60 60),Z2147,Z2147⟩,⟨(R (R Z2866 u24 24) u64 64),Z6196,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z3878,Z7312,(R u78 (R u76 Z498 76) 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4838 u72 72) u96 96),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2325 109),(R (R Z5680 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2996,Z6516,Z2996,Z2996⟩⟩,⟨⟨(R u84 Z924 84),Z4406,Z7534,(R u84 Z924 84)⟩,⟨Z1750,(R Z5426 u112 112),Z1750,Z1750⟩,⟨(R u49 Z2531 49),Z5760,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3200,Z6798,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,Z7059,(R u65 Z64 65)⟩,⟨Z1145,Z4588,(R Z7663 u24 24),Z1145⟩,⟨Z1956,(R Z5535 u96 96),Z1956,Z1956⟩,⟨Z2762,(R Z5868 u112 112),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z281 78),Z3741,Z7165,(R u78 Z281 78)⟩,⟨Z1355,(R Z4706 u112 112),(R Z7793 u64 64),Z1355⟩,⟨(R Z2186 u108 108),Z5619,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2882,(R Z6268 u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4006 u72 72) u96 96),(R Z7333 u24 24),(R u76 Z542 76)⟩,⟨(R u29 Z1507 29),(R (R (R Z4856 u60 60) u72 72) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),(R Z5700 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3029,(R Z6567 u64 64),Z3029,Z3029⟩⟩,⟨⟨Z980,(R Z4450 u112 112),(R Z7569 u24 24),Z980⟩,⟨Z1800,Z5452,Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z5788,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3257,Z6842,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R Z7094 u64 64),(R u1 Z101 1)⟩,⟨Z1186,(R (R Z4627 u39 39) u103 103),(R (R Z7686 u24 24) u64 64),Z1186⟩,⟨Z1975,Z5558,Z1975,Z1975⟩,⟨Z2781,Z6008,Z2781,Z2781⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3797,Z7218,(R (R Z349 u72 72) u103 103)⟩,⟨Z1386,(R (R Z4802 u72 72) u96 96),Z7844,Z1386⟩,⟨Z2232,Z5636,Z2232,Z2232⟩,⟨(R u113 Z2933 113),Z6388,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4036 u72 72),Z7365,(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1568 29),(R (R Z4873 u60 60) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R Z5721 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3049,(R Z6636 u108 108),Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4496 u112 112),Z7593,(R u84 Z1030 84)⟩,⟨Z1827,(R Z5476 u112 112),Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R Z5807 u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3317,(R Z6864 u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R Z6974 u24 24),(R u1 Z15 1)⟩,⟨(R u93 Z1082 93),(R (R Z4534 u96 96) u112 112),Z7625,(R u93 Z1082 93)⟩,⟨(R Z1865 u108 108),(R Z5496 u60 60),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2668,(R (R (R Z5828 u39 39) u103 103) u112 112),Z2668,Z2668⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3633,(R (R Z7117 u24 24) u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1287 93),Z4651,Z7736,(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R Z5581 u60 60),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2834 u103 103),Z6120,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z469,Z3852,(R Z7264 u64 64),Z469⟩,⟨Z1443,(R Z4825 u72 72),Z1443,Z1443⟩,⟨(R u45 Z2303 45),Z5666,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2984,(R (R Z6468 u24 24) u108 108),Z2984,Z2984⟩⟩,⟨⟨Z883,Z4362,(R (R Z7511 u24 24) u64 64),Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4898 u60 60) u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z5742 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6730 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,(R Z7035 u64 64),(R u65 Z34 65)⟩,⟨Z1131,Z4565,(R Z7650 u24 24),Z1131⟩,⟨Z1936,Z5520,Z1936,Z1936⟩,⟨Z2734,(R Z5850 u60 60),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z3708,Z7139,(R u65 Z226 65)⟩,⟨Z1330,(R Z4676 u112 112),Z7761,Z1330⟩,⟨Z2153,(R Z5599 u96 96),Z2153,Z2153⟩,⟨Z2870,Z6212,Z2870,Z2870⟩⟩,⟨⟨(R u78 Z502 78),Z3882,(R Z7320 u24 24),(R u78 Z502 78)⟩,⟨(R u93 Z1488 93),(R Z4842 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z5684 u39 39) u60 60) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3011,(R Z6532 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z934,Z4414,Z7541,Z934⟩,⟨Z1756,Z5433,Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3208,(R Z6821 u24 24),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,Z7064,(R u65 Z68 65)⟩,⟨Z1167,Z4594,(R (R Z7667 u24 24) u108 108),Z1167⟩,⟨Z1962,(R Z5540 u96 96),Z1962,Z1962⟩,⟨Z2769,Z5960,Z2769,Z2769⟩⟩,⟨⟨(R u78 Z291 78),Z3761,(R Z7171 u64 64),(R u78 Z291 78)⟩,⟨Z1359,(R Z4711 u60 60),(R Z7799 u108 108),Z1359⟩,⟨Z2193,Z5624,Z2193,Z2193⟩,⟨Z2886,Z6284,Z2886,Z2886⟩⟩,⟨⟨Z554,(R Z4014 u72 72),(R Z7337 u24 24),Z554⟩,⟨(R u93 Z1533 93),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5707,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3033,Z6580,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4459 u60 60),(R Z7574 u24 24),(R u84 Z1018 84)⟩,⟨(R Z1814 u103 103),(R (R Z5459 u96 96) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z5792 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3261,Z6850,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7098,(R u65 Z115 65)⟩,⟨Z1195,(R (R (R Z4631 u39 39) u103 103) u112 112),(R Z7690 u108 108),Z1195⟩,⟨Z2042,(R (R Z5562 u39 39) u103 103),Z2042,Z2042⟩,⟨Z2785,Z6024,Z2785,Z2785⟩⟩,⟨⟨Z357,Z3813,(R Z7230 u24 24),Z357⟩,⟨Z1402,(R Z4806 u72 72),Z1402,Z1402⟩,⟨(R Z2236 u108 108),(R Z5643 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2946,(R Z6404 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4041 u72 72),(R Z7370 u108 108),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1594 93),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3080,(R (R Z6652 u64 64) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4502 u60 60),(R Z7598 u108 108),(R u84 Z1034 84)⟩,⟨Z1831,Z5480,Z1831,Z1831⟩,⟨Z2628,Z5812,Z2628,Z2628⟩,⟨Z3322,(R (R Z6868 u64 64) u108 108),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,Z6984,(R u65 Z21 65)⟩,⟨Z1101,(R (R Z4542 u60 60) u96 96),(R Z7635 u24 24),Z1101⟩,⟨(R Z1870 u108 108),(R Z5501 u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2672 84),(R (R (R Z5832 u39 39) u60 60) u103 103),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u76 Z176 76),Z3641,(R Z7121 u108 108),(R u76 Z176 76)⟩,⟨Z1304,(R Z4656 u112 112),(R Z7740 u64 64),Z1304⟩,⟨(R u109 Z2121 109),Z5586,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2838 u103 103),Z6136,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z483 u12 12),Z3861,(R (R Z7277 u64 64) u108 108),(R Z483 u12 12)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z4829 u72 72),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2314 109),Z5671,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2988,(R Z6484 u24 24),Z2988,Z2988⟩⟩,⟨⟨(R Z904 u20 20),(R Z4377 u96 96),(R Z7521 u64 64),(R Z904 u20 20)⟩,⟨Z1730,(R (R Z4902 u60 60) u72 72),Z1730,Z1730⟩,⟨(R u49 Z2523 49),(R Z5748 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6757 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,Z7043,(R u1 Z38 1)⟩,⟨Z1135,(R Z4572 u112 112),(R Z7654 u24 24),Z1135⟩,⟨Z1945,(R (R Z5524 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2747,(R (R Z5854 u60 60) u112 112),Z2747,Z2747⟩⟩,⟨⟨(R Z244 u77 77),Z3716,(R Z7144 u64 64),(R Z244 u77 77)⟩,⟨Z1343,(R Z4684 u60 60),Z7772,Z1343⟩,⟨Z2159,(R Z5607 u96 96),Z2159,Z2159⟩,⟨Z2874,Z6228,Z2874,Z2874⟩⟩,⟨⟨Z512,(R (R Z3942 u39 39) u103 103),(R Z7325 u108 108),Z512⟩,⟨(R u93 Z1493 93),(R Z4847 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z5690 u60 60),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3018,Z6540,Z3018,Z3018⟩⟩,⟨⟨(R Z959 u20 20),(R Z4426 u96 96),(R Z7545 u64 64),(R Z959 u20 20)⟩,⟨Z1762,Z5441,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z5768,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3234 u64 64),Z6830,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3524,(R Z7083 u24 24),Z87⟩,⟨Z1177,(R Z4603 u112 112),(R (R Z7671 u24 24) u108 108),Z1177⟩,⟨Z1966,Z5547,Z1966,Z1966⟩,⟨Z2773,Z5980,Z2773,Z2773⟩⟩,⟨⟨(R u15 Z302 15),Z3765,(R Z7176 u24 24),(R u15 Z302 15)⟩,⟨Z1366,(R Z4722 u60 60),Z7810,Z1366⟩,⟨Z2203,(R (R Z5628 u39 39) u103 103),Z2203,Z2203⟩,⟨Z2891,(R Z6356 u24 24),Z2891,Z2891⟩⟩,⟨⟨(R u76 Z594 76),(R Z4023 u72 72),(R Z7341 u24 24),(R u76 Z594 76)⟩,⟨Z1553,(R Z4864 u72 72),Z1553,Z1553⟩,⟨Z2440,(R (R Z5712 u96 96) u112 112),Z2440,Z2440⟩,⟨Z3038,Z6596,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4470 u96 96),Z7580,(R u84 Z1022 84)⟩,⟨Z1819,(R Z5463 u96 96),Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z5797 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3295,(R Z6855 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3586,Z7102,(R u65 Z125 65)⟩,⟨Z1199,(R (R Z4635 u39 39) u103 103),(R Z7704 u64 64),Z1199⟩,⟨Z2046,Z5566,Z2046,Z2046⟩,⟨Z2792,(R Z6056 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3823,(R Z7234 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1408,(R Z4811 u72 72),Z1408,Z1408⟩,⟨(R Z2240 u108 108),Z5649,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2966,Z6420,Z2966,Z2966⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4314,(R Z7489 u24 24),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z4881 u39 39) u72 72) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3087,Z6668,Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1038 84),Z4510,Z7602,(R u84 Z1038 84)⟩,⟨Z1835,(R (R Z5484 u39 39) u103 103),Z1835,Z1835⟩,⟨(R (R Z2652 u20 20) u60 60),Z5816,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3326,(R Z6882 u64 64),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R Z6931 u64 64),(R u1 Z5 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z4521 u39 39) u96 96) u103 103),Z7607,(R u29 Z1044 29)⟩,⟨Z1847,(R Z5489 u112 112),Z1847,Z1847⟩,⟨(R u84 Z2661 84),(R (R Z5821 u39 39) u103 103),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z130 65),Z3614,(R Z7108 u24 24),(R u65 Z130 65)⟩,⟨(R u84 Z1240 84),(R (R Z4641 u39 39) u103 103),Z7725,(R u84 Z1240 84)⟩,⟨Z2068,(R Z5572 u112 112),Z2068,Z2068⟩,⟨Z2815,Z6092,Z2815,Z2815⟩⟩,⟨⟨(R Z429 u13 13),Z3829,(R Z7247 u64 64),(R Z429 u13 13)⟩,⟨Z1413,(R Z4817 u72 72),Z1413,Z1413⟩,⟨Z2253,(R Z5656 u96 96),Z2253,Z2253⟩,⟨Z2973,Z6440,Z2973,Z2973⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4332,(R Z7500 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4887 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5734 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3099 u108 108),Z6696,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3401,(R Z7008 u64 64),(R u65 Z26 65)⟩,⟨(R Z1118 u24 24),(R Z4549 u96 96),(R (R Z7642 u24 24) u64 64),(R Z1118 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5506 u60 60),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2693 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z194,Z3651,Z7128,Z194⟩,⟨Z1321,(R Z4663 u60 60),(R Z7747 u64 64),Z1321⟩,⟨Z2139,Z5591,Z2139,Z2139⟩,⟨Z2846,Z6184,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z492 78),Z3875,Z7309,(R u78 Z492 78)⟩,⟨(R u29 Z1470 29),(R (R Z4835 u60 60) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R Z5677 u60 60),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,Z6504,Z2993,Z2993⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4392 u39 39) u103 103),Z7531,(R u84 Z921 84)⟩,⟨Z1736,Z5422,Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R (R Z5753 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3182 u64 64),(R Z6778 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,Z7055,(R u1 Z44 1)⟩,⟨Z1142,Z4584,(R (R Z7660 u24 24) u108 108),Z1142⟩,⟨Z1951,Z5530,Z1951,Z1951⟩,⟨Z2752,(R Z5864 u112 112),Z2752,Z2752⟩⟩,⟨⟨Z270,Z3732,(R Z7151 u64 64),Z270⟩,⟨Z1351,(R (R Z4700 u60 60) u112 112),(R (R Z7781 u64 64) u108 108),Z1351⟩,⟨(R Z2183 u108 108),Z5616,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2879,Z6252,Z2879,Z2879⟩⟩,⟨⟨(R u15 Z531 15),(R Z3998 u72 72),Z7330,(R u15 Z531 15)⟩,⟨(R u29 Z1502 29),(R (R Z4852 u72 72) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5697,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3024 u60 60),Z6556,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u84 Z970 84),Z4442,Z7559,(R u84 Z970 84)⟩,⟨(R Z1788 u39 39),Z5448,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,Z5784,Z2574,Z2574⟩,⟨Z3246,Z6839,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3533,(R Z7088 u108 108),(R u1 Z92 1)⟩,⟨Z1182,(R (R Z4623 u39 39) u103 103),(R (R Z7681 u24 24) u64 64),Z1182⟩,⟨Z1972,Z5555,Z1972,Z1972⟩,⟨Z2778,Z6000,Z2778,Z2778⟩⟩,⟨⟨(R Z323 u39 39),Z3783,Z7209,(R Z323 u39 39)⟩,⟨Z1376,(R Z4799 u72 72),(R (R Z7831 u64 64) u108 108),Z1376⟩,⟨Z2229,(R Z5633 u112 112),Z2229,Z2229⟩,⟨(R u113 Z2921 113),(R Z6376 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4032 u72 72) u112 112),Z7362,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z4869 u72 72),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z5717 u39 39) u96 96) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3046,Z6620,Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1027 84),Z4488,(R Z7590 u108 108),(R u84 Z1027 84)⟩,⟨Z1824,(R (R Z5473 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z5803,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R (R Z3314 u96 96) u112 112),Z6861,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3352,(R Z6958 u64 64),(R u1 Z10 1)⟩,⟨(R u93 Z1070 93),(R Z4526 u96 96),(R Z7611 u64 64),(R u93 Z1070 93)⟩,⟨Z1856,Z5493,Z1856,Z1856⟩,⟨Z2665,(R (R (R Z5825 u39 39) u60 60) u103 103),Z2665,Z2665⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3618,(R Z7112 u24 24),(R (R Z162 u12 12) u20 20)⟩,⟨Z1278,(R (R Z4646 u39 39) u103 103),Z7733,Z1278⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5576,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2822,Z6108,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R Z7256 u64 64),(R u65 Z452 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z4822 u72 72),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2297 45),(R Z5661 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,(R Z6456 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4349 u112 112),(R (R Z7505 u24 24) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z4895 u60 60) u72 72) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5739 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3103 u108 108),(R Z6712 u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,(R (R Z7021 u64 64) u108 108),(R u65 Z30 65)⟩,⟨Z1124,(R (R Z4559 u39 39) u103 103),(R Z7646 u24 24),Z1124⟩,⟨Z1924,Z5515,Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R Z5847 u60 60),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3672,Z7135,(R u1 Z206 1)⟩,⟨Z1327,Z4671,(R Z7752 u108 108),Z1327⟩,⟨Z2150,Z5596,Z2150,Z2150⟩,⟨Z2867,Z6200,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z499 76),Z3879,(R Z7313 u108 108),(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),(R Z4839 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5681 u39 39) u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2997,Z6520,Z2997,Z2997⟩⟩,⟨⟨Z926,(R Z4409 u60 60),(R Z7538 u64 64),Z926⟩,⟨Z1751,Z5427,Z1751,Z1751⟩,⟨(R u49 Z2532 49),(R (R Z5761 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3205,(R Z6805 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,Z7060,(R u65 Z65 65)⟩,⟨Z1146,(R (R Z4590 u39 39) u103 103),(R Z7664 u24 24),Z1146⟩,⟨Z1957,(R Z5536 u96 96),Z1957,Z1957⟩,⟨Z2763,(R Z5869 u60 60),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z282 78),Z3756,(R Z7166 u64 64),(R u78 Z282 78)⟩,⟨Z1356,(R Z4707 u112 112),(R Z7795 u64 64),Z1356⟩,⟨Z2187,Z5621,Z2187,Z2187⟩,⟨Z2883,Z6272,Z2883,Z2883⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4007 u72 72) u96 96),(R Z7334 u24 24),(R u76 Z546 76)⟩,⟨(R u29 Z1509 29),(R (R Z4857 u72 72) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),(R Z5701 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3030,(R Z6568 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z988,(R Z4452 u112 112),(R Z7570 u24 24),Z988⟩,⟨Z1811,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2578 49),(R (R Z5789 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3258,(R Z6847 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3555,(R Z7095 u24 24),(R u1 Z102 1)⟩,⟨Z1187,(R (R Z4628 u39 39) u103 103),(R (R Z7687 u24 24) u64 64),Z1187⟩,⟨Z1976,(R (R Z5559 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2782,Z6012,Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3799,Z7219,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1395,(R Z4803 u72 72),Z7846,Z1395⟩,⟨Z2233,Z5637,Z2233,Z2233⟩,⟨(R u113 Z2934 113),Z6392,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4037 u60 60) u72 72),Z7366,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z4874 u72 72),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2492 49),(R (R Z5722 u60 60) u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3050,(R Z6640 u108 108),Z3050,Z3050⟩⟩,⟨⟨(R u84 Z1031 84),Z4498,Z7595,(R u84 Z1031 84)⟩,⟨Z1828,Z5477,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z5809 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3318,(R Z6865 u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R (R Z6975 u24 24) u108 108),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),(R (R Z4536 u96 96) u112 112),(R Z7631 u64 64),(R u93 Z1083 93)⟩,⟨(R Z1866 u108 108),Z5498,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u84 Z2669 84),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u112 112),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3635,Z7118,(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1292 93),Z4652,Z7737,(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z5582,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2835,(R Z6124 u24 24),Z2835,Z2835⟩⟩,⟨⟨Z479,Z3854,(R Z7265 u108 108),Z479⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z4826 u72 72),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2304 45),(R Z5667 u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2985,(R Z6472 u24 24),Z2985,Z2985⟩⟩,⟨⟨Z900,Z4366,Z7513,Z900⟩,⟨Z1712,(R Z4899 u72 72),Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R (R Z5743 u96 96) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6736 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z7039,Z35⟩,⟨Z1132,Z4566,(R (R Z7651 u24 24) u64 64),Z1132⟩,⟨Z1937,(R Z5521 u96 96),Z1937,Z1937⟩,⟨Z2742,(R Z5851 u60 60),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z227 65),Z3710,Z7140,(R u65 Z227 65)⟩,⟨Z1337,Z4679,(R Z7767 u64 64),Z1337⟩,⟨Z2156,(R (R (R Z5600 u39 39) u96 96) u103 103),Z2156,Z2156⟩,⟨Z2871,Z6216,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z503 78),Z3883,Z7322,(R u78 Z503 78)⟩,⟨(R u93 Z1489 93),(R (R Z4844 u72 72) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R (R Z5685 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3012,Z6535,Z3012,Z3012⟩⟩,⟨⟨Z936,Z4418,Z7542,Z936⟩,⟨Z1759,(R (R Z5435 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2551 113),(R (R (R Z5765 u39 39) u60 60) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3209,(R (R Z6822 u24 24) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,Z7066,(R u65 Z69 65)⟩,⟨(R Z1169 u24 24),Z4595,(R (R Z7668 u24 24) u108 108),(R Z1169 u24 24)⟩,⟨Z1963,(R Z5541 u96 96),Z1963,Z1963⟩,⟨Z2770,Z5964,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z293 78),Z3762,(R Z7172 u64 64),(R u78 Z293 78)⟩,⟨Z1360,Z4714,(R Z7801 u108 108),Z1360⟩,⟨Z2197,(R (R Z5625 u39 39) u103 103),Z2197,Z2197⟩,⟨Z2887,Z6288,Z2887,Z2887⟩⟩,⟨⟨(R Z564 u79 79),(R Z4016 u72 72),(R Z7338 u24 24),(R Z564 u79 79)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z4861 u72 72),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5708 u96 96),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3034,Z6584,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1019 84),Z4462,(R Z7576 u24 24),(R u84 Z1019 84)⟩,⟨Z1815,(R Z5460 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2588 49),(R (R (R Z5793 u39 39) u60 60) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3263,Z6851,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3581,Z7099,(R u65 Z116 65)⟩,⟨Z1196,(R (R (R Z4632 u39 39) u103 103) u112 112),(R Z7696 u64 64),Z1196⟩,⟨Z2043,(R (R (R Z5563 u39 39) u60 60) u103 103),Z2043,Z2043⟩,⟨Z2786,(R Z6028 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z360,Z3818,(R (R Z7231 u24 24) u108 108),Z360⟩,⟨Z1404,(R (R Z4808 u72 72) u112 112),Z1404,Z1404⟩,⟨(R Z2237 u108 108),(R Z5645 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2953,Z6408,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4042 u72 72),(R Z7376 u64 64),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2497 49),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3082,Z6656,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4504 u60 60),Z7599,(R u84 Z1035 84)⟩,⟨Z1832,(R (R Z5481 u39 39) u103 103),Z1832,Z1832⟩,⟨(R Z2649 u60 60),Z5813,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3323,(R Z6873 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R Z6985 u108 108),(R u65 Z22 65)⟩,⟨Z1102,(R (R Z4543 u60 60) u96 96),(R (R Z7636 u24 24) u108 108),Z1102⟩,⟨Z1871,(R Z5502 u112 112),Z1871,Z1871⟩,⟨(R u84 Z2673 84),(R (R Z5833 u39 39) u103 103),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3642,Z7122,(R u84 Z177 84)⟩,⟨Z1307,Z4657,(R Z7741 u108 108),Z1307⟩,⟨(R u109 Z2122 109),(R Z5587 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2839 u103 103),Z6148,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z3866,Z7285,(R u78 (R u76 Z486 76) 78)⟩,⟨(R u84 Z1454 84),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2315 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2989,(R Z6488 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R Z905 u20 20),(R Z4378 u96 96),Z7522,(R Z905 u20 20)⟩,⟨Z1731,(R Z4903 u72 72),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z5749 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3158,(R Z6763 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,Z7044,(R u1 Z39 1)⟩,⟨Z1137,Z4574,(R Z7655 u24 24),Z1137⟩,⟨Z1946,Z5525,Z1946,Z1946⟩,⟨Z2748,(R Z5857 u60 60),Z2748,Z2748⟩⟩,⟨⟨Z247,Z3725,(R Z7145 u108 108),Z247⟩,⟨Z1347,Z4688,(R Z7775 u64 64),Z1347⟩,⟨Z2171,(R (R Z5609 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2875,(R Z6232 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z524 15),Z3959,Z7326,(R u15 Z524 15)⟩,⟨(R u93 Z1495 93),(R Z4848 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z5691,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3020 u60 60),(R Z6543 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z960 u20 20),Z4430,(R Z7546 u108 108),(R Z960 u20 20)⟩,⟨Z1763,(R Z5443 u96 96),Z1763,Z1763⟩,⟨(R u113 Z2555 113),(R Z5776 u60 60),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3235 u64 64),Z6831,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z7084,Z88⟩,⟨Z1178,(R Z4604 u112 112),(R (R (R Z7672 u24 24) u64 64) u108 108),Z1178⟩,⟨Z1967,(R (R Z5551 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2774,(R Z5984 u24 24),Z2774,Z2774⟩⟩,⟨⟨(R u15 Z305 15),Z3767,(R Z7203 u24 24),(R u15 Z305 15)⟩,⟨Z1368,(R Z4726 u60 60),(R Z7811 u64 64),Z1368⟩,⟨Z2205,(R (R (R Z5629 u39 39) u60 60) u103 103),Z2205,Z2205⟩,⟨Z2892,Z6360,Z2892,Z2892⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4024 u72 72),(R (R Z7342 u24 24) u64 64),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z4865 u60 60) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2446,(R Z5713 u96 96),Z2446,Z2446⟩,⟨Z3042,(R Z6600 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1023 84),Z4474,Z7585,(R u84 Z1023 84)⟩,⟨Z1820,(R (R Z5465 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2602 113),Z5798,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3301,(R Z6856 u108 108),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7103,(R u65 Z126 65)⟩,⟨Z1200,(R (R Z4636 u39 39) u103 103),Z7707,Z1200⟩,⟨Z2047,Z5568,Z2047,Z2047⟩,⟨Z2796,Z6060,Z2796,Z2796⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3824,(R Z7235 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1409,(R Z4812 u72 72),Z1409,Z1409⟩,⟨Z2241,(R Z5650 u60 60),Z2241,Z2241⟩,⟨(R Z2968 u60 60),(R Z6424 u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4318,Z7490,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z4882 u39 39) u72 72) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3089,(R Z6672 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u84 Z1039 84),Z4512,Z7603,(R u84 Z1039 84)⟩,⟨Z1836,(R (R (R Z5485 u39 39) u60 60) u103 103),Z1836,Z1836⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z5817 u39 39) u103 103),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3327,Z6887,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,Z6950,(R u1 Z7 1)⟩,⟨(R u29 Z1050 29),(R (R (R Z4522 u39 39) u96 96) u103 103),Z7608,(R u29 Z1050 29)⟩,⟨Z1848,Z5490,Z1848,Z1848⟩,⟨Z2662,(R (R Z5822 u39 39) u103 103),Z2662,Z2662⟩⟩,⟨⟨Z139,Z3615,(R Z7109 u24 24),Z139⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z4642 u39 39) u103 103),(R Z7726 u64 64),(R (R Z1251 u72 72) u96 96)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5573,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2817,Z6096,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),Z3830,Z7248,(R u65 Z434 65)⟩,⟨Z1414,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1414,Z1414⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z5658 u96 96) u112 112),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z2975,Z6444,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4341,(R Z7501 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4888 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z5735 u60 60) u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3100,(R Z6700 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,(R Z7009 u108 108),(R u65 Z27 65)⟩,⟨(R Z1119 u24 24),(R Z4550 u96 96),(R Z7643 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5507 u60 60),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z5842,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3663,(R Z7130 u108 108),(R u1 Z195 1)⟩,⟨Z1322,(R Z4664 u60 60),(R Z7748 u108 108),Z1322⟩,⟨Z2140,Z5592,Z2140,Z2140⟩,⟨Z2852,(R Z6188 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z3876,Z7310,(R u78 (R u76 Z496 76) 78)⟩,⟨(R u29 Z1472 29),(R Z4836 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),Z5678,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2994,(R Z6508 u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z922 84),(R Z4402 u112 112),(R Z7532 u108 108),(R u84 Z922 84)⟩,⟨Z1737,Z5424,Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z5757,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3195,Z6796,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R Z7056 u24 24),(R u1 Z45 1)⟩,⟨Z1143,Z4586,(R Z7661 u24 24),Z1143⟩,⟨Z1953,(R Z5533 u96 96),Z1953,Z1953⟩,⟨Z2754,(R Z5865 u112 112),Z2754,Z2754⟩⟩,⟨⟨(R Z271 u14 14),Z3733,(R (R Z7157 u64 64) u108 108),(R Z271 u14 14)⟩,⟨Z1353,(R Z4702 u112 112),(R Z7786 u64 64),Z1353⟩,⟨(R Z2184 u108 108),(R (R Z5617 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2880,Z6256,Z2880,Z2880⟩⟩,⟨⟨(R Z536 u12 12),(R Z4002 u72 72),(R Z7331 u64 64),(R Z536 u12 12)⟩,⟨(R u29 Z1504 29),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5698 u112 112),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3026,Z6560,Z3026,Z3026⟩⟩,⟨⟨(R u84 Z971 84),Z4443,(R Z7567 u24 24),(R u84 Z971 84)⟩,⟨Z1789,(R Z5449 u112 112),Z1789,Z1789⟩,⟨Z2575,(R Z5786 u60 60),Z2575,Z2575⟩,⟨Z3254,Z6840,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3534,Z7089,(R u1 Z99 1)⟩,⟨Z1183,(R (R Z4624 u39 39) u103 103),(R Z7683 u24 24),Z1183⟩,⟨Z1973,(R Z5556 u60 60),Z1973,Z1973⟩,⟨Z2779,(R Z6003 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3793,(R Z7215 u24 24),(R (R Z347 u72 72) u79 79)⟩,⟨Z1380,(R Z4800 u72 72),(R (R Z7832 u64 64) u108 108),Z1380⟩,⟨Z2230,Z5634,Z2230,Z2230⟩,⟨(R u113 Z2927 113),Z6380,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4033 u72 72),(R Z7363 u108 108),(R u76 Z605 76)⟩,⟨(R u29 Z1566 29),(R (R Z4871 u72 72) u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5718 u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3047,(R Z6628 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1028 84),Z4492,Z7591,(R u84 Z1028 84)⟩,⟨Z1825,Z5474,Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R Z5804 u60 60),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z6862 u64 64),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3353,Z6960,(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),(R Z4527 u96 96),(R Z7612 u108 108),(R u93 Z1076 93)⟩,⟨Z1857,(R Z5494 u112 112),Z1857,Z1857⟩,⟨Z2666,(R (R Z5826 u39 39) u103 103),Z2666,Z2666⟩⟩,⟨⟨(R Z163 u12 12),Z3619,(R Z7113 u24 24),(R Z163 u12 12)⟩,⟨(R u93 Z1281 93),(R (R Z4647 u39 39) u103 103),(R Z7734 u108 108),(R u93 Z1281 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5577 u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2828,Z6115,Z2828,Z2828⟩⟩,⟨⟨(R Z455 u77 77),Z3849,Z7257,(R Z455 u77 77)⟩,⟨(R u84 Z1441 84),(R (R Z4823 u60 60) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2299 45),(R Z5662 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2982,(R Z6460 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4350 u112 112),(R Z7506 u24 24),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4896 u72 72) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z5740 u60 60) u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3104 u108 108),(R Z6719 u24 24),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,Z7029,(R u65 Z31 65)⟩,⟨Z1127,(R (R Z4560 u39 39) u103 103),(R Z7647 u24 24),Z1127⟩,⟨Z1927,(R Z5516 u112 112),Z1927,Z1927⟩,⟨(R u113 Z2720 113),Z5848,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3675,Z7137,(R u1 Z207 1)⟩,⟨Z1328,(R Z4674 u112 112),(R (R Z7753 u64 64) u108 108),Z1328⟩,⟨Z2151,Z5597,Z2151,Z2151⟩,⟨Z2868,Z6204,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z500 76),Z3880,Z7314,(R u76 Z500 76)⟩,⟨(R u93 Z1485 93),(R Z4840 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R (R (R Z5682 u39 39) u103 103) u112 112),Z2329,Z2329⟩,⟨Z2998,Z6524,Z2998,Z2998⟩⟩,⟨⟨Z927,(R Z4410 u60 60),(R Z7539 u108 108),Z927⟩,⟨Z1752,Z5429,Z1752,Z1752⟩,⟨Z2548,(R (R Z5762 u39 39) u103 103),Z2548,Z2548⟩,⟨Z3206,Z6809,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,Z7062,(R u65 Z66 65)⟩,⟨Z1148,(R (R Z4591 u39 39) u103 103),(R Z7665 u24 24),Z1148⟩,⟨Z1960,(R Z5538 u96 96),Z1960,Z1960⟩,⟨Z2764,(R Z5870 u60 60),Z2764,Z2764⟩⟩,⟨⟨Z283,Z3758,Z7168,Z283⟩,⟨Z1357,(R Z4708 u112 112),(R Z7797 u108 108),Z1357⟩,⟨(R Z2188 u108 108),(R Z5622 u60 60),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2884,Z6276,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z547 76),(R Z4012 u72 72),(R Z7335 u24 24),(R u76 Z547 76)⟩,⟨(R u93 Z1531 93),(R (R Z4858 u72 72) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5704,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3031,Z6572,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1016 84),Z4456,(R (R Z7571 u24 24) u108 108),(R u84 Z1016 84)⟩,⟨(R Z1812 u103 103),(R Z5457 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z5790 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3259,Z6848,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,Z7096,(R u1 Z103 1)⟩,⟨Z1191,(R (R (R Z4629 u39 39) u103 103) u112 112),Z7688,Z1191⟩,⟨Z2030,(R (R Z5560 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2783,Z6016,Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3800,Z7221,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1396,(R Z4804 u72 72),(R Z7848 u64 64),Z1396⟩,⟨Z2234,Z5639,Z2234,Z2234⟩,⟨(R u113 Z2939 113),Z6396,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4038 u60 60) u72 72),Z7368,(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1590 93),(R Z4875 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),(R Z5723 u96 96),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3051,(R Z6644 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1032 84),Z4500,(R Z7596 u64 64),(R u84 Z1032 84)⟩,⟨Z1829,(R Z5478 u60 60),Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R Z5810 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3319,(R Z6866 u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R (R Z6981 u24 24) u64 64),(R u65 Z19 65)⟩,⟨Z1091,(R Z4538 u96 96),(R Z7633 u24 24),Z1091⟩,⟨(R Z1868 u108 108),(R Z5499 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u84 Z2670 84),(R (R (R Z5830 u39 39) u103 103) u112 112),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3637,Z7119,(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1293 93),(R Z4654 u112 112),Z7738,(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5583,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2836 u103 103),Z6128,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3855,Z7269,(R (R Z480 u12 12) u14 14)⟩,⟨(R u84 Z1448 84),(R (R Z4827 u72 72) u96 96),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5669 u60 60),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2986,(R Z6476 u24 24),Z2986,Z2986⟩⟩,⟨⟨Z901,Z4370,Z7514,Z901⟩,⟨Z1723,(R Z4900 u72 72),Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R (R Z5746 u96 96) u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6740,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,Z7040,(R u1 Z36 1)⟩,⟨Z1133,Z4567,(R Z7652 u24 24),Z1133⟩,⟨Z1942,Z5522,Z1942,Z1942⟩,⟨Z2743,Z5852,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z232 65),Z3712,Z7141,(R u65 Z232 65)⟩,⟨Z1341,Z4680,(R Z7769 u108 108),Z1341⟩,⟨Z2157,(R (R Z5603 u96 96) u112 112),Z2157,Z2157⟩,⟨Z2872,Z6220,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z504 78),Z3885,Z7323,(R u78 Z504 78)⟩,⟨(R u93 Z1490 93),(R Z4845 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R (R Z5686 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3016,Z6536,Z3016,Z3016⟩⟩,⟨⟨(R Z957 u20 20),Z4421,Z7543,(R Z957 u20 20)⟩,⟨Z1760,Z5437,Z1760,Z1760⟩,⟨(R u113 Z2552 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3211,(R (R Z6828 u24 24) u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R Z7067 u64 64),(R u65 Z70 65)⟩,⟨(R Z1170 u24 24),Z4599,(R (R Z7669 u24 24) u108 108),(R Z1170 u24 24)⟩,⟨Z1964,Z5542,Z1964,Z1964⟩,⟨Z2771,Z5968,Z2771,Z2771⟩⟩,⟨⟨(R Z296 u72 72),Z3763,Z7174,(R Z296 u72 72)⟩,⟨Z1362,Z4718,(R (R Z7802 u64 64) u108 108),Z1362⟩,⟨Z2198,(R (R Z5626 u39 39) u103 103),Z2198,Z2198⟩,⟨Z2888,(R Z6292 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z4018 u39 39) u72 72) u103 103),(R Z7339 u24 24),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1535 93),(R Z4862 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3035,Z6588,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1020 84),Z4466,(R (R Z7577 u24 24) u64 64),(R u84 Z1020 84)⟩,⟨(R Z1817 u103 103),(R (R Z5461 u60 60) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z5794 u39 39) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3291,Z6853,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,(R Z7100 u108 108),(R u65 Z117 65)⟩,⟨Z1197,(R (R Z4633 u39 39) u103 103),Z7697,Z1197⟩,⟨Z2044,(R (R Z5564 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2787,Z6036,Z2787,Z2787⟩⟩,⟨⟨Z366,Z3820,(R Z7232 u24 24),Z366⟩,⟨Z1406,(R Z4809 u72 72),Z1406,Z1406⟩,⟨(R Z2238 u108 108),(R Z5646 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2964,Z6412,Z2964,Z2964⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4046 u72 72),(R (R Z7382 u64 64) u108 108),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z4879 u39 39) u72 72) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2502 49),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3083,Z6660,Z3083,Z3083⟩⟩,⟨⟨(R u84 Z1036 84),Z4505,Z7600,(R u84 Z1036 84)⟩,⟨Z1833,(R (R Z5482 u39 39) u103 103),Z1833,Z1833⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z5814 u60 60),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3324,Z6876,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,Z6989,(R u65 Z23 65)⟩,⟨Z1114,(R (R Z4544 u60 60) u96 96),(R Z7638 u24 24),Z1114⟩,⟨(R u45 Z1879 45),(R Z5503 u60 60),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2674 84),(R (R Z5834 u39 39) u103 103),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3644,Z7125,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1309,Z4659,Z7742,Z1309⟩,⟨(R u109 Z2128 109),Z5588,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,(R Z6168 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z488 76),Z3868,(R Z7291 u64 64),(R u76 Z488 76)⟩,⟨(R u76 Z1455 76),(R Z4831 u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2316 109),Z5673,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2990,(R (R Z6492 u24 24) u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z906 u20 20),Z4381,Z7523,(R Z906 u20 20)⟩,⟨Z1732,Z5419,Z1732,Z1732⟩,⟨(R u49 Z2525 49),(R (R Z5750 u60 60) u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3179 u64 64),Z6766,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,Z7045,(R u1 Z40 1)⟩,⟨Z1139,Z4576,(R Z7656 u24 24),Z1139⟩,⟨Z1947,Z5526,Z1947,Z1947⟩,⟨Z2749,Z5859,Z2749,Z2749⟩⟩,⟨⟨Z263,Z3726,Z7146,Z263⟩,⟨Z1348,(R Z4694 u112 112),(R Z7776 u108 108),Z1348⟩,⟨Z2179,Z5611,Z2179,Z2179⟩,⟨Z2876,Z6240,Z2876,Z2876⟩⟩,⟨⟨(R u15 Z525 15),(R Z3990 u72 72),Z7327,(R u15 Z525 15)⟩,⟨(R u93 Z1497 93),(R (R Z4849 u72 72) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),(R Z5693 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3021 u60 60),(R Z6544 u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u84 Z967 84),Z4432,(R Z7547 u108 108),(R u84 Z967 84)⟩,⟨Z1765,Z5445,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z5777,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3242,(R Z6832 u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3527,Z7085,(R u1 Z89 1)⟩,⟨Z1179,Z4605,(R (R Z7677 u24 24) u64 64),Z1179⟩,⟨Z1968,Z5552,Z1968,Z1968⟩,⟨Z2775,Z5988,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z308 15),Z3769,Z7206,(R u15 Z308 15)⟩,⟨Z1369,(R Z4727 u60 60),(R Z7816 u64 64),Z1369⟩,⟨Z2209,(R (R Z5630 u39 39) u103 103),Z2209,Z2209⟩,⟨Z2893,Z6364,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4027 u72 72),(R Z7352 u64 64),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1555 29),(R Z4866 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),(R (R Z5714 u60 60) u96 96),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3043,(R Z6604 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1024 84),Z4476,(R Z7587 u64 64),(R u84 Z1024 84)⟩,⟨Z1821,(R Z5468 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z5799 u60 60),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3311 u112 112),Z6857,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7105,(R u65 Z127 65)⟩,⟨(R u84 Z1228 84),(R (R (R Z4638 u39 39) u60 60) u103 103),(R Z7711 u64 64),(R u84 Z1228 84)⟩,⟨Z2048,(R Z5569 u60 60),Z2048,Z2048⟩,⟨Z2802,Z6068,Z2802,Z2802⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3825,(R Z7236 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1410,(R Z4814 u72 72),Z1410,Z1410⟩,⟨Z2243,Z5652,Z2243,Z2243⟩,⟨(R Z2969 u60 60),Z6428,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4320,Z7492,(R u15 (R Z750 u13 13) 15)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4884 u72 72) u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3091,Z6676,Z3091,Z3091⟩⟩,⟨⟨(R u84 Z1040 84),(R Z4514 u96 96),(R Z7604 u64 64),(R u84 Z1040 84)⟩,⟨Z1837,(R (R Z5486 u39 39) u103 103),Z1837,Z1837⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R (R Z5818 u39 39) u103 103) u112 112),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3328,(R Z6889 u24 24),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,Z6951,(R u1 Z8 1)⟩,⟨(R u29 Z1051 29),(R (R (R Z4523 u39 39) u96 96) u103 103),Z7609,(R u29 Z1051 29)⟩,⟨Z1850,(R Z5491 u60 60),Z1850,Z1850⟩,⟨(R u84 Z2663 84),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z141,Z3616,(R Z7110 u24 24),Z141⟩,⟨Z1254,(R (R Z4643 u39 39) u103 103),(R Z7729 u64 64),Z1254⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5574 u60 60),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2818,(R Z6100 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z440 65),Z3843,Z7249,(R u65 Z440 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z4819 u72 72),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5659 u96 96),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2976,(R Z6448 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4342,(R Z7503 u24 24),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4891 u60 60) u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5736 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3101 u108 108),Z6704,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,Z7014,(R u65 Z28 65)⟩,⟨Z1120,(R Z4551 u96 96),(R Z7644 u24 24),Z1120⟩,⟨(R u109 Z1917 109),Z5508,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),(R Z5843 u112 112),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3665,Z7131,(R u1 Z200 1)⟩,⟨Z1323,Z4669,(R Z7750 u108 108),Z1323⟩,⟨Z2144,(R Z5593 u112 112),Z2144,Z2144⟩,⟨(R (R Z2864 u24 24) u64 64),Z6192,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z3877,Z7311,(R u78 (R u76 Z497 76) 78)⟩,⟨(R u29 Z1474 29),(R Z4837 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z5679,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2995,Z6512,Z2995,Z2995⟩⟩,⟨⟨(R u84 Z923 84),(R Z4404 u112 112),Z7533,(R u84 Z923 84)⟩,⟨Z1749,Z5425,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R Z5758 u60 60),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3196,Z6797,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z7058,(R u65 Z62 65)⟩,⟨Z1144,Z4587,(R Z7662 u24 24),Z1144⟩,⟨Z1954,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1954,Z1954⟩,⟨Z2757,(R (R Z5867 u60 60) u112 112),Z2757,Z2757⟩⟩,⟨⟨(R Z272 u14 14),Z3735,(R Z7162 u64 64),(R Z272 u14 14)⟩,⟨Z1354,(R Z4704 u112 112),Z7789,Z1354⟩,⟨(R Z2185 u108 108),Z5618,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2881,Z6260,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4005 u72 72) u96 96),(R Z7332 u24 24),(R u76 Z541 76)⟩,⟨(R u29 Z1505 29),(R (R Z4855 u72 72) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,(R (R Z5699 u60 60) u112 112),Z2382,Z2382⟩,⟨Z3028,Z6564,Z3028,Z3028⟩⟩,⟨⟨Z979,Z4448,(R Z7568 u24 24),Z979⟩,⟨Z1799,(R Z5451 u60 60),Z1799,Z1799⟩,⟨(R u49 Z2576 49),(R Z5787 u60 60),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3255,(R Z6841 u108 108),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,Z7093,(R u1 Z100 1)⟩,⟨Z1184,(R (R Z4625 u39 39) u103 103),(R (R Z7684 u24 24) u64 64),Z1184⟩,⟨Z1974,Z5557,Z1974,Z1974⟩,⟨Z2780,(R Z6004 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3794,Z7216,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1383,(R Z4801 u72 72),Z7835,Z1383⟩,⟨Z2231,(R Z5635 u60 60),Z2231,Z2231⟩,⟨(R u113 Z2928 113),Z6384,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4034 u72 72),Z7364,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z4872 u72 72),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5720 u96 96) u112 112),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3048,(R Z6632 u108 108),Z3048,Z3048⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4494 u112 112),Z7592,(R u84 Z1029 84)⟩,⟨Z1826,Z5475,Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z5806,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6863 u108 108),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R Z6970 u64 64),(R u1 Z12 1)⟩,⟨(R u93 Z1077 93),(R Z4528 u96 96),(R (R Z7617 u64 64) u108 108),(R u93 Z1077 93)⟩,⟨Z1860,Z5495,Z1860,Z1860⟩,⟨(R u84 Z2667 84),(R (R Z5827 u39 39) u103 103),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z164 u20 20),Z3620,(R Z7116 u24 24),(R Z164 u20 20)⟩,⟨(R u93 Z1286 93),(R (R Z4648 u39 39) u103 103),Z7735,(R u93 Z1286 93)⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5580 u112 112),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2831,Z6116,Z2831,Z2831⟩⟩,⟨⟨Z459,Z3850,(R Z7258 u108 108),Z459⟩,⟨(R u76 Z1442 76),(R Z4824 u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2300 45),(R (R Z5664 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2983,(R Z6464 u24 24),Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4352 u112 112),(R Z7507 u24 24),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4897 u72 72) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R Z5741 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6724 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R Z7030 u64 64),(R u65 Z32 65)⟩,⟨Z1128,Z4564,(R Z7648 u24 24),Z1128⟩,⟨Z1931,Z5519,Z1931,Z1931⟩,⟨Z2731,Z5849,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3679,(R Z7138 u108 108),(R u65 Z221 65)⟩,⟨Z1329,(R Z4675 u112 112),(R Z7758 u64 64),Z1329⟩,⟨Z2152,(R Z5598 u96 96),Z2152,Z2152⟩,⟨Z2869,(R Z6208 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z501 76),Z3881,Z7315,(R u76 Z501 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R (R Z5683 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2999,Z6528,Z2999,Z2999⟩⟩,⟨⟨Z928,Z4413,Z7540,Z928⟩,⟨Z1755,Z5430,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R (R (R Z5763 u39 39) u103 103) u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3207,(R Z6817 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,Z7063,(R u65 Z67 65)⟩,⟨Z1164,Z4593,(R (R Z7666 u24 24) u64 64),Z1164⟩,⟨Z1961,(R (R Z5539 u60 60) u96 96),Z1961,Z1961⟩,⟨Z2768,Z5871,Z2768,Z2768⟩⟩,⟨⟨(R u78 Z290 78),Z3759,(R Z7169 u64 64),(R u78 Z290 78)⟩,⟨Z1358,(R Z4710 u60 60),(R Z7798 u108 108),Z1358⟩,⟨Z2189,Z5623,Z2189,Z2189⟩,⟨Z2885,Z6280,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z548 76),(R Z4013 u72 72),(R (R Z7336 u24 24) u108 108),(R u76 Z548 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z4859 u72 72),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2394 45),(R Z5705 u60 60),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3032,(R Z6576 u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4458 u60 60),(R Z7572 u24 24),(R u84 Z1017 84)⟩,⟨(R Z1813 u103 103),(R Z5458 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3260,(R Z6849 u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,Z7097,(R u1 Z104 1)⟩,⟨Z1193,(R (R (R Z4630 u39 39) u103 103) u112 112),Z7689,Z1193⟩,⟨Z2041,(R (R (R Z5561 u39 39) u103 103) u112 112),Z2041,Z2041⟩,⟨Z2784,Z6020,Z2784,Z2784⟩⟩,⟨⟨Z354,Z3811,(R Z7229 u24 24),Z354⟩,⟨Z1401,(R (R (R Z4805 u39 39) u72 72) u103 103),(R Z7850 u64 64),Z1401⟩,⟨Z2235,Z5641,Z2235,Z2235⟩,⟨Z2942,(R Z6400 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4039 u60 60) u72 72),(R Z7369 u64 64),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1592 93),(R (R (R Z4876 u39 39) u72 72) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2494 49),(R Z5724 u96 96),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3079,(R Z6648 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4501 u60 60),Z7597,(R u84 Z1033 84)⟩,⟨Z1830,Z5479,Z1830,Z1830⟩,⟨Z2626,(R Z5811 u60 60),Z2626,Z2626⟩,⟨Z3320,(R Z6867 u108 108),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z6982,(R u65 Z20 65)⟩,⟨Z1095,(R Z4539 u96 96),(R Z7634 u24 24),Z1095⟩,⟨(R Z1869 u108 108),(R (R Z5500 u60 60) u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2671,(R (R (R Z5831 u39 39) u103 103) u112 112),Z2671,Z2671⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3639,Z7120,(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1299 93),(R Z4655 u112 112),Z7739,(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),(R Z5585 u60 60),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2837 u103 103),Z6132,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3857,(R Z7271 u64 64),(R (R Z481 u12 12) u14 14)⟩,⟨(R u76 Z1449 76),(R Z4828 u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2313 109),Z5670,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2987,(R Z6480 u24 24),Z2987,Z2987⟩⟩,⟨⟨Z902,Z4374,(R Z7515 u108 108),Z902⟩,⟨Z1729,(R (R Z4901 u60 60) u72 72),Z1729,Z1729⟩,⟨Z2522,(R (R Z5747 u60 60) u96 96),Z2522,Z2522⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6747 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R Z7041 u24 24),(R u1 Z37 1)⟩,⟨Z1134,Z4568,(R (R Z7653 u24 24) u108 108),Z1134⟩,⟨Z1943,Z5523,Z1943,Z1943⟩,⟨Z2746,(R Z5853 u112 112),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z233 65),Z3715,Z7143,(R u65 Z233 65)⟩,⟨Z1342,(R Z4683 u60 60),Z7770,Z1342⟩,⟨Z2158,(R Z5604 u96 96),Z2158,Z2158⟩,⟨Z2873,Z6224,Z2873,Z2873⟩⟩,⟨⟨Z505,Z3886,Z7324,Z505⟩,⟨(R u93 Z1492 93),(R (R Z4846 u60 60) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R Z5688 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3017,Z6539,Z3017,Z3017⟩⟩,⟨⟨(R Z958 u20 20),Z4422,Z7544,(R Z958 u20 20)⟩,⟨Z1761,(R Z5438 u112 112),Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3233 u64 64),Z6829,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,Z7082,(R u65 Z71 65)⟩,⟨Z1175,Z4600,(R (R Z7670 u24 24) u108 108),Z1175⟩,⟨Z1965,Z5544,Z1965,Z1965⟩,⟨Z2772,Z5976,Z2772,Z2772⟩⟩,⟨⟨Z300,Z3764,Z7175,Z300⟩,⟨Z1365,Z4719,(R Z7807 u64 64),Z1365⟩,⟨Z2199,(R (R (R Z5627 u39 39) u103 103) u112 112),Z2199,Z2199⟩,⟨Z2889,Z6352,Z2889,Z2889⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4019 u39 39) u72 72) u103 103),(R Z7340 u24 24),(R u76 Z593 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z4863 u72 72) u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z5710 u96 96),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3037,Z6592,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4469 u96 96),Z7579,(R u84 Z1021 84)⟩,⟨Z1818,(R Z5462 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R (R Z5795 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3292,Z6854,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3585,Z7101,(R u65 Z118 65)⟩,⟨Z1198,(R (R Z4634 u39 39) u103 103),(R Z7698 u108 108),Z1198⟩,⟨Z2045,(R (R Z5565 u39 39) u103 103),Z2045,Z2045⟩,⟨Z2789,Z6052,Z2789,Z2789⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3821,(R Z7233 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1407,(R (R Z4810 u60 60) u72 72),Z1407,Z1407⟩,⟨(R Z2239 u108 108),Z5648,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2965,Z6416,Z2965,Z2965⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4047 u72 72),Z7390,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R (R Z5728 u39 39) u96 96) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3085,Z6664,Z3085,Z3085⟩⟩,⟨⟨(R u84 Z1037 84),Z4506,Z7601,(R u84 Z1037 84)⟩,⟨Z1834,(R (R (R Z5483 u39 39) u103 103) u112 112),Z1834,Z1834⟩,⟨(R Z2651 u20 20),(R Z5815 u60 60),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3325,(R Z6877 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R Z6991 u64 64),(R u65 Z24 65)⟩,⟨(R Z1116 u24 24),(R Z4545 u96 96),(R Z7640 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z1880 45),Z5504,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2675,(R (R (R Z5835 u39 39) u60 60) u103 103),Z2675,Z2675⟩⟩,⟨⟨(R u76 Z182 76),Z3647,Z7126,(R u76 Z182 76)⟩,⟨Z1316,Z4660,Z7743,Z1316⟩,⟨Z2133,Z5589,Z2133,Z2133⟩,⟨Z2841,Z6172,Z2841,Z2841⟩⟩,⟨⟨(R u76 Z489 76),Z3873,Z7307,(R u76 Z489 76)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z4833 u72 72) u112 112),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2318 109),(R Z5675 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2991,Z6496,Z2991,Z2991⟩⟩,⟨⟨(R Z907 u20 20),Z4386,(R Z7524 u108 108),(R Z907 u20 20)⟩,⟨Z1734,(R Z5420 u96 96),Z1734,Z1734⟩,⟨(R u49 Z2526 49),(R (R Z5751 u60 60) u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3180 u64 64),Z6770,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,Z7047,(R u1 Z41 1)⟩,⟨Z1140,(R Z4578 u60 60),(R Z7658 u24 24),Z1140⟩,⟨Z1948,(R Z5527 u112 112),Z1948,Z1948⟩,⟨Z2750,(R Z5861 u60 60),Z2750,Z2750⟩⟩,⟨⟨(R Z268 u14 14),Z3729,Z7148,(R Z268 u14 14)⟩,⟨Z1349,(R Z4696 u112 112),(R Z7779 u108 108),Z1349⟩,⟨Z2180,(R Z5612 u112 112),Z2180,Z2180⟩,⟨Z2877,Z6244,Z2877,Z2877⟩⟩,⟨⟨(R u15 Z529 15),(R Z3993 u72 72),Z7328,(R u15 Z529 15)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4850 u72 72) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5694,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3022 u60 60),Z6548,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u84 Z968 84),Z4434,(R Z7549 u108 108),(R u84 Z968 84)⟩,⟨(R Z1786 u39 39),(R (R Z5446 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),(R Z5782 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3244,Z6836,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,Z7086,(R u1 Z90 1)⟩,⟨Z1180,Z4606,(R Z7679 u24 24),Z1180⟩,⟨Z1969,Z5553,Z1969,Z1969⟩,⟨Z2776,Z5992,Z2776,Z2776⟩⟩,⟨⟨(R u15 Z314 15),Z3773,Z7207,(R u15 Z314 15)⟩,⟨Z1370,(R Z4728 u60 60),(R (R Z7822 u64 64) u108 108),Z1370⟩,⟨Z2210,(R (R Z5631 u39 39) u103 103),Z2210,Z2210⟩,⟨(R u49 Z2895 49),Z6368,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4028 u72 72),Z7353,(R u76 Z599 76)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z4867 u72 72),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R Z2457 u16 16),(R Z5715 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3044,Z6608,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1025 84),Z4486,Z7588,(R u84 Z1025 84)⟩,⟨Z1822,(R Z5470 u60 60),Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z5800,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3312 u96 96),Z6858,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R Z7106 u64 64),(R u65 Z128 65)⟩,⟨Z1231,(R (R (R Z4639 u39 39) u60 60) u103 103),(R (R Z7717 u64 64) u108 108),Z1231⟩,⟨Z2049,Z5570,Z2049,Z2049⟩,⟨Z2809,Z6080,Z2809,Z2809⟩⟩,⟨⟨Z406,Z3826,(R (R Z7237 u24 24) u64 64),Z406⟩,⟨Z1411,(R (R Z4815 u72 72) u96 96),Z1411,Z1411⟩,⟨Z2244,(R Z5654 u96 96),Z2244,Z2244⟩,⟨(R Z2970 u60 60),Z6432,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z830,Z4322,Z7493,Z830⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z4885 u72 72),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R Z5732 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3093,Z6680,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4516 u96 96),(R Z7605 u108 108),(R u84 Z1041 84)⟩,⟨Z1838,(R (R Z5487 u39 39) u103 103),Z1838,Z1838⟩,⟨Z2659,(R (R Z5819 u39 39) u103 103),Z2659,Z2659⟩,⟨Z3331,Z6918,Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38529 ok38529)

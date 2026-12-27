import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s20237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084360455804573614104) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 140750642962500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 1062950674377408560) (lf 125908377247941) (lf 125908377247941)) (lf 16040927441)) (node (node (lf 40134926082057) (lf 1008923975550156840) (lf 40134926082057) (lf 40134926082057)) (node (lf 90671650296583557193433100) (lf 9002893888271801679880) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 130306155323589) (lf 3326217)) (node (node (lf 13959807116) (lf 10402988040) (lf 13959807116) (lf 13959807116)) (node (lf 9002839869819446395028) (lf 1044917583901753366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5973401625) (lf 3342663)) (node (node (lf 31337759285257) (lf 936833944711200790) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 127557845188696) (lf 1548459) (lf 1548459)) (lf 15906676933) (lf 112163273637928))) (node (node (node (lf 1204363) (lf 123156846313516) (lf 1204363) (lf 1204363)) (node (lf 31339370061863) (lf 1062977065811017832) (lf 31339370061863) (lf 31339370061863)) (node (lf 8486466154191170060422) (lf 1108004263508508720) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 134706483601589)) (node (node (lf 110511187370117) (lf 123156845674540) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637770711055) (lf 91268860657676) (lf 34637770711055) (lf 34637770711055)) (lf 184723389923400) (lf 3227941)) (node (node (lf 117110136283283) (lf 698140415009931276) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 118758262374436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1728715) (lf 3162479)) (node (node (lf 972878684850667668) (lf 2097307) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 828752495148138532) (lf 12953559213) (lf 12953559213)) (lf 16577798375) (lf 810743601377476654))) (node (node (node (lf 4630814725) (lf 1008900885134540830) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826474012186542088) (lf 107761266884616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 57730333745221) (lf 1153040264211398712) (lf 57730333745221) (lf 57730333745221)) (lf 1112522164304265398)) (node (node (lf 1206988890263601156) (lf 900818886755680308) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8781505959233624260750) (lf 17181032462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134704738771141) (lf 3178801)) (node (node (lf 47830836387863) (lf 698139315632504846) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 13288128560) (lf 3825655833) (lf 3825655833)) (lf 140752589668560) (lf 3539325)) (node (node (lf 855771350710796430) (lf 891803996086911014) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 7969885242734605287460) (lf 12819292335) (lf 12819292335)) (lf 15638012073) (lf 112163072270400))) (node (node (node (lf 2617368583) (lf 7895990182247599030312) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962452104) (lf 828737101985349640) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107132035269) (lf 8781623065464292442182) (lf 128107132035269) (lf 128107132035269)) (lf 140753999085758)) (node (node (lf 1171471) (lf 1008923977160769600) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 738671705970737172) (lf 64324987412517) (lf 64324987412517)) (lf 12618104419557713690646) (lf 3408193)) (node (node (lf 100615985488007) (lf 698140415546802196) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107875993) (lf 114362363281476) (lf 101717107875993) (lf 101717107875993)) (lf 1990819) (lf 14228676764)) (node (node (lf 125905692598437) (lf 135250333057072) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 1098969576328527910) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906480301) (lf 15033720910)))) (node (node (node (node (lf 548871) (lf 1008906382290108440) (lf 548871) (lf 548871)) (node (lf 100617059360903) (lf 1062958374113345606) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 891820483057057840) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17248919761)) (node (node (lf 79791760605869319544422404) (lf 918833291573231660) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 8560181037701221892104) (lf 130303739076749) (lf 130303739076749)) (lf 1062963875027697860) (lf 3244303)) (node (node (lf 10134659219) (lf 828747552714588168) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 7969822184643240591382) (lf 31339772698647) (lf 31339772698647)) (lf 119311441764505) (lf 3359063)) (node (node (lf 10330573028832560988168) (lf 11007123492) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564827) (lf 17181769832) (lf 1564827) (lf 1564827)) (lf 15369543845) (lf 963862690173468712))) (node (node (node (lf 1597587) (lf 123157383184436) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 1071986464089030764) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 1099008059235991600) (lf 48933166964805) (lf 48933166964805)) (lf 134706416484532)) (node (node (lf 7379454317793297612932) (lf 1008906383766503470) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 91277957943850287122169870) (lf 7305649320498383061004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 15101206733) (lf 3211559)) (node (node (lf 99516071190661) (lf 85221546786828) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 134151425392676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321431) (lf 3482023)) (node (node (lf 1302683) (lf 882795697320525860) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 1044925280483147812) (lf 12684992669) (lf 12684992669)) (lf 16040911015) (lf 112163273687086))) (node (node (node (lf 13221568645) (lf 1008911880250982430) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 127552476479496) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852041) (lf 9002902928456405270596) (lf 48933703852041) (lf 48933703852041)) (lf 7986683961)) (node (node (lf 13758472331) (lf 123159530864692) (lf 13758472331) (lf 13758472331)) (node (lf 35737416605737) (lf 7231862345302922264590) (lf 35737416605737) (lf 35737416605737)) (lf 972894631594852500) (lf 3375413)) (node (node (lf 87421443301523) (lf 747682759824424974) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638497305) (lf 15972810800) (lf 31339638497305) (lf 31339638497305)) (lf 106994141370981130044981282) (lf 810737553325326360)) (node (node (lf 303139) (lf 1062940781927301158) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 8707836070477622345764) (lf 1564847) (lf 1564847)) (lf 15906726059) (lf 112163609403464))) (node (node (node (lf 4765048839) (lf 1008905283852206120) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 1044909887320358920) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 1153055658313941062) (lf 128106595131529) (lf 128106595131529)) (lf 2105569)) (node (node (lf 10671480971) (lf 123158724722760) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 118757322850326) (lf 64324987297813) (lf 64324987297813)) (lf 119311441649815) (lf 3522881)) (node (node (lf 6715326495144419672198) (lf 882790749048438804) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288604825) (lf 17181474884) (lf 106115288604825) (lf 106115288604825)) (lf 7047258181) (lf 15033983132)) (node (node (lf 99517413499013) (lf 1062950677531951160) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 7969885243834116915238) (lf 565315) (lf 565315)) (lf 13503516619794991923246) (lf 123159664312387)))) (node (node (node (node (lf 1138821) (lf 123158993764376) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 140750777180230) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 972886377069330480) (lf 47834058006599) (lf 47834058006599)) (lf 140753462198480)) (node (node (lf 11342520455) (lf 1008906383632285740) (lf 11342520455) (lf 11342520455)) (node (lf 1062952877763674252) (lf 8560226073697495678984) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1062963875027648652) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 1044920334828765192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 8560262110191096102934) (lf 101717107957927) (lf 101717107957927)) (lf 119311307448473) (lf 3514795)) (node (node (lf 119307280507017) (lf 13154607172) (lf 119307280507017) (lf 119307280507017)) (node (lf 855787295240175770) (lf 17181868148) (lf 855787295240175770) (lf 855787295240175770)) (lf 7986815079) (lf 810742501865848876))) (node (node (node (lf 1409359877) (lf 117661435658326) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 1099009161364930670) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874311) (lf 7969876246530466807864) (lf 57729796874311) (lf 57729796874311)) (lf 7986896983)) (node (node (lf 13624254603) (lf 116559910125614) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 8707836057283482812428) (lf 131403384971407) (lf 131403384971407)) (lf 1843409) (lf 3326247)) (node (node (lf 117108525670533) (lf 936833944040112140) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813353) (lf 101166210285606) (lf 31339772813353) (lf 31339772813353)) (lf 14967038111) (lf 3449251)) (node (node (lf 103364630364308) (lf 1062939682415673380) (lf 103364630364308) (lf 103364630364308)) (node (lf 4362592287) (lf 7305739405685070168100) (lf 4362592287) (lf 4362592287)) (lf 9076870068535266164902) (lf 123156979802158))) (node (node (node (lf 11074183301) (lf 123159530684446) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 7969732104954111623176) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125765) (lf 8560262135479863541828) (lf 119310502125765) (lf 119310502125765)) (lf 7047159865)) (node (node (lf 13758472325) (lf 1008916279908171830) (lf 13758472325) (lf 13758472325)) (node (lf 3691421747) (lf 9002749776382260445198) (lf 3691421747) (lf 3691421747)) (lf 1761367) (lf 3408183)) (node (node (lf 100615985504407) (lf 936833944174329870) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543145) (lf 114361557975096) (lf 4362543145) (lf 4362543145)) (lf 1876131) (lf 116561320017944)) (node (node (lf 1400995) (lf 101165472088112) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 1153049058962374692) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1941613) (lf 123158725419080))) (node (node (node (lf 13355786375) (lf 1008911880922071080) (lf 13355786375) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 7969822176946659196936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7969930299079227113608) (lf 9076843038133824847960) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3219847)) (node (node (lf 11745353871) (lf 15034122444) (lf 11745353871) (lf 11745353871)) (node (lf 103916265447573) (lf 6789140491931134230550) (lf 103916265447573) (lf 103916265447573)) (lf 9076798002144061571270) (lf 3227973)) (node (node (lf 7896026205551489900678) (lf 1044920335634071572) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495894168) (lf 134153707094086) (lf 864792845495894168) (lf 864792845495894168)) (lf 7852564549) (lf 123155906060318)) (node (node (lf 8412526040113757855906) (lf 891820488761327684) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 9003056034351061729318) (lf 1663171) (lf 1663171)) (lf 1958119) (lf 6715371531134182948888)))) (node (node (node (node (lf 1138823) (lf 123155906789406) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 1071971070926241872) (lf 26940786663461) (lf 26940786663461)) (node (lf 118210990497927) (lf 1098992666072973360) (lf 118210990497927) (lf 118210990497927)) (lf 16577880275)) (node (node (lf 10268778629) (lf 112161729396780) (lf 10268778629) (lf 10268778629)) (node (lf 26941189316623) (lf 1153040260990173192) (lf 26941189316623) (lf 26941189316623)) (lf 61028197523471) (lf 3473695)) (node (node (lf 99516071190675) (lf 1107970729612066824) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 101166076067876) (lf 135801968418983) (lf 135801968418983)) (lf 1008925627771322520) (lf 3309929)) (node (node (lf 119309428007061) (lf 15570526312) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 7969741127546529169444) (lf 4094074925) (lf 4094074925)) (lf 7449927719) (lf 112161730093100))) (node (node (node (lf 2483134469) (lf 15034122396) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 90169080578056) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259986953) (lf 8781541992974418231352) (lf 57729259986953) (lf 57729259986953)) (lf 135805995245751)) (node (node (lf 7453250302387237781643) (lf 7084369478396991160372) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 6789077437138304417806) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16309215443) (lf 3391789)) (node (node (lf 7822122132367603810436) (lf 1071941932861472780) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 134151559610406) (lf 35737953558553) (lf 35737953558553)) (lf 141302345490641) (lf 3375485)) (node (node (lf 157232243326990) (lf 140748495478820) (lf 157232243326990) (lf 157232243326990)) (node (lf 12953575607) (lf 7969876235535350530084) (lf 12953575607) (lf 12953575607)) (lf 15638257865) (lf 123157383241780))) (node (node (node (lf 1006706695) (lf 1008900885805629480) (lf 1006706695) (lf 1006706695)) (node (lf 828755251310133384) (lf 7969741112153366380552) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107132035271) (lf 8560226107782356140102) (lf 128107132035271) (lf 128107132035271)) (lf 17249001711)) (node (node (lf 95118293049477) (lf 1008916280579260480) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 101165002326036) (lf 12282388627) (lf 12282388627)) (lf 65426780905495) (lf 3391803)) (node (node (lf 118209782161559) (lf 1071941932995690510) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974313) (lf 130854232637496) (lf 101717107974313) (lf 101717107974313)) (lf 1892515) (lf 94568940011564)) (node (node (lf 88255274378863047984037892) (lf 118757658394672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187618913452080) (lf 882796790993518630) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 15906726093) (lf 15034056867))) (node (node (node (lf 11208417415) (lf 1008916278968647720) (lf 11208417415) (lf 11208417415)) (node (lf 26941055082509) (lf 7305793433487435923464) (lf 26941055082509) (lf 26941055082509)) (lf 15772262603) (lf 3178761)) (node (node (lf 14026924169) (lf 123159665344598) (lf 14026924169) (lf 14026924169)) (node (lf 134702322458773) (lf 8781388851895389683734) (lf 134702322458773) (lf 134702322458773)) (lf 9076798002144061472918) (lf 3211591)) (node (node (lf 31337759301653) (lf 747682760361295894) (lf 31337759301653) (lf 31337759301653)) (node (lf 417835) (lf 129756331606096) (lf 417835) (lf 417835)) (lf 16443580645) (lf 878297596123529256)) (node (node (lf 1368103) (lf 1062957274601717828) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 891813885987192880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040960233) (lf 918828892184477720))))) (node (node (node (node (node (lf 90117) (lf 810731501045317656) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 936857584546742342) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 1071957873766367280) (lf 117111747289221) (lf 117111747289221)) (lf 17248936145)) (node (node (lf 9740061028098481635332) (lf 918829993038299180) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 90673421238059478307651620) (lf 1153029265873731592) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 114912724033677) (lf 3195149)) (node (node (lf 13959807112) (lf 738675560167014408) (lf 13959807112) (lf 13959807112)) (node (lf 9002857884217955877012) (lf 140747555078166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 5973286937) (lf 3178833)) (node (node (lf 48929945329673) (lf 1044920335768289302) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548443) (lf 134154915053656) (lf 1548443) (lf 1548443)) (lf 15906676901) (lf 92369916117032))) (node (node (node (lf 1335435) (lf 900815593455288366) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 1071984265065775208) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 140751984590896) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 134705544077493)) (node (node (lf 11342651529) (lf 123159530799148) (lf 11342651529) (lf 11342651529)) (node (lf 61026049777679) (lf 9395634188) (lf 61026049777679) (lf 61026049777679)) (lf 14027432137) (lf 3309861)) (node (node (lf 86321931657349) (lf 10403020812) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 127554355527716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1728667) (lf 3244399)) (node (node (lf 972878684850667656) (lf 747687708499165220) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559197) (lf 882795691481890852) (lf 12953559197) (lf 12953559197)) (lf 15638257863) (lf 864786796906020910))) (node (node (node (lf 9463472261) (lf 1008901984646184990) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826477860678582280) (lf 108860778528776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 48933166948361) (lf 7674737355146901635140) (lf 48933166948361) (lf 48933166948361)) (lf 7986913385)) (node (node (lf 147337511018500) (lf 116561924227124) (lf 147337511018500) (lf 147337511018500)) (node (lf 26941189365801) (lf 6125057700878335901710) (lf 26941189365801) (lf 26941189365801)) (lf 119311307415701) (lf 3211569)) (node (node (lf 47832447000599) (lf 698140415144149006) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542185) (lf 13959299120) (lf 35737953542185) (lf 35737953542185)) (lf 140752589619408) (lf 3383707)) (node (node (lf 999886538786652302) (lf 936839992360697894) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 8560181053094384680996) (lf 12819292319) (lf 12819292319)) (lf 1049465172316979368) (lf 116561118781504))) (node (node (node (lf 4764852231) (lf 1008901985317273640) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 882780298319101960) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 9002983994349209714758) (lf 114912455598217) (lf 114912455598217)) (lf 140753998954686)) (node (node (lf 43433863667727) (lf 112163608445000) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 90170020102166) (lf 31339638464533) (lf 31339638464533)) (lf 119311441748119) (lf 3440961)) (node (node (lf 118208171532423) (lf 738675560972320788) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703145) (lf 118760409858116) (lf 106115288703145) (lf 106115288703145)) (lf 8929278100447367282850) (lf 15033663523)) (node (node (lf 99517145063557) (lf 882806692436803640) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441922748) (lf 140748628820006) (lf 140750441922748) (lf 140750441922748)) (lf 130307497500845) (lf 15033024579)))) (node (node (node (node (lf 155659) (lf 1008911879848329240) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 1071965573368102982) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 972885277557686320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17248886993)) (node (node (lf 9740205152083657170950) (lf 954862088592195628) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 846771849111306380) (lf 9002902895471056437256) (lf 846771849111306380) (lf 846771849111306380)) (lf 936861435992506508) (lf 3326223)) (node (node (lf 12013723795) (lf 882790748243132424) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 7969885235038023893014) (lf 65424633159703) (lf 65424633159703)) (lf 119311441666201) (lf 3424599)) (node (node (lf 84122774184073) (lf 11141341222) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 134156257230956) (lf 1466539) (lf 1466539)) (lf 9003074085041038983332) (lf 123156577935400))) (node (node (node (lf 7158066364012550996100) (lf 123157517402166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1099008061853302892) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 140753863868464) (lf 57729259987013) (lf 57729259987013)) (lf 1103514964915290292)) (node (node (lf 1006739467) (lf 1008911881324724270) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 7969732107153134878732) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1712333) (lf 3227943)) (node (node (lf 117108257235077) (lf 828747552983023628) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 135250937036836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843423) (lf 3252619)) (node (node (lf 1269907) (lf 891802896575283236) (lf 1269907) (lf 1269907)) (node (lf 864795044384964764) (lf 1098968476816900132) (lf 864795044384964764) (lf 864795044384964764)) (lf 16577781959) (lf 95668451000366))) (node (node (node (lf 10000375941) (lf 900806792127774750) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 134149546344456) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 1153030369411907652) (lf 57729796874249) (lf 57729796874249)) (lf 7852597337)) (node (node (lf 112710479093899) (lf 1008911881861595190) (lf 112710479093899) (lf 112710479093899)) (node (lf 1369121227842879528) (lf 7305649321597894688782) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1098997070630109332) (lf 3391797)) (node (node (lf 100615582834835) (lf 85221681004558) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639465) (lf 16375513136) (lf 3825639465) (lf 3825639465)) (lf 1892581) (lf 819744752580083736)) (node (node (lf 319523) (lf 1071947981182058534) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 9002983975657512042532) (lf 1564831) (lf 1564831)) (lf 16040943819) (lf 109962102161480))) (node (node (node (lf 9597689991) (lf 7084369471799921393704) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 1098953083654111240) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 8560262142076933308496) (lf 119311039013001) (lf 119311039013001)) (lf 2105537)) (node (node (lf 11745222795) (lf 123159531028552) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 134150485868566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 135804250415255) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 891797948303196180) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084382990303170461848) (lf 114362497499206) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 7047258149) (lf 756694358199435294)) (node (node (lf 125906229502117) (lf 1071957876786708536) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 8560262118987189125158) (lf 581699) (lf 581699)) (lf 1648378493358686254) (lf 123155772538904)))) (node (node (node (node (lf 1204357) (lf 963886878691082264) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 972891879123910736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 1044943972181000240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753462165712)) (node (node (lf 13490004103) (lf 918839888643096620) (lf 13490004103) (lf 13490004103)) (node (lf 1062952877763625100) (lf 9002947931467330224136) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 61028331806791) (lf 3359007)) (node (node (lf 1220629) (lf 1062934733338279944) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 9076843001849941131286) (lf 101717107859607) (lf 101717107859607)) (lf 1008925627905638600) (lf 3342691)) (node (node (lf 119309428007063) (lf 13288824902) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575925) (lf 747687701318516772) (lf 4362575925) (lf 4362575925)) (lf 7047274567) (lf 819749701120606252))) (node (node (node (lf 2483101701) (lf 15034056860) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 1108016360619688046) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 8707746009480191049784) (lf 44535120453641) (lf 44535120453641)) (lf 7986667575)) (node (node (lf 11476787339) (lf 963865983540903982) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 6051198666989325418510) (lf 131404458746023) (lf 131404458746023)) (lf 14430150867) (lf 3375401)) (node (node (lf 117110136348821) (lf 972862741059141644) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 114360350015526) (lf 31339772813337) (lf 31339772813337)) (lf 1826975) (lf 3539321)) (node (node (lf 103364630364300) (lf 1071946881670430756) (lf 103364630364300) (lf 103364630364300)) (node (lf 4228309039) (lf 8560118002699601379364) (lf 4228309039) (lf 4228309039)) (lf 1908841) (lf 819754099167117364))) (node (node (node (lf 13221666949) (lf 1008923974879068190) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160357) (lf 9002749773083725561864) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 9002983993249698086980) (lf 128106595147973) (lf 128106595147973)) (lf 1693418338862694456)) (node (node (lf 11611119757) (lf 123158994010166) (lf 11611119757) (lf 11611119757)) (node (lf 12282405043) (lf 9076536752677232869390) (lf 12282405043) (lf 12282405043)) (lf 65426915254343) (lf 3424567)) (node (node (lf 118208171548823) (lf 972862741193359374) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 118759604551736) (lf 4362543129) (lf 4362543129)) (lf 1925351) (lf 123156242300952)) (node (node (lf 1466531) (lf 107762541953072) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 9003074047650059616292) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315742765) (lf 123158724673603))) (node (node (node (lf 10134610055) (lf 918844286421237800) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 8560117987306438590472) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 9003083094431732973676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3350935)) (node (node (lf 783713206178758790) (lf 123159665279062) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 7231862349700968775702) (lf 101716973625493) (lf 101716973625493)) (lf 8191327264458147414166) (lf 3293509)) (node (node (lf 7896026205551422750854) (lf 1071941933398343700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845361676440) (lf 17181491270) (lf 864792845361676440) (lf 864792845361676440)) (lf 7852564517) (lf 774711505823563816)) (node (node (lf 8412490009117514285188) (lf 936856485035114564) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 1153049059096592422) (lf 1728707) (lf 1728707)) (lf 16040911023) (lf 7084306412609045069848)))) (node (node (node (node (lf 1204359) (lf 783718704608559144) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 140751448268880) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 1044953867785797680) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16309182643)) (node (node (lf 11342520453) (lf 116561924161580) (lf 11342520453) (lf 11342520453)) (node (lf 61026184060967) (lf 1153049057083326472) (lf 61026184060967) (lf 61026184060967)) (lf 1712209) (lf 3490079)) (node (node (lf 117108257235091) (lf 140747891343368) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418967) (lf 107763145932836) (lf 135801968418967) (lf 135801968418967)) (lf 1827027) (lf 3342697)) (node (node (lf 119309428007049) (lf 15838961772) (lf 119309428007049) (lf 119309428007049)) (node (lf 499765) (lf 8560036937906308562980) (lf 499765) (lf 499765)) (lf 7986798663) (lf 112163273670700))) (node (node (node (lf 4630618117) (lf 123159664885846) (lf 4630618117) (lf 4630618117)) (node (lf 57728186064937) (lf 91268592222216) (lf 57728186064937) (lf 57728186064937)) (node (lf 48933703852101) (lf 8781587028970692018232) (lf 48933703852101) (lf 48933703852101)) (lf 16577781975)) (node (node (lf 1155085) (lf 819754093462863924) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 90169483231246) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14430134419) (lf 3359023)) (node (node (lf 7822230218758660702340) (lf 1098963530625744908) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543159) (lf 17181229094) (lf 4362543159) (lf 4362543159)) (lf 141302345441489) (lf 3391869)) (node (node (lf 157234323775510) (lf 91269867372582) (lf 157234323775510) (lf 157234323775510)) (node (lf 12953575599) (lf 8560172045895129923620) (lf 12953575599) (lf 12953575599)) (lf 15638257833) (lf 123157382455348))) (node (node (node (lf 1543577607) (lf 7379481348182792060968) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962468516) (lf 8560036922513145774088) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502125705) (lf 9002947965552190685254) (lf 119310502125705) (lf 119310502125705)) (lf 17249001695)) (node (node (lf 112710479093893) (lf 123158994092096) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308953267) (lf 118757188632596) (lf 16308953267) (lf 16308953267)) (lf 1540279456911376406) (lf 3506491)) (node (node (lf 100615985488019) (lf 1098963530759962638) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 134152767569976) (lf 101717107974297) (lf 101717107974297)) (lf 1990891) (lf 95668451639342)) (node (node (lf 88255274414891845003001860) (lf 127553751547952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744825) (lf 891803990382477350) (lf 141300197744825) (lf 141300197744825)) (lf 15906726061) (lf 15034056771))) (node (node (node (lf 13355901063) (lf 123158993895464) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416805) (lf 7674728314962298044424) (lf 59926672416805) (lf 59926672416805)) (lf 13758980235) (lf 3211529)) (node (node (lf 14026907785) (lf 698134917183275016) (lf 14026907785) (lf 14026907785)) (node (lf 6936804533563976614036) (lf 828744798566744086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076798001593970114710) (lf 3227975)) (node (node (lf 48929945346069) (lf 85222217875478) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414164371881738282) (lf 130855843250256) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15638241477) (lf 810740302842593320)) (node (node (lf 30239724216359) (lf 1071964473856475204) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 936849882931986480) (lf 117111747322053) (lf 117111747322053)) (lf 17248936173) (lf 1008900884731887640))))) (node (node (node (node (node (lf 155653) (lf 1008905282778464280) (lf 155653) (lf 155653)) (node (lf 96218610196615) (lf 972886381565771846) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172896167502018) (lf 1098979471933243440) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 17248919785)) (node (node (lf 9740205143286557491204) (lf 783720898397323308) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421238059478307651596) (lf 7674737322161552801800) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 130306155323533) (lf 3244301)) (node (node (lf 13959790728) (lf 747682759421771784) (lf 13959790728) (lf 13959790728)) (node (lf 9002857885867424645268) (lf 7231952421693516349462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123709622509781) (lf 3211601)) (node (node (lf 48932092846101) (lf 1071941933532561430) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564851) (lf 17181638744) (lf 1564851) (lf 1564851)) (lf 16443547845) (lf 107213658636328))) (node (node (node (lf 1597579) (lf 123156980531246) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 1099005862830047336) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 1099005860212703280) (lf 1646665) (lf 1646665)) (lf 134706416615636)) (node (node (lf 13490135177) (lf 1008923975818592300) (lf 13490135177) (lf 13490135177)) (node (lf 91276186993368266130636814) (lf 129751768203276) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 14027432137) (lf 3326245)) (node (node (lf 99516339658901) (lf 738675560435449868) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 129753378816036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1663131) (lf 3285391)) (node (node (lf 972878684850651272) (lf 90170355744804) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058221) (lf 891802890870849572) (lf 12685058221) (lf 12685058221)) (lf 15638257831) (lf 900815593925050414))) (node (node (node (lf 10000343173) (lf 1008905283181117470) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 114358336749576) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 7969885260326791331908) (lf 57729259970569) (lf 57729259970569)) (lf 7986815065)) (node (node (lf 10537246859) (lf 123158993993780) (lf 10537246859) (lf 10537246859)) (node (lf 35737416622125) (lf 738668407435853838) (lf 35737416622125) (lf 35737416622125)) (lf 134704470204565) (lf 3244337)) (node (node (lf 47832447049751) (lf 10403037198) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542169) (lf 15570108464) (lf 35737953542169) (lf 35737953542169)) (lf 843877) (lf 756694357796782104)) (node (node (lf 999903581552459926) (lf 972868789379727398) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564855) (lf 8707755005684329529380) (lf 1564855) (lf 1564855)) (lf 7449976939) (lf 123158188548160))) (node (node (node (lf 2617434119) (lf 6715425583125804515368) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 891787497708060680) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 9076843028238220197958) (lf 128107668906181) (lf 128107668906181)) (lf 140753462083774)) (node (node (lf 9961593105863866925062) (lf 123158994157640) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64325255864357) (lf 91269531746326) (lf 64325255864357) (lf 64325255864357)) (lf 122610110881943) (lf 3473729)) (node (node (lf 118209782210711) (lf 747682760227078164) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 127556503011396) (lf 106115288703129) (lf 106115288703129)) (lf 7315726437) (lf 15033720988)) (node (node (lf 125906229469349) (lf 891813891691561016) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922744) (lf 8560118003799113007142) (lf 140750441922744) (lf 140750441922744)) (lf 1067481769849749676) (lf 15034122307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900803493592891416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 1098987171132375110) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 1098986069003108400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140753462198504)) (node (node (lf 9740205152083657170948) (lf 1008905284120641580) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062952877763674276) (lf 1153030365385375752) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1062963875027697804) (lf 3195157)) (node (node (lf 14161207443) (lf 891797947497889800) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 8560181045397803286550) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 123709622493385) (lf 3490135)) (node (node (lf 101715094462613) (lf 1269808) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466523) (lf 17181802604) (lf 1466523) (lf 1466523)) (lf 1892455) (lf 783720904101576748))) (node (node (node (lf 1089541) (lf 123158188490816) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 1108015261108060268) (lf 31339370061861) (lf 31339370061861)) (node (lf 40136939708425) (lf 140753998102576) (lf 40136939708425) (lf 40136939708425)) (lf 134705476960436)) (node (node (lf 9597722763) (lf 1008916279371300910) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 972854491231944716) (lf 96218744414351) (lf 96218744414351)) (lf 15101206729) (lf 3260711)) (node (node (lf 117110136316053) (lf 882790748511567884) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 17181212708) (lf 1515577) (lf 1515577)) (lf 15101321375) (lf 3375481)) (node (node (lf 1269899) (lf 972867689868099620) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 1107975676205858852) (lf 4362592311) (lf 4362592311)) (lf 16577781927) (lf 107214061289518))) (node (node (node (lf 11074117765) (lf 1008916278297559070) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160359) (lf 17180983304) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 8560226106682844512324) (lf 57730333745161) (lf 57730333745161)) (lf 7852597305)) (node (node (lf 10537246853) (lf 918844287360761910) (lf 10537246853) (lf 10537246853)) (node (lf 1369129474381430824) (lf 8560027918612425900046) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 1098995421161226388) (lf 3424565)) (node (node (lf 118207768879251) (lf 882790748645785614) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 2097200) (lf 3825639449) (lf 3825639449)) (lf 1990885) (lf 864780748853870616)) (node (node (lf 1351843) (lf 1098969578946330662) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1153040262869221412) (lf 1581121) (lf 1581121)) (lf 15772246187) (lf 109964249645128))) (node (node (node (lf 10134560903) (lf 7379517376979811090472) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 140746615554056) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 9002983999846767853648) (lf 128107668906121) (lf 128107668906121)) (lf 3162371)) (node (node (lf 10671480967) (lf 1008923977697640520) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 6125057705276382412822) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804116164759) (lf 3178821)) (node (node (lf 7896026205551489900690) (lf 936833944576983060) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845495992488) (lf 118760544075846) (lf 864792845495992488) (lf 864792845495992488)) (lf 7315693637) (lf 774708756708950046)) (node (node (lf 125906229436549) (lf 1098979474550980664) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 9002983976757023670310) (lf 1614019) (lf 1614019)) (lf 1958123) (lf 1008893188150378520)))) (node (node (node (node (lf 1335429) (lf 123159530635288) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1044949473161969744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 140750776483888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 140753327947984)) (node (node (lf 92919001325703) (lf 1008911881190506540) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 8560262102494514708488) (lf 1433647) (lf 1433647)) (lf 44535523106831) (lf 3408159)) (node (node (lf 10182836929063844724740) (lf 1071941932593037320) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 91270471270436) (lf 135802102669479) (lf 135802102669479)) (lf 1008925627905638552) (lf 3178857)) (node (node (lf 101715094446217) (lf 13959913552) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575917) (lf 6789149506826970382372) (lf 4362575917) (lf 4362575917)) (lf 7047274535) (lf 864785697394393132))) (node (node (node (lf 4630585349) (lf 15033663566) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 81372987424776) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745223) (lf 7674737348549831868472) (lf 57730333745223) (lf 57730333745223)) (lf 16577880279)) (node (node (lf 13624270987) (lf 123159530815534) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 82472901722126) (lf 131403384938639) (lf 131403384938639)) (lf 16309199059) (lf 3457321)) (node (node (lf 117110136283269) (lf 1044920335097200652) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 127554489745446) (lf 3825655861) (lf 3825655861)) (lf 123710025179345) (lf 3187075)) (node (node (lf 846763051944411276) (lf 1098968479434702884) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 8707691955289546227748) (lf 4228309023) (lf 4228309023)) (lf 7047028777) (lf 864790095440904244))) (node (node (node (lf 13221798021) (lf 6420241649148895789096) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 747672308155727880) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 1153049061109858372) (lf 110514274869385) (lf 110514274869385)) (lf 1693417238545760312)) (node (node (lf 13758603405) (lf 123159530881078) (lf 13758603405) (lf 13758603405)) (node (lf 12148170899) (lf 828740400520232974) (lf 12148170899) (lf 12148170899)) (lf 48934106488855) (lf 3522871)) (node (node (lf 100615582834823) (lf 1044920335231418382) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825541145) (lf 127555697705016) (lf 3825541145) (lf 3825541145)) (lf 1990887) (lf 123155503407128)) (node (node (lf 1351717) (lf 108862053597232) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 1153055656032239652) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315693613) (lf 13691543630))) (node (node (node (lf 11208351879) (lf 900812289685913640) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 8707691939896383438856) (lf 26941055131685) (lf 26941055131685)) (lf 8560262142083443769480) (lf 3449251)) (node (node (lf 9597722761) (lf 15034122318) (lf 9597722761) (lf 9597722761)) (node (lf 134702591025317) (lf 7305649325995941199894) (lf 134702591025317) (lf 134702591025317)) (lf 9076798002144061571222) (lf 3342661)) (node (node (lf 1253401) (lf 10403102742) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 118761215164496) (lf 516157) (lf 516157)) (lf 6778560549) (lf 878296496611885096)) (node (node (lf 8412526037914533249156) (lf 972885282054144068) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 9003074048749571244070) (lf 1613893) (lf 1613893)) (lf 1958063) (lf 7379454317788934766616)))) (node (node (node (node (lf 1335431) (lf 123156577878056) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 1044953871208480856) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 1062968266563715120) (lf 963880284776317062) (lf 963880284776317062)) (lf 1108019665060905138)) (node (node (lf 13490004101) (lf 123158993928236) (lf 13490004101) (lf 13490004101)) (node (lf 61026184060943) (lf 9003074032256896827400) (lf 61026184060943) (lf 61026184060943)) (lf 184723389923400) (lf 3178789)) (node (node (lf 99516339626131) (lf 698136016963354636) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322663) (lf 108862657576996) (lf 135802505322663) (lf 135802505322663)) (lf 1827019) (lf 3195245)) (node (node (lf 828746454143238280) (lf 15973179502) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499757) (lf 9002758795676143108132) (lf 499757) (lf 499757)) (lf 6912794663) (lf 94568939372588))) (node (node (node (lf 2483200005) (lf 7379454321087469649950) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 9127198728) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 8560262128882793775160) (lf 57729796874309) (lf 57729796874309)) (lf 16577781943)) (node (node (lf 1206988890263601156) (lf 1008906384169156660) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176664260750) (lf 129751902421006) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16309182611) (lf 3457327)) (node (node (lf 1237015) (lf 1107970729880502284) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 12348489776) (lf 31339772715033) (lf 31339772715033)) (lf 123709958062288) (lf 3416479)) (node (node (lf 157234323775502) (lf 828753601303609382) (lf 157234323775502) (lf 157234323775502)) (node (lf 12953575583) (lf 9002893903664964468772) (lf 12953575583) (lf 12953575583)) (lf 15638241481) (lf 864791194952532022))) (node (node (node (lf 2617319431) (lf 918829992769863720) (lf 2617319431) (lf 2617319431)) (node (lf 1044928033423917192) (lf 9002758780282980319240) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 8560262136579375169606) (lf 128106595147913) (lf 128106595147913)) (lf 17248936127)) (node (node (lf 112711552966797) (lf 123158187851840) (lf 112711552966797) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 134150351650836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1540295949653041174) (lf 3350935)) (node (node (lf 118208171532435) (lf 1107970730014720014) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719529) (lf 17181376568) (lf 106115288719529) (lf 106115288719529)) (lf 1925315) (lf 98966986522676)) (node (node (lf 99517413531813) (lf 129752774836272) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728441) (lf 972868784883105830) (lf 141300197728441) (lf 141300197728441)) (lf 15906676941) (lf 15034056899))) (node (node (node (lf 13356032135) (lf 123156577239080) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 7969876220142187741192) (lf 59926672416781) (lf 59926672416781)) (lf 15772246155) (lf 3227913)) (node (node (lf 9530605704) (lf 698136016694919176) (lf 9530605704) (lf 9530605704)) (node (lf 9002857885867424759972) (lf 936831191234248726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1777753) (lf 3260743)) (node (node (lf 31337759301641) (lf 882790749182656534) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 134154378182736) (lf 1564861) (lf 1564861)) (lf 15638241445) (lf 864783498371137576)) (node (node (lf 88859811084653856798556166) (lf 1098986071620747332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 972878680487821360) (lf 125908377215173) (lf 125908377215173)) (lf 16040960209) (lf 1008901984243531800))))) (node (node (node (node (node (lf 90119) (lf 7084369463003828371480) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 1044943975603830854) (lf 100616656707719) (lf 100616656707719)) (node (lf 7822338331541218279556) (lf 140749836845104) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906709713)) (node (node (lf 9740205152082650513412) (lf 1008901985585709100) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 7969885227341442498568) (lf 130303739125901) (lf 130303739125901)) (lf 130305886822541) (lf 3211535)) (node (node (lf 1543675923) (lf 85221278351368) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 7305739397988488773654) (lf 1499191) (lf 1499191)) (lf 119311441764553) (lf 3244369)) (node (node (lf 48932092846089) (lf 140747891458070) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564843) (lf 134155988795496) (lf 1564843) (lf 1564843)) (lf 16443547813) (lf 116559508168744))) (node (node (node (lf 1335443) (lf 116560313417780) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 1108013062084804712) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 140753058463792) (lf 44535120453701) (lf 44535120453701)) (lf 134706416615604)) (node (node (lf 13490266249) (lf 1008905284254859310) (lf 13490266249) (lf 13490266249)) (node (lf 91277957943850287122169894) (lf 6789140486433576091660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15101206733) (lf 3162407)) (node (node (lf 117108525703317) (lf 747682759690207244) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 130852890460196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 122059885199514) (lf 3342703)) (node (node (lf 1286299) (lf 828752501791981604) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 972867685371478052) (lf 12685058205) (lf 12685058205)) (lf 16040911047) (lf 900827139535339566))) (node (node (node (lf 11074084997) (lf 1008906382692761630) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 118756383326216) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 8560181070686570725444) (lf 57730333810761) (lf 57730333810761)) (lf 7986815033)) (node (node (lf 11610988683) (lf 123157382545460) (lf 11610988683) (lf 11610988683)) (node (lf 35737416622121) (lf 6789140487533087719438) (lf 35737416622121) (lf 35737416622121)) (lf 1098997070630109380) (lf 3309873)) (node (node (lf 84023517546404981246148614) (lf 738675560569667598) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543157) (lf 15838576688) (lf 4362543157) (lf 4362543157)) (lf 876645) (lf 774708756306296856)) (node (node (lf 999903581552459918) (lf 1044926383417786406) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 9076689887159191650340) (lf 12819226783) (lf 12819226783)) (lf 16040960235) (lf 123158187761728))) (node (node (node (lf 4764917767) (lf 7084360464600666636328) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 972852292208689160) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 1153049061244076102) (lf 119310502109321) (lf 119310502109321)) (lf 135255903944894)) (node (node (lf 9961593105864873598982) (lf 963880277192065096) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 64325255864341) (lf 10066722838) (lf 64325255864341) (lf 64325255864341)) (lf 135804250415303) (lf 3506497)) (node (node (lf 118209782145159) (lf 85222083657748) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973658265) (lf 134153572876356) (lf 101716973658265) (lf 101716973658265)) (lf 7852597349) (lf 15033663555)) (node (node (lf 125905424130181) (lf 1044936279022436408) (lf 125905424130181) (lf 125905424130181)) (node (lf 140750441906360) (lf 9002893904764476096550) (lf 140750441906360) (lf 140750441906360)) (lf 1957999) (lf 123159664943190)))) (node (node (node (node (lf 1106053) (lf 1008916277894905880) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 1107994370387132486) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 140750642249776) (lf 1630279) (lf 1630279)) (lf 130857723298000)) (node (node (lf 10268778631) (lf 918834391084875820) (lf 10268778631) (lf 10268778631)) (node (lf 1062944631225090188) (lf 7969930263337716285448) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1062962225558880396) (lf 3277079)) (node (node (lf 14161436819) (lf 936833943771676680) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 7969930271034297679894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709622493337) (lf 3318163)) (node (node (lf 101715094462601) (lf 12349300792) (lf 101715094462601) (lf 101715094462601)) (node (lf 1400987) (lf 17181818990) (lf 1400987) (lf 1400987)) (lf 7449944167) (lf 878297596391964716))) (node (node (node (lf 872488965) (lf 123158725361736) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 140753327317100) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852103) (lf 7674728341350577111096) (lf 48933703852103) (lf 48933703852103)) (lf 2023543)) (node (node (lf 11476770955) (lf 123158993944622) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 8707691942095406694412) (lf 131403384971431) (lf 131403384971431)) (lf 1712329) (lf 3309863)) (node (node (lf 99516339626117) (lf 891797947766325260) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 11140464678) (lf 35737953558581) (lf 35737953558581)) (lf 1827031) (lf 3424633)) (node (node (lf 86321998758028) (lf 1044925283906158628) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592303) (lf 140748494602276) (lf 4362592303) (lf 4362592303)) (lf 15503777959) (lf 123156980588590))) (node (node (node (lf 13221601413) (lf 123158993813534) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 6789140484234552836104) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 9002947964452679057476) (lf 114912455614661) (lf 114912455614661)) (lf 7852466233)) (node (node (lf 11610988677) (lf 900819986267308086) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 8781388847497343172622) (lf 1466419) (lf 1466419)) (lf 1098997070629994644) (lf 3359031)) (node (node (lf 87421443301511) (lf 891797947900542990) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953443865) (lf 108863999754296) (lf 35737953443865) (lf 35737953443865)) (lf 1876163) (lf 116559172534296)) (node (node (lf 1368227) (lf 1107976778201088038) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 9003056033251550101540) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1071986469458493610) (lf 116561655652424))) (node (node (node (lf 11208302727) (lf 1008906383363850280) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 7674674271766769500168) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769540) (lf 9003056061838852423768) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 3195139)) (node (node (lf 11745222791) (lf 15034056782) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 738672805482364950) (lf 101716973740197) (lf 101716973740197)) (lf 135804116066455) (lf 3195205)) (node (node (lf 7896026202252887867526) (lf 972862741596012564) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 127556637229126) (lf 864792845495992472) (lf 864792845495992472)) (lf 7315693605) (lf 123156242350110)) (node (node (lf 6641602578041397330052) (lf 140749837656120) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 1153040263003439142) (lf 1630403) (lf 1630403)) (lf 16040943791) (lf 6641584554839210524696)))) (node (node (node (node (lf 1597573) (lf 1008923974476415000) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1062963871671484496) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 972891874627551280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577896691)) (node (node (lf 110511187370119) (lf 918844286689673260) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189349415) (lf 9002983960264349253640) (lf 26941189349415) (lf 26941189349415)) (lf 61028331806735) (lf 3440927)) (node (node (lf 86321931657363) (lf 1098963530357309448) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669463) (lf 11006246948) (lf 135802102669463) (lf 135802102669463)) (lf 1008925627905540248) (lf 3211625)) (node (node (lf 119307280490633) (lf 14496784472) (lf 119307280490633) (lf 119307280490633)) (node (lf 532541) (lf 7305658340891777351716) (lf 532541) (lf 532541)) (lf 7449927751) (lf 900814494413422636))) (node (node (node (lf 1409392645) (lf 117661972529238) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 7969669054559328321544) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964745) (lf 7969885253729721565240) (lf 48933166964745) (lf 48933166964745)) (lf 16577880247)) (node (node (lf 13624500363) (lf 1008923975952810030) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 6051207674188580175886) (lf 855780147877691534) (lf 855780147877691534)) (lf 14295916691) (lf 3375405)) (node (node (lf 6641530511650192507012) (lf 1062934733606715404) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558569) (lf 129753513033766) (lf 35737953558569) (lf 35737953558569)) (lf 141302345490649) (lf 3219847)) (node (node (lf 1302559) (lf 1107975678689460260) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 7305793448880598712356) (lf 4228243487) (lf 4228243487)) (lf 13282128667113555558440) (lf 116560313475124))) (node (node (node (lf 1105927) (lf 918828893258219560) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 6789149491433807593480) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013063) (lf 7969930297422576746566) (lf 119311039013063) (lf 119311039013063)) (lf 208914994790460)) (node (node (lf 13758734477) (lf 1008923976489680950) (lf 13758734477) (lf 13758734477)) (node (lf 16308936883) (lf 90169885884436) (lf 16308936883) (lf 16308936883)) (lf 65426915254295) (lf 3359035)) (node (node (lf 118207768879239) (lf 1062934733740933134) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 129754720993336) (lf 106115288719541) (lf 106115288719541)) (lf 1892547) (lf 92369916756008)) (node (node (lf 29140078370853) (lf 114359611818032) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047669808) (lf 828753594659766310) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1639370194860933164) (lf 14228750531))) (node (node (node (lf 13355835527) (lf 7896107275837910876200) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 8781478916191355863048) (lf 59926403964965) (lf 59926403964965)) (lf 8560262142083443753096) (lf 3547567)) (node (node (lf 14026924173) (lf 123159664312398) (lf 14026924173) (lf 14026924173)) (node (lf 134702591025301) (lf 8560027923010472411158) (lf 134702591025301) (lf 134702591025301)) (lf 9076770979996205891734) (lf 3162439)) (node (node (lf 13745439023113) (lf 738675561106538518) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 127557308317776) (lf 516147) (lf 516147)) (lf 15906709733) (lf 783718705078321192)) (node (node (lf 8412526040113556504708) (lf 1044942876092203076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 882806686598234160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040911023) (lf 1008898685708599320)))) (node (node (node (node (lf 1597575) (lf 112161730035756) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 1071975468972752984) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 1098997064119550000) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 958517)) (node (node (lf 92919001325701) (lf 963864884029276204) (lf 92919001325701) (lf 92919001325701)) (node (lf 25841409253391) (lf 90169349013516) (lf 25841409253391) (lf 25841409253391)) (lf 22549241934) (lf 3195173)) (node (node (lf 117108525670547) (lf 698139315498287116) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 114360215797796) (lf 135801968320663) (lf 135801968320663)) (lf 1826971) (lf 3244397)) (node (node (lf 972861642219094152) (lf 16510050422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 1153012775078117412) (lf 12953559221) (lf 12953559221)) (lf 16040927463) (lf 123156846370860))) (node (node (node (lf 4630683653) (lf 1008898686111252510) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 101164197019656) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 9002983986652628320312) (lf 44535120437257) (lf 44535120437257)) (lf 16577650871)) (node (node (lf 147335430619140) (lf 1008911881727377460) (lf 147335430619140) (lf 147335430619140)) (node (lf 1071961176664227982) (lf 134149948997646) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8929188018558074372242) (lf 3506479)) (node (node (lf 30238650343447) (lf 140747891376140) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655849) (lf 13153894448) (lf 3825655849) (lf 3825655849)) (lf 140752589668568) (lf 3441021)) (node (node (lf 1288063580368977934) (lf 882796796832153638) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581247) (lf 9076680879959936892964) (lf 1581247) (lf 1581247)) (lf 15638241449) (lf 123157516673078))) (node (node (node (lf 4764803079) (lf 783718699374067752) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468488) (lf 1153012773199069192) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119311039013061) (lf 8707836089169320017990) (lf 119311039013061) (lf 119311039013061)) (lf 16577847487)) (node (node (lf 7527046286980775231620) (lf 123159530963008) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 17181081620) (lf 1482805) (lf 1482805)) (lf 12618104419557713690646) (lf 3375425)) (node (node (lf 118209782145171) (lf 140747891392526) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 108864805060676) (lf 106115288719513) (lf 106115288719513)) (lf 1925283) (lf 109964250284104)) (node (node (lf 95119098552453) (lf 130852286480432) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624304824) (lf 1044926379994775590) (lf 106115624304824) (lf 106115624304824)) (lf 15906676909) (lf 117660831105102))) (node (node (node (lf 1122313) (lf 123159530766376) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 8560172030501967134728) (lf 59926403915789) (lf 59926403915789)) (lf 1053954476615417994) (lf 3293449)) (node (node (lf 114358739894408) (lf 698140414741495816) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857885867424759956) (lf 972859988790083606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5973401673) (lf 3293511)) (node (node (lf 48929945346057) (lf 891797948437413910) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 17181573200) (lf 1548467) (lf 1548467)) (lf 16443613413) (lf 112161461657640)) (node (node (lf 88859811120682653817520134) (lf 1107993270875504708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 1044936275599491120) (lf 117111478853765) (lf 117111478853765)) (lf 17248936169) (lf 6715425574329711493144))))))
set_option maxRecDepth 524288 in
private def p20237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16da353c7350d4e1c92315c6170b0a18aa670c5ad19c134f669e8680828f041c0bd81468e4f3494041472387de01ec27784208d5b0194356441f87de01c420f468b853216740e583eb0932362c39187270e561b7437d86ab0d16105c100814501cd362e24c85c50bd11c7639b871c9b131cac3914d5584fa15b46aa46c18d820b2a68ec57b1a391506334852b0a8134762618d1c8daf1d0c36b837a9b0f0efc69d4d698396088c6b44d858b2e12642094d8387de168c22e841e9b03073c3884d7f8b42335a205c3ed081535f62098d7b81ca1a2437d4d798ac609bc2f782bc8d831b043534d778cd60f926bac5a5049e349e2348d269ae70c5c0b74d6f87da013c6b942f185e20dca6aac5c50bad1bfe2ab8559005513961f5830b1aaa35bc27286fe9ae7121c204431d8a5e199218cc319063a0e426b8c1cf0425349e2bd85c28c57131417b862a811b0f241c8408b811600040464ce1862a084a0c6c18d19c134761f68d268ddf34743774d2780a6349a6b7c1cb0b3a07fa679c5a519e535b62ff8d6b879614cc3314d2788ca102a0bec1cb02fa0c24693808a9ad30a640fe4d67852a03ca6b2c6ff09ca07f26b1c3eb0b36134c20a4d6187961c6e29981c48e1f1a0436e871b0b6d139638786ae89c7139427185269abf343c38a4571853607f227cc3e90ae20fe227bc4f70a3613e26aec07d1981356e2848d59896613d26abc5850982344a644c3ed191135562cd84d9082919fe387867e870b064403680a8865316ac0388420864f0c9c1c283289aa715e42e1403d839200f2392c1cb0e49354635586898e561a226a7c013001e05a25a9c00f02d51c962ca806503fd106e1f7841a8d5b072c0838179061207fc0a386ad0d1f1c94347430580ee107a180c30506fe0c0256dc5290a791c4603e871095b3049c265417182e22b640c18b5282e306040c38ada82db05c400d816c96ab353c6a88b2304662d526a8c237047e2c626a7ca49147e08d451c4adf97222cb41748ade8c5b073402681ee86630d241988343100d1436286853c8c5318b42a686289a9b09941544d4b8b1207da6a4c31f062e096a6a3c6170c4d351630b85850c4d071e1c1837d0a5a071a10ac3c3078e08526a1c3c106413506084816a9a7f19a42a14d3d8dba1c6a0ecc1c9007209fc0ec4d3b8cd60f8a64ec1a9193a149a69cc11f07ad34de0e78d358b5a0852369c7310da506ce0d381b29a6712d430e4d3183a209a40154d1580be3452697cc7d06d204da696c59d08270fac2094d2180663482695c2d3072134a60e785a90ac5349e0ff8d258dd219e2691c24b0b5201bc1084d21839210cc10e805d03b2347e043869f8d3e347639b867a8d8b1cac3624d1b8b6e07f468cc6e90e291b0639a86c09a2f343c3814d1587d6104c04386f78dee1cd433c4d1387da119c024840a8e5f0ebc1e846758cea1cba688c3970cad0fde1f483f69a1f1cd437b4d0d9a1a343c59a82191645343e11882251629343658b8b45043e2cba685c1c903b134261cd8656933f267c4cb86451331341e1f48569087a0fda061c0c30d0a1a8201ec2e30ad600f40ed4d0587960712681c53307961992645c3c3191534061fd848a99ff14bc31f866299fb0ed409f81ba99f70edc07181bc99cb0ebc67241c58352071205fc3bf0cc9002e3858696800b002c00280be87cf0734023858705ea09440fa43e587ce0df41f2467180a6101a337c00d0ce219ba67cc5cb08fd108e03d84228d231cc4348442387de13bc2d5842299ef0f243334cf58af61012679c1cf062609341094cf18ad60762352c3ef0d4933be1e2866099db16ac675c617062e1902674c2db0721339e169832299cb0e5c1ea4ce3804205aa670c10902dd10761f7841c99bf0fb40e680550055337625985268d1b1cdc34647218e6a1c824acc9590a4d336e2c4805508111bce38786f299b31cdc34f4cd78c2e190266ac2df06dd1fbe19787ee883b13a422b841c88b31164669c5a3199d1a962748457084119ce33986a4817306b405c4cd187de1072667c3ef083d33362d38ccb8b5e0ae2660c3ef198133261c082bc998f00840b94cc5842a16a4661c5ad0ccd33062d7841e997f16b41094cbd839e0852085c10b02d132ee0848168997304c408f802a996f046c095802a996b099c15e4cb387de108a658c3ef0b5e108a657c6f10d0b1cac3424ca9834e32a238fc72b0e3d32b630b862499571cdc37747118b5e084a004c009000215b42eb83f70e3e1cac37847098e861c2235cc73d0d711c36388870c8e1719d43854ca9874606ca653c6f30e1e1a8a652c6ef0e6e1c5a651c26705711936651864b0c9a2d4a651cb550c9e2e025c1cb5b170619445c342c186560e2c1604ca183a2074c1c84c9f84ce0a4264ec10d03891b2e39e86ca99370fc41f9852699330b4c64bc267074a0e4264ac3470c3e0f4432b8c938e761b82648c3a7024a0f5a647c1fb165d3236168830e991706a40a881c4991316142054c878d3a1ba639a86a68cef19dc37446bd8e521af235dc7430d753216084802a990706a40e34c818966132a39dc73d0e7531fe36f86938e861a4a34dc7110d3531f61b18c7b873e0f7a63cc3a5051931de0d380dd075206ca0d8c1a7024e06c21ecc55b0aa606a40e2815302a219021ebc1a703610dd61ec837507ad31d62e7838f0a4d) (ReplayFast.packedGroup 6 0x402345c38500de2c7c39b8d648cdf0df419543858cde0e145548005163e23043908b1502022c7c5e18b171a4e32642cf8b250d162c9a57cc04915db15ec2044721892a2eec5768d270b3a167c57c849f05461c0c39085ea91832aa458e466f955236cc1c243098b42170a0cbcabb0cde066c0cb8aa906122c7c5e380a3163a125469685a51aa60c044604d2d963e125458c8b151b6a36ba5e3c19b163e2c7424a80a3163221d45e38b229a330e8c1eb4c89877a07025e3c23b162d19be55d8aa90612001433748bb95da018457a8af715de0894696466f8cde2c7a193c2d502210c2658f8bc715762c7c5548309032e3542184caa9000a2c7c2a2819b1aae0c041c28d7515c62c7456b8b19162a2ca424a830905ce22ec19385a10146349a5d9c2d902211516554854497272e4c5d98b95044a2e825e3caa917872c742138b1a97772bd42138af2976f1324290848a972f14cc0e146d98db21bc2460c8c116322b5c1738b28970714b40e1466f963a125456488e6806f041c01b80ab0cdd2b2658e8b2109aa2b8a562c4c519112aa60388cd08e6b01c439a48e3878607022a2cd51163d0e1658f8db100e23592160c9ab0a4d0ace1e082c083230fdc2a28412800b00146e3806d070a004c0b7816b078606440218049163e2aec24a88e2800b001403687351639064603680050e6a0e140248013163e2e0c0c8816b02de0f0c1598c82801b2b2c2138ac8800b0e14024802d002601b458f8dbd177634646e3816f1b92001465f8313001a2b345658ac9158e164c6838cab158a1c5c11d8d96801b12545e18bc70c8e2ec2002c043009200b458f8abb092a2f0c5548bb7172e02ac1f48d070396018437686f1001a1a140024dc99b8e01b41c2801302de05ac1e18b1f0092010c5dd88e39906147424588e29b8f02641c24dbf892a2c725ddc06d177536f604d83849a3301b46684ca5994a365a5e2cd191b2d2eee6688bbb178610f45db438580da0e145e28dbd04ae2c625e2c06d070a2f146decdbf015135be2c98743892a1d0a5e2c06d163e0e146688dbd020235bc5e2824b158e12545d84bc5842e334458f8bc5092a2aea6e2cd970ad200fc6e1c7171b8332ac1fb4bc597862b2c5cb8ba50b2a36e437487150b6e365c2b28bb719322f126b7c06d19a237041258ac7176635bc5d84dc1842e33446d74dbf831e2c626dec06d1b6336c458f4dbb860e06326dcc061053216540fe4db7959a10c45654d8b959a10f4564438580da2c7c6688d8b1b6e0e146d9c24f042e2c7c55d8b1d162e040458a8063092a0a642ce8db303fa109c3558b1b1b1232645928713164e17fc5964db7963e362c0368cd116422aec6a88b1d092a239c2698b2b1b6621d465f8b151b6b088458b4db3842e093c6d74d8b80da33446d98abb163a12546c54db380da36c66688d64977710c42138bba9b5f2aec58e8b15162e018c696c59d05322e6e5cd8d2c9b2316042044d8b95762c8c58e8d6f80c635a62c987429acb2c8c2188b1c9aa32c842178b1c9a3703140154cf19b5a167414c8b9a998b14b46414acf892a124c5674ba981ca35440fe4b9b8e021ac40fe4b9397262ea41108b9a972708a411d8b92977316a41084b8397062f042138bb8970710ec2178bb68e87104c37d84a18db2128239ec30702d91cde2d784208e6b168c210473180d6333a345c0610d1505f6113817c8e57165468d47298b2e3592389c5971b151c1e0e78cc48c9b19345c1448387da120a375c0591b211b7602e8d6889cb01a427241c9839233c20edc1c903b508060e58200882b0fac20a41fd839607f220bc3eb082d1b6e2208d6e8dab1bac36a46818dba1a0235ac7290d691b3639886cc8cdb1cf433646cf8e861b3a36cc72b0e0d1a0e39b8682801b1cd400645498e2615221bdc6db06f519b636c837a801b19b40064dad8b3a01a424a84129b57169c20d4d8580c6361256dc50515b50ca61f78328860b0fbc1824215839e08526a5c1cd1a9507662b781d89a5b01a46964cf987e233e201ec235007919c61f68670883b01ec20e4cf587da33d2352c07b0d4904460d5811084e307441384211839e0842107c1cf041d11fe1f8847e835f069c0d741b5834e06d20fbc1cd03ed07d60e681f483e307340f841f3839a07ca106c1cf0419101e1f68406881b0fb4206442187de108216ec1d305b912fe1f984be83df07340f741c38352070a0e0c1a9038110261f68408880b0fb42024cbf80f232fa391c5ab0e4533ce03c8cf299ff0f1467f4cdb87da336a6d4c06300d22b0a241c4830811369e1c58387064536960a4802a852703a4015428f851e0e041494da388aa333a6d0c44107f135be01f83f89a37089468d4d238b4e333a64cc5811add0ace2968516855f0f0464c4213849601bc0e78d230b520abc159821285e30f741784d9f80de092c67046b18dba1ac2188c47b0919084e10983110721346e0e5829b1a3532fe0e7831f197d357e6af85b69b3b073c18a85ad041d33860e78ce0822b351416f811487f30fa42b483f89b270fac6c94d9b8b5a0c5466b4d9980fa32c20ffc1cb03fd365e2b485b69acb072c6c282a31ac934d603c81cf063e34d2656c57f19591c460e787109b2b00c40c180889b27135420a4571839615c2388c3130e2136462ca8d689b1f02c42934d8d80ee32ca392c5690b1e)) (q (ReplayFast.packedGroup 6 0x80c6d382b89ba30f243324dcf81aa06ba5e1cc0517862e826e6c117097604426e5c0750419372630f86529b8f05641924dbf824a06d217bc2f70c4d1afe0718d7885531afc1544dbd8b0607c235fc69b0d7d36ee0fd82a48a830e8c6c344a7894e15026dbc37905d536d610182b899530354654427586f209d41754db38412350a6d8c6370c7a36be2ef85db0ac536b604c81049b2b12c42a04d93877e0f7a6c5c3a901a606d408b8123011e028c6988cf89b0b033c063802a9b0714742464d7f8b02102a6bdc207064135e61da81450c6606fc1878d758da61a5a6b4c585081135962fa83c90572357e03a82bc977f0ea45df4d518962041269fc4b7022134b62878d1d896234fa67cc0d3036a0a44145812319f1345e07181be99f3160c0fa4cf181a606d2676c08f01e5335e03a802a997f01ac0794cb18742361a5e2c101020a0a2c0358251178932be2d5841a994b04cc1eb4c8587760f8a63dc41109c12f1e0a1830e8a5314a45e3453f8a1e14fa1b4c36907c92f1e282853e841f16941074bc5808e02a25e1c58703e12efe06981b29777014c6c8435787720d5c63d4bb980a207ba5d6c203056d2e8e2be81f08def01ec668408980ba10dc2ce80890dee10525cdc57d008e07ca39ac45d0e692cae02c8082807f060401f8b278d3e022a591c07319092c8668f82e2963b00cc68f8ad096370c2c15a816501e52bde2ca856b0b6d2bd603b8d228ddf00c46ca86ef1b412bce026810495df19fc38c87f48d6f32ac178c03507f10a8603a82f0850b15ac019859500b219ec33c8cd90dd207240ed86eb0bd607fc1688399053e0a8436b86b705092b8e018844307ed2ade02681f28b13162455b4573845e15cc17480830d3e076a471c05111c52b8603c83131ae12b5e028858705f207d2569c04f080d2b462b582e2959b162402a840c816302c467c4acb8b2610e40198ac98ad62aca563c5930b6d1a262b5858f0d120b8a562c02f00b2021a561c2450e212aee27484510e6d2ade02a840a95671c3c0434483889e120a0cbc58f0926065a473c0531589120e02784828dfb092437e45718b3215c2471c2530afa233e17981f4918315d41fb48bb8b2e00bc2498d1490ef11e42e7486d85a60c92425c5a308a6354a406c0871a4a07f2401c59700be00bc24984130dee02123fac4310b6d0b8e01c82791a1500fe01f82e303b51f7e1d28c9e8e7b05340884715844a0a6442d47138afa07ca381cd2319a6183a37ec5a50afa35c410881f5055e07ca37dc58903e91be61c382908db316240f9468f808e07ba345c56b0d13336438b85b68c9f01c46c14649874e0f5a1c2c595070917ae2ca822b03f9166e368830e86531674034829b09262e6a185c2b50b5232f2149c10905263502178c2b517710a1e652841680cf019c6c94005800a2aea057c2870b9202ba0c8c03b093a1c143818cab1a1e0642109c0631b0a0a746bd420185a60bea0a3c2db1a65039e1378562800b039c0378005084a2c7c100840f092a018c185824b1b3e2624595859b08261bec37e8d890d1e0ca423685a519e62c841088d7115922b8c14a8307028e2cb456b819505e2084c3028b270e262c92194c49500c610946b48b22861708040318b1f092a103c073806f039e001458c830b08da093c2d28b21042235c4327864907822ca459585790c2e32fc6bc8ac90fbd0c2e58c806f084a2c8c40185930c8e2c842098b2b165a119c37d8d0f0b5a196458d8d890e2a2c9c2b485b70bd6085c14a8210815f02bc138420181ce2c740378cb0836f0ef41f140e795762c5458f832910da001421281b708d22c5c58d80631b5a1c04358859d0532080418384950df61a2407380e500061be465584f915c60c2c42541b7800a10941948b1f162e1a2c1128b2281cf06dc07345458db2105a237c56d015600ec13e80c1195e0fda194cb15000a0ca422e8b1c865300144068005084a13f440187f508de01c46868b230b2a191432583290a8a36e437487151b2e2c6a0dbc1b70e7a0802436c0a50009212e5958d7f16512036590845b1639200e591865116311fd6002845516391d0e1e283908e430e040d944a189421bc2356c2f7098d1a9e2d38cb28d17018467845458b2a2e8c5d68bab1b2e16ac66b8715060e1a9a1c2cbc51b710ca62ca80610c8a192c19485690b6e1c5c38a8cab0dd21b6c6dc81ff15c236ec577432995e62efc6768bbc832f357c2094179879600362998c82800b2aec0bc806f032e1c8458f8005032e00340bc838500de1cdc1948b1c893f048408844178076341a1c2caf700de1cdc57a859300c61d0a0bccabb02f2065c002800d15c60ca658f8495065220320bcc1790e6a2c72194c8e70286050446788e3109505e655d8b1f000a00345548329032e0e14686817911c60b9a1c2caa9001a2c7c6df82171b5d0ca657a849511750b9e3fa8877028220f20bcc7f510ee050c4364065853207f2006c197163e0e140328ac300de1cdc0068db70092093c0544065800a0e1455b8545163e01941948735159600342ce857b02f20c246938ad30b3e136456784171a2e127a0bcc005070a2adc58f81970a8a0ca439a800d1a3a2acc6ab8ad11596167410b8257158e0c040bc82e70d5a104440143299b6e2b346c583291aae2b4c3218ad0870b065c1c2868b00de1c8612780a90086) (q (ReplayFast.packedGroup 6 0x175e69e80868b2f165c20e85d7042e241411782310422169448845d78bae10744ce89b103b21a8436287f5035a06a407989448baf165c032841d133a26c447d85c5124a15bc016822f0bae342a2cbc52500ca01242478383071e0a4420e89b10b2d175e350871f0bad1fd614e82ca8f4f026c42b441d883a2672229c5a50421107629281ad0356337c247806500a2011c0168383071e0a442e284530f4e24b447d891f0ada107449382110b1a169449a823d1bfd1076111841c8f4f06b40d4827d11061e9c079879c8f4f147c1c48cc30421114e229878f84fa165e0d3881e88a7085c2e28051008e06b40d58cdf005a24b447d891f0ada10744938249126a163c6ff441d835a06a414d859900ba07f435486ab0d5e32ac6c4867f15c617a449980f3123a12645958497125e05dc498841d124101961c1838f052214940d58389035a019422981cd03aa337c38989070056123c1f7878f0b2e09f47028939125a24bc4938e0305720a6c49a82550b8223ec21687a68b2f0fbc292848f071e0e2449b8a2913f228242cb82b913920a6c3d445978b2e00ec10b82470492244c510842d00be1e6e0438d3d1b2d1e3e4cd8383071e0a4429281ad0356114c66f848f039a00ac48381d500ca0e2470282b90f1d114e1c1838f0522114c3fa89b10f311e3e3c781ad035203cc0d581ad0f3a073c3cd49b19362380449b47f588a601941c1838f052214940d58389035a123c1f6802b039e0ae434e879d0f1e26c43fa8936936309e413e89b08f3b1e7414e829913951e76292851f0a46252414d89588d3b06b40d480f288a701941c1838f052214940d58389035a06a44ee892913be2694517827f091e0fb401581cf057226ec3c782a301e6252a032c383071e0a4429281ab035a06a403289dd1252241c4d2827f145e123424783ed0056073c2ac876d1376359c10b845303b2275434e859d00d21ba40fe829501e61e74071894a9acf073c4dd8773043e18044ed4a2f934a09fc3cc4907925227741c1838f052214940d581ad039a337c389802b091e274c10b83ef0ada00ec4ea8a2f0f920fdc05386f5120e1a047044a2f885610b44ed8255120d28ae4df829912991fd6493891d124a0a6413d878e8e2706ac0d68a2a8c8f085c4938219044a2494389893480cb01941c1838f0522191c29281ab035a1fd413d827d124a073466f802b091e24b41f7854f125e07cc10b8a2f1262109c3e480a70b8211ca517c27d07de24bc0d681ab04f6249466f892d0a4a123c493838f071228bc15b891d05321ea2517c0690b3a03e447d8035085a20360d681a901e60a544064a2d9a4a021a3fac383071e0a4429287f5091e1e62515c1f3039a153c0154a1787620f4a3cdc79b00551e660d581ad0f361e640154775835606b450b802b014e1dd250bc0a70ee51fd61c1838f0522191c0d581ad07da337c01587f513d21dcc05387730abe15642b081ab035a37ea4f4c95f08d224164f48219045e24124f4c9a30446240a4afc95f046208944d1495f935e08644e347f587060e3c14881ad03560fb401585510c8e1494204848d12be1fd411882190c02271a4afc1ad0356337c4c447f5835a06ac1f6802b0ee606a43b6879d19be0e24300825d01f237dc3c7860301c6257a032c383071e0a443238525035606b449b89c90fea00ac0e685510ab226c413c82190ee627a44fc84531412285c204848d00ca1aa466c8ad11c15285e2af85590ac206ac0d680a71bf5114e667845508a609724f4c383071e0a440e689b1126e09e429283f5091e1e624abc0a704b901960d681a90b3a01a403247f587060e3c1488647139224dc0d681a907da0fbc4fc8a090076167403487f5136209e42ba82191a16255c34e47f593920fbc50480690b3a0fb44fc803b0a9e06b40d481f303ee085c3fa8a2104aa244c21680870cf2255e374806580ca07f46b389568feb085c4e483ef14120fb44fc803b085615a44f487f50de60fda3fac59d0d5e1c646dc87f512ae03e450b49e987da27e41f78a09085616cc10b89c900d200ec489825f05ea021c515867b195613e2323c525035606b40e7802b07da153c2478e07126e38344d881f3048a09244f48a210c8e28bc32c8a2c9c1b09e43cd4e0b8c022882704c05f010d381e29283ed091e381413d879a9c0b153c1f783ed1c0a09f43cd4e05925a24bc492856d03e6085c123824911f624d401a84450b26370c2db4e03927224dc2b28383071e0a4449481ab071206b449382b905361e3c13d8925039a337c015892d07de24bc034842b0e551e3e0d581ad0f1e1e340154e0184f624926ffc1ad0356337c496804700a223ec48f84451b8906e60a081b883e30bd40f84dfd84060d8412f4dfb8b8209740e6802b03ce158a6fcc5d90bba158a263c5810afe131a6fbc1d1039e0ada6fac15d02c600aa6f9c4f709f612cc28c4ddb8966141c26442f985f2376a6f8c26d057937be1e1853102ca07120a9c53102a607126f6c3c302c2070206dc58511ce102c06d81b49bd7148428e84f49bd314246ea4c4d989a2a442168c589bcf080c15d4de58a96154c6f1c5e50c1d378604881029bbf028c0824ddd895612426edc58703ed0afe1b0820704b10aee15f83870575376609381ae9b7f0e9c6df4dd18bea37426ebc02b0abe11fa6e3c63f1b8d375609384c89ba7) (ReplayFast.packedGroup 6 0x24082830b8c12246a17bc0690e55084e24c821285e308c4568411589ce366a083c98d001206ac0d682f1020e23ec4858cdf120608c434489150bf6246a083c98d047a13f400481ab035a1944325864505ee337c08a8107127627b44da8b1d0d12017402c8a31139a256c18a830a822b08f449e89b7163a1a2402e80591466273c20e895c820f32b40d681ab19be08f4262810713de24fc4dc8115164e2b42083c4c50c2e06b40d58cdf0b0208f41c1838d0c4e0bec2fd860909d2041c0458115835606a40ba817f0306258418b8168820f163c292851f0a4619ec33f868d0e3216dc2b58925163e258c01788bb0306045416081070b5625dc2778cea89d308f449c89b312e62b440c18b2685ef148c4f189fd05ee27fa178c4fd131a00241fa86510c961914274823d05e113a62918909122e246417bc57f195a185c17b84c885e30bc465587171b2e1b1c1788cab0e2e1c94322858d0b2616542748a0b141e196450846c7806a15a4356cdc10cf513a627e851f0a4606b465984e9139e13d4519893d16362b144ae44e988461ab432c84e913091ab627489868b8b087c4d2459789fa06ac29181ad026e259c264817b0ea21d3c01541378356069c29181390d5a04da2b2c58105c513a60bf808a88df06ac0d484e902d511960f4828a88c3017c02e805b13aa26ec388897a88bf085c11f823713a2233c4d243e18b02117c171c48108110ad628f83890c0a17e43324245835606b437f41fd8aa617920c0c60700132634004899a817b115c691408380b605dc041406581560302004c383071e0a440328009017a24040c085250092123c3c74187932610ac4cc4181805a14941c1838d11f601240238045091e24b44d88925030224d42cf818703fa11b46a9809f04ae1fe449582fb069a22220fec5230992226a0c3c91f124a0e0c1c6852312760c0c2668186830315b411881c90d46336437987171a0e3684498893308d6348c497842b158d02f6491800900ca00b41c1838f05220914129818100be02f417189550d3a0a5415a89c7044616740fe880d0d5210b466c89f703b201544d742e380be159411e84390b262aca05ec27d005a02ac17183e113ee01544d7822f03b21a8434280bc87c310b423742e38aca08f421c85930e1e2b120c0c02d05c609f4503823d07c219ec35486c305960a54230805312d61a744a78db9165627040bb81810b5232f44bf831313c91186292848f13e21114257889687c3159429281ab0a3e148c0d68cab19b207641608cdf13e211141fb42e38b4e12bc667425380fe0412122c00900ca0914117856f05c61a84342827d005a03040038b210c02109403f80ff15ea17fc50d843314210916004827d00ca0e0c1c782910a4a06ac0d6824508c2337c0f18253091e22241c183890bfe0f84449834713dd0916122800908c209f40328383071e0a4429281ab0a4606b466f80510afa123c232859703e2133444d459784fa26f4111885688cb09f411c885688c317fc4dc42458012091420ec1ad03520ad40794245801201fc30080fe8013019400a801707060e3c14885250a3e0e241c6852318ea107415c8009042e0914117823d0472165c23089b3144611944f54597871a148c4928935125611962be85a519c21192230c52500ca147c2918c75071e0e2420e82b90012085c122822f047a08e4230848f07060a443c744658ac607c430e4461802a005c1c6852300aa014c49289af134e258c2d2857b19c2165c2b1861d1aa6212c21284611356200c58f42458012085c1c78389083a0ae428f85250a4631d40328015002e0e0c148838d133a091447d827d0d8e0fd42e28231045a244448485a50af633cc670856311fe246430e8d5310961184232890d09e6243c26c8493113d1b1e12288fb04fa0e0c1c782910a4a069c247881e848b0e0c1c7829100ca0e2420e82bd133a14940248047091e26c404e80f91132183c66989950926264a0c3c2e9111500261c7841d052a01941c18291001200b412286c711f60124023892d136224942b681868e3b336436146c784fa0b2c361871d19b235540ec85c58b8a015402489028b8b242c02389a8848b149449c891504fa012424787a680130e3c1c4841d05720af414a8065005a00244d8871f0ade061e68586a10d8a0b2a004c38f0712107415c82bd00ca0e0c1488525035606b466f848f00a206b40d58cdf052a00b40d48009048a061c2e2827d05961b0c363871d0cfe3554041896902ea05dc0c0897d13c619f61898d4e8b8b24b42168906830f06b40d58cdf030e021a122c93904fa215c0f18203048a2224447833513d500260d681ab19be220c004808b030f19ec33e8cab0d8a0b2c13e892d0ada0fda004c05b00be06b40d58cdf035205d4482800902d605a40c3831312d606044f2418780b60024561891309d206040c3896e80131714490800912f9244e2e2892b13c6002613e8008920b016c02f8973141626140c08ac313d5220e02f8425120e24144418a0a920f1094441892e920b09f416586c30e3a35544f888838b5e0c1238fc02d0a4a147c29189b1124a26cc38f82cb0d861b1c38e867f1aaa26a402989630b2e022c041842500be220a2cbc1ab035205d40c08177134e25dc1898168883b10742cb898891070c14160471f8b1a16bc2d289ab135e017c2b284391565)))) (q (q (ReplayFast.packedGroup 6 0x281a2aec9f1092627ea2a2c1ab035a00ac2a7855d0bc9030613984550182191a22ac0470e2503060e787750ae6030421e893504f226ba060c1cf0eea15cc0d5851f0a4606b406086a107de16bc015804508aa09e44d789b30b1e0a1c11d89a70e2233846598ccf08b613d222ac925126a24e448f82310b1e3712060c7750ae606ac0d6840f08aa249449a80c104621e1443a809d0055115613c89af1366151438e42e980a606044c6824f05d209cc5cd84548c8f24c413c8b1e8ae71d3c49642e9871e0e240c085a500a6093c10882bd039e1dd41748007932a248c4c9899d1322124c003449d931208b44c742e988ba1cc20c0c18105d215ca22ac64712450ba60c082e900a612744c9845515e912764c68053132a1c141c1838f05160ba43638525091612744918991133210f438f46a18a4a147c291892f04f20b02342c98b053626720c0c2e90e0a2654029898d00121c9c0c0879d0bf20ca401c82790eb60bc435086a30d0a1bcc3c0841714551e06032894f009209146d1475b92aa0a644e3432993460a644a3418187120e3c15b81a70eb626544c6872707120e3c15b82e907061c141458053035606b43ba8181093a1094015832912be1e0413c89a9087a26ba3c0c09b10a90ca6292851f0a460ca466987808eeb06ac0d683ed009200aa0c0c98d0e4e0e241c782b705d20e0c382828b00a614940d5851f0a4606b4245849d00561dd44af818108ba1e063c089c08303257c292851f0a46334c0c0878184320b023bac09d0136216a393c389071e0adc174870500a626344978927123a249410c829907de06ac0d68329048a00ac66780a70eed0ca629280490916026c42e42e98e0a2654029898d071e06ac1c481ad06521c9c15b82e9124e24744928219092a0a6442f87ab0ea3026c01542e987120e3c39382b70a4a0ca41c1870505162654029898d00120ba43a8848b0eea1e0413c809d112d1e064d18da9128e167424a80ab053235f23bac1ab035a00ac3cc87750fa91d461c4838f056e0ba40d581ad009200ac3a8879d0bf2257c3c080a70f2e1dd43e5478f892a25123c0c7730f061dd613c8495128d1d463d280a713d21dda174c1ab035a109c3a8804900560ba42fc879d0f1a1eac13c8ace8ea326a44a689bf04f2125414c88848e4f0ca41c1838f0e0a0a2c4ca8053131a002429289230ae61b1c393848b0e3e10c421389f68e3f257c38f809d013621ca38fc95f035606b438f802a8e4f257c0d581ad009200ac174871f8e3e262413c87748e3f1e5c323c27913110ba61c1838d084a10c42178d7f135e287426084c304f228944b8830305d21e422b9c38f071215ca194c383071e1c141458995131a00241f680170e3e24b449389250c8e109c2ce8041065224e42fc89351b2e1c5c6558d068e3f1c7c1c1838f0e0a0a2c004852507da122c00b899500a626341c4869d057217e44af87990e4e1d3e13c89a88e4f109c3e480a70f011c7e1c78705001214941f6848b132a26341c482b70e3e1ea43ce85f912be1c9c4e389bf0b2610c414347278b3a0a644a6842712aa0894143471f924e247424a82990f591c164ca81ad0356337c292848b039a014c023802b093a26340d681ab039a011c0158cdf1322148c21387c9014e1e044c58225044226644c7846d11c613243eb449d87de264a0c8c5fb1435030638f892e800f109c01d849d03221c14003868301811c7e24989388e3b124c24e405380a60412387c0871a4a15c2363c5f900111b0e02e87270ae106064d18279112d014e0298181133116ce11c89e68ae70ae434e44e7805e00d44964107990e15c2029c00900a617f408340bd884a348c273844d088a10e405e44e7921a10ac485410780a6041c212898d035606b41858cdf09ce23ec481890f04f200e41188ad108621a84486868515ea019447e44e7820e014c212844b0872280c57a80fe86170c2c222844b13e50c2e487843d1215014e0828107084a263400486c706161134222843900a624cc492892d125e00cc2c0848117761014352891f0982247449d80590ae605d40bb84e680a71bfc4ce86a5047a16cc02989ad0d86254a2d9c9a90d862532029c6a5047a0f8402985b312c62504361c27915a21c743fa45b3871e0e2435282bd047a16cc0d386c304f2251c328c29d0ca2206a361c02f047a1b0c3418cd905e201944a346c3805e19ec36180830fea0b2c4a18abb0f391bfe017823d0a4a147c29182c113e2282c502827915a216041f0848100a6101435086a312d61304362867f141a0b2c0418643052a0a6c4bf8a0f1a6a2702185c30b00111b1e0838009061606b40d58cdf001211143048a008d4b0e3c1c481ad035203cc66583048d1b287c39289f48d13016402d89530d4a250a05ec9f5017a27c2328ccc104b919164f8858d1351175e340808a820f041c08244ef8ab61792273c46f1241041e2738107001218242fe898d047a149428f852309de175c32282c10d12282a322c23d0b1a26e22ebc925125e163602f8aca89df00242fe898d047a06ac0d68cdf09de24b449c892f006a1c9402f85d689df06b40d58cdf047a16344fd8a0b0b2613ba2c6c1ad0356337c11e858f132213be0178d970e3219fc274c08700be264a083c107132e00242fe898d08ae06a41c781a7071206b466785af057203cc3ce882289cf) (ReplayFast.packedGroup 6 0x277c394894b01ca05ec68a817f806a00cc4e989a502fb121c14480de82f703dc32340e580ba003c016880c81130214017899d0b2a0174002899b034e06b414d85710e5605fc35586af0a8e15a41398d890cfe17a4043802d01be1214243855d13e50216017807f000a266c0d381ad1382272c02f858d1346160c0038289009a097c0fb80df05ea12144e689c30ace065a017c00513360024007805702f6039403a807304a602141f18089124e27044bc89cb005e164c45d8087138619e433f8d0f0e32019c0c383e113890226002800901ca01d4129899b02f602141f1807300ae165404484e7005e00c4494892f1242104c49c891f05ee05f42b3892b0c5624ea044c595001201cc02b800f000a266c04386790cfe1ba438c85eb07ce0a6c4ea897b1a2a022432389d907c2365c4e943e78012015c00280870cf601d4039800f00fe266c342810507c21adc4fd43e38012015c4ed8935138e288c017870e810b002400783e7010a0f8c503408588720212209c9351242249c49e843909c9094e4cd85fd04a502162258a03084a111404289f087cf0024007841707ce10e41f1c3e3086628521f3c425140e24bc2258445089a280c2fe86fe87c710e421b842d143a0f844fb4309882e27544a589db13be163c24c8d1485c717f44cd42a3889e159214ec9db088a274a0c8c2a31295061e4e389cb0e4a26fa0bdc00900ee039603f80fc810b120466d406593860a644a840059336085c15a8005030e0394003800900fa085c15a800501ca001c0048191030e01d403c838f0a3e0e242918085047a281c4c1895505c601940bd82bd144613ec513829d0e4d0b8e5038499092a288c2fe8a14810b0ad40028187042e0394003800900ea01e44ea894b010a126424a89df046f17f44eb40e581ca276c11b89a481cb08f411789ae800b001448040658b8e0ad410b838d0a46061c2d4819115c2021411e822f140e25544d7805f0b06001c0048935003e003c01780ab1a5207d40f982f504e618746ce829501ca1a1c3418064810b0ad40c88217082e25ec4ea89db08c208dc2c989a50826160c0038701001224a4340800f005e021422f817712cd06460c8823f047a27420c8c5b313b5001e026800682f70e3c1c48d9d1abe3382060c4c50153192c4da40078b060a240f94005800e262c0378005042e263400480c10939001e002898f04422632002c217000a066c054800719c2267c2bb85a5014a170a09bc0f50011001e00282170322029400340a9800a085c04b806f0322001e2bb85f906120e2428f8666800b085c1c783890a460014003806b00de01c403682b712f225ec4a1897f044a086414c898312ee17e45cd88e307ce261438e84cd093222c2003c005042e06ac0d48009008602a412280c1026e25d40b58169062e001a09bc2170b8a2b844bb897b0462260a060c28908a9001e28f852308ba11b42784005800a010c10b80c0800b1c4c388813d042e0e0c1c4838d05c6001c035806f00e217142bb8597000a11b4184832b0c0a0f8c1b84005827a147c29184f3026e05ec10c80048b2f17e42bb807100de01ac39880930611001e17187130e2204f410b851f0a4602a400380f50e3e171422e846d09e604dc0bd80050432165c4ec471f848a04f410b838f0356147c1c48523035a073c670821100560af41f784fb000a263411885f913310b8e3898711042e0b8c0548775039e1c7a171c581027a085c1c7851f0712148c035806f00e20adc38f85c50bf20c2427d80050e6208643ce89c3129227044e782e30e4d1cc628f813d0a4613ec1c4838f056e275c4a589d51376277c4f082e305461c9e26c88b28b8b257c2e2471f88d227a42e2c9db0b8a26ea389c711042e160c38981f28e3b11a42f08af88e270a240048093071e0e0c5e2471181f600240378607032105ee29184c90a3e04f427989c51382259426a817b10251c160d581ad039e01f401545758aea010468f8d0a8b330874043431380f20c4c10644978546166424b8ba88de70874225859515911b1e1228cce8d8312544c9469d80ee1a72345c00f01e5118e03a80f283030c2c3cd89f2818303040c084628d0b282c4c289cb0112287a323c9d7092627522b9ccfb0a8b31fc1e94463801201ac082838f0712002403a82b900d6240403b8607030e118c257885b0d0a2632231c009001e2664222844d087227c41f08a04882f276c21c89d48183030408042f190ea216c071883c85c7125c24a8a0a850f125442f4247886235ba0c8c98d133208944c54187830e26ec11e89c6830f088c11589da830317ec4d0417f85361b042b8408982fe135404440098012001c060c6091341014e2c0804908c60b8a01dc1871321001e01d80070322002201dc0530302073c3ba898d035606b449180c1042e093c123803b07de1d4201dc28713ee26bc503803b04f215d46858427194e0fda143c5250a3e148c1748545082e0a1c37a85930ce60bc4160454593e226a42c9868b05e10ba6218843d13e103060c0800705420402003c52500a606040e787750916001c1c1838f048e0a2c004809b0a89001e4ca898d00a6060417480c1039e1dd40d581ad0ae6011c01583ef000d15ce4c6805303020ba40608525039e1dd42458009071e0e0c14585450ae616bc04e8cce8ae7149424588990aba027444b8427087a)) (q (ReplayFast.packedGroup 6 0x244178402f808600b4017899b071e0e2402980fb001201bc03582b700b200ec4c6405980d6251201dc06f0076262c0488714808700bc4cc403d801e010c004402d8002240401e8425005e0014233846b00b200b450389d5138227c407a8385129d01660498008805b00141c781ab071206b402180a701ea024c15b802d007e1e3c3c18785005500fe03289d6807b00140d581ad039e00c4037846b0012010c01580a7026e00d63c289950f1e264a018c001120100be15a899a805b06ac0d687770ef200aa000c99b056a0002001c5d70de9000603f800513360e3c0d38389005e00042128c99053a266421c844b088a0c2c00189f1005a003c02680bd13f61a9415e8651129900b61f780051336069c0d6870501be26fc07b8273051216544a689a90dba00cc64381c8800f0734026802a80032664017807f1336069c0d6800107de00fc01e802d006a00cc01887050006001c06f808b02fd00f601f8001005e266c02c805f007a016c4cd83ef0e0a013c2fe89f2807b00bc000805907de00140418705009e012c026803c810700bc000803f00b2017c002899b035606b40418cdf01162c7c50c89d7138615ac0424083937e020c02e8089010d022e2c084828113274c3ce808880bf266c00180bb000a069c0d6800f00ae01f403b80df01160a2415189a9010e26fc142894c80b300fc000802f000a266c0d381ad07ea017c02c800f00ae01dc04584850bfa037c1398289010e15d44d283290111022e4eb808b1385016602f803f1336016402dc5fd1386017402d80050b2a0b8c406808b92a228b4375405b846e266a02cc05f0ad20fd401f800107de00bc03f8005071e0e2415c80591376275c4ef805d00b6012c026896704ba1bbc4ec84570d4a064442d405b9336121400281ab034e06b401580df039a09cc2ba89a480b3020c3ce805b00b2021c044c6790cfe1ba438c85eb030d016e4a4805b010b0174395408380fe038402d80f70b1e270c02e818080bf00bc00083ef0e0a012c2b4803f000a266c6e1805f12da1c942fe897280bf0014000802f0ad200fc35685691b8616bc03e8087011601640c1805f083a1c9402d405f80b21a244a8405b8a4a147c291895901ee286201fc001005e0014044805f001e013c025804d00b62634042841d007a15a46e187251b2e26cc4b98591007e28cc4f583151a6e0a5404186f10dea1b143408673059a022c0ed83cd02ea3352041c72509f21b6c51881150d1900f60d489a912d215ac4fd858f0b6e1c5c38c8cd90cfe00f4045808313c605d433e897c810b126c03f810280b700bc02f804b001e02240008005010a021c045805d00b605d44b2897908de060c4e24085805e017c026804f002a022400080050cfe1c6404280a900ba1bca054c67f0e3219ec65583ef000a266c4df81870b8e169c27c8d97139a16442bf89cf0c2e158a042c9a9134615a42ca85b680bf022400083ef005e00144cd81ab035a1c1402f848701520304043867b0cf232ac37480851a0e26a44df81cd0dd600ac03b80e4818306ac0d6805700ba00ac0e689a2815300bc044805f00020fbc38280050152266c24380050cf619fc65587191a0e2bdc4df405f80020fbc3828089005e00140d381ad01be09cc02f81c90d4619fc054c08700ba262a02fc99b035a069c06f828907de1c1400289a5134601742ca80870cf219fc37487190dd617ac6cb805e811300041f7802f00fe266c0d381ad005a00d401980310e0a001c2c084871932103406f8451051226b4060896280bf039414a869c800f26a44b48583000e0a240fb82f304bd0006017807f1336000402f802d006a00cc0188089093602a424389908153069c0d680df051226a44b185811932103426184748113266c0d381ad0006037c1448b1f1352258c2c0840d07c2131405489ac80bf05ec0448005133605f402f80870cf632ac0cb83f90005065e002805f010e19ec66c899b034e06b406f8273051207242fe8b1e82fb00144cd81a7035a280c24280f701be253c139828900b226ac043869f039105ee044800502f619ec274417b995633640bd8d07132105ee24d807f000a266c29281a70a3e148c0d68581090e326420680df08ea1304139828903920b044da805f0b26159c577808681130134025804f000a06a4044867b010e022c02f805d00b605d44f8896b135627044bf8569007e19f44f24089800a191465583f8810b121424389d71a0e274a000c02f000a02140e78089000205ec505858f02fa1c942b48dc282fb00144cd81ab035a27c41f6804f005605f402b8ac882f700144cd81a7035a017c2c98d15010e19ec33f8cab19b21c640cb821307f227ec0bd8487039209cc06f4213809e01344fd88c11365065e002899b0932124c392858d032e013c0268644832f000c0d381ad01ca037c07b817f85122c7a001c485090e27ca000c1cf000a266c0d581a7035a00040168003006a00cc018817b02fa084c072807500560fb4322896905120be406f89fd090a159c0cb89f282fb14940d3851f0a4606b4160817d13e105ee0d381ad13f605f44d940e5834e06b44a6817d128d0226042802f000a266c0d381ad13aa277c2c98089061200b40bf408993aa073c03a808902f63452044c1ab035a00b401a802b07da274a042c02f000a266c0d381ad010a01742ca808913aa) (q (ReplayFast.packedGroup 6 0x14c417444178752105a346c22b17c5123e5dc848e8d13075c58b468787260bb208ac6cb022a19b2342ca6714d210d4532430d852e0c32341c265073219b20dbc3a3036d06462f08190831301fc0c442e18cae0a0e35c866d05c20a0a0f0c1e1051d0c3e199830e8bc707842f1828e8d0318fc6ad464b8d02192c45f4681868e0cd4465467d85b60c8a33dc2d105d512f625e81108c8b07340e7825a86f30de416786448cf30b6419246738bea0ae2328c4a30b821852242c3c50909192e19d88bc8c8f0b6402f446199263422158c2b108c1191619181f9054d18ae10482b685ef128c17b45f7875a0f4a2f9c54b0c4d17be0a482dc80ab015437d45eb828a0c3c6ba81ba8bd315e431345d9809a012c17d45d785fe014417e45c5880604d4264448f891e1484266430b861617122b4c3a70ad1171e2c6804705f515a609285691b7d127640a850311d50c2e185849c8b8b0c2c465427784ee195a2dbc143027e214a2d9c55b0aa619022d7c3fb0991165e36a873283db07b4180459580f20aea2c9c1d1039e0ae22c7c2091b6601cc15d458d85f615740f9416182c2056c0154587857a0adc2bbc5a91ae115d61cf8d8687cf0f2c0b283e68ae318cc5e34467874e04bc23343d5872a0f522b5c7d90fba00aa2b4c55d156e0bea2aec2fb0b0e0bfa24dc3c30935061e169818686f71a6c1bd427184e20e42072c2d301c908d611a8bde890717b42414495892a1574438456782aa36ca17ac2f510e20d54405456594da2f8c10e8bae8abb0cfc1aa8808847308e411e822317c9151e2158a848a47297c5368225153513e6169832089d307140398c8289cf189417e44e583f60cfc5eb44c58b421982119c4c50466089c58a44c59476086c51c449d8682202a037c06f1ae1126e0b08d7a892f0eb419c83d2854b0a941bc830c892b12541a7833910dd125640483370fed003629983cb0019121631f86668907176443b448183ba0a3a237c5f719ed11ae2f0828e88cf078c17d44618bda02ca22fc06b00e6067a22dc41109fe304222bc5130349115609682d5082511460e982c0889f082c651441d84d60e420a7c14f1b49105e06e81b48827052469f43f98a1212cc56c43f583560b5464b43e78c7e0c921f1c3fb1bb50f8603c8210871b14cc64543898c4a0bfa1c2c11d025e00aa194c62506010c2e1a9833b10110c261a8833b10dd0be61d883530a8a00fa17bc3fb092106f663f81bc85eb0d441a987f685e30ebc1d8884285d337d40e2400d8e0e01d400642e787160e041c780e685c7205c0a287ec859b071464e816e8597202446b8141108d0b0616a802a855333ec1db82a883e318f40f842a385720a8c15e427188f211ec13842bf879218f431b80e79942039c1c842b587620eb4423429d875e0a72151c0751ae10a761d688a8851315342a58640850f0e44650826b0ac50a1603c8706850307ac14742758a8a33f2129cc7f079d0946027840c848b01bc106423787f61222059c0b304e1085629983cb0ccd084e09981b483e318dc2b141db8a36199a0e4c5f50391072e2888dd4839317043074197876206f20c8c3a901ba0a420c3c3c30721060e13585ce83030e9c652417f8bde17cc2b1417d80b2362a0bdc2230d8504de1f88dd6822b0e6413a405b8b0a016a072c3c51b8d036e04a82be818312cc6f440bf81de378205ec041118102ae2c381f081530e5c64a40318b0600c2045c0550db1022612a8b9a810f11a457c407d80fa1cda042c0551a95020e6db828080cb0f5c0d980ad1971017e1018d4280b7036c202405981a636fa02bc66b017d014e06a8dd880870e9c0d8403f828206ea01ec3c1175900ee15c82bd015a335a01bc3c90bea1982018c04d051207da017c215038900b6281850111d9001e0d581ad000d001603980f280030004480800500d604da002c02d133600bc01d807100620e241c7899b005a00bc01d806f056e02440388005006e28144ec895313ea27140298299050e284a01bc99b005a00bc01d806f012201b4038803700a600d201bc51f0a4600b42798389071e0adc2128005133600dc64c803d140600fc4c084d510c100f602b8005133610bc223894f125e270450380ab0bf2125c505403b884a00f4004824501f632646678037806e2814501843b13e100de01b89f5085e27ca01bc429084e284a01ac9910063265c2148992805f00f40168005035606b4017800901f600c44a28995006a00ac1f786c100b100d64c689450712073c6fb87a50532262a018c03d035606b4053803100560fbc01a40318712073c6fb87771316251414c898c805f0e3c28f83890a4606a4038809300de01b4048808f056e13cc42d82e712f625e414c8942805b00c4016807108b600f4363402d80022404021802d133600f401780370012326401d8993132a016424a8137128901660d581ad0f961f34015403b85d2280c21589f2806f00bc01e8043005a00144cd838f07060e241c681a900de01ac15b8059006e2704501894f1b720a64355803b0d8a0ba416585811aae344c64c82730d42130c0f981f704a20bfa01bc06b128a00140168043005e01641c4806f071e01ac15b806d00ae06a401d83eb000a266c215843113e6270c4c085811a2632640e58db9098624c4354803712d901661c4806f071e01ac15b81a913aa275c4a584310077) (ReplayFast.packedGroup 6 0x1b6e05186da8f4b1e94199832f0e991e963a483390f691e6630f87908d871b0c3cc479d8ef615442b081cd0c4e187c594475d8c3e1dea362cadf0eb90dd636283748f3709fc5928279168d09fe13f827d162d1e660e781cd16322cc410c8b3c8d87073c0e686c3165d0c3e168830e8f2f07c4677478f813e077c12c47858bea199a3c1c20319cd1e061f78a788ef3051419a8633076a32322a2c54503751da600c800f0ed11dd663f8cfa8e5f0b1439747698a5a053c07681c2802f03a400b4761990613a4032475f8c7618d42b1456d8a5a331400b81c487ef0d4c050c39707d9025e05080970055000e2b6843f00060fda025c0ad0096005a3adcc8306fa06ca3a8c37316791d3e03b8cd0802f005c59142e9802e0ba2113c017044d114600b8450850f005c14342c1802e0b02360c0170d810e1600b838482c3005c0b0414f802e053a073c01701cd0b9e00b82e683e3005c0f84743802e36c215fc017057d019600b80648077005c01d473d802e36ba0bfc01702fd1cde00b8df48e67005c65b4731802e37e2392c01719711c8e00b8d8482fb005c0be4293802e0a4a315c0171a61158e00b85628057005c01545d980e2368a0fac04703e91666024840682130114036810902de2b6c09d424f8b4a093c037405d80ba1662157c34507d901d600b83c104ce0b4c15783f5035a0e0c2ec802b00ea18aa24fc0170192127a004c017019a346a003c017000e002238ac01316a508ae11587151492088c59a4715847a089451d46ff81e20f1c65a423587260d141e9422d81a60a2a01acb93006a08b4118821917c900d601a821b046917ae218844b14f115ae5ca8ba10446293a01acbd7043e2ffa00bc035002d094e129803e8a9f2ebc5e88225173d122e5418a8d08562a6a1f8c0f102f10fb601f8c7f142d00a6169858c804b10e453d401f8792153a00bc029003e005c012876907da15aa14bc2970dad0aa6162826501c60aa21f6c3f107da12ac06a848a8aaf0354109454f8bea0af229dc3cb02a514e616883350c6617aa29bcbab173a088c5294255872e125a119c2330e2907d612a81f48a6b15bc391451f84f22ac2286cc0b085a3042124cbe904922f02256c6ff086e11342218c4687e714bc29343ef885210d453f4107873e364a020c441151100d601a853b034e1d7c25681a70a3e14343b0403587de0fb40838041006a264c21385348083153c08383f107e614e402085370a4d01061f7873d00821c9a29cc3f107e614e4293454f820e0fbc5b98737085214d45c241078e620fbc1f68b6916be2644217873316c501061f7804116d6182c5b940418e861094216810716fe29342a78557169a170c303821704ae09541278601171a2d745968b3b171e15b402041078e8610b421285570a9e170c2ff82170c1618145bd8a4516862de412b8255049e15b45a88b1f166601060208069020e1c923a1c3ed16d2182c5b0473d8876109c5b6473787de0fb45b4842716e5151e22285468a6b14d44ca873316fd1cc639b873107da14e44c88c9a8e6f0fb45b047338a6e326a29dc52b193514d629d89a10a6a326a398c3ed16d11cae303828e8e5312cc26447278e4e2e045ba843116d91c9e3938b77086a2daa393c447085e2dba392c27b045a342a391c27b1a151c7e13d8aaa8e3b167c2d4825c8bef0cec2fb471981aa124238bc21b17c5166601985988e2b2c64598821d147d191e531842914c90ba61de82e8848f168c20d406380c6091a2c9c3610c8d104e08d841287070e3c00085d107060a4201dc5930075020e1cc80828e270ea467c429380e60a4a388c2fd11ce0bea387c019001e037a2a6c1190a9900fe1d8803e8e0f0e24192448780f61082128c48704a11c0637f8a7d0e022a5211dc23b152a089452c47058a42132a375c12503490a360e6828c84270e9c10942d5896e0b52115ca3d168a08ac59742d785ae1baa0c3c1a9030d089e1c283d68443088411346ff8dfe31442168c5c851b0744146470188562a1a37fc439088a311237dc58909211bbe2e880008a9b12ec377430199b610143388585060108ee111823d17d508e663f83d4844308e411082250476295a110c23914b6088453944ef8a9a13ba228c3a708a20bfc17e81cd07091bd637a8a590432294237ac22f04462e62017c5ad1a6a00ba36dc1cd0db51bce2d982890bc91bc62ec80de893f034401542d585aa127a377c2d50e7907f62a581fc8dd7188469944c7898e179222fc12d08bd1ba62c0860e8dbb08541e5872303890a1e1d28286897b052c25e46db839e096236ccc5718d610e454746d58b021012128c58104a11b1e16a83028cfb0f1431b867c8d8b0ec40de423f85a61d0a114c38b07020c0a113c22717ae2f7c11f8a54844f089c534822914c1089e115822717fd13e6566830280eb01cc03a84f88d87086c58b46c1874e069c160cca105820e4235bc07102051abe2aa854b0c49139e0e681d309cd1ab606a81b289cf15842a884e68d572ab413f8ba687130bfc30b855d07111aa605181028d4b0edc01f408b811636f4316849085c718b45dc81b485970b8c16546a18812133a2dbc61f1191122604281f70b061222171c5b705c5036606c869f824606d218bc31706dd1a761b381e3013e09622f5c3b50bd51a6e0eb8870848b083412280790339191e0a5864685d3))))) (q (q (q (ReplayFast.packedGroup 6 0x145c0c08def0c4e1ea41b78c0480471d4c3e887c50ab200743d2879f199e1f841d3845b06de37bc3f340158a9e1f12001cd9503a21d940e681690abe154400e80230006179419480d5095605ea001c7650066000c5a381cd162e2a8c00a803901860762019c0d50fb1000e13f8765000600cc303860b053100ce0e881cd02d2157c2a881cf04ba03ec25585e500ba00560e6879a8007000c13f87651b2a00cc0e881cd02d2157c2a8801d00460ca400a861501e6040406a85e4802b19140e881cd02d208b42af8551002a007401180a106de0e9c36086ad0cba378a050c1cd039e09740538645065a08b40e983c5026e0cac31f80a0826f0ca40d38559002a0074013802302d614bc0798ccf0202035409b852709c612cc39387ce8067000c13f8765045a073c00e802703a600cc12b805d0f5e04e43a583c506420c8c31f816a8273060409c417b81e60402019c01d0046040c19480f2800709fc3b285590aa2073c00a8561039a0e840de8627000606c409383f906fa1b6c051805306c2097432085c10bfe1024333851b0999000e13f8765074206f436285510ac2189c0ba81cf002a0734051825d0b8217fc3058605081605ec5d58c2914d630646068033000505ee0e781cd00ba0f545fa8bd3153a31cc019817a87ab073413d8b288743154400e8561004606f431383a103620fe41be832901e615640e78561039a1b6c05186a906c2097432086010cc10e860de86c50aa215843138b9085c312940824299839a2e345a68b2d04f60172116c2e504e601741d0828d169a08b434342978ab215841e585330a76322c32082990cc509fe14b877d08c207440e683c70a521ddc1d7875702d21dcc33f826507aa1b8439d877f0d5a03541d3827f05c21dea14bc29708c114a60e881cd072a1dcc0b4875688c31e2c230877d0a0b32c417244618ed611843a283970eca0f342a8856105f21e243c38adb0a520604282860b0c4e0dcc3264461872e1d942a8856119221e743bd86270eba0d1c5a58a1700ba09ec230467f8ee61df416283c70eed17a61d386ac88a31dd467240a18f8a1dbc3a980a10fcd04e62a88015003a1584011862508a204e2250c669172106f61d381bc845f073c0e6856b045e17a21c1c4a1017905be009800f02dd06ae0d587230705015602a849082b314bc0ac45f989561c621c9c0590e250abe1c982ae87df10dc1f74547887a151a0acc1590d0115f61e487848af315e46a342e7870e0b9a0fac57d03e90a0e1cc8282859b13a4166437986ee0de2113c3a7044d15c61a085708bef14cc36e456f8a5e1d7c331453585b6187200bc71b002e05e2273c2d90296350a1eec0d708d50a662ac81cf0ac2073436d80a306c2097429986410bfe199a14bc3bd0d0d08b630283db0c89017602e81cd03a205a43b241bd86ce139a0b4c3a904590176172879500ba1dcc163816880bb14d40e7805d16ba191459885ff16b20a6c0b4c3290f19017629a82e50f2a07440b4879306b21eb402e803d078e03843b683b1037a285a02ec1690f261e340e7801d039a008c1e287a716760f7414c8b8f158203cc02e871b1a9235aa0b4c2970e8e0b940e7801d004e008c183836f06521e342b7876d02d204fc572829901e62ad22b7c01503a2007401183cb0d821d6214bc2e50f2a0d841b387930f5a1e4417287950bee1b7c16883ad039e0ca43c687a7052e2cea29ac32d0a6a1b6c3a3405d839e2cec0e68b2d043217e43008b8d16fe09ec02e8a4d01ea0a3c3b98ddf04ae1d1c5ae853586a60b943ca405d8ade09ec10c80331a4214d45b986a315ea19fc212805c87bb073c59d829b169908c60e783dd04622f8c10f8c26846308641188bf2845f073c0e6856b043208bc52b46878dde0b92197c32f05a21a1a194c1cf03a20ca22fec5fd05751ede0c9837086530f2433941398aa200540138561039a04e4194478386b21e0a273c1d3039a139a3b2cd950ec91ece10c823117e1139e17d812d09cd1e6e3cd827f15491ebe0e68b3d163209ec3228b5d0c0a2d5a13fc27f153e09ec55147ab8a0218cc329479f83521eaa2a7c79f058a1eba1e3c1cf03a20f1c2a747ad87260e543c847ab879632823d3c6690f3d13ae27585168f4b0d4c2818bfc8f4335b410a47998bea0aea3a5c7a50f661ef41a2874a8e2f073c0e68baf0e2e301a172c3bf05c908de251823685cb0b943358d3b07460e7c2a88561039a189c3d08799169a09ec59647a1839a30ac5ea827b0eb11b1630f87b68a6f14dc3d38be1043a29aa2a7c0f1056d0b9600082e519410f760e781cd0a9d08965e78225173909e65da8c0104f22aba172c39f07ba0b922f4ca61043a2f5a1eec1cf03a2073468683dd0f2217a45928b170bf20b0c15c87a08bd31e440e681cf1a1a00540e880270bd2086413c82c3166e2a843d085f9007517a60e681cf1a1a2d1c3028b4c87bb15442b086270c3e073c0e68b391696086459442e587461b143ab83a3073e154400a80270ac20f740e781d10ac2073432283e50f5617a430280f5168e2d5c5928b3717160adc55e82e505321e82362c3a3073e15440e78015004e15840e687ad04b20f761ee8d2f0c4e073436247ad87461d5a3d5c3e50c0a15840e68aa516ae2c943cd85e90f220b945c546ef83a2074c1d0828d0dde0e423d4c61f0f711e9e117821914b9) (ReplayFast.packedGroup 6 0x11fa10dc38504360e0a1dac60319fd0e1610d83848747059c0af80148743077463c438586a60d1c3ff430f85420c3a1c1c807069a22e21aac3cb0bb6177c0de81d1065317ec10a432186420302193c5cf00390c866b483f8861f0b4c1954025989a151c0128c428197032c2454157897218720a6c157029901c60ab84f300e2067a0a6c14d00290c3620c84708567082415942fd8c32043425f42fb878236d2176c50f0a7902562df80951bf903661d480d885d319ac6e842e582220052005c00b0a910a962f080dd1b050a662f080dd05ed0a0e39d82831a210a5e1d9830e85270374235428d87f6145c3824275867209d203ccdcb041a01e464441d38786074c0568cc484731a5434b866d0da60c320dbc66b036d08d61d882c5047233ea10ec6cf0d760eb416381fb0549058e004869e821716ac08541338b7a1852085ccb30846039603b8b96813f0f1431b8666810708542598533172e08d427a400b9b2a1f946ca87db1b2a1d9c005809f0fd214043aa84ff01061f4a04fcd950ece069c00584fd096614bc29380e507f203042c2809f0c4e351c2aa8deb09e2055c6678d950ece0394093828c81cb36542978767034e12cc293800b09fa058c3b8810b0c7e37ac09e81330f8e0ec407283970a8904ce085866b19fd042e6ca81630ee2002c3aa85030fa614bc3b381a70966149c27e87bf076a04fc1a0821d07460efc149811302661eec168861f07360bb436486cf0dae0c3c131862f072237ac278841902150a4e6ca8d190ecd08766ca87550016140c3e9821d051b0f8c146421d9b2a1d540b187710f7e0d0409f800b0a061f4c2978767034e12cc29384fd07d20fac099836f043a00ac20c8b4e843b14bc00c847d1976356458283fd0379058e6ca800b0eaa140c3e9852f0ece069c2598527043a058c00880b5052508762978d04813f36543b3800b09fa0a5a04ac09f0b26025400a416382c600e4015821c802f0f2c00b4257836237641bf837d019a031412b40838946020a14bc1250a9a36fc0048157011e067a149c5310966069c0e1875b1b1e00e201fc3a919e1002e149800b007d03966ca832d06760d1c1a987bf0f7603943aa423589f6141c57a403f9b2a1fa46ca87e5051a08d401f8770846f18fc2be42359b2a15043f2828d0fc61f1c1cb852f0762035411b82130eaa1eec1a982350a8a1b7c09f86930f7e33ec31f857d0f61047625d815d023a0c9a149cd950ecd002e6ca876700160a366ca87da84ff052c0aa800884af104c11381370381095611381788017002c11bcd9500a61f92113c0ed01d20052005c00b1b2a1d520f8c17b07860704641815b0a3a00240f8823082f703b46f6403f844e05e2005cd950ece1f9401f877100161f1c1d18d950d5a1f6a01fcd950a6605ec3e381791ac201cc09e803f0f7e056c00480e9046300ac0d7422781da089a0bdc3a3077a05ea117c479003908b60bc8af50bed089e074802b1b9d087e01a8015080613220e5c5ab060900fe1f5863304aa087c26f400b8396002c01f421f8e1a1b9a10ec3ff1bb5072e1f5814109b5032e0658c55085a319a065c4450872312a04bc3c11ba5020e1fd8511024e072c0418bb7096e12d401980cb012e16e423b421b86760d0419a880083e3002439080b883b3045c00441d38a5a04e40e241ab81e20aea001c00303550746001856e802f000c00b404b8006012a0e7c0030ed107360018796812f000c04b41bd80061d7a0bfc0030ad905ee001876080eb000c03a4009800600220b5c003093d05a600182e882c3000c113414f80060e1209cc00302c104de001814e8187000c0f840a180061d0a032c00300c9019e001873c80bb000c0bf403980061cda01ac0030e6500ce00187308057000c392402780061c8a011c003052500760018562802b00ac001c0c3002a000c10b801d0ab207342a885c3084a17fc3058b1700ce2d0c5a4846908ba2cfc09b8b40803b00740508026803b0ca40e78003039a00d400a86050046074401c801d06a20d2c1aa874900661d3201cc05d007209cc172401d8006085c11781cf039a00d42ac85510b8611742348425002a17fc3058ba117f6300c5fb801d026f124c1c1403398f20b92011c003004604dc01986c2826f073c00181cd004600d400a813702d204e4172416982d204dc0e680230aa215840e982fb05fa04b43124137839e000c0e68023006a005410b85590aa20df4343816b0c0a170c3e081370f8505ae1be868702d31ed40e78003039a008c01a82170ab215442e180a5069608ba09cc605051904de0968511010500e601980390f45030e00181cf039a343201cc00305860172011c0030142008c01c40bd97562f8410f8c24814300541ed8686810708dc29085ae80d3075c04140398072019e00181cf039a2c5c597821d147900e600182170ab215440e781cd014a170c686403380060b2402e40158a0a0054013c0030047017416482c306521e8a00ec003039e07345d28bdb04362fe200ac003039e07342b2871704622f8c5d782170ab2154400e80270b86349c212846d08ba303c6118c15017a01a42ce86ed1a1e019c20a8d6316061344616818f1ae5000e001827f0eca08b40118d9503a207340b483c70029008e001827f0eca365414b822d039e073401185c112ad008e3e2875306a615442b080230a32)) (q (ReplayFast.packedGroup 6 0x1641ec41cd8aa60732087c10f056102ae1d98238810b02140558dbd0c5a123a1ffc3ff0d5609f438f43ff9792147c60e42e58146377c354854503490706052850b095e13cc08280ad019a05340cf81d90382106420685bd08e9068609380c1034206bc1ff80c5029906860938509096606c40d781a1033e0dfc062808f05c90b660a582d88adb0b4419a8d78835b06b42b6456f81461a3a279c0a509e50cae1e2832a86530ca46b5415182a217ba2b6c52708f6087a2b4c4b70995159609684be81bf004c3878cc701bd158e23f85268aa31bcc308427181721544077816b1b5a0052075c52504e100f61b382d30406164c2b3869d002a03ac136803c81930d9c1d382d30b2603242b3846700290f661ad83d8861f14bc2be83d50bea072430785bd061d15860a2818a8a4736046b885a508e90fbe6c083ef1ae112b60fe860c87b701cc2ca40c9835a0f6a05cc26d01d611ec06480b887df16b427b43e380de0aea187c3c90cb218d41f140418e020c3c25683ef0081141e2198c5c87c70b9c15142238a46088c3468c2683c7026c0f14297852e161a090c50707c61554090801480f701ec0854555896617122a8c1030202023c0b541258a9a04946df80c5019a00240a6808f0339129604c84a48a8b012c0d1452184ca0b0c6dd42e18956035c170855889e3040465f810485c3029417043d985a60e9c0928dbf04fe13c2166c5550be50a3629983cb051a0b3200bc4ab002d0b7600c800f011e03b429842b18c360b72085c10b0d4e0852059c1790a660f2c05982b107b20852251c54502d61542146c521051a1332099c4a30265005e06a8dcf002e0114082455f8956035c6ef853c8ab3035c2f086fb07b915462818d6b042a17c42fd822f0c42051a274cd6102f203a409b8099029214cc1e584e90a9f12ac0b581048a93026c082454582b60b52088c0d7074a178408841138226105a29ec4ab01ae178402a83dc84a70ec41294531820603f425580de8a530b441d986830b35141625580d50201137630f86530e5a1c2426e45038c7a18dc27dc033045d0e661db8d1684ef0b441cc86e104ee1b2c33d43cf9bb2049c1e74491895603546ef42778dbe1b8436b873b04ed022e255808a85cb02640ca82e48803052c33c43878ba2360a117c491091a1004117430d86fe19ba009c013001e05ca0f4c07319c6001204eca910db210d4542401180221a2a049c09d012600520e0c08f095e142c1864111851e0a440f4838704d204dc0e281c10a3603b408c8110815f02bc059810089e712bc08144f1833a028c2e344e381d637c216cc2d9023634fa26fc2c9058a218a24fc16b093d136e316868f01f912fe0528511034912ee27f8c7a8973140447c4275875a09d224fc491091a100c23d801487730d1c1dc448b83ae21ba1c9c1190339036613380d9072504a61ad849e81b30ea406c80d3036a04a408b8476879f09fc0ce421d843a0f3a1c2c2030b260e141b0848a894b023c00a449f85a615a2245c0ef01d61e3c00a43e1878a339c43683e10ccd04a605180fc82330464094801487730d44434437b88c609720d5c3b90cd617d40d5803686ab14c41aa420581de02fc102860305750d0e1bd8cfa866f0d0c19b87ee86871fc41a187fe879f1b7c1d782c7079d121614485c288cb17b406143cf866e0f3a18dc31b0835107600481b287eb36544084305999e0c1435b431b8e9e0c0a187c701095a1e02181c5a71aba0aea15fc31b057d07362a585f103990a5e136801483e3053c0da41ab990a0f941c08315057101960bd81f101d20194118802b06fe033400481391a7d061e299857d0bea03c40d5831f172d050e0a18633052d04d60c3813485830f241fa8267074a007c6b280eb0006009c23282c083d717d437f418783ba07aa09ac3a5030e09a41e282d30352107409a83030c42188c14380c30be2085209ac135024204e41138b9683d70e940c38269078a0b4c0d4841d03d607a40618139042a0c3c5cb43db84da0f6a236c1430c6613721f9c26d070206d423680ef0055098625983f28313062407f41e383c6098223ec4af014e0412235c13108fa11b2227c0ef08d50f6e1e08d2a80cf0f040d383a904ce034c64f83db19d2019c02e844e890704c423ec11f08ef03ac077801488db0f0415d8df1041200aa235c20905750ba629782e888c30b0c344445d8586323a140c5df050104be097847e87c316a41f041ed8c4604d40f6412f8b9a0e42063c0c7025d087619b821c82c7004c0b141d18cd607421c2c26700790d061e0878283170ec42a241098316042210dc3410f5501d61d280748073027401c411d823a086a063c0cf018e0e121aac0390389070e1ca872e825f0d54147411d8a62047409780cd018a089c01c81c2825f14c408e812f084b089c3ad412f874e04bc0da44158b1600720f3c1e70b16012412e41658a0e3562041c1650c7e020a209cc2317de08645e6423d80921032111c23d04462fca0e8c5ed03a10ff62f08650851718ac14543f98b7e00720e8c3bf03a104461c581110c550fae297848487d312e431c8534830b097438e8cbc82e305c451a8a3f030a291a1edc2910b060a2a1eac52f1ba10f1e1358482878712cc278807b1ab10e1601c8d60846f14bc11b43838b120a3a10dcdef06de086c5ae408d84ce023205ac5cb016a) (q (ReplayFast.packedGroup 6 0x1d40d2840119ee144c23b851d03da0b5c19340cb8c06025427184ab057a0e0437880fc809b0144003820904060f042fa84e301b20464169835b009a025607c8cc90b8d01362fa80d9013e0d6c1e084e3000e082408c80510406082c257831b012a0b4c1e084e3095e0af41c0855d0b8612bc07e8531009a013c06584f281b312ac0d5805d000e082425783c109c6025415e83810362058c2898015022e052c07781b4812b198403ac315063e068a028c4ab01b220ca003c1ab0782001c1338ca3070a036403a82b70c06180403480f9044621c2003c4af0956014404a800680a306ac051803d06c237f402e82590b7e0f3c0fb805108ad001e1e08673035612ac1c0800706b6017417181b10b6e18a40b2853710fd059607d81950369017603488da800f09b41c0838b0356159c2738da7094a00540b18007025221ec034822106962e8c2b540078716159c137826d07020f0408c85d70aba001c1c4862100ba059204ac4ab0c06182c04a82bb01f208ac43d41a381f206740d180350a2505962d685a1194604562f2860c82270b7c18188ab068e0afc412821b1086045412488b7022604f429788b519fe0fac31f81651be622bc30185f1083e2bd406a80fe8437086c089c30311560a7445482bf0ffa20941a3861f0736125c45786e10d9609dc1978113110d086e6f7830311560afc3fe88250c3e22dc45a806511520a74168821b0b2e15c215fc2bf10490c0e2a08824857f22d402988ae856720a441585391031075e43e88c703ae22820c2ccfb106903c61cb839d112901ce6b0807302f103b623688bc816f02dc1c84031895e029c23e85c10206184c30a80f101da00c40c2429b8606107a04ec09d05660a6c15f8a868647026c57942ff817202fc0b585490029011e0f7862d008e0412100c2cd1aa5018e5be8b7100c62e1a003c2d30782080417f855d0712001c31080e68617168c6f242f58b760fe2176c519093a30fa15fc2b308622a52159c09d0536111c2178a888537112c224850684fb030c191409d813a1b64226843718b1098e19b83311001096e26984d51625009612d80250a8e17aa12dc02504b610fc2138a8884b729fc2198c4684ab038c46e4249872e062a103c3a7036619240bc804b1ac1079607c817883c7078c3238a6683c7143422184371811073e34281cf1822113460941cf886e10e460d41bf839e14b40ec81230849061e36a838281933654410409f80ce032202fc3510066017c04a881c80bf00cc03380c9012a0ee2019c02f07ea202c1a388050bd21fac017c353069a22fc0ba830b078a0bd4196805f03ca00bc32c85ff10da078c0ad8254805f0d4c0ba830b069a22fc169832d00be0f9c4708501030e22ac29982f5093606a41e28215013e18f40178287112a236c25580330c1e237408585c104fa145c208845b18be318414d827b0491017e0ba82f506160f141a9834d117e0b4c19681bf115617d402f41bf86a621240ba830b078a0d3445f82f5065a0edc1038cff07d618fc46e85e70bf621b467380e3027a07e40df86990d7a0aac131826507422252103c353109205d418582f5069a22fc1e288e10a02050446e884911c20e6434b870b040e12ec27088df11b2103c05385c1095e11cc1fd88da840f0cb4317886d19ce081c4168d410c9107960c381e480bf017c11b8db50e2a0e041c7802283cb35ac6818465005f14cc169849b0b7e0794017825a80470b4c2fa820300be0d0411b82bf0576008c2ae427d86a6236212fc5c104bd09e615a864b07a5085e19f88ca83c31abc6a94155915607ec4654151915633ec46e40d781ae17846ee414588d201242054115914e22ac3fe82af1085043e10b827305be075c1b98bc281df03ec0cf40eb8bbe078206dc63f074502ee31d846e81670df437c409784f209ec13e8aa6810b20b4034c069107601a429582ec80d313d413984a1075601a40d4853307e20e341e58d6102f202cc27480e907220544087855b0ac501a64148069056a0d1c1ca88191056187c3bc82d1012e04543684069907220a403482d9068e09cc40c861f076217d404a881d0592075c0548bc31066174404284ab093e183c5d5815501de15e41594069868e20e403488191056209431981450a5101a61e282f104e60eac16c8347072a09cc412861f058a09940e1883301521b7c37084ab0ba21b5c35c86cb093e0b3c00780eb0912123406d80bb00d22072250c4a10a09142e03b86a685db20dc176883089eb13d425084a99042157c41944a19a5a18a430f84a085db12a417645058cd212c42a1850f094e230a27ac8290a5619a429f8826891f0fac31f85f1091d13ce5aa8878891f107c27b434b912a1a6c45f4129877222fc1a5887081930324094448b875a025e1cd827707a102562fa83c904060d8404b867d057218f4136809505cd11b62458890838b0df40e243a3874613d2142c62d177206ba10fc14d1b9a0052035c0d509561414035810480db03b4644806d020507ae1fe853c8117178406b855f0902022a088c0a303d605e46b0853307960e3407680e9029204dc142802703be377c395825c80eb0d6c03a408b8bc20f7404580d70956087c24681110202041423d8cec843f17841ee808b01ae1f7a0d6c1ad043d1066280846c87b30ecc29042b189561562099c5dd0265022e29e808a8473) (ReplayFast.packedGroup 6 0xcd465880c9077a14cc6b0866b0cc604f4317852880f30efc1cf83df00f20a5465880c9008e20ac1b283630fd6207407282c315ce0c4c6474079852a32c4064804710560ef463e881d00f21172023c1ab104a32c40648357106612ac023835d1aed011e4148273103a011c23040e5905604fc40c407b80f60394085420f96d62d841058b76841b0fd400b87ea840306dc41c40b983020dba035c0b91b9e01ac01541fb862213c20fac0950ea1045614485b3022907866b586030429069611d8a3e813f069404f886b0666219a04fc331013d075653c82671511073e15982e91075065628d84b50c8215f20b2c1650329066e5458203152506565208a490416290a0c1cb6716e2082c5c341198c5204620b2c16516ca086c5b7416584b209b45af4155809e009205fc3670146377c35480bf007a037c05683928297052c0a8cbbf1065052e6ca889c828b0f14195832504960dca080c24b049a0182014c16d0e2a350401440f39b2a2142073c15110910226184808910e10366016825b102d02f647a82351169026646f885104a623e2046c233041e2d52044c309042d02160428089189e082463640898442080c629408598c631240c18c5a80af066c68e80a50007000c0c7819b00ae123c042887e80af000c0c7819b091e015c001835b011e066c0e780850c5216dc63781f50e6a05140468c6318a6114c101800718d90216001835b011e0d7c0ca82d9010a01be00481ae80af000c1af835b032a01bc12d82d911c2129403480c5035d000e0cd827d014a000c65883650d1e022402b86290b6e073c0378c6f049e0232037c25b11f1015e0018365196209f40cd819500de133c05e80991a4e132c2cf851b00ad02f60ca819b011e08342bb83bb09c615a425240998d1e3432037c27d000632c41b2868f059a01bc05282011a190226001836519621a3c04780a504fa063c0cd819507de022404c8c810e520b346a285d909ed026631485b7017a1ecc11240898d1e080464085b7028a022434786290b6e02340c182090132182c22c8c688133193c62d408d97962fb410c8c1e81132ef4606821917cd000e1b68089011e0264052827d031e06541d280f30006036416a86c703c23432001c19b031e09f4052808f011205f407983a50296000c17780e705aa15342c48aa9011a235441282c703f62f745ed820917b103ce160820c81cf029413e81cf0132023c04483a5094a039c31580270522052c0be827d02aa040407080e9065a2064079837482ab181c3048b8881cf18ac013829108ee17f4073414b811e0224001809904fa063c1b683a502960bbc04681d5014a073c46e818f065a01fc455815504821acc3498d6119f621220a5c3a504860362044c0a504fa073c0b2836d02960a2c0478099031e066c14d808904b60a742a683ef09ee0a5c32f82ba853b23e4021883a81132e041278089057617fc209428b831e0fc404c832d01c203d423b8dbf05aa21441ba82c90191052e1b68165011e0264052827d031e066c0e7814b0f3211dc121c2d511bd052e6cf824f07de36040a588e082cb029413e818f065a01fc14588cb112a22ac0aa82c3039e090c35986bb07b235840b2428b831e09f4052836d065a01fc15f829d02e207ec145839707a21b9435a81cf04850a7646a804310550a2e6b082b484fb09f41b68c91103909f640e8ca910f50136221804c84db1114026426788820132131c43f0099097e21e804c84b713fc02642598872013212ac4370099092621a804c847710cc026422388620132110c42f0099086e216804c841710ac026420988520132101c427009907fe223804c839f16d402641638176073a0a5c1630295032e66680ca83e30f1413e41ed8962225206dc52f01b5061e569818683c7029c12f41bf822e06fa034c3cd00d1033e0678548838313b417e41458af6051205dc52f017506860d081c0839f08dc18741b5868a0ce443241a5866e098c3f941a3809a078c67a81ce830710ec02641138226229a0b8c4df110e0b1c42c416584aa21220b1c25b16221364638414b961a317426b8c64825f04bc29341438a4a060a08cc5b716b503ce41282c71059012e02581708137026c048801481df11dc15d40e7804e11dc08040d9804e0a2a010c021003603ca065cd991b1a0ada04ec145081a0354082408181020132030c475013a0132012c473004a0132020c0410099002e132861f0a02050c32a86530b2218bc318800b042a1ac42f382a71a9a01840ff407d874e07c2028c07d1552106c2d1823a809b01446ca804d0a822362026cd95009a23ac472805300a10136407839701b2213406580d9109a0ec40268397079a08dc01988ad0ae623a206cc04d11d60194028404d80a2203c026839701b209d442640d9802e2392065c2f911d9027e19e88b8812b02541a78349117d0256438834510d101d62c4871080a33654417404d91a2129c4664007895e06ac1e084ab000e082c101820900a2013430486030c16138c04a805d034e01d415e84db07160e040d8862902c600542038117097a162c0734075895606ac028809500ba0f04026860309c6182c30480070412080c10584af01ee0ab403a8dd919ee18a428d851d0a6a06bc14285cf0ce2105204ac3c1009a180c271860900a2001c1048203041612bc08c82d306b6027c04a80cb055a)))) (q (q (ReplayFast.packedGroup 6 0x3cc05e88a280f709cc03d85e1029501ee0698281074e14bc240828f052202cc1c5826b037a199c2f8801d02ae2b5c01f40398072237a031c03911be00e400a82c101e208dc005806300120ad41e986df0d2603cc46a8c9119fa2052031c32d024a00ca01cc575002b0054017c5410015005631485b700120054017800b046e028467f83eb07d217c42f685ff0bf6007409083f503420324182858b01a205f42b7402f9192002400a8815005e0db4005864b0b6e237c15a88d5177e228c13b81c311e222d46e784ab022e0bfa017c64b0231008604b81ec802b20e400485b70c5200bc0ba8015046e0dbc46f82ed072e12bc0b185d10cae1d0433b8278802b16dc314802f02ea00e467f83eb0bf617fc05080090b6e18a4017817516b60dcc00a8011004204ec56e8dcf00c6029c23e8a4b018a05dc0028aea80c72bd40648182802b040c55f80a701221c0c0314009801200541064009801605d46b080091ad6080408e8033040e145425c85b70c520c5c61f4017914e0b144464009840200540198d6100e6005c0058207001216dc314815b00730dbc5ad40178072005c0054039811a05e40748d610a6606a403e87a1065208542f68039010a1664049810d0ac500e60bc80e91ac204e401c807a810b01f410a85ed0f4202340f2817901d2358429981a90ac6043404980c280fb02340f2817901d201cc6b0801508461964043800b008a01f405385b70c5214640424087810e1ba411e408d82f2358400a83f1020a12ac25781e103961824305849d0a3234d402081a3080a061c2c48585080e1bd40f383ff10b1005629983cb03520e340a98d6102f201cc0a480e9094a00540e085b30a9e158a00ac17901d235840a484a500e600541e5815300f607843d08155020901fe05b812e808b005c022807f0a5a06fc0d783d7019a031409b81c480ff011412b88f0808b081c02283f5036e027c0fa80d30c5a03341f881b7012a074c03f836b011a2cf204fc04501a636541f8817102990256069862d019a0fc40db81d302120dac51f808d811a06d404f404587ea06dc1f88045177e02540a681710ea101160d7852d0eb603a40d9837d02fe01146a8410981ea03ec0e38b8302120f5a0accd39083905360db83f1040e050e438889511560b0c1a58285162d04e607c8af50c1d04d66178c35043629ba026c135009a2a041048a8a809b09540268c48826b314c631821b152d027623880610af60272096c1030192034403b850b06161082090c0d503f504465858b0f047628da068c0d118b62a4c10d8c4e821f36ac65786668217042c628810f1889042e085810f04da0442085c10b0412086c54a411183aa2a1a087c24904b2082c53e410b988e31740268a88816f02dc29340e594ea098c61940d181a2312411d8a8081a3098c0cd40cf94ee30ec11d8c3881932b4c2cc8104809703d402540c796022bf40ff8afe8187083c0618b6504062dba061c25f04462d7a02dc3a700b619c427c40ad91de227442782a9115d02861da83ea811705c44558895058621c2041c0a10c6e0b4c1e280c3050e17b40a1405f915e0b140a54057907e00f61fb8880804f0b2442083f71149002e023882d001603241cb8835004e206402b82c1104a00f467d86930dbe00cc50b40579052009c40c8047105a017c3f58345015a015c023882d004e20641d88835072e08dc2b9882480bf002c2544057808e20b41cb882b004e206413a87eb007b002c064808b1065009e00580c9007a20ac0138839026a14f4419402780e635840ad802702f203a409c81df019e0a3c05081e0807b00f441d817901c2358409e83f1104a011c41683970016032419d8633043a207408887eb0a02137441481dd07ba20ca01ec17901d203846b0813d07960fc44128047105a0e5c00580c9018e37bc1aa882b043a077c40e400b80ae20ac023882d0106209411b83f11076206400583f70fd5002e023882d001620a402b882b0106209401e881d05920b4c1ad8567046e17d402f8007106a300c5fd8839092615946688bf88107020c40c8047105a0b1422888348107002c4148057105605ec41984ab094620e2005c0571056002c412823707e202b440c400b80ae20ac023882d107220d400583eb0106179c15488188017011c41683af04ca03443f5834503861b8416282830ba6175437186750dbe1b3c35d8763107602b440c861f021e002a068c05710560b7c023882d00d2056441c40ad85be011c416883b00d20abc3f54057808e20b41ca810b1032015c13a87ea80af015c41d8047105a0e5419d810b0ac2206202bc0570a1220e202bc047105a0cec09088330956015c05183671bbe1aa441480d1015a03940a682c5033e2094138811b1071015e09088330956011c183805706da040c082854d1072117c0b541219066011c416833b09560b9440e82c900f220e4414812d096614bc2a680710359042e023882d0676011c41683f1104a0b141d6839504e603941e8882910661b7c25587091072042c09082dd08aa05ac0bc8dad044d048641d84190fd5042e29984ab035214ec66e8d6100e611ec0ae849f0242005419484eb0aa90396023882d00f3187c2454047808e15d44144047808e0b7c03c882507e2073a03cc047105601e441482d1196203241d980e510321a0c34a818481cb01e441480471056) (ReplayFast.packedGroup 6 0xb6c010807f075202b2010c4b30e320c4420184c101b500760008023001208bc00e80eb0159006e06a80b0802b002c1e68033167a000405c802280070e5c0048113002e0b14450884100061fea009c0d302fa0412008c009007a232a006cc1b0446305a003c049000d002600680090302002a006c011000200e41f8801300da0024335800d1ac200c41f283691a0635ac2f884eb002a06340b78ceb05120a34350401582f203a43358d031ac200040ae81d102d2026c2df832304b9004e00580390c9600441f88009001a3584039817904ae03a41b7820d0462004c0f185170095004e1f8800d03c600040bc8d6116a208b4074815d169e026c0d24011808a002a007c5e10526037402a4007809e0412000c0010081000e1d783450ae5000625880030956236c00084b1095622bc1628007096212ac4778451109d001e00084b1095622bc25782c5169a182c5a281e5045a28f412c8b40800715042588046800312c400885f50002000c6f382fb001603dc1f94003800217d41e484b100220fc402884ab095e009c13780030c1616ec17a831d0cc2065430b8007079217d418e83811b0e00440d88035099a336c114805c800712c40138381002200042558051000608140ac800a800f01341fa40038bea0f2418e81150cc1000601385f5096200441c08001001611ac1eb40018bea0f2400d80010c161312000c051096212bc25583f10702361c00d80bb079200b400885f509c600041c5854b011206c401a802100060c6c00380131a7e0054306800f0cb616c415680fd009e0592007c6670b5a003a009c54b002605cc3db8409096e1322010c1b100a212ac02c801301be16340f98b3d00d2008202cc19d1a7e1292016c08907ea0b2c0b683710059006e25583c90bea138c137847f0702361c1c784b100220fc402884af0036125402d805903020f5c098811f0906056426d836b01de0f6c5ac8d5d04c20b2c55c8b0715e212640eb40598702361c02c405b81f20f8a02cc49507ea0dc451f80811039006e2588381000217d41e4801100a212bc0d880071ae20aec07c800f0c1a0c742428660801f12c4305822b1039001e00d800f000d00d61e485f509c600d408d812b000f023c00a40018bea0f24258801100a212ac0fe84ef0c120c7433286610a36009c173857f0b02133400080070511009e1e485f509c612c4008801f1aca03dc118800a800312c400880010702007c241800a800312bc2558bbb079217d430486650a360144258831d004e19843038001057603e40b240018ba200040fe85f50792016418c82a280b300441378517098d015e5df800a808312c4020402d8a2e00b45844051896212ac0a8404d82da0b2c28b802d15d100f609f884880730044032800a804f106c6d58247095900562fa83c909c611dc29840118046004400a80fb00160e9c0d94015804612ac03b83f5002a020c01384af0a260044004807b05a60d5c005835900b600e40408a6700a2042c3058a988073015c4384027802a00440138023095e144c0058dbf01f61baa014c2390015009e0088023095e12ac1808107002a144c0198083186231043058c3d041609b461b8aa914e1008e0058023002232440264023802200e400a800906ae03c4005823900662054011835900ce17d422783c50bea138c0b04023802a00441ab800b0472020c28a8033074e0b4c1e2803900122ff401180270bea138c2c78029029e1c1a013c17111bd008e0088357001608e40198015010614541d381a705a6009c233802311be00f403a80a70b82078c6cc8060807b2ff42fc805e804f004401c85d1000200f403d82d300b2002c1c085c90472009c2338023015d009e004801500f600441ab800b007208e440a8033004d01ee026807780ee004201ec03d0aea004201ec011007a013403bcc910015013600a8009009900f601c832d00220054004800b04720d6440a802791be03c40798099004e00f2033c8df02e20262026c5150106013202cc23f074e002a026c2cb02da2ba2008c0391146013441c8011092223c2008c059009a20e400886290b6e15040948c05059221fa02cc0671071013641c8541002a002440a88df01e60fdc47c401180061504008810500b20db413f804c80b316dc01c80150c52000c008810501aa04b406281030012170402c802504a22b340e4837a809b000c00885b700720054314810501aa04b40268199019a0314081854100120db41e281ef10f614dc18a846308ee2ecc15081da80b3142c1858d8c809b04140668103033e076403b809c8007029400140118c5216dc01c8015095612bc2898011009a000e0518002809b067c0918671009a106c1238d5d0a9607dc12e853710f5004625784ab002a00240c786f700f62b4c20380fd0026001c0084039802a002401c8059059605b403e800a810712e440a407d8a2a31dc57484b907e90166005801501a601640be82e1020a03f4257874f030e01ee2db86290a26013201cc00b0072019e2a088de807309cc01c80418956052a01cc039039a002c033804102a207ac20b83dd07fa04cc15282f301060f82020c2730562052a01cc015079a002c020803300ce00241788397007222d2020c0d302fa0b8408280fd095e182c3a781870a260102031c2f1046e0ad201cc0f30ae623d200ac009002a002c031803900f6)) (q (ReplayFast.packedGroup 5 0x17d400580010046187c00388db01aa140c2be800f870e3422003c2df001221240a080f10e721cfc34986cd037606e41bb80e105d6379c1a540038006001c00080130015001e0018001001e00540038023002e0064164889c8033006c4194007802a003c00180010bea005c00383d50aa200da00bc0010046002c16c81b1024e01bc1c08d64800f003c00a8003000e005c40e80690002002405f4017801e17d41e480010046005400183cd034e010c6ec81b1024e192c066837f07023594065801f057200ec07a8d3f096e007400b84c9004a064c30286fd019e04d407288ef0926052c00c827b1761007625f85110202148a00bcd9115da183a003c00100460054001800b03420c8400380c0802b000c000802300a6002a007c00b0002000c011800f001237640d8812700a6010c06280cd06fe044c00a86a901c200741628017108222442b688a50a5e12cc2848071043d007600180010046003c029801b808600661e6864b0296234c03c88c4802b044c1e6862d01160db458b824501da139443d400f80120bc41cb83cd001600a416c8dd90362049c029806f018a09fc1bf808f00b2067c081832d06c213f4231808b061a18bc1e886e30cea37244624003802a0e5c1e6803300060fd4004884f07da23ca001c00b00060036000806b0045000e00a839700020f34011803300120bc41e986e10e76006400580d50aae003c001801b0a06003409e801d0a3a360c68085d10a2e03646888c23184218143218c1a803b00040118503078a199c33185f10bf617fc11782f705b6145c087814500c1003600083cd00460054019800b01aa155c00d8503078a008433386630be217ec2ff801d05ee121c28b80d9001a3042010c3970012360c0c585d10152211200ec0d50002140c2f885fb0bfe08bc38c82f7018e13040a3401b80660024165816d06de2bea007c0010046155c06a800903220a6420b85e10526003c1e385e3054a02cc1c582690a2e0364087811f013603fc03081e908c6238c08881f1059500661e68033072e00241fa884f00120bc41e986df0d260fb40cb88f701c622da00ac397079a00cc004806307a61b7c34980150016006402f852f034e000401184b30a4e11ec06a855708f2000c01f800f01ae178c01584c3037a0f0a00cc52f0002008c11b80bb0afa18d400c80d509f5006600483f511a633f44274015802a0f345a68033072e002403183d30dbe1aec0008023096614bc00583c507d608dc31f81a70bce17b42f885fb0a4e006c1098113004208bc00e847f016a0dcc00c8ad506f2084436b829f17ad00861f5800b0a5e069c25985270036179c1e2800907d2) (q (ReplayFast.packedGroup 3 0xdbc1cd82d111b6237400688ab01c61afc1cc88e10156098457d8ad508f60012007c0010046000c005854100a6236a003c05700060004011802f0016001c00b8029024e06c40d7814306fe031413f836100b1001e0178057000603c444a800b0012212400080230066202c00388ab076e099400988bf0c3e003c2f388dd01ce038c1a186990d2e0b3c35e86910556236c0fc80d50a060cac00a88e119fe059c0af85fb093d005609e800909a214040f48188801f002c0048849078a000401183eb11c21a9434a873b11b60354281800f0ccd004e00580010046155c46d4007801600040118007030222fa003c23711c2) (ReplayFast.packedGroup 1 0x6ca800b0002008c0c08541000e000c007880b0022002442480331196000401181a7117e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20237 : (runProg 6 (evenMask 217) (s20237,get4 s20237 0) p20237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h46 h60 h62 h64 h72 h80 h88 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s20237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4980,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,(R Z6566 u64 64),Z962,Z962⟩,⟨Z1755,(R Z7638 u88 88),Z1755,Z1755⟩,(R u120 Z2872 120)⟩,⟨⟨Z161,(R Z5403 u48 48),Z161,Z161⟩,⟨Z1116,Z6845,Z1116,Z1116⟩,Z1962,Z3359⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (R Z5970 u16 16) u80 80),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1357,(R Z7337 u88 88),Z1357,Z1357⟩,(R u60 Z2252 60),Z3651⟩,⟨⟨Z579,Z6262,Z579,Z579⟩,⟨(R u93 Z1486 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2554 113),(R Z4280 u38 38)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5097 u14 14) u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z994,Z6654,Z994,Z994⟩,⟨Z1815,(R Z7671 u88 88),Z1815,Z1815⟩,Z2982⟩,⟨⟨Z182,(R (R Z5483 u48 48) u103 103),Z182,Z182⟩,⟨Z1165,(R (R Z6933 u16 16) u80 80),Z1165,Z1165⟩,(R (R (R Z2055 u8 8) u48 48) u56 56),Z3491⟩,⟨⟨Z495,Z6038,Z495,Z495⟩,⟨Z1407,(R (R Z7404 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2322 109),Z3818⟩,⟨⟨(R Z614 u80 80),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),(R Z7501 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2603 113),Z4370⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5217 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1013,(R (R Z6783 u16 16) u80 80),Z1013,Z1013⟩,⟨Z1832,(R Z7717 u64 64),Z1832,Z1832⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5609 u103 103),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1200,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1200,Z1200⟩,Z2176,Z3545⟩,⟨⟨Z519,Z6102,Z519,Z519⟩,⟨(R u60 Z1423 60),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R Z2485 u80 80) u110 110),Z3879⟩,⟨⟨(R Z771 u80 80),Z6414,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),Z7532,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u120 Z2673 120),(R Z4518 u38 38)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5334,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),(R Z6818 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1856,Z7778,Z1856,Z1856⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z300,(R Z5738 u48 48),Z300,Z300⟩,⟨Z1316,(R Z7203 u88 88),Z1316,Z1316⟩,(R Z2214 u47 47),Z3615⟩,⟨⟨Z555,Z6170,Z555,Z555⟩,⟨Z1447,(R (R Z7445 u16 16) u80 80),Z1447,Z1447⟩,(R u113 Z2519 113),(R (R Z4164 u14 14) u42 42)⟩,⟨⟨Z922,(R Z6486 u88 88),Z922,Z922⟩,⟨(R Z1654 u88 88),(R Z7575 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u120 Z2776 120),(R (R Z4630 u48 48) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4997 u48 48),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z979,Z6582,Z979,Z979⟩,⟨Z1761,(R Z7643 u88 88),Z1761,Z1761⟩,(R u120 Z2880 120)⟩,⟨⟨Z165,(R Z5434 u38 38),Z165,Z165⟩,⟨Z1140,Z6850,Z1140,Z1140⟩,(R Z1971 u110 110),Z3385⟩,⟨⟨(R u65 Z434 65),Z5986,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z7346,Z1368,Z1368⟩,Z2272,Z3716⟩,⟨⟨(R Z590 u16 16),(R (R Z6294 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2558 113),Z4290⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5122 u14 14) u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z6674,Z998,Z998⟩,⟨Z1820,(R Z7679 u88 88),Z1820,Z1820⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z191,(R Z5527 u48 48),Z191,Z191⟩,⟨Z1172,Z6950,Z1172,Z1172⟩,(R u72 Z2071 72),Z3500⟩,⟨⟨Z499,(R Z6054 u88 88),Z499,Z499⟩,⟨Z1411,(R (R Z7408 u16 16) u80 80),Z1411,Z1411⟩,(R u109 Z2409 109),Z3830⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6362,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),(R Z7506 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2614 113),(R Z4388 u38 38)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5263 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,(R (R Z6787 u16 16) u80 80),Z1019,Z1019⟩,⟨Z1836,Z7738,Z1836,Z1836⟩,(R u60 Z3062 60)⟩,⟨⟨(R u72 Z277 72),(R (R Z5633 u42 42) u48 48),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1212,Z7085,Z1212,Z1212⟩,(R Z2184 u110 110),Z3563⟩,⟨⟨Z539,Z6118,Z539,Z539⟩,⟨Z1427,(R (R (R Z7430 u16 16) u80 80) u88 88),Z1427,Z1427⟩,(R u49 Z2505 49),Z4070⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6430,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7547,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2714 113),(R Z4556 u38 38)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5347 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R Z6823 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,(R Z7795 u64 64),Z1860,Z1860⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨(R u72 Z328 72),(R (R Z5763 u48 48) u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1327,(R (R Z7300 u16 16) u80 80),Z1327,Z1327⟩,Z2224,Z3619⟩,⟨⟨Z559,Z6194,Z559,Z559⟩,⟨Z1456,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1456,Z1456⟩,(R u49 Z2525 49),(R (R Z4172 u14 14) u48 48)⟩,⟨⟨Z926,Z6514,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7598,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2810 u56 56),(R Z4675 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5024 u38 38) u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,(R Z6598 u64 64),Z985,Z985⟩,⟨Z1770,(R Z7653 u88 88),Z1770,Z1770⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨(R u72 Z173 72),(R Z5449 u48 48),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1145 u88 88),Z6857,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R Z1976 u110 110),Z3434⟩,⟨⟨Z455,Z6006,Z455,Z455⟩,⟨Z1388,Z7377,Z1388,Z1388⟩,Z2283,Z3763⟩,⟨⟨Z600,(R (R Z6310 u16 16) u80 80),Z600,Z600⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2577 49),Z4318⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5159 u14 14) u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z6690,Z1002,Z1002⟩,⟨Z1824,Z7690,Z1824,Z1824⟩,(R u60 Z3002 60)⟩,⟨⟨(R u65 Z227 65),(R (R Z5559 u42 42) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,Z7017,Z1190,Z1190⟩,(R u120 (R u72 Z2076 72) 120),Z3506⟩,⟨⟨Z503,Z6070,Z503,Z503⟩,⟨Z1415,(R (R Z7412 u16 16) u80 80),Z1415,Z1415⟩,(R u109 Z2421 109),Z3861⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6382,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1556 29),Z7513,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2626,(R Z4403 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5293 u42 42) u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,Z6799,Z1029,Z1029⟩,⟨Z1846,Z7748,Z1846,Z1846⟩,(R u60 Z3072 60)⟩,⟨⟨(R u72 Z286 72),(R Z5667 u48 48),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1255 29),Z7092,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2189,Z3574⟩,⟨⟨Z544,Z6138,Z544,Z544⟩,⟨(R u60 Z1431 60),(R (R Z7436 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u113 Z2510 113),(R Z4096 u42 42)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6450 u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1628 u64 64),(R Z7556 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2734,(R Z4570 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5368 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1091,Z6832,Z1091,Z1091⟩,⟨Z1866,Z7821,Z1866,Z1866⟩,Z3320⟩,⟨⟨(R u72 Z334 72),(R (R (R Z5797 u38 38) u42 42) u48 48),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1345,Z7309,Z1345,Z1345⟩,Z2236,Z3635⟩,⟨⟨Z563,Z6210,Z563,Z563⟩,⟨(R Z1464 u124 124),(R (R Z7458 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u49 Z2530 49),(R Z4235 u48 48)⟩,⟨⟨Z931,Z6534,Z931,Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7620,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 (R u120 Z2818 120) 127),Z4940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5068 u14 14) u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,Z6614,Z990,Z990⟩,⟨Z1800,(R Z7664 u88 88),Z1800,Z1800⟩,(R u113 Z2933 113)⟩,⟨⟨(R u72 Z178 72),(R (R Z5473 u38 38) u103 103),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1154,(R Z6868 u64 64),Z1154,Z1154⟩,Z1996,Z3464⟩,⟨⟨Z488,Z6022,Z488,Z488⟩,⟨Z1401,(R (R Z7400 u16 16) u80 80),Z1401,Z1401⟩,(R Z2294 u124 124),Z3799⟩,⟨⟨Z607,(R (R Z6326 u16 16) u80 80),Z607,Z607⟩,⟨(R u29 Z1505 29),Z7494,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2588 49),(R Z4334 u38 38)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5173 u14 14) u42 42) u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,(R (R Z6779 u16 16) u80 80),Z1006,Z1006⟩,⟨Z1828,Z7701,Z1828,Z1828⟩,Z3041⟩,⟨⟨Z244,Z5587,Z244,Z244⟩,⟨(R Z1196 u88 88),Z7057,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2121 109),Z3528⟩,⟨⟨Z507,Z6086,Z507,Z507⟩,⟨Z1419,(R (R Z7420 u16 16) u80 80),Z1419,Z1419⟩,Z2469,Z3873⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z6398 u64 64),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1580 93),Z7524,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u120 Z2660 120),(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5322 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1036 u88 88),Z6811,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1850,Z7770,Z1850,Z1850⟩,(R u127 Z3242 127)⟩,⟨⟨Z290,(R Z5712 u48 48),Z290,Z290⟩,⟨(R u93 Z1292 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2209,Z3591⟩,⟨⟨Z548,Z6154,Z548,Z548⟩,⟨Z1441,(R (R Z7440 u16 16) u80 80),Z1441,Z1441⟩,(R u113 Z2514 113),(R Z4130 u14 14)⟩,⟨⟨Z906,(R Z6466 u88 88),Z906,Z906⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z7568 u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u120 Z2763 120),(R (R Z4602 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5377 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1107,Z6839,Z1107,Z1107⟩,(R u109 Z1905 109),Z3351⟩,⟨⟨(R u72 Z386 72),(R (R Z5838 u42 42) u48 48),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1353,Z7316,Z1353,Z1353⟩,Z2240,Z3644⟩,⟨⟨Z568,Z6242,Z568,Z568⟩,⟨(R u29 Z1477 29),(R (R Z7463 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2550 113),Z4260⟩,⟨⟨Z936,Z6550,Z936,Z936⟩,⟨(R Z1736 u42 42),(R Z7634 u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u120 Z2867 120),(R Z4957 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4983 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,Z6570,Z967,Z967⟩,⟨Z1756,(R Z7639 u88 88),Z1756,Z1756⟩,(R u120 Z2874 120)⟩,⟨⟨(R Z162 u8 8),(R Z5422 u38 38),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1117,(R Z6847 u64 64),Z1117,Z1117⟩,Z1963,Z3373⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5974,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1358,(R (R Z7342 u64 64) u88 88),Z1358,Z1358⟩,(R u60 Z2262 60),Z3689⟩,⟨⟨Z580,Z6270,Z580,Z580⟩,⟨(R u93 Z1487 93),(R (R Z7471 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2555 113),(R Z4282 u103 103)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5105 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z995,Z6658,Z995,Z995⟩,⟨(R Z1817 u103 103),(R (R Z7672 u64 64) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2992⟩,⟨⟨(R u72 Z184 72),(R (R Z5489 u42 42) u48 48),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1167,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1167,Z1167⟩,(R u120 Z2068 120),Z3495⟩,⟨⟨Z496,(R (R Z6042 u16 16) u80 80),Z496,Z496⟩,⟨Z1408,(R (R Z7405 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2324 109),Z3821⟩,⟨⟨(R Z616 u80 80),Z6350,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1529 93),(R Z7502 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2604 113),Z4378⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5230 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1014,(R (R Z6784 u16 16) u80 80),Z1014,Z1014⟩,⟨Z1833,Z7733,Z1833,Z1833⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),(R (R Z5618 u38 38) u42 42),(R (R (R Z273 u8 8) u14 14) u38 38),(R (R (R Z273 u8 8) u14 14) u38 38)⟩,⟨Z1202,Z7082,Z1202,Z1202⟩,Z2177,Z3546⟩,⟨⟨Z522,Z6106,Z522,Z522⟩,⟨Z1424,(R (R (R Z7426 u16 16) u80 80) u88 88),Z1424,Z1424⟩,(R (R Z2487 u80 80) u110 110),Z3881⟩,⟨⟨(R Z772 u80 80),Z6418,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),Z7533,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2678 u124 124),(R Z4526 u42 42)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5335 u48 48),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,(R Z6819 u88 88),Z1042,Z1042⟩,⟨Z1857,Z7779,Z1857,Z1857⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z320,(R (R Z5753 u38 38) u103 103),Z320,Z320⟩,⟨Z1321,(R (R Z7293 u16 16) u80 80),Z1321,Z1321⟩,Z2219,Z3616⟩,⟨⟨Z556,Z6178,Z556,Z556⟩,⟨Z1450,(R (R Z7446 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2521 113),(R (R Z4169 u14 14) u48 48)⟩,⟨⟨Z923,Z6494,Z923,Z923⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7577 u64 64) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2779,(R (R Z4631 u48 48) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5007 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,Z6586,Z980,Z980⟩,⟨Z1762,(R Z7645 u88 88),Z1762,Z1762⟩,(R u120 Z2883 120)⟩,⟨⟨(R Z166 u8 8),(R Z5436 u42 42),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1142 u88 88),Z6853,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z1972 u110 110),Z3390⟩,⟨⟨(R u65 Z446 65),Z5990,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z7363,Z1380,Z1380⟩,Z2277,Z3719⟩,⟨⟨Z593,(R (R Z6298 u16 16) u80 80),Z593,Z593⟩,⟨(R u93 Z1493 93),(R (R Z7480 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2574,(R Z4294 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5133 u14 14) u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,Z6678,Z999,Z999⟩,⟨Z1821,(R (R Z7686 u64 64) u88 88),Z1821,Z1821⟩,(R Z2996 u124 124)⟩,⟨⟨(R u1 Z195 1),(R Z5537 u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1174,Z6952,Z1174,Z1174⟩,(R u120 (R u72 Z2072 72) 120),Z3501⟩,⟨⟨Z500,Z6058,Z500,Z500⟩,⟨Z1412,(R (R Z7409 u16 16) u80 80),Z1412,Z1412⟩,(R u127 (R u109 Z2411 109) 127),Z3854⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6366,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1552 u126 126),(R Z7509 u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2615 113),(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5269 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z6790 u16 16) u80 80),Z1023,Z1023⟩,⟨Z1837,(R Z7740 u64 64),Z1837,Z1837⟩,(R u60 Z3066 60)⟩,⟨⟨Z282,(R Z5658 u48 48),Z282,Z282⟩,⟨(R (R Z1224 u8 8) u56 56),Z7086,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R Z2185 u110 110),Z3564⟩,⟨⟨Z541,(R Z6122 u88 88),Z541,Z541⟩,⟨(R u60 Z1428 60),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2506 113),Z4074⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7549,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2719 113),(R Z4558 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5352,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R Z6826 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1862,Z7797,Z1862,Z1862⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨(R u72 Z329 72),(R (R Z5769 u42 42) u48 48),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1329,(R (R Z7304 u16 16) u80 80),Z1329,Z1329⟩,Z2225,Z3620⟩,⟨⟨Z560,Z6198,Z560,Z560⟩,⟨Z1460,(R (R Z7453 u16 16) u80 80),Z1460,Z1460⟩,(R u49 Z2526 49),Z4190⟩,⟨⟨Z927,Z6518,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7612,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2812 u56 56) u63 63),(R (R Z4916 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5036 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z6602,Z986,Z986⟩,⟨Z1788,(R Z7654 u88 88),Z1788,Z1788⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨(R u72 Z174 72),(R Z5455 u38 38),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1147 u88 88),Z6860,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z1983,Z3460⟩,⟨⟨Z459,Z6010,Z459,Z459⟩,⟨Z1394,Z7386,Z1394,Z1394⟩,(R Z2289 u124 124),Z3774⟩,⟨⟨Z601,(R (R Z6314 u16 16) u80 80),Z601,Z601⟩,⟨(R u29 Z1501 29),(R Z7489 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2578 49),Z4322⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5160 u14 14) u38 38) u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,Z6694,Z1003,Z1003⟩,⟨Z1825,Z7692,Z1825,Z1825⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z232 65),(R Z5560 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,Z7039,Z1192,Z1192⟩,(R u109 Z2110 109),Z3508⟩,⟨⟨Z504,Z6074,Z504,Z504⟩,⟨Z1416,(R (R Z7415 u16 16) u80 80),Z1416,Z1416⟩,(R u127 (R u109 Z2424 109) 127),Z3864⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6386,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1564 29),Z7516,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2628,Z4422⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5298 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,Z6803,Z1030,Z1030⟩,⟨Z1847,Z7751,Z1847,Z1847⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u72 Z287 72),(R (R Z5675 u38 38) u48 48),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1281 93),Z7093,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2197,Z3575⟩,⟨⟨Z545,Z6142,Z545,Z545⟩,⟨(R u60 Z1432 60),(R (R Z7437 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2511 113),(R Z4102 u48 48)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6454 u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7558,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u62 Z2743 62),(R Z4571 u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5373 u38 38),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z6833,Z1095,Z1095⟩,⟨Z1867,Z7843,Z1867,Z1867⟩,Z3328⟩,⟨⟨(R Z352 u103 103),(R (R Z5802 u38 38) u48 48),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,Z7310,Z1347,Z1347⟩,Z2237,Z3639⟩,⟨⟨Z564,Z6218,Z564,Z564⟩,⟨(R Z1465 u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2531 49),Z4254⟩,⟨⟨Z932,Z6538,Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7622 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 Z2820 120),Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5074 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,(R Z6626 u64 64),Z991,Z991⟩,⟨(R Z1812 u103 103),(R Z7667 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u72 Z179 72),(R (R Z5474 u38 38) u42 42),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1155,(R Z6873 u64 64),Z1155,Z1155⟩,Z2030,Z3465⟩,⟨⟨Z489,(R Z6026 u64 64),Z489,Z489⟩,⟨Z1402,(R (R Z7401 u16 16) u80 80),Z1402,Z1402⟩,(R u109 Z2318 109),Z3800⟩,⟨⟨Z611,(R (R Z6330 u16 16) u80 80),Z611,Z611⟩,⟨(R u62 (R u29 Z1507 29) 62),Z7495,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2589 49),(R Z4336 u38 38)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5178 u14 14) u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1007,(R (R Z6780 u16 16) u80 80),Z1007,Z1007⟩,⟨Z1829,Z7708,Z1829,Z1829⟩,(R u127 Z3042 127)⟩,⟨⟨Z247,(R Z5590 u103 103),Z247,Z247⟩,⟨(R Z1197 u88 88),(R (R Z7068 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2122 109),Z3536⟩,⟨⟨Z509,Z6090,Z509,Z509⟩,⟨(R u60 Z1420 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2478,Z3874⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z6402 u88 88),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1581 93),Z7525,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u120 Z2661 120),(R Z4451 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5330,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1037 u88 88),Z6812,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1853,Z7773,Z1853,Z1853⟩,(R u127 Z3243 127)⟩,⟨⟨Z291,(R (R Z5720 u38 38) u48 48),Z291,Z291⟩,⟨(R u93 Z1293 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R (R Z2211 u41 41) u47 47),Z3595⟩,⟨⟨Z550,Z6158,Z550,Z550⟩,⟨Z1442,(R (R Z7441 u16 16) u80 80),Z1442,Z1442⟩,(R u113 Z2515 113),(R Z4134 u14 14)⟩,⟨⟨Z907,(R Z6470 u88 88),Z907,Z907⟩,⟨Z1639,(R Z7569 u88 88),Z1639,Z1639⟩,(R u120 Z2764 120),(R (R Z4603 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5385 u38 38) u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,Z6840,Z1108,Z1108⟩,(R u109 Z1906 109),Z3352⟩,⟨⟨(R u72 Z392 72),Z5954,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1354,(R Z7332 u88 88),Z1354,Z1354⟩,Z2241,Z3645⟩,⟨⟨Z569,(R Z6246 u88 88),Z569,Z569⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7464 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2551 113),Z4262⟩,⟨⟨Z941,Z6554,Z941,Z941⟩,⟨Z1749,(R Z7635 u88 88),Z1749,Z1749⟩,(R u120 Z2868 120),(R Z4961 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4986 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z968,Z6574,Z968,Z968⟩,⟨Z1759,(R Z7640 u88 88),Z1759,Z1759⟩,(R u120 Z2877 120)⟩,⟨⟨(R Z163 u8 8),(R Z5423 u103 103),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1119,Z6848,Z1119,Z1119⟩,Z1966,Z3375⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5978,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1359,Z7343,Z1359,Z1359⟩,Z2269,Z3690⟩,⟨⟨Z581,Z6278,Z581,Z581⟩,⟨(R u93 Z1489 93),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2556 113),(R Z4284 u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5110 u14 14) u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z996,Z6662,Z996,Z996⟩,⟨Z1818,(R Z7675 u88 88),Z1818,Z1818⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u72 Z185 72),(R Z5494 u48 48),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1169,(R (R Z6941 u16 16) u80 80),Z1169,Z1169⟩,(R u72 Z2069 72),Z3496⟩,⟨⟨Z497,Z6046,Z497,Z497⟩,⟨Z1409,(R (R Z7406 u16 16) u80 80),Z1409,Z1409⟩,(R u109 Z2326 109),Z3823⟩,⟨⟨(R Z617 u80 80),(R Z6354 u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1531 93),(R Z7503 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2605 113),Z4382⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5242 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1017,(R (R Z6785 u16 16) u80 80),Z1017,Z1017⟩,⟨Z1834,Z7734,Z1834,Z1834⟩,(R u60 Z3060 60)⟩,⟨⟨(R u72 Z275 72),(R (R Z5620 u38 38) u48 48),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1203,(R Z7083 u88 88),Z1203,Z1203⟩,Z2182,Z3547⟩,⟨⟨Z531,(R (R Z6110 u16 16) u80 80),Z531,Z531⟩,⟨Z1425,(R (R (R Z7428 u16 16) u80 80) u88 88),Z1425,Z1425⟩,(R u49 Z2490 49),Z4058⟩,⟨⟨(R Z773 u80 80),Z6422,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7534,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2682 49),(R Z4534 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5340,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),(R Z6820 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,Z7785,Z1858,Z1858⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z323 u8 8),(R (R Z5756 u38 38) u48 48),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1322,(R (R Z7294 u16 16) u80 80),Z1322,Z1322⟩,Z2222,Z3617⟩,⟨⟨Z557,Z6182,Z557,Z557⟩,⟨Z1451,(R (R Z7447 u16 16) u80 80),Z1451,Z1451⟩,(R u49 Z2523 49),(R (R Z4170 u14 14) u48 48)⟩,⟨⟨Z924,Z6498,Z924,Z924⟩,⟨(R (R Z1657 u80 80) u88 88),Z7582,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R Z2785 u126 126),(R (R Z4655 u42 42) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5013 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,Z6590,Z983,Z983⟩,⟨Z1763,(R Z7649 u88 88),Z1763,Z1763⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨(R Z167 u8 8),(R Z5438 u48 48),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1143 u88 88),(R Z6855 u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R Z1974 u110 110),Z3413⟩,⟨⟨(R u65 Z447 65),Z5994,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z7364,Z1381,Z1381⟩,Z2279,Z3722⟩,⟨⟨Z594,(R (R (R Z6302 u16 16) u80 80) u88 88),Z594,Z594⟩,⟨(R u93 Z1494 93),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2575,Z4314⟩⟩,⟨⟨⟨Z35,(R (R Z5143 u14 14) u48 48),Z35,Z35⟩,⟨Z1000,Z6682,Z1000,Z1000⟩,⟨Z1822,(R (R Z7687 u64 64) u88 88),Z1822,Z1822⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u65 Z221 65),(R Z5546 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,(R Z6975 u88 88),Z1186,Z1186⟩,(R u120 Z2073 120),Z3503⟩,⟨⟨Z501,Z6062,Z501,Z501⟩,⟨Z1413,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1413,Z1413⟩,(R u109 Z2412 109),Z3858⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6374,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R Z7510 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2616 113),(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5272 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1024,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1024,Z1024⟩,⟨Z1838,Z7742,Z1838,Z1838⟩,(R u60 Z3067 60)⟩,⟨⟨(R u72 Z284 72),(R Z5663 u38 38),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1226 u8 8) u56 56),Z7089,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R Z2187 u110 110),Z3566⟩,⟨⟨Z542,Z6130,Z542,Z542⟩,⟨(R u60 Z1429 60),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2508 113),Z4078⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6438,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R Z7551 u64 64),Z1606,Z1606⟩,(R u113 Z2726 113),(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5353,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R (R Z6828 u64 64) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z7800,Z1864,Z1864⟩,Z3317⟩,⟨⟨(R u72 Z331 72),(R Z5774 u48 48),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1330,Z7307,Z1330,Z1330⟩,Z2231,Z3632⟩,⟨⟨Z561,Z6202,Z561,Z561⟩,⟨(R Z1461 u124 124),(R (R Z7454 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u49 Z2528 49),Z4194⟩,⟨⟨Z929,Z6522,Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7615,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 (R u120 Z2815 120) 127),(R Z4932 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5037 u42 42) u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z6606,Z988,Z988⟩,⟨Z1789,(R (R Z7659 u64 64) u88 88),Z1789,Z1789⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨Z175,(R Z5459 u48 48),Z175,Z175⟩,⟨Z1148,Z6863,Z1148,Z1148⟩,Z1984,Z3462⟩,⟨⟨(R Z483 u42 42),Z6014,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1395,(R (R Z7398 u16 16) u80 80),Z1395,Z1395⟩,(R Z2291 u124 124),Z3793⟩,⟨⟨Z605,(R (R Z6318 u16 16) u80 80),Z605,Z605⟩,⟨(R u29 Z1502 29),Z7490,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2579 49),Z4326⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5167 u14 14) u48 48) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,(R (R Z6749 u16 16) u80 80),Z1004,Z1004⟩,⟨Z1826,Z7697,Z1826,Z1826⟩,(R u127 Z3037 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5567 u42 42) u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,(R (R Z7053 u16 16) u80 80),Z1193,Z1193⟩,(R u109 Z2115 109),Z3512⟩,⟨⟨Z505,Z6078,Z505,Z505⟩,⟨(R u60 Z1417 60),(R (R Z7417 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2466,Z3866⟩,⟨⟨(R Z722 u110 110),Z6390,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1565 29),Z7517,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u60 Z2648 60),Z4426⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5313,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,(R Z6806 u88 88),Z1031,Z1031⟩,⟨Z1848,(R Z7758 u64 64),Z1848,Z1848⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u72 Z288 72),(R (R Z5688 u42 42) u48 48),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1286 93),(R Z7107 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2198,Z3579⟩,⟨⟨Z546,Z6146,Z546,Z546⟩,⟨(R u60 Z1433 60),(R (R Z7438 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u113 Z2512 113),(R Z4103 u48 48)⟩,⟨⟨Z883,(R Z6458 u88 88),Z883,Z883⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z7565 u64 64),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u62 Z2752 62),(R (R Z4590 u38 38) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5374 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,Z6834,Z1096,Z1096⟩,Z1869,Z3333⟩,⟨⟨(R u72 Z380 72),(R (R (R Z5818 u42 42) u48 48) u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1348,Z7311,Z1348,Z1348⟩,Z2238,Z3641⟩,⟨⟨Z565,(R (R Z6234 u16 16) u80 80),Z565,Z565⟩,⟨(R u29 Z1468 29),(R (R Z7461 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2532 49),Z4256⟩,⟨⟨Z933,Z6542,Z933,Z933⟩,⟨Z1712,Z7624,Z1712,Z1712⟩,(R u127 (R u120 Z2822 120) 127),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5083 u14 14) u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z6630,Z992,Z992⟩,⟨(R Z1813 u103 103),(R Z7668 u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u72 Z180 72),(R (R Z5476 u38 38) u48 48),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1158,Z6875,Z1158,Z1158⟩,(R (R (R Z2053 u8 8) u38 38) u56 56),Z3488⟩,⟨⟨Z491,Z6030,Z491,Z491⟩,⟨Z1404,(R (R Z7402 u16 16) u80 80),Z1404,Z1404⟩,(R u109 Z2319 109),Z3811⟩,⟨⟨(R Z612 u80 80),(R (R Z6334 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z7498,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2591 49),(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5198,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1008,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1008,Z1008⟩,⟨Z1830,Z7712,Z1830,Z1830⟩,(R u127 Z3043 127)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z5593 u48 48),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1198 u88 88),(R (R Z7077 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2128 109),Z3540⟩,⟨⟨Z512,Z6094,Z512,Z512⟩,⟨Z1421,(R (R (R Z7423 u16 16) u80 80) u88 88),Z1421,Z1421⟩,(R (R Z2483 u80 80) u110 110),Z3875⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6406,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1582 93),Z7528,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u120 Z2666 120),Z4470⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5331 u38 38),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),Z6815,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1854,Z7776,Z1854,Z1854⟩,(R u127 Z3246 127)⟩,⟨⟨Z293,(R (R Z5727 u48 48) u103 103),Z293,Z293⟩,⟨Z1304,(R (R Z7199 u16 16) u80 80),Z1304,Z1304⟩,(R (R Z2212 u41 41) u47 47),Z3613⟩,⟨⟨Z551,Z6162,Z551,Z551⟩,⟨Z1444,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1444,Z1444⟩,(R u113 Z2516 113),(R Z4138 u14 14)⟩,⟨⟨Z920,(R Z6474 u88 88),Z920,Z920⟩,⟨Z1645,(R Z7571 u88 88),Z1645,Z1645⟩,(R u120 Z2772 120),(R (R Z4604 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5392 u48 48) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,Z6841,Z1111,Z1111⟩,(R u109 Z1917 109),Z3353⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5958,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1355,(R Z7335 u88 88),Z1355,Z1355⟩,Z2242,Z3647⟩,⟨⟨Z573,Z6254,Z573,Z573⟩,⟨(R u93 Z1484 93),(R (R Z7465 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2552 113),Z4270⟩,⟨⟨Z959,Z6558,Z959,Z959⟩,⟨Z1752,(R Z7636 u88 88),Z1752,Z1752⟩,(R u120 Z2869 120),(R Z4974 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4991,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z6578,Z970,Z970⟩,⟨Z1760,(R (R Z7642 u64 64) u88 88),Z1760,Z1760⟩,(R u120 Z2878 120)⟩,⟨⟨(R Z164 u8 8),(R Z5426 u48 48),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1131,Z6849,Z1131,Z1131⟩,Z1969,Z3384⟩,⟨⟨(R u1 Z408 1),(R Z5982 u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,Z7344,Z1360,Z1360⟩,Z2270,Z3691⟩,⟨⟨Z585,(R Z6290 u64 64),Z585,Z585⟩,⟨(R u93 Z1490 93),(R (R Z7476 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2557 113),(R Z4286 u42 42)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5120 u14 14) u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z6666,Z997,Z997⟩,⟨Z1819,(R (R Z7677 u64 64) u88 88),Z1819,Z1819⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u72 Z186 72),(R Z5516 u48 48),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1170,Z6948,Z1170,Z1170⟩,(R u120 Z2070 120),Z3498⟩,⟨⟨Z498,Z6050,Z498,Z498⟩,⟨Z1410,(R (R Z7407 u16 16) u80 80),Z1410,Z1410⟩,(R (R (R u109 Z2328 109) u110 110) u125 125),Z3825⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6358,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R Z7505 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2613 113),Z4384⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5253 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,(R (R Z6786 u16 16) u80 80),Z1018,Z1018⟩,⟨Z1835,Z7735,Z1835,Z1835⟩,(R u60 Z3061 60)⟩,⟨⟨(R u72 Z276 72),(R (R Z5627 u48 48) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1206,Z7084,Z1206,Z1206⟩,(R Z2183 u110 110),Z3550⟩,⟨⟨Z536,Z6114,Z536,Z536⟩,⟨(R u60 Z1426 60),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 Z2491 49),Z4062⟩,⟨⟨(R Z774 u80 80),Z6426,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z7537,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2708 113),(R Z4535 u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5341,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),(R Z6822 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,(R Z7786 u64 64),Z1859,Z1859⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z325 u8 8),(R Z5762 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1323,(R (R (R Z7295 u16 16) u80 80) u88 88),Z1323,Z1323⟩,Z2223,Z3618⟩,⟨⟨Z558,(R Z6186 u88 88),Z558,Z558⟩,⟨Z1453,(R (R Z7450 u16 16) u80 80),Z1453,Z1453⟩,(R u49 Z2524 49),(R (R Z4171 u14 14) u48 48)⟩,⟨⟨Z925,Z6510,Z925,Z925⟩,⟨(R (R Z1658 u80 80) u88 88),Z7594,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2787,(R Z4674 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5016 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,Z6594,Z984,Z984⟩,⟨Z1765,(R (R Z7651 u64 64) u88 88),Z1765,Z1765⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u72 Z172 72),(R Z5445 u38 38),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1144 u88 88),Z6856,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R Z1975 u110 110),Z3427⟩,⟨⟨(R u65 Z452 65),Z5998,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,Z7370,Z1383,Z1383⟩,Z2281,Z3756⟩,⟨⟨Z599,(R (R Z6306 u16 16) u80 80),Z599,Z599⟩,⟨(R u93 Z1496 93),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2576 49),Z4316⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5152 u14 14) u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,(R Z6686 u64 64),Z1001,Z1001⟩,⟨Z1823,Z7689,Z1823,Z1823⟩,Z2999⟩,⟨⟨(R u65 Z226 65),(R (R Z5554 u38 38) u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1187,Z6987,Z1187,Z1187⟩,(R u120 (R u72 Z2075 72) 120),Z3505⟩,⟨⟨Z502,Z6066,Z502,Z502⟩,⟨Z1414,(R (R (R Z7411 u16 16) u80 80) u88 88),Z1414,Z1414⟩,(R u127 (R u109 Z2420 109) 127),Z3860⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6378,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1555 29),(R (R Z7511 u64 64) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2617 113),(R Z4402 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5280 u38 38) u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,Z6795,Z1025,Z1025⟩,⟨Z1845,Z7745,Z1845,Z1845⟩,(R u60 Z3068 60)⟩,⟨⟨(R u72 Z285 72),(R Z5664 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1254,Z7091,Z1254,Z1254⟩,(R Z2188 u110 110),Z3572⟩,⟨⟨Z543,Z6134,Z543,Z543⟩,⟨Z1430,(R (R Z7435 u16 16) u80 80),Z1430,Z1430⟩,(R u113 Z2509 113),(R Z4094 u42 42)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6442,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),Z7554,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R Z2731 u125 125),(R Z4562 u42 42)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5358 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z6831,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1865,Z7820,Z1865,Z1865⟩,Z3319⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5791 u38 38) u48 48) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1335,(R Z7308 u88 88),Z1335,Z1335⟩,Z2235,Z3633⟩,⟨⟨Z562,Z6206,Z562,Z562⟩,⟨(R Z1462 u124 124),(R (R Z7455 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2529 49),(R Z4234 u48 48)⟩,⟨⟨Z930,(R Z6530 u64 64),Z930,Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7617 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2817 120),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5042 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z6610,Z989,Z989⟩,⟨Z1791,(R Z7660 u88 88),Z1791,Z1791⟩,(R u113 Z2921 113)⟩,⟨⟨Z176,(R Z5464 u38 38),Z176,Z176⟩,⟨Z1149,Z6866,Z1149,Z1149⟩,Z1987,Z3463⟩,⟨⟨Z486,Z6018,Z486,Z486⟩,⟨Z1396,(R (R (R Z7399 u16 16) u80 80) u88 88),Z1396,Z1396⟩,(R Z2293 u124 124),Z3794⟩,⟨⟨Z606,(R (R Z6322 u16 16) u80 80),Z606,Z606⟩,⟨(R u62 (R u29 Z1504 29) 62),Z7492,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2587 49),Z4330⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5172 u14 14) u42 42),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,Z6772,Z1005,Z1005⟩,⟨Z1827,Z7698,Z1827,Z1827⟩,(R u127 Z3038 127)⟩,⟨⟨(R u65 Z239 65),(R Z5572 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1195 u88 88),Z7054,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2116 109),Z3527⟩,⟨⟨Z506,Z6082,Z506,Z506⟩,⟨Z1418,(R (R Z7418 u16 16) u80 80),Z1418,Z1418⟩,Z2467,Z3868⟩,⟨⟨Z724,Z6394,Z724,Z724⟩,⟨(R u29 Z1567 29),Z7522,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2651 u56 56),(R Z4442 u42 42)⟩⟩,⟨⟨⟨Z88,(R Z5318 u38 38),Z88,Z88⟩,⟨Z1035,Z6807,Z1035,Z1035⟩,⟨Z1849,Z7769,Z1849,Z1849⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u72 Z289 72),(R Z5693 u48 48),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1287 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2199,Z3589⟩,⟨⟨Z547,Z6150,Z547,Z547⟩,⟨Z1440,(R (R Z7439 u16 16) u80 80),Z1440,Z1440⟩,(R u113 Z2513 113),(R Z4126 u14 14)⟩,⟨⟨Z894,(R Z6462 u88 88),Z894,Z894⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z7567 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R (R Z2757 u38 38) u56 56),(R (R Z4596 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5376,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,Z6835,Z1102,Z1102⟩,Z1870,Z3339⟩,⟨⟨(R u72 Z383 72),(R (R Z5823 u48 48) u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1349,Z7314,Z1349,Z1349⟩,Z2239,Z3642⟩,⟨⟨Z567,Z6238,Z567,Z567⟩,⟨(R u29 Z1473 29),(R (R Z7462 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2549 113),Z4258⟩,⟨⟨Z934,Z6546,Z934,Z934⟩,⟨(R Z1735 u38 38),(R Z7633 u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u127 Z2831 127),(R Z4947 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5093 u14 14) u38 38),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,Z6638,Z993,Z993⟩,⟨(R Z1814 u103 103),(R Z7670 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z181,(R Z5482 u103 103),Z181,Z181⟩,⟨Z1160,(R (R Z6932 u16 16) u80 80),Z1160,Z1160⟩,(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),Z3489⟩,⟨⟨Z492,Z6034,Z492,Z492⟩,⟨Z1406,(R (R Z7403 u16 16) u80 80),Z1406,Z1406⟩,(R u109 Z2321 109),Z3813⟩,⟨⟨(R Z613 u80 80),(R (R Z6342 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),(R Z7500 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2602 113),(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5203 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,(R (R Z6782 u16 16) u80 80),Z1009,Z1009⟩,⟨Z1831,Z7715,Z1831,Z1831⟩,(R u127 Z3044 127)⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z5603 u48 48),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R Z1199 u88 88),(R (R Z7079 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2133,Z3542⟩,⟨⟨Z518,(R Z6098 u64 64),Z518,Z518⟩,⟨(R u60 Z1422 60),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R (R Z2484 u80 80) u110 110),Z3876⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z6410,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7529,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u120 Z2667 120),(R Z4495 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5332 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1040 u88 88),(R Z6817 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1855,Z7777,Z1855,Z1855⟩,(R u127 Z3255 127)⟩,⟨⟨Z298,(R (R Z5733 u42 42) u48 48),Z298,Z298⟩,⟨Z1307,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1307,Z1307⟩,(R Z2213 u41 41),Z3614⟩,⟨⟨Z554,(R Z6166 u64 64),Z554,Z554⟩,⟨Z1445,(R (R Z7444 u16 16) u80 80),Z1445,Z1445⟩,(R u113 Z2517 113),(R Z4152 u14 14)⟩,⟨⟨Z921,(R Z6478 u88 88),Z921,Z921⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7572 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u120 Z2773 120),(R Z4628 u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z5398 u42 42) u48 48),Z141,Z141⟩,⟨Z1114,Z6842,Z1114,Z1114⟩,(R Z1920 u103 103),Z3357⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5966,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1356,(R Z7336 u88 88),Z1356,Z1356⟩,(R u60 Z2250 60),Z3649⟩,⟨⟨Z574,Z6258,Z574,Z574⟩,⟨(R u93 Z1485 93),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2553 113),(R Z4278 u38 38)⟩,⟨⟨Z960,Z6562,Z960,Z960⟩,⟨Z1753,(R Z7637 u88 88),Z1753,Z1753⟩,(R u120 Z2871 120),Z4979⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20237 ok20237)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s34469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419248833) (lf 8707836081472738623544) (lf 57349)) (node (lf 101715094462601) (lf 11543273516) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542185) (lf 7822320292945868685340) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441764553) (lf 738675560435449868) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 13356032135) (lf 3195187) (lf 13356032135) (lf 13356032135)) (node (lf 125905692565637) (lf 14228676692) (lf 125905692565637) (lf 125905692565637)) (node (lf 17181450424) (lf 7527046293573482151976) (lf 17181450424) (lf 17181450424)) (node (lf 1876131) (lf 16510050422) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3211625) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 95667175669776) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 112161729380396) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 90169080578056) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516339626131) (lf 10201096216) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 7084369463003828371480) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 7822338321638029361206) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194349) (lf 140747555733526) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 1204363) (lf 3326217) (lf 1204363) (lf 1204363)) (node (lf 1286299) (lf 11677319203) (lf 1286299) (lf 1286299)) (node (lf 864792845495992488) (lf 6420223629252828135454) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 680011) (lf 747682759824424974) (lf 680011) (lf 680011))) (node (node (lf 110512261111943) (lf 3408193) (lf 110512261111943) (lf 110512261111943)) (node (lf 127005338443943) (lf 6641512492847125954576) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111478853765) (lf 7896026211044618059816) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 882796796832153638) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956875) (lf 3195253) (lf 9731956875) (lf 9731956875)) (node (lf 130303739125901) (lf 7896107262643771342864) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249052438445024641036) (lf 7822239238048180518958) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129722466349) (lf 7969822176946659196936) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230218758660702340) (lf 13087506460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 116558433779736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 8855401031261475225664) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 135251071254566) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630814725) (lf 3293463) (lf 4630814725) (lf 4630814725)) (node (lf 10551816850382935736334) (lf 12214362166) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1400987) (lf 8855220868584682405918) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 972862741596012564) (lf 1843421) (lf 1843421))) (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 57727112241189) (lf 6198817656675055681552) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 6641611587432091074604) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 972885282054144068) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 878287698908119056) (lf 1140973581) (lf 1140973581)) (node (lf 105015105872015) (lf 7526974227183351070744) (lf 105015105872015) (lf 105015105872015)) (node (lf 1630351) (lf 7896161322331974303790) (lf 1630351) (lf 1630351)) (node (lf 130307497500845) (lf 9445399575458545303564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615582834823) (lf 783718705078321192) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508519) (lf 7822176177757792567324) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 131955086458956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880279) (lf 140750642741316) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 8265006123018195828766) (lf 12953575583) (lf 12953575583)) (node (lf 1585337444088922200) (lf 1098963531296833558) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 42334217805837) (lf 3342681) (lf 42334217805837) (lf 42334217805837)) (node (lf 57728185999369) (lf 92368640737296) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 7527091331768779194412) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1044953871208480856) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 1080971122617221136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362461201) (lf 6715389545532692463640) (lf 4362461201) (lf 4362461201)) (node (lf 16174915785) (lf 7896125296833490157620) (lf 16174915785) (lf 16174915785)) (node (lf 1958123) (lf 101165002326036) (lf 1958123) (lf 1958123))) (node (node (lf 1253401) (lf 878297596391964716) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 8264925057125391384604) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270019068054) (lf 747682759421771784) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249001663) (lf 140753461313646) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 9445624786226239815748) (lf 548871)) (node (lf 119307280490633) (lf 864786790463569966) (lf 119307280490633) (lf 119307280490633)) (node (lf 94298575369917379513745432) (lf 7896125283639350624284) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 123709622493337) (lf 891797947766325260) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 40133852274697) (lf 3359031) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 1080987066810892384) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 94569274638376) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 747687708499165220) (lf 1892515) (lf 1892515))) (node (node (lf 7527046280383705464964) (lf 3342697) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15772000427) (lf 8855247882485865283600) (lf 15772000427) (lf 15772000427)) (node (lf 15638012041) (lf 117659287601196) (lf 15638012041) (lf 15638012041)) (node (lf 8855486620552901755048) (lf 108860778528776) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 99516339658901) (lf 878294296783290396) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 7527136356769936703512) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 116560447045686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177961) (lf 107763145932836) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1597587) (lf 3293453) (lf 1597587) (lf 1597587)) (node (lf 1286173) (lf 900827139937992756) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 92369580261406) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 972862741193359374) (lf 1810587) (lf 1810587))) (node (node (lf 110512261111941) (lf 3547567) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617059360903) (lf 7822104113566684741648) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 8265006128515753967656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 1062940781927301158) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671497359) (lf 3252619) (lf 10671497359) (lf 10671497359)) (node (lf 129753983303820) (lf 8855391997673941401616) (lf 129753983303820) (lf 129753983303820)) (node (lf 14832738501) (lf 7379562416274619760686) (lf 14832738501) (lf 14832738501)) (node (lf 16175177963) (lf 8560172030501967134728) (lf 16175177963) (lf 16175177963))) (node (node (lf 30238650343447) (lf 819744752982736926) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 131951596797976) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 131954281152576) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675403389523623988) (lf 118759604551736) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 13221568645) (lf 13221568645)) (node (lf 855771350710796430) (lf 918839882200645667) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575901) (lf 8264952079822667284510) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1098963531162615828) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476787339) (lf 3539277) (lf 11476787339) (lf 11476787339)) (node (lf 31338833174537) (lf 6715326490739862650896) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430036103) (lf 7527055302971760164908) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 1071964473856475204) (lf 7047274535) (lf 7047274535))) (node (node (lf 79724190736521) (lf 878296495001272336) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 6420178589958019465240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040648847) (lf 117659421818926) (lf 16040648847) (lf 16040648847)) (node (lf 13503521126143666995246) (lf 107761535320076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532435) (lf 900827139132686376) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 6420241642551826022428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 8855446079352376918102) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 140750776959046) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617434119) (lf 3326245) (lf 2617434119) (lf 2617434119)) (node (lf 88253503491431971867082756) (lf 954875276826345539) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564855) (lf 7822338308443889827870) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 12349300792) (lf 942181) (lf 942181))) (node (node (lf 95117487743115) (lf 3473755) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716168335497) (lf 7084324422609508073488) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 7822284272944942678060) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1062977065811017832) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509587) (lf 13087408144) (lf 46731190509587) (lf 46731190509587)) (node (lf 3020234769) (lf 8855211858086892765208) (lf 3020234769) (lf 3020234769)) (node (lf 16174882961) (lf 116560312827956) (lf 16174882961) (lf 16174882961)) (node (lf 16040911023) (lf 129752305074196) (lf 16040911023) (lf 16040911023))) (node (node (lf 31337759301641) (lf 878307491996762156) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 7527082315773431414812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 891787501265010696) (lf 53332287348821) (lf 53332287348821)) (node (lf 17181884606) (lf 8560036937906308562980) (lf 17181884606) (lf 17181884606))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 8560262136579375169606) (lf 1138821)) (node (lf 972861642219094152) (lf 918829992434565166) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107974297) (lf 8265096193911231774748) (lf 101717107974297) (lf 101717107974297)) (node (lf 977398781112287384) (lf 1071941932861472780) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 79791760605869319544422404) (lf 3211577) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 15033983072) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 7822203205952626606120) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 972867689868099620) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 8855256889685120040976) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 7084360467899201519662) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 140746616209416) (lf 1925227) (lf 1925227))) (node (node (lf 117110136316053) (lf 878297595318222876) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 8855301930079440338968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 109964048269376) (lf 119311307530437) (lf 119311307530437)) (node (lf 1990771) (lf 129753378816036) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1409359877) (lf 3326223) (lf 1409359877) (lf 1409359877)) (node (lf 10478164998020038606860) (lf 12080930868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516123) (lf 7084324430306089467934) (lf 516123) (lf 516123)) (node (lf 120960373571738) (lf 1098963530759962638) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 110512261243017) (lf 3260741) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707362447522) (lf 6198808649475800924176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 8855337967672552390696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 882806692436803640) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 3154468903) (lf 123154966773776) (lf 3154468903) (lf 3154468903)) (node (lf 14832738445) (lf 8265006131814288850990) (lf 14832738445) (lf 14832738445)) (node (lf 130307900154029) (lf 9445624753240890982408) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836371475) (lf 918821190502998046) (lf 47830836371475) (lf 47830836371475)) (node (lf 828761849185206420) (lf 6641539521041959993372) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9002984002601856041108) (lf 116561655005256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547829) (lf 134152767569976) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 11074183301) (lf 11074183301)) (node (lf 855771350710796430) (lf 1008911876090257472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 7527091324072197799966) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 10403102742) (lf 6510338135) (lf 6510338135))) (node (node (lf 42332338626571) (lf 3539285) (lf 42332338626571) (lf 42332338626571)) (node (lf 2751766537) (lf 86871082516496) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964805) (lf 8855220876281263800364) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 1153029265337311300) (lf 7986798663) (lf 7986798663))) (node (node (lf 79724123619464) (lf 864780748316999696) (lf 79724123619464) (lf 79724123619464)) (node (lf 8781505959233624260750) (lf 6346436649659320827928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974477) (lf 8264961099116549947444) (lf 1974477) (lf 1974477)) (node (lf 16175194347) (lf 90169483231246) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782210711) (lf 1008913530189774888) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669491) (lf 7527046286976412385308) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 85221278965768) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985309) (lf 135254426697816) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 10134560903) (lf 3260711) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 13690830915) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 116558836432926) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 13154345028) (lf 843843) (lf 843843))) (node (node (lf 112711552835723) (lf 3375457) (lf 112711552835723) (lf 112711552835723)) (node (lf 128105521160357) (lf 8855211853688846254096) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512009) (lf 105564659515436) (lf 13490512009) (lf 13490512009)) (node (lf 13282160193960349040712) (lf 1071986464089030764) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 29139004465157) (lf 783715955561054232) (lf 29139004465157) (lf 29139004465157)) (node (lf 7583670289) (lf 8855220865286147522584) (lf 7583670289) (lf 7583670289)) (node (lf 5839167571) (lf 7379562420672666271798) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 9445705824631253565460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48929945329673) (lf 918828892922937388) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 7527091322972686172188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 1071941932593037320) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926084087873) (lf 8781623046772594769956) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 9445795934007196483672) (lf 1138823)) (node (lf 972878684850651272) (lf 1080959575597105187) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288703145) (lf 117658213859356) (lf 106115288703145) (lf 106115288703145)) (node (lf 761939) (lf 698139315632504846) (lf 761939) (lf 761939))) (node (node (lf 92918464454791) (lf 3440955) (lf 92918464454791) (lf 92918464454791)) (node (lf 88859811120682653817520134) (lf 5756068777307456864272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 7379508369780556333096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1098968479434702884) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961448974183116652550) (lf 3285391) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7315234829) (lf 7822284257551779889168) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 8855247898978539700270) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 8560027915313891016712) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283269) (lf 918820090991370268) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864357) (lf 8265060162915189489688) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 112163071557696) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 101166210285606) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 2483134469) (lf 2483134469)) (node (lf 120956816408724) (lf 864791194952532022) (lf 120956816408724) (lf 120956816408724)) (node (lf 1564843) (lf 94568603549726) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 747682760227078164) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379454317793297612932) (lf 3211591) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1384489) (lf 7084252365015470014480) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 116559507521576) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 891820483057057819) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745353871) (lf 3383707) (lf 11745353871) (lf 11745353871)) (node (lf 7449468943) (lf 6346382606463792283672) (lf 7449468943) (lf 7449468943)) (node (lf 1663175) (lf 109962840309806) (lf 1663175) (lf 1663175)) (node (lf 16175177901) (lf 9445705818034183798792) (lf 16175177901) (lf 16175177901))) (node (node (lf 100615582834835) (lf 10603749406) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098979476296204436) (lf 8264852999531353325596) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 65426915254343) (lf 8265096220299510841420) (lf 65426915254343) (lf 65426915254343)) (node (lf 1684411689229664310) (lf 118760409858116) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 1105927) (lf 3440927) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 12886237248) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 7379562407478526738462) (lf 4228309023) (lf 4228309023)) (node (lf 12987084341976450695256) (lf 891797948437413910) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 42333143965709) (lf 3539287) (lf 42333143965709) (lf 42333143965709)) (node (lf 57727112224777) (lf 7379454313390888255504) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964745) (lf 7822230229749414133804) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 1071965573368102982) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 954842291477438480) (lf 12013707411) (lf 12013707411)) (node (lf 7583686701) (lf 8264898033328603856920) (lf 7583686701) (lf 7583686701)) (node (lf 1646737) (lf 105565196386356) (lf 1646737) (lf 1646737)) (node (lf 132507192058031) (lf 140747018862606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7896026205551489900690) (lf 11274838056) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 94568469331996) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 698140414741495816) (lf 135804116164759) (lf 135804116164759)) (node (lf 17181868252) (lf 140753058660456) (lf 17181868252) (lf 17181868252)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 11208351879) (lf 11208351879)) (node (lf 99517145063557) (lf 1008922871206674499) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953567416) (lf 6420241649148895789096) (lf 12953567416) (lf 12953567416)) (node (lf 1892581) (lf 14496522328) (lf 1892581) (lf 1892581))) (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044936279962468516) (lf 7527055287578597376016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564270277) (lf 109962706092076) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960348811304) (lf 1153056754939986038) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 83418980840614172431630340) (lf 1008895936929988632) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7583834129) (lf 7527082313574408159256) (lf 7583834129) (lf 7583834129)) (node (lf 16309215443) (lf 8265006136212335362102) (lf 16309215443) (lf 16309215443)) (node (lf 7584194665) (lf 108861718052886) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330573028832560988168) (lf 1080958479508570156) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813337) (lf 7896071240443822080028) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287234073) (lf 698136016963354636) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248952513) (lf 8560172046994641551398) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 8781623057767711047736) (lf 90117)) (node (lf 119307280507017) (lf 13087637548) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953542169) (lf 8855337961075482624028) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441764505) (lf 747682759690207244) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 7305658333200028598407) (lf 3375413) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229436549) (lf 1008923977362178134) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 7895981175048344272936) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 16509788278) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3228009) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 7084360451406527102992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 8855392013067104190508) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 91268592222216) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108525670547) (lf 13087473688) (lf 117108525670547) (lf 117108525670547)) (node (lf 7717969971) (lf 8264961083723387158552) (lf 7717969971) (lf 7717969971)) (node (lf 48933972254741) (lf 7896125297933001785398) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363561) (lf 9445705825730765193238) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1335435) (lf 3178765) (lf 1335435) (lf 1335435)) (node (lf 1302683) (lf 11678277678) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 7084306415907579953182) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 828747553117241358) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92918464454789) (lf 3440961) (lf 92918464454789) (lf 92918464454789)) (node (lf 100616656707719) (lf 6715299469142098378768) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907571875973) (lf 8264961092519480180776) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 891803996086911014) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365063) (lf 3277173) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739076749) (lf 109960827043856) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153036) (lf 8264961095818015064110) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13429734148749317144620) (lf 8560117987306438590472) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822230220957683957892) (lf 878294296917508126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 8855401009271242670104) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 117660629778496) (lf 134704738771093) (lf 134704738771093)) (node (lf 1675403390463279156) (lf 140748629475366) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 9463472261) (lf 3326231) (lf 9463472261) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 13087719478) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 104465551409306) (lf 95668115193886) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101304989) (lf 1044920335634071572) (lf 15101304989) (lf 15101304989))) (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 3825541159) (lf 6346391609265000529936) (lf 3825541159) (lf 3825541159)) (node (lf 13490512007) (lf 6715398563727063498796) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 972885279906660420) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973577) (lf 756694357259911184) (lf 1140973577) (lf 1140973577)) (node (lf 131404458746023) (lf 8855139800492854706200) (lf 131404458746023) (lf 131404458746023)) (node (lf 1958031) (lf 8855392014166615818286) (lf 1958031) (lf 1958031)) (node (lf 15906480301) (lf 90169349013516) (lf 15906480301) (lf 15906480301))) (node (node (lf 118207768879239) (lf 819747494782369827) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508503) (lf 8264898035527627112476) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 117661971955796) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 118760544075846) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 1543626759) (lf 1543626759)) (node (lf 29140078370853) (lf 13423108168) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581247) (lf 8855301933377975222302) (lf 1581247) (lf 1581247)) (node (lf 1585337444088905816) (lf 11007123492) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716168335525) (lf 6420241635954756255760) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745161) (lf 8855256905078282829868) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 1071975468972752984) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 9663963152) (lf 1220629) (lf 1220629)) (node (lf 7583834159) (lf 7084324427007554584600) (lf 7583834159) (lf 7583834159)) (node (lf 13758963857) (lf 8855355988668131672116) (lf 13758963857) (lf 13758963857)) (node (lf 16040943791) (lf 107762072190996) (lf 16040943791) (lf 16040943791))) (node (node (lf 13745439023113) (lf 810742494416699427) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 8855220867485170778140) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270018969750) (lf 828747552714588168) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17248936127) (lf 135256305746036) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 548883) (lf 3227907) (lf 8560262135479863541828) (lf 548883)) (node (lf 119309428007061) (lf 878307492130979886) (lf 119309428007061) (lf 119309428007061)) (node (lf 11511025036863824265240) (lf 8855355975473992138780) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311307448473) (lf 972862741059141644) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 79790579942186610048679940) (lf 3408183) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 1080987068958376032) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 6715398561528040243240) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 828752501791981604) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980976582794) (lf 3178861) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452171) (lf 98965710602256) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 8855446056262632734764) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 118756383326216) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117108525703317) (lf 774708756574732316) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308936883) (lf 7822284261949826400280) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 123157516910646) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248952557) (lf 108862657576996) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10478020865789331144716) (lf 918833290969448500) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499763) (lf 6420241643651337650206) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 1044920335231418382) (lf 1728715) (lf 1728715))) (node (node (lf 92919001391241) (lf 3178821) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875364007) (lf 8855121781696298680336) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 105564391079976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1071947981182058534) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745239183) (lf 3277175) (lf 11745239183) (lf 11745239183)) (node (lf 1062944631225090188) (lf 116557896908816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480325) (lf 7527136368864564609070) (lf 15906480325) (lf 15906480325)) (node (lf 132507057873069) (lf 9445615746041636225032) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47830836387863) (lf 819741998096760862) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025317) (lf 6198817663272125448220) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 8855355999663247949896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662549) (lf 127555697705016) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 10000375941) (lf 10000375941)) (node (lf 87421510402190) (lf 918839882200670272) (lf 87421510402190) (lf 87421510402190)) (node (lf 4094074909) (lf 8855247890182446678046) (lf 4094074909) (lf 4094074909)) (node (lf 1810637) (lf 1107970730417373204) (lf 1810637) (lf 1810637))) (node (node (lf 13624270987) (lf 3375445) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999399) (lf 7084261372214724771856) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 7822203208151649861676) (lf 15503777927) (lf 15503777927)) (node (lf 7986864231) (lf 1098986071620747332) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956877) (lf 783715955024183312) (lf 9731956877) (lf 9731956877)) (node (lf 1071952929991475342) (lf 7084261376612771282968) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130855441318030) (lf 8855446057362144362542) (lf 130855441318030) (lf 130855441318030)) (node (lf 13503521126143666995246) (lf 135249326424076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145171) (lf 918826693899681832) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 6641602571436743295004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 123159664394326) (lf 135804250415315) (lf 135804250415315)) (node (lf 1112522164304265398) (lf 127557845188696) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764917767) (lf 3162407) (lf 4764917767) (lf 4764917767)) (node (lf 88255274414894044227608610) (lf 1008918477656555596) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819226783) (lf 7896125284738862252062) (lf 12819226783) (lf 12819226783)) (node (lf 827459) (lf 12349038648) (lf 827459) (lf 827459))) (node (node (lf 112709673787531) (lf 3490139) (lf 112709673787531) (lf 112709673787531)) (node (lf 128105521160359) (lf 7379472327789397770256) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 7896071249239915102252) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1071984265065775208) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 711652308504789016) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583670313) (lf 94568200896536) (lf 7583670313) (lf 7583670313)) (node (lf 16175079569) (lf 117659824472116) (lf 16175079569) (lf 16175079569)) (node (lf 16040911023) (lf 134150351650836) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346057) (lf 900814488306475052) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 7896017197248293535772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 972862740790706184) (lf 48934106603593) (lf 48934106603593)) (node (lf 17181819070) (lf 7969822192339821985828) (lf 17181819070) (lf 17181819070))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 9445705852119044259910) (lf 1204357)) (node (lf 972878684850667668) (lf 918829986596020270) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719529) (lf 8855392004271011168284) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627905540248) (lf 1098963530625744908) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 79791760605869320014209030) (lf 3277113) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88858040197222780681601030) (lf 16107462768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 8264925063722461151272) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819))) (node (node (lf 25840603766799) (lf 3342701) (lf 25840603766799) (lf 25840603766799)) (node (lf 3020251149) (lf 100065222246416) (lf 3020251149) (lf 3020251149)) (node (lf 13758980235) (lf 7527082325669036064814) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 6125057697579801018376) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 819740898585133084) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 105563317338136) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 7822338327135587500096) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 130852890460196) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 2483101701) (lf 2483101701)) (node (lf 121506572181645) (lf 12080144436) (lf 121506572181645) (lf 121506572181645)) (node (lf 1007679) (lf 7527046288075924013086) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 698140415546802196) (lf 1810525) (lf 1810525))) (node (node (lf 6198790635083801870468) (lf 3293509) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 6346382602065745772560) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 109962437656616) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 891813891691561016) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 3187075) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154468879) (lf 131951059927056) (lf 3154468879) (lf 3154468879)) (node (lf 15906480269) (lf 8855301942174068244526) (lf 15906480269) (lf 15906480269)) (node (lf 16175177957) (lf 8560262102494514708488) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832447049751) (lf 954849988058832926) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098979476296319140) (lf 7084261378811794538524) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 117661166649416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443416757) (lf 135252279214136) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 1008913531800387648) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 8264961087021922041886) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 738675561106538518) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957888523) (lf 3359063) (lf 24740957888523) (lf 24740957888523)) (node (lf 7046766629) (lf 6346436645261274316816) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 95669054717996) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 972886381565771846) (lf 7986798631) (lf 7986798631))) (node (node (lf 1543675923) (lf 878307490117713936) (lf 1543675923) (lf 1543675923)) (node (lf 3154485289) (lf 7084306412609045069848) (lf 3154485289) (lf 3154485289)) (node (lf 1679505) (lf 100067638165556) (lf 1679505) (lf 1679505)) (node (lf 132507192090799) (lf 101164599672846) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145159) (lf 1080956280485314600) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015777091751) (lf 7822194192156302082076) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 698134917183275016) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248919773) (lf 140751984918616) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 11208302727) (lf 3309863) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 13691805772) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575993) (lf 8855401012569777553438) (lf 8657575993) (lf 8657575993)) (node (lf 843811) (lf 13288824902) (lf 843811) (lf 843811))) (node (node (lf 86321394720901) (lf 3408225) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104447385737) (lf 94567664025616) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 7527172396562072010796) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282160193960349040680) (lf 1099008061853302892) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 46731190509573) (lf 900827138058944536) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362412049) (lf 95667712540696) (lf 4362412049) (lf 4362412049)) (node (lf 14430150867) (lf 7527136373262611120182) (lf 14430150867) (lf 14430150867)) (node (lf 7584211053) (lf 90170020102166) (lf 7584211053) (lf 7584211053))) (node (node (lf 48932092846101) (lf 918841537910636588) (lf 48932092846101) (lf 48932092846101)) (node (lf 1515577) (lf 100066027552796) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 1098963530357309448) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105585) (lf 9445705833427346587684) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 9445804941206451241048) (lf 1204359)) (node (lf 1269787) (lf 1080959579020197934) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 123155772080156) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007709) (lf 698140415144149006) (lf 1007709) (lf 1007709))) (node (node (lf 110510650499207) (lf 3506491) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811120685952352403462) (lf 6198790635077291409424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 8264952085320225423400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 1107975678689460260) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961448981879765196806) (lf 3309935) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 59926403915789) (lf 8265006115321614434320) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 98967723868206) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 6789149491433807593480) (lf 16040943787) (lf 16040943787))) (node (node (lf 6641530511650192507012) (lf 1008892084880957468) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864341) (lf 8855355973274968883224) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007239381) (lf 7896161332227578953792) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880243) (lf 118758396592166) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630618117) (lf 3162391) (lf 4630618117) (lf 4630618117)) (node (lf 120956816408716) (lf 864791188510081078) (lf 120956816408716) (lf 120956816408716)) (node (lf 1564827) (lf 6641611579735509680158) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 828747553519894548) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454317793767399558) (lf 3227975) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2751782949) (lf 7526974222785304559632) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 8855446054063609479208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 891820488761327684) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 107214463729699) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 6420169582758764707864) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958091) (lf 7822338317239982850094) (lf 1958091) (lf 1958091)) (node (lf 132507057627309) (lf 9445777875628221857800) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118207768879251) (lf 13087522846) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 86871887822876) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 116561923440716) (lf 48934106488855) (lf 48934106488855)) (node (lf 1684411689229533238) (lf 127556503011396) (lf 1684411689229533238) (lf 1684411689229533238)))) (node (node (node (lf 1006706695) (lf 3473695) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 12885450816) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 7527136360068471586846) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 972862741730230294) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217707533) (lf 3178841) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825541129) (lf 7895963147455695224848) (lf 3825541129) (lf 3825541129)) (node (lf 57729259986953) (lf 8855247897879028072492) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1098987171132375110) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 963849490866397200) (lf 14161191059) (lf 14161191059)) (node (lf 4362461225) (lf 8855193843688383250456) (lf 4362461225) (lf 4362461225)) (node (lf 1974497) (lf 7822320306140008218676) (lf 1974497) (lf 1974497)) (node (lf 1974511) (lf 7969822180245194080270) (lf 1974511) (lf 1974511))) (node (node (lf 7896026202252887867526) (lf 783720896249823267) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 6715398554930970476572) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 10402988040) (lf 135804116066455) (lf 135804116066455)) (node (lf 17181802716) (lf 135255768875116) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 13355835527) (lf 13355835527)) (node (lf 125906229469349) (lf 1008922877850550356) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922744) (lf 6641602578033813061672) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925349) (lf 15570526312) (lf 1925349) (lf 1925349))) (node (node (lf 112711552868493) (lf 3539297) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044928033423917192) (lf 7895990169053459496976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012101) (lf 7822338316140471222316) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960214593576) (lf 76974940848136) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 86321931657363) (lf 1080953530968047640) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215908652483279650832) (lf 7896017195049270280216) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14430134419) (lf 105565330604086) (lf 14430134419) (lf 14430134419)) (node (lf 8657969261) (lf 118757322850326) (lf 8657969261) (lf 8657969261))) (node (node (lf 84122774184073) (lf 1080971124496269356) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558569) (lf 8265006121918684200988) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691760790363645214744) (lf 698139315498287116) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248821441) (lf 9445705834526858215462) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 7969885260326791331908) (lf 548869)) (node (lf 119309428007063) (lf 819750800632234030) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339638497305) (lf 109961632350236) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509721) (lf 828747552983023628) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 14362001475) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 8264916056523206393896) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 17181139072) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 3260777) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 7822230214356251344912) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 116559775957036) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110461640) (lf 101164197019656) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117110136283283) (lf 711654507528044572) (lf 117110136283283) (lf 117110136283283)) (node (lf 92487031301390908245950482) (lf 8855256894083166552088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 8855355989767643299894) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194345) (lf 91270471270436) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1597579) (lf 3195149) (lf 1597579) (lf 1597579)) (node (lf 1269907) (lf 11677491246) (lf 1269907) (lf 1269907)) (node (lf 864792845495894168) (lf 7379454321087469649950) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810643) (lf 882790748645785614) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325701) (lf 3506497) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875314855) (lf 7084234350616960499728) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 8855256902879259574312) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 972868789379727398) (lf 7852564549) (lf 7852564549))) (node (node (lf 96216999387271) (lf 3162487) (lf 96216999387271) (lf 96216999387271)) (node (lf 95119165653132) (lf 7822338300747308433424) (lf 95119165653132) (lf 95119165653132)) (node (lf 13758980293) (lf 8855256906177794457646) (lf 13758980293) (lf 13758980293)) (node (lf 110016382146554406048989228) (lf 7305793433487435923464) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957885309060) (lf 774708756708950046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 117657945423896) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 8855446067257749012544) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675403390463148084) (lf 107764488110136) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 900825483422752832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 7084360459103108497438) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1062934734143586324) (lf 14832804045) (lf 14832804045))) (node (node (lf 11476770955) (lf 3440973) (lf 11476770955) (lf 11476770955)) (node (lf 2751782921) (lf 6420178585559972954128) (lf 2751782921) (lf 2751782921)) (node (lf 118210990497927) (lf 7084333445201925619756) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 1044942876092203076) (lf 7986815079) (lf 7986815079))) (node (node (lf 1140957193) (lf 878294295977984016) (lf 1140957193) (lf 1140957193)) (node (lf 131403384938639) (lf 85772107743256) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681671) (lf 116559910174766) (lf 16040681671) (lf 16040681671)) (node (lf 8855504637150434525356) (lf 91268860657676) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782161559) (lf 864783498371137576) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633159703) (lf 8855193845887406506012) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 123159530176596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 127556637229126) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 2617368583) (lf 2617368583)) (node (lf 29140078338053) (lf 13422362691) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292335) (lf 105563719991326) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652184) (lf 11141341222) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92919941079177) (lf 6641602564839673528336) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512069) (lf 100067101294636) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 1108004265991782488) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944596496403) (lf 10939924496) (lf 15944596496403) (lf 15944596496403)) (node (lf 7583686673) (lf 7527046284777389129752) (lf 7583686673) (lf 7583686673)) (node (lf 16174915729) (lf 112162266251316) (lf 16174915729) (lf 16174915729)) (node (lf 16040943791) (lf 108861583835156) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759301653) (lf 810742495423397932) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 95667980976156) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 882790748243132424) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17181884654) (lf 140753998184566) (lf 17181884654) (lf 17181884654))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260675) (lf 9445705851019532632132) (lf 77978150488493595035746308)) (node (lf 119309428007049) (lf 900827139535339566) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719541) (lf 112160655638556) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638600) (lf 1044920335097200652) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 79791760533807327459983364) (lf 3424567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 15033720928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 7084333443002902364200) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 882795697320525860) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 3195245) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15772016811) (lf 7084369458605781860368) (lf 15772016811) (lf 15772016811)) (node (lf 8560262138234951729288) (lf 123156845821996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110232232) (lf 127552476479496) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 99516071190661) (lf 878296495806578716) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 7896071238244798824472) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 131953610063926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952553) (lf 118758262374436) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1089541) (lf 3211535) (lf 1089541) (lf 1089541)) (node (lf 10478164980977407000588) (lf 1008905283517022260) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499739) (lf 6641602572536254922782) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 1062934733740933134) (lf 1728667) (lf 1728667))) (node (node (lf 110511187435657) (lf 3195205) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875298439) (lf 83572547584016) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 7896107275837910876200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1098969578946330662) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 3309943) (lf 96217938911371) (lf 96217938911371)) (node (lf 129753983254668) (lf 8855401004873196158992) (lf 129753983254668) (lf 129753983254668)) (node (lf 13758931085) (lf 7822284274044454305838) (lf 13758931085) (lf 13758931085)) (node (lf 15906726093) (lf 7969885227341442498568) (lf 15906726093) (lf 15906726093))) (node (node (lf 47832447000599) (lf 864780749256523806) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025301) (lf 6346391615862070296604) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 112163608428616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662517) (lf 129754720993336) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 11074117765) (lf 11074117765)) (node (lf 104464276209814) (lf 954868679756505152) (lf 104464276209814) (lf 104464276209814)) (node (lf 4094009373) (lf 98966650126366) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1153002877057458196) (lf 14832738461) (lf 14832738461))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57727112241161) (lf 7379409277394614468624) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 7895990184446622285868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1107993270875504708) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956873) (lf 878297594512916496) (lf 9731956873) (lf 9731956873)) (node (lf 1071961176664260750) (lf 7526983234382605828120) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1679561) (lf 123156980039726) (lf 1679561) (lf 1679561)) (node (lf 1648378493627318318) (lf 140746884644876) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 100615985488007) (lf 918841537642201128) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957927) (lf 6715389547731715719196) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 131955757547606) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007731) (lf 129756868477016) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 4765048839) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 1008918473160097859) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 8855355976573503766558) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 13153894427) (lf 876647) (lf 876647))) (node (node (lf 95118293049483) (lf 3539291) (lf 95118293049483) (lf 95118293049483)) (node (lf 128104447402121) (lf 7527046280379342618640) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564270279) (lf 8265006130714777223212) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 1099005862830047336) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 878294296514854936) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362444817) (lf 7084333434206809341976) (lf 4362444817) (lf 4362444817)) (node (lf 1080987069563076752) (lf 123157382692916) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1958063) (lf 135249863294996) (lf 1958063) (lf 1958063))) (node (node (lf 48932092846103) (lf 900827139401121836) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076626847213796245654) (lf 8855247889082935050268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 1044920334828765192) (lf 48934106603545) (lf 48934106603545)) (node (lf 16510730430) (lf 8560118002699601379364) (lf 16510730430) (lf 16510730430))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 9445777909713082318918) (lf 1335429)) (node (lf 7969822186296669536392) (lf 918841538044854318) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 116558702215196) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627771322520) (lf 1107970729880502284) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 79791760605869320014209028) (lf 3359035) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88859811120685952419553314) (lf 16107044931) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734412161093) (lf 8855220874082240544808) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1062939682415673380) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603750411) (lf 3162479) (lf 25840603750411) (lf 25840603750411)) (node (lf 3020201997) (lf 7379562399781945344016) (lf 3020201997) (lf 3020201997)) (node (lf 1925323) (lf 7822230230848925761582) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 6789140484234552836104) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670533) (lf 864776894858919964) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638579221) (lf 7822320290746845429784) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530389) (lf 7896125303430559924288) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 135250937036836) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 4630585349) (lf 4630585349)) (node (lf 86321998758028) (lf 13087703092) (lf 86321998758028) (lf 86321998758028)) (node (lf 94905178124558540946620442) (lf 8264916051025648255006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 10403086356) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 6420169578360718196752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504451858498) (lf 8855355982071061905448) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676933) (lf 1044936279022436408) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480967) (lf 3219847) (lf 10671480967) (lf 10671480967)) (node (lf 3154436111) (lf 5829873772398985314328) (lf 3154436111) (lf 3154436111)) (node (lf 130305886822541) (lf 105564793733166) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 8707836055084459556872) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84023517438318590189256710) (lf 1008893184392585246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098979476296319124) (lf 7526983236581629083676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834291348) (lf 131954818023496) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1103514964915290292) (lf 140749837434936) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 1080969474624847936) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 8855256897381701435422) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 747682760361295894) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932939) (lf 3408215) (lf 42333143932939) (lf 42333143932939)) (node (lf 31338833158153) (lf 6420223621556246741008) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 7084360466799689891884) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1044943975603830854) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422740499) (lf 900809545336029200) (lf 3422740499) (lf 3422740499)) (node (lf 4362461229) (lf 7379454317788934766616) (lf 4362461229) (lf 4362461229)) (node (lf 1843401) (lf 7527136372163099492404) (lf 1843401) (lf 1843401)) (node (lf 16175194343) (lf 118756785979406) (lf 16175194343) (lf 16175194343))) (node (node (lf 6715326495144419672198) (lf 1080971124227833896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 7895981168451274506268) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 698136016694919176) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753864851676) (lf 130857453863016) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 13355786375) (lf 3326247) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 963886881576763476) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806492703664705601592) (lf 117658348077086) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942147) (lf 13288562758) (lf 942147) (lf 942147))) (node (node (lf 95117487743109) (lf 3440993) (lf 95117487743109) (lf 95117487743109)) (node (lf 128105521160329) (lf 7084333429808762830864) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 7896107278036934131756) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807456308923179341512744) (lf 1099009161364930670) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46732801187861) (lf 918823944382414872) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583834153) (lf 6715425574329711493144) (lf 7583834153) (lf 7583834153)) (node (lf 16309199059) (lf 7822284278442500816950) (lf 16309199059) (lf 16309199059)) (node (lf 7584211049) (lf 91269531746326) (lf 7584211049) (lf 7584211049))) (node (node (lf 48932092846089) (lf 954857684640038947) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558581) (lf 7527136358968959959068) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 1107970729612066824) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105569) (lf 7969822193439333613606) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 1335431) (lf 1335431)) (node (lf 237595) (lf 1080959575597277230) (lf 237595) (lf 237595)) (node (lf 101716973658265) (lf 131951865233436) (lf 101716973658265) (lf 101716973658265)) (node (lf 778323) (lf 10403037198) (lf 778323) (lf 778323))) (node (node (lf 92919001325703) (lf 3350935) (lf 92919001325703) (lf 92919001325703)) (node (lf 100617059377319) (lf 6346364587667236257808) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 8855247895680004816936) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 1153011674963247140) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365067) (lf 3342703) (lf 87420906365067) (lf 87420906365067)) (node (lf 95119232770189) (lf 8855301925681393827856) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 7084369475098456277038) (lf 59928551661581) (lf 59928551661581)) (node (lf 1071986469458493610) (lf 7969741112153366380552) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822122132367603810436) (lf 10940022812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 112160387203096) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237781) (lf 116561118134336) (lf 121510599237781) (lf 121510599237781)) (node (lf 16309182643) (lf 127554489745446) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483200005) (lf 3211543) (lf 2483200005) (lf 2483200005)) (node (lf 990878240020267148) (lf 1080963973643681827) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 6715398556030482104350) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 882790749048438804) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379454317793767399556) (lf 3260743) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31338833174565) (lf 7822122127965194256400) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 123156577386536) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 891820486613844036) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 684626312694005776) (lf 1187857) (lf 1187857)) (node (lf 131403384971431) (lf 7084252369413516525592) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663119) (lf 8855355985369596788782) (lf 1663119) (lf 1663119)) (node (lf 15906676941) (lf 78074720927756) (lf 15906676941) (lf 15906676941))) (node (node (lf 100615985504407) (lf 774711505823563816) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772796951) (lf 6346436651858344083484) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254295) (lf 8855401037858544992332) (lf 65426915254295) (lf 65426915254295)) (node (lf 1684411688424226870) (lf 134153572876356) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 1543577607) (lf 1543577607)) (node (lf 1400995) (lf 13087801408) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 7822284265248361283614) (lf 12953575607) (lf 12953575607)) (node (lf 12987084341976450695256) (lf 1044920335768289302) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 24740957888517) (lf 3211609) (lf 24740957888517) (lf 24740957888517)) (node (lf 7046897705) (lf 8264898028930557345808) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745221) (lf 98967589650476) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 1107994370387132486) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 1008885487811190800) (lf 12013723795) (lf 12013723795)) (node (lf 3154452497) (lf 92369177608216) (lf 3154452497) (lf 3154452497)) (node (lf 1843345) (lf 7896107282434980642868) (lf 1843345) (lf 1843345)) (node (lf 16175194287) (lf 9445705821332718682126) (lf 16175194287) (lf 16175194287))) (node (node (lf 7896026205551489900678) (lf 783720904101576748) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968418983) (lf 7084333436405832597532) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108004270019068102) (lf 9127813128) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16376496348) (lf 140753327095916) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 14228414548) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 7084324435803647606824) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 15838961772) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3162467) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279962468488) (lf 8264925050528321617936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13490495625) (lf 7896125292435443646508) (lf 13490495625) (lf 13490495625)) (node (lf 132506789404841) (lf 7969624018563054534664) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516071190675) (lf 1080971123154092056) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124825265393434640) (lf 8855247886883911794712) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8929188018558074372242) (lf 8855337975369133785142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8657969257) (lf 130851950936086) (lf 8657969257) (lf 8657969257))) (node (node (lf 101715094462613) (lf 11543085091) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558553) (lf 8855301932278463594524) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210438467608) (lf 698140415009931276) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248952513) (lf 7969876246530466807864) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 8560181070686570725444) (lf 90119)) (node (lf 101715094446217) (lf 864786796906020910) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953443865) (lf 7822338307344378200092) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441666201) (lf 882790748511567884) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 22541666230281) (lf 3506485) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113757855906) (lf 14362894422) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 8855211866882985787432) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 17180917883) (lf 1892547) (lf 1892547))) (node (node (lf 7526974222789667537028) (lf 3309929) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611234443) (lf 8264952072126085890064) (lf 11611234443) (lf 11611234443)) (node (lf 14564270217) (lf 8855401020266358947884) (lf 14564270217) (lf 14564270217)) (node (lf 1080992019110461608) (lf 107761266884616) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 86321931657349) (lf 756694358065217564) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 100065759117336) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 112162400469046) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 101166076067876) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 1269899) (lf 13087653934) (lf 1269899) (lf 1269899)) (node (lf 864792845361676440) (lf 7822176178857304195102) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810635) (lf 891797947900542990) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370117) (lf 3522881) (lf 110511187370117) (lf 110511187370117)) (node (lf 127004935774343) (lf 7379382255796850196496) (lf 127004935774343) (lf 127004935774343)) (node (lf 125907840311429) (lf 7379562412976084877352) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 1044926383417786406) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938927759) (lf 3211639) (lf 96217938927759) (lf 96217938927759)) (node (lf 129753983303844) (lf 112159850332176) (lf 129753983303844) (lf 129753983303844)) (node (lf 13758980237) (lf 100067235512366) (lf 13758980237) (lf 13758980237)) (node (lf 13429720636300764741676) (lf 7969876220142187741192) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 783715955963707422) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 123155503644696) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 123158187999296) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 108863999754296) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 11074084997) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 900827140743299136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7527082316872943042590) (lf 4362575917) (lf 4362575917)) (node (lf 1810645) (lf 1071941933398343700) (lf 1810645) (lf 1810645))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 7046766631) (lf 6641539514444890226704) (lf 7046766631) (lf 7046766631)) (node (lf 15503909063) (lf 7379481350381815316524) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 1062957274601717828) (lf 7047274567) (lf 7047274567))) (node (node (lf 1224988445433233416) (lf 774708755769425936) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 855780147877691534) (lf 6346391613663047041048) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13624729743) (lf 8855401021365870575662) (lf 13624729743) (lf 13624729743)) (node (lf 1648379043718709350) (lf 101164465455116) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 100615985488019) (lf 878307491728326696) (lf 100615985488019) (lf 100615985488019)) (node (lf 93694038668630720082395158) (lf 92369446043676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 131955623329876) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 135253218738246) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 4764852231) (lf 4764852231)) (node (lf 55528894341157) (lf 13423370312) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292319) (lf 109961766567966) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 11141079078) (lf 843877) (lf 843877))) (node (node (lf 86321394720907) (lf 3440987) (lf 86321394720907) (lf 86321394720907)) (node (lf 128104447402149) (lf 6715389541134645952528) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 7527136367765052981292) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 1153040260453589080) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 9664225296) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362444841) (lf 7895981166252251250712) (lf 4362444841) (lf 4362444841)) (node (lf 15101141137) (lf 7896161325630509187124) (lf 15101141137) (lf 15101141137)) (node (lf 1958119) (lf 118757188632596) (lf 1958119) (lf 1958119))) (node (node (lf 48929945346069) (lf 864785697394393132) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 7379508363183486566428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 891797947497889800) (lf 1777753) (lf 1777753)) (node (lf 140753999085758) (lf 6789149506826970382372) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 9445777908613570691140) (lf 1106053)) (node (lf 828746454143238280) (lf 918829986595848227) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974313) (lf 7896161312436369653788) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905638552) (lf 1062934733606715404) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 79791760605864921497911300) (lf 3178809) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 15033172035) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 7379481348182792060968) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 891802896575283236) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980976582788) (lf 3244397) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8633859947400709554314) (lf 7527091316375616405520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 131952938975276) (lf 1679563) (lf 1679563)) (node (lf 1080992018976014504) (lf 135249057988616) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 117108257235077) (lf 783715955829489692) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308953267) (lf 8265006119719660945432) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 8855337980866691924032) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153054011731837160) (lf 127554355527716) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 872488965) (lf 3244303) (lf 872488965) (lf 872488965)) (node (lf 10478164998020038606868) (lf 1080962877555081268) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1007677) (lf 6715389548831227346974) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 1071941932995690510) (lf 1663131) (lf 1663131))) (node (node (lf 110512261177481) (lf 3227973) (lf 110512261177481) (lf 110512261177481)) (node (lf 6715398561535624495238) (lf 5829873768000938803216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670170696942895236) (lf 8265042157312772997160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1153012774474874918) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 3342711) (lf 10671480971) (lf 10671480971)) (node (lf 1433647) (lf 117657408552976) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 7896071250339426730030) (lf 15906611405) (lf 15906611405)) (node (lf 15906726061) (lf 8560181037701221892104) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650327059) (lf 918823944785068062) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322458773) (lf 6420178592157042720796) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 7896161336625625464904) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 130854232637496) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 13221601413) (lf 13221601413)) (node (lf 104464276209806) (lf 963875879145439267) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564735) (lf 7084369466302363254814) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 1153002877058244628) (lf 1810589) (lf 1810589))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 3825541157) (lf 7526983229984559317008) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 8264925065921484406828) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1153029267149291588) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731940489) (lf 819744752043212816) (lf 9731940489) (lf 9731940489)) (node (lf 1071961176664227982) (lf 86871619387416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843405) (lf 131953073193006) (lf 1843405) (lf 1843405)) (node (lf 16175194347) (lf 9445705820233207054348) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171532423) (lf 954870334661230632) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957911) (lf 7084324429206577840156) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 131956428636256) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248985325) (lf 130856380121176) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 13691543628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564831) (lf 112160789856286) (lf 1564831) (lf 1564831)) (node (lf 942183) (lf 13154607172) (lf 942183) (lf 942183))) (node (node (lf 112710479093899) (lf 3318163) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716168319113) (lf 7895981161854204739600) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012103) (lf 8855301941074556616748) (lf 15638012103) (lf 15638012103)) (node (lf 62129453998121) (lf 1108013062084804712) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801155093) (lf 774708756306296856) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583834157) (lf 7527055291976643887128) (lf 7583834157) (lf 7583834157)) (node (lf 1728595) (lf 131953475846196) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 140747421515796) (lf 1974385) (lf 1974385))) (node (node (lf 31337759285257) (lf 918828887084204067) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 7084369465202851627036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1062934733338279944) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105473) (lf 8707836070477622345764) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 8781713147352444665944) (lf 1597573)) (node (lf 972878684850667656) (lf 954858784151855150) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107875993) (lf 8855401011470265925660) (lf 101717107875993) (lf 101717107875993)) (node (lf 778333) (lf 1153006726154289164) (lf 778333) (lf 778333))) (node (node (lf 84122371432583) (lf 3391803) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 16107724912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 95668786282536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1071946881670430756) (lf 1876069) (lf 1876069))) (node (node (lf 81604190059559036492267526) (lf 3244399) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7315234853) (lf 7527136352371890192400) (lf 7315234853) (lf 7315234853)) (node (lf 1663115) (lf 8264952088618760306734) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 7969732104954111623176) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136348821) (lf 918823944650850332) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 109961363914776) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 8265060184905422045248) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 140748495257636) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 1409392645) (lf 1409392645)) (node (lf 990878240020267148) (lf 864791188308672547) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 8855211861385427648542) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 738675560972320788) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454313395251101828) (lf 3162439) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 6641530507245635469328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664485213765386246) (lf 112161460944936) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676901) (lf 1071957876786708536) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222791) (lf 3416479) (lf 11745222791) (lf 11745222791)) (node (lf 7449468967) (lf 6198808653873847435288) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 8855337970971087274030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 8781623031379431981064) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546404981246148614) (lf 1080953531370700830) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098977826827436180) (lf 7822131141761518780444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 7896161338824648720460) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 108864805060676) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7231862348606289805445) (lf 3408159) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 417827) (lf 1080971125838446656) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 100066161770526) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 882790749182656534) (lf 1843297) (lf 1843297))) (node (node (lf 24740957921293) (lf 3424599) (lf 24740957921293) (lf 24740957921293)) (node (lf 57728185999397) (lf 7084306408210998558736) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745223) (lf 7527082324569524437036) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1062958374113345606) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 900827137522073616) (lf 10134659219) (lf 10134659219)) (node (lf 3154485265) (lf 7527028270378879615000) (lf 3154485265) (lf 3154485265)) (node (lf 1974473) (lf 8265006135112823734324) (lf 1974473) (lf 1974473)) (node (lf 16175194343) (lf 135249460641806) (lf 16175194343) (lf 16175194343))) (node (node (lf 7895918115861830975622) (lf 11275624488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 8855211860285916020764) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 698139315229851656) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181868268) (lf 135255500439656) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 10134610055) (lf 3162411) (lf 10134610055) (lf 10134610055)) (node (lf 125905692598437) (lf 1008922875703066708) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744825) (lf 131951999451166) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 14496784472) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 828755251310133384) (lf 7379481334988652527632) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595147913) (lf 8855337969871575646252) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 1153052356893474926) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83417800140907063963435012) (lf 918817891968114712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583637521) (lf 7379508360984463310872) (lf 7583637521) (lf 7583637521)) (node (lf 14295916691) (lf 7896071254737473241142) (lf 14295916691) (lf 14295916691)) (node (lf 8657969263) (lf 101165136543766) (lf 8657969263) (lf 8657969263))) (node (node (lf 10330573028832560988180) (lf 954857684640227372) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772813353) (lf 7822284264148849655836) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332377) (lf 1153006725885853704) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105537) (lf 8560118003799113007142) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 1597575) (lf 1597575)) (node (lf 253979) (lf 1080971124630487086) (lf 253979) (lf 253979)) (node (lf 106115288604825) (lf 6346436652957855711262) (lf 106115288604825) (lf 106115288604825)) (node (lf 778315) (lf 738675560569667598) (lf 778315) (lf 778315))) (node (node (lf 110511187370119) (lf 3375425) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218610196615) (lf 6420151563962208682000) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840344261) (lf 98967321215016) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 828753601303609382) (lf 7047258149) (lf 7047258149))) (node (node (lf 96216999387275) (lf 3482023) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739125925) (lf 105562780467216) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601153092) (lf 7527091332868290822190) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 8560036922513145774088) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 10469531676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93089501971846011145191444) (lf 7896161310237346398232) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771141) (lf 8265105220901695832128) (lf 134704738771141) (lf 134704738771141)) (node (lf 1108019665060905138) (lf 134151559610406) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4630683653) (lf 3277079) (lf 4630683653) (lf 4630683653)) (node (lf 1302559) (lf 12215148598) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 7084333437505344225310) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 891797948303196180) (lf 6241755165) (lf 6241755165))) (node (node (lf 1138699) (lf 3293511) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 85771570872336) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430052551) (lf 131952670539816) (lf 14430052551) (lf 14430052551)) (node (lf 9003074085041038983332) (lf 972885277557686299) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9346855575561) (lf 878285499884830736) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971407) (lf 7379400274593406222360) (lf 131403384971407) (lf 131403384971407)) (node (lf 1958087) (lf 112161863598126) (lf 1958087) (lf 1958087)) (node (lf 15906676909) (lf 81373255860236) (lf 15906676909) (lf 15906676909))) (node (node (lf 118208171548823) (lf 878296496611885096) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 7084306414808068325404) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 117661435084876) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 135253084520516) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 918844280247222339) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 7896071241543333707806) (lf 12953575599) (lf 12953575599)) (node (lf 1585337444088922204) (lf 1071941933532561430) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 42333143932933) (lf 3277145) (lf 42333143932933) (lf 42333143932933)) (node (lf 7046766601) (lf 8855193839290336739344) (lf 7046766601) (lf 7046766601)) (node (lf 48933166948361) (lf 7084369473998944649260) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 1153030366660919366) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 1080953530431176720) (lf 14161207443) (lf 14161207443)) (node (lf 7583686697) (lf 6641602569237720039448) (lf 7583686697) (lf 7583686697)) (node (lf 1974417) (lf 109963242962996) (lf 1974417) (lf 1974417)) (node (lf 16175194287) (lf 90169885884436) (lf 16175194287) (lf 16175194287))) (node (node (lf 7896026205551422750854) (lf 783720897659125804) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 7527055294175667142684) (lf 135801968418967) (lf 135801968418967)) (node (lf 972895731106496662) (lf 738675560167014408) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249001711) (lf 135255903092846) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13355901063) (lf 3309873) (lf 13355901063) (lf 13355901063)) (node (lf 125906229502117) (lf 14227767363) (lf 125906229502117) (lf 125906229502117)) (node (lf 17181450430) (lf 7379472340983537303592) (lf 17181450430) (lf 17181450430)) (node (lf 1876163) (lf 15973179502) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3178857) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936279962452104) (lf 8855220860888101011472) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906181) (lf 8855355984270085161004) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388457) (lf 78074452492296) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108257235091) (lf 10939990040) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124835161132302352) (lf 98966247473176) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1744981) (lf 109963377180726) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 135249997512726) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119307280507029) (lf 11544059948) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772715033) (lf 105563585773596) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622509781) (lf 10403020812) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248821441) (lf 7969885253729721565240) (lf 17248821441) (lf 17248821441)))))))
set_option maxRecDepth 524288 in
private def p34469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5414c50bd8dba42f28d6c47306fd46ae27f84aea22b09540f483bf222a024a8d4c335052d469e41091a5913a230488f51a3809643528d0c4850da216e425d519f88de09328b4c9070ded24264848874a1b70efc1cd90db22d1463e8c78874a33b168c1d681a0a33723bc43951998b9a18c28cbc6f7232b43bc47f5193866e0a5a8c8c4830d4a160424c518f913a230425c50fb891a13ac87d518d8c06462e2b985e0a3131e4c35c8694a30f160c24c5185890601ac26985bf22fa45fc0db51838c2a12fc30750fd8d72167c87e5033891640ca8c0c3c522d1242644e89090de545fe41f88bca2fb1b442df84baa2f7454c0309179920e45de048881f91de207a1f7c20300e202e21f6c3ed086e0fba8bac043029244e28b9c6ad0e15437e12990dea2d309548b4517183b607640098129016945be437882f925220ba8b6c5d1099945ae009800f03a945a63648069053120fe48c883ea2cf0bd428580baa2cb09e40cc83b8a2c712fc2ee50638102418a8b0c18b0c9216ba8afc75b0fc941ae236906aa2bb13ec3578704a2b711a43f441dd83ba3d840f88fa883bb07bc0fa8f6683b3077400d81d8a2b345648ad8f8f05aa3eaa8adc2d905c23e1a8accf0d1e0a0b5c780515796fe101c6ac515582ae066a11dc0ef0475454e36386f6a2a31af4146514f8b3218c28a6c0c30209452e097802aa29311941f351478d2600aa8a2c15703ad450e44e8908a2831b2403686f7100b201447f426d84a600e418d826ca27f055c0d0513d832e0ed289dc0c3027544e60618108a26f1e4c3da50438446410c3185131830644c289ac25b056f1b9c15b513388be41ba446c931111944c63249020a25f0c9c1968307020d093e235824ea25b030c083512b844e088408351298aea1e7a490c9351241449e12e83070055440e0309102a24b0f0414c512388be11e2890c817100b201445b84b8a23f1b5425cc48509714476242806d0975248e48c8922a2370e1c221511988820c9288bc25b0dc61a5288ac299222723f440b511185d21b8c03982b2a21f023c430c861221b24d440c510b920621f6494887ca2131bd4883c297220b23f447f4879926621e2881c4850972023c880c8b71266205a87fc305068d233e49888cea1fb122c28090fb809212ba87cc6950f3218c287bc4ff0e0943d636b8706a1e7112423a44978906125a25ac485096943c642f90ef926622da876d0ed1f3a0aec7c750ed85a60b1c7c250eb84a609b2874c0710169439e36b8704a1cb096c3718695003e0ad2871c82710c543863ca8630a1bf0e5c34f803d04dd437634e84dd0ded436e205886b1266223a86cc305019204ea86bc7b30fb143560ab819c84a306fc128410f88de1faa085c10b0022043a81ac4672069434e3e487e8a1a3087c22c81a90489433e3d787ab0d29433647b88f911490936111824ca19718d42fa8658a193118c3f550c78b8a43164088858a187192c3ed50c18a2a1d843f584390e3906963ec87db0f261acc34a419f833e004c0d240bd84b2011c35d83ab05de0a2a05dc0bd001e02ea404c0530955201e0068809100d149e0638527021121164988844a17f11b43f650bd84b60f5417582b4a1771dd436186f8a1731a7c1365087891a421a85bc4690fcd42d62d1860ea167173c26650b18b2e169431850af871e110a856c38707d142ae02981a09123422c44850a9926623fa853d023181a036c5ec50a582ae076a449c9191125428e2948630a137122c84d50a18916096402a802aa13f15cc318509d8d0e19e484dc4b10a9a12ba84cc57f0bf5425e3228630a12b423c37b4837926a20da48ac9331229424e29c85d70c6142467178630a11f422c480508d8d7a015425648b391de22ca845c93510c142263c987caa10f174427684cc90d301441d781a0901f203c43440cd844e033246fc91911bd421613a802aa0eb150429f834c902b217432f881511f5215683a8854a1071adc3a25081856e1b8c37387eca0ff1b9c15a507d84b60ada83dc15703a941e6321823aa0ef04e41a65075927223c2839c195030600aa0c7c17f031e00aa838c275064941be182834c8473192411c506d8c8a16b2127c2230272093a82fc22120bd41ae3b687eaa0d3096c37482b6915f22bc413c929104d419e110823a9073246441c490f9252243a832c9351159418e37482b4a0c323c4469c93911a5235e42588f29023204446b50578442415a82fc64d0475417645988ef10cd416e325853690a319344285059910a24c442650578c9e08ea82ac8ad126a2402387c30506911c3638686790e1d414e0cc84a50b69414620d8478a09f10f41a8504d81fe08ea825c25d04be110a824c3050651411e3a187dc90ef2284425c93710950c0e4028877060541161398324a087057c1264957891e1244318495592ae255401550418ae2171281fc10104fa0caa81ec3a3207140ee1c39039860a110a81bc189204140d611181bd049940ce35c84aea063217c47ec93310d5229e40a88a68cef201447e8676a05f055c015502d8446093a815c5730b5d40a644f902792722152812c41908f1214611081030475204e4098850a047408c68080d915e5408e06b80e1164d08e6110818b047140861108238a03f087431c8449045d198e10f865308aa0912330c0b10431185e33186170cc1407638e84410c61) (ReplayFast.packedGroup 6 0x47b634e86f4a3bb019c8e451c7a38e447a8edc6b5095946260ab9188a3ab039c01551c9a23e1b5419a91c690032004240516f823245bc14b51c7918221d414b51a98dc60aca8cec46f205946260eb81db08ce40b28bec6e9099945ee36d84cca2e3079c8ee415f92ae057a470c1e711c1445627591c68237019408d510980ee45c287bc4db22f542e61649114a1531b2485450818d32476a829c6c9242d413612d90809273122c91e49378416467249ac4d7241924ce02d921492631dcc8ea492b80be46a248fc48b2311246603691c891f312148be48f780da47b2477c253217123b635790f691d71914829422f843a08ba120c21f0481091e10f824691d31934826426b84a609aa138c25304e109a6129826884df094c1374231843a08c2115c21d045508b610e822c8937120c24d4245843e0912121c21f04850a4e12a82928977121425d429784aa0a5a14ac255052912f624284bc91531374884485d91522172429c8a910a5211e4548846913323e444c489d91f223da410c89d104122fe47788be908323bc420482991de20a2463c91f118d20ce48f8832910b24c44424897926e225a406c9371019230e49b88c2913724e444d488992722222473c91912550e1649a8384904b24d441248039266200a311c8ed0c452396473862291c723a4311489b91c6188a44cc8eb0c45225e4728622886b226c21a4881913210d2406c89708690e164408384801b2034006480b90160032401c803001908de1108236a383019c8e05167841a459a8d7c06d235d454612c9150a223096c888426d8d4609b288fc06d223d09461118250a1bf0b5c86f480989162022843c07f210d41e6110907882c308940b0430f84ba0c3a159c25b05650ac612d82b0846b088411a423d844208f2146c25905190a2e12c828a850f0964143428984b20a22157c25b055d12ae24584aa8963122c25844cd891a13321c8c25f072115f6248857c850b0964142424b8446092a124c223049112b624584ac8953122c25443e580fa0f92418c6e5106142f603e90bca1a711a48695069810241a2846c48b2119411e3259046a47b14b4256523b887a10e41f45239823a00aa8ddc4dd23750a66364825520fe0a6291bc5170c61471e024848d0d7243ec25685a58b4a165c903518789ba461a884c03f230d42a6163910890d71b1c43590a922a540ee35a91c68687119481d42b585d201cc12d91110dc60cf41a182b4a46b0e4c0d051ff80e60ba48db4875913a21d28edc2dd23fd22de16591da90d70954242886b116e0a6425d83bb0b6e076a15ac2b5079b0f34221510784aa42ec19b9106a42f0b1c90b510984aa0cdc3ba9108a467441437a52318d8e20128ddc03f21ba41548c350db8596436a421d1bb108541fe88286f687cb096c1f2907ea32b465437a522f8c561792916c25b07ae1b9c158423b8c9a08ea8dbc25b236d48ae47988cd926e2332914c39302f1461e241869d230d4866242921882bf4384318815f0af9489e0ad8630a29f169c8a7449989061262912c69b0ded488e12a8298a3b7095436491daa44304fc04742b780fa096c1f282b6a43f1b1c25c506384b6418a90ec03103e2024290dc131005548662dd84baa42f1df437c519384aa464a831c3d520c5485636491a8a427031c31852118d3a1b0c3ba86f4a41f0514047520d8d36454a369c7930d721b4a8dbc6e7236d450e41091430de9482e8a18820a4131db485f51ff8ef21bd28b6c7bd012124a610391fe923b444c045491780fe45b22cac5950c6120c6246807f0bb6133214dc5f51741046e19a86d504aa12149048917123a24a444e88bb10de20c425e829b0366046a904c7130ee61d2a486c9351219481e2878630905724cc41552059252245a8eac3190d4214748ea520390f20df28fec6d500da095419b91fc86ff09541bf5201841247fe02280b8a3fb1c4c14b91fb8e9621d444e891ca3571abc2d091aa912b24e444a8434a3f3118c8fbc7f908fd47d60a981e70b0600fc0bc51a984aa0b148d451f38e261c8a8f8c103033947be35587150efe1d1225bc485096d47b61df91aea3d7082402280b491b722dc49988db0bf5469603691a5235d47a612d90628b6b07ec05c45b18b6218942da519b80da466a8d2d1a510e923860a98583036e17ec421889d11c11e0e3c190f4895f122c25751e78972479608c882f117508de3248236a3c71ab48f0c6d90e0d477e3838695061a1d4c1a6437f852e0dfc43cc87910d5463e36a806d231d449636e82ed0a0644928eec03f0b06054c24c81b7115620ee499883aa3b70efc14c51d98c5617728e3c48b009e471a8ebc3a50885466e8d0919b0129469e8d38090812b095404a51d58e261c928e9c3ad033d47463cd8442a39f054c0db516d8db61234279916ca39b15dc31851cb8d0e1a2401551c9890a0f148be91af2337466c45f51c78a6a12b28e2c5d50c6142ce24686d909e642ca8e1c6cd0e95470636684b8a37f018425c51bd8f2e110a1f1c3dd07c6110a8ddc89d125d46e612d82b4924b24cc49251258d5e1c2a369c5a9075a1ed204ac6d32249024e38a87448003024c0008094a36f0f5c15a51b5890600d424c50a583fa42928d5c48b235546ce36a9102a21b212c42b48ad861a110a3ded10d11591eee3de866f0f7546c601a9190a357014c8d551af84aa)) (q (ReplayFast.packedGroup 6 0x4f862878536a7bf1e0404953dd853a0d2a9edc5710bda16329ecc64f0fb54f5e3279020a7ab193c81b53d3882e4f4615182f6a79f13242a5434f8eda0d2e1a7843906954f3638f87daa7970a741f653c98eba4f0a9dbc7c9276d35fe6af83f51afd4f1e0c585aca78b070c10b53c388da1faa9e0c643206d4efe82b853321854ef637382b082c315ec0b053bb883611f29dcc079055d4ede0e283eaa76b118c3fb847ca767145c06653b1831208d29d7c45f20a14c8635993210e894eb60ad93ab8f3215f29d4c3d500fa41ea9d3c79b2675222e406888b078d4e9635d86b70fb9417e07c905e8243145c09053a3855245229d0c7c30f8e1cae39a872b0d294e7e2098478a71719043fa84690fb61fa43f5872f271503a607a80e8a73b0c14095876d08da0d329cdc6dd0e0903a6074802a82430484066539984e60bda9cbc38707694e5635a84aea7271fd43325391911a21629c7c6b909594e3637182b0a7171b7c0d253898ebe0d229c3c57702c1234642988d0a70b1adc145538388c61fdc23f538184e64df49bfc7cf064d4df613983b2a6f715cc2ef537981ee415a9bbc43707694dd60c883b4a6e701e40155371813a0bfa9b7c7390fb54d661779358a6db43843da536b82d608ba9b4c3b726cf10f4193536588f24d8e21c83268ff7118c3fd847ea6c3187c291535f832e40829aec45f08fd164e2c98630a6b74d6c290441f883e12029adc8c7109d4d6602380b8a6af1aec143535581ee419a9a9c05323b54d4622e840d08f14d3e14e8346a69b1ac4143485b88ba105423e48339066216a880c05f09b21b54048910109754d2e35492aea6830b3c9a05349808e0a22920c4f724814d1e966839911214d1602d814301154d0e0f792ad10c200029a0c041259a41748c842338096068c11082330c6140be03b902ea67f1b5414b533da55e0514887533b82b20e4299cd2f708854cde03c9268a66b00cc0a2910f26054cce0fa9331828a0002997c6d70d624cb63c28708a2db00d40fa916d23214cae018921d0f7a461a352c5870d494ca635e84f9127146a603c91a8a64f1b2437b53258d924372991c04b0346412c8ea53218d161ed298fc81711fa24ca98ec03109be4a3a98dc39704d149fe27c927ea5d31af497453198f0a457298bc2d10d4e0e74045886104dd4b5e02892d6a46b1aa491a53158d5a0bac87a531385ce0a2a988c4cf0e094c3e3cb8390a61b1af402a8acca61701f41ea91b8a613014435d83af05154c1e02784aaa60b050c88153038d3e4aba980c6bd00aa12c297fc80d114211d297ec6c709b600cc97dc69f25cd4be60179102a5ef1c6c18752f5806a0242979c68b0cf61ed2978c69f0d861dd494a92aea44300bc02d9220a5df055c1d481a0a5db0b8c83152eb8ba2139c8be52e980aa12ba973d143011d4b962e48630a2d3207c8b452e389ca24e2970c6af09f624e296fc0551641490e02992429273013c49c52dd806a440a96dc6a7255d2c861738b20a5b31abc95e45478a8e18c28c9c6cf23254b5e17886b125ab0ea414552d38d9e24aa966c39925994b463568704a59f1aa424b52cd8d4e09ba64cc39719311446288871ca5970e1c1f548919122102a964c58325114b1e367829690e320e443852c58d5e13fc38552c38d621c2a960c5050e1913ce36d84f30e154afe36e870aa57b13a425652bb8dd20aca95cc02f027e4ad602d92b4a56f133c38552b5a382440404652b380e602e2874c20321d146568ca84b8a563019495452af80720c5487552ad807e0e5c13743ef8a16011c17983eea55701a41df9222a55303040a0916ea54f233c47252a58d760a2a940d28112014a8e1c3846507d5442e1be910b0df14a8635884f70db61c2a815c19120554a7e0dd8160a53b0b1c19a8c8ea53701c410080b8a5330bcc023807316414a5e3588288a52b422c48086f4a5270104354928f072e4a4645a880f04dd4a3e2c18498a51b0b4c26e9288a5171dbc38252898d5243ac82e849896431b743588acda3720acc145834305112a9e5908aa703562b32943c6bd05114a1690c85bb11b54a0e0238284a12b437c34f9094a503422c1374ca187e60fb41df8ca0a4ff14b42b652518d92494291ac041093209bc2bf9234a4fb1b241668296a4f7017c166921ca38f1b540368337238d49e65978b310bd22caa934c34524731b8c83e514582ae48e48a251a9868a46a22cec02b038e04ea2cac59d0b294866035921886430c8438c9268a4ef117423d52758cba225c479527380ce470419c91e4a4e30e1c1d8526f8e221d2a894c38f225149b61868694a4d716a42585269818a0c3a933c46308fd4996230847e915f1a84060803b063203944578496a4c72ea42f88dcca4c31184816525f8dae1aac3bf8706a4bb11a4221525b8686109292cc84b203d22de03488b6a4af0eb42d5525591fe494e877911ea32f1b1c25c869d232d494634e86f6a49f1c5448f4c25830a0582352c6a509312d565aa8cad03563092926c69d2151492e19a82968df71bec08c524980921abc256516f866a45ba923c6d90e1549162338248a34b0efc8d24b2d85da01cc05b480b962206cc59646fb905e202a37cc6fb0cce1be2921c5a92065490603a917aa47f144c066523d9d1e18c290bd05523d948568f6869d007e24048328498a41b019419a86c9052d) (ReplayFast.packedGroup 6 0x8948508e071ba61a844c68e0305ce38343619420931b0cdc367805f23f60a5a381c441065218bc112843b0c52089c4c689fb04b209848509437005614dc24689f31bde0c64a148e111c0e3824701942706921dcc19b8e0d143e0bcc3818dd309aa28326f7c48d0c5218bc29b8441044210ec7078ef11d8e3b5c6f783491d520cdc50a80e1132137be366803b05720b941738def1dd2051426a8061011e1dd490591ec93e739f422083290c5218bc113822513f6428429b8259005609844c6843b28520d244f9943893f726342208329044a10ec113943d284a27ec1a4825b140600aa4fdd425044a089c11189e1287227cc7788e95066e0ce401c8ea91c5a096c09d802b027a1a1ca1682b31dd20ae4a1749f393c227cc28e89fb0c5e089411391c904b600ac246854a93f7089411382230276157c2ac89fb00561a044fc84ad287d27ee24589fb287f1dcc764543993c2089411382231c1e38443b983370672380c6fc825b027600ac2af89faa84b50e4a128e0ea87b263422083290c5e089421d8629044e14dc245802b04b60d2472291c913c250e4a1f8e0ea8730c5418c8e94a393472419c83351d55472631786290c5a388419b90909c8b089c11185530275263622083290c5e089421d8629044e26347228543068e50e4a1e8259214250dc0158537091a51047018df91c0e382403291c909a6135470682f31ba5510618c944113c150f621d8441065226342a183471c8a18bc1128629044e50fc18c943d13c200ac2458537288327cc28e8ea1066a3892a1fce031bf2380419a831713c150f621d8441065226342a183471c8a0c644f0943d287e154c2a8894706ca27e2a1fc2210632262c34089f30a3a03644a385590abe12b44fc87791d8950f618c89e10d121a043c289f906ca251ca1dc5590e0950e64c68225044e0ae4a1c831913c20d7ca1b9315287600ac3c289f8a8771e144fd5437844a089ca1b54398572380c15d82c71c024a5c70654378512096433f802aa86b115423a49f3844a089c4f889f3005550cea1982bb05a23782a19ce89058a377a98ad31505a60b1c74453159d260aec7534e4588820ca44c68225044e3aa4722802b04b23a5415d93151d8e14fc76b86d51c1e096474a8315137a08844c580390d0250cc4f884ad01b2133c4a39103015e37baa19ce0f04b23a5418a85530a86251c0a08e2ca62b3aa412c8e950576383c9a5885f11fa4c5429f8ed6a62b1b5403693149c8b1104194898d1d52383c245848d1d8e3b5c01d86d500da391474a83150d520aec875885f11fa4c5692585431c593916754848d1dae1b542458ec7007619fc144828d0572391477482f31bde051426a91029c8b0ae4754848d1dae01b436a848b1d8e134c7229315117e12e298ac06d0daa089c1118873241a0a5c716832f1de7053409d4e4589163b1c2468ed709a61bb415c8ea900da00ec6f782fd028a0ea41d5808f1c8a3bcc40c90650d49263631782250c52089c12d802b0916123433f8537262a383c7638ed70076263474a828905720b941738def1dd2051427094318d8e440a4c6c48b1d8e00ec33f86e304420c544f9898d01b250b47748785285e0ae416887090a1237baa17c48b1d8e1aa418a803b091a3b5c4df82ed1bde1354a17542d9292123476b848b1d8e134c16988ef13da26fc43380af103e37bc030808ea62b18a4317848b0a6e1234a1483170d4627cca168e071c12010498a8e0d0ef21b1c26982d3252b4a5447753158c5218bc2458537062e27cca168e070082123470486a30cfe1b8c3c289fb0ef6385c3ee93150f064b4470282b905da133c28290eb1ba6382c433806103ea45daa16c3170d4619fc246848b0dc618a401c851d1d7650b4762878513f61dec76787dd0f064b4415c82ed099e3794a17c061267950b618b848d09163aec35187790d8e0b4c477942ba116240437954298cfe1234245822128520c644f9898d0a3a03647468ebb12920a2417282e71bca3b1426d877913da15a44fd5429844a08847038e091c021a8414482b905c60b941738e051ba6383401a84e100c21de436386f51202241c832881f093202442bf81e103de06746fd54279c22383c34c84410652089421d82271c060d2419b89e1062e380412c90a10056381c2468e0900da134c85449e1844a089c4f089dd0055509618b8e00a847096c112822728460ae416f8dd3008e00ac33f8288a847089c11290a11c0e1b0c12d94210056123433f8e090512134c17291bf1ba5508611382252142381c016804700a2374c6fd84e1242a1bd42c389071c26207c35d941f03de38141718286a83f02449a280611bf250762a08e08a83706ac12150d78c8e435a8d0c5b911b64682986c6e901024c32143c3ab050d50660708230a82f17d459154158d6a1acc2d548a3911a228aa09c25d04b60d1a065c649019618c2a08c63926d5503e82b804b27ad50360e481cf0055502e2f185e50ae61852a04c5730c0216b2a03c30b0699501639987290d29500e3d687b10d29500623381d104994ffe34286790f694ff60df824aa7f706fc12653f988ce073412453f78c724f8c46b865ca7eb18e49f193f391ae197a9f8c8550c2d4fbe35c9243095e4fb607f823ca7d718ac2f053e9848e4f9e42a865ca78f180c9e353e58222152a917d22f0a954f8e22680d70461))) (q (q (ReplayFast.packedGroup 6 0x3a6c3c292c11d2217842de8d088f2346a436b8017044a089c85086b1222e1e447118eb10a3a4adc4574791887e18b48db8aee8d971c0c00a801708820ca4317843b0c5210fc316901d131a0d2443f82b90d960b4416f82db13f61e4474b8eeb11da3ada4fdc43f0c5a38047068e0511db1ac436e91b717a91e46314862f0e0618b480e8441087626341a4887f05721b2c16882df05b623b429b834d005a005400b8329028a1e444fd851d216527ee18c812b15d91e463c88ec50d4224c428e84d513df244445984968f231b3424283190e261b744fd8e8b1d621ac435089310a3a1a5448589ef0f2219da4fdc6dd087e18b485e91b713f61ac45eac69515df0a1c3cf49fb896618b42f28e8d1ca63a6c28e85bf19f923b600a8017087e18b402a8e9315de3a2a365c87f0572110421d898d069218a4317862d203a1c0c00a8017087e1b2c4fd849311da0b4c1678ded1bc62bbe36e86af236e1a543cf84fb22e527ee3658dd3131a39fc3b98713065e3794498890b122a470c8e746cb888210ec4c6834d02561c0c02394250c5218bc024853708820ca421d898d069221fc73f82210c5a1b2c4768e0705a60b3c7628eb123fe42f48b38ecd1cae3b042f085bd17aa33f406c8aee8d97110421d898d0e06011ca1286290c5e012429b80450ee61c4c43f8349065e00b4194862d0d963804498890b122a1d2c366907524791b2e3b982b90c5210fc31682d3059e1b2c28e8e0d1bf6381428486dd22e6459c70985af076e244e2c3839d19b11b2e350871304422f44392890b1222244c48a88b3101e1d2c24d82710d821b2c0ba91b91c760f5c725487f931a1c0c016887f13f623b418b86a321d6217c48a941d1be20124764541d865e110421d87130ee61d2c36691cf009241d475d51cf888210ec83a8de693f71104194832f08760d343178629092614dc4fd91cf0e261dcc8fd8dd31262242c83a89152386379a8fdc0471cc5473e6f880471d2d27ee350802d04420c5c875885f10c6219c48a890f1166473c7088df10a3a01145e88c8113f6126a8e7c7130ee61d2c49886cd28393ba6845887a91db23b402a80491bbd23b66f280471d1921fe220843b131a0d241a6832f0e0600b443f94251dd21a8c875885f10c6245443e91cf06fa1dbc3bc87731dd6384436e85411db2018499e84d909aa3b8c4768ec8a39f110421d832f028a384483a87130ee61d2c3668e0890ff110421d898d06920d341978703065218bc1128629044e428429b887f028a3844a1190750e261dcc70486cd00c21d2c25c891b917e246a43fc051044e0894850832f005a088c8e791fb0ee65084a11831906fa21ec43f890d103e24c40458e3d03c2078c0f78e571d62509e1ea916aa847381c26a941ca8431dcc11382252142023c40c881710364194877887d06fa0c647038dfb0d424c743528e0b1c26508c70682e70dba14148b951fb865e384476483190a3a32041738eeb0ef2138488551cf844e08948508061283a473c2a08ed8a39f1dcc18c837d10f6243449890b38a823aea774c02d0c5e18a431694251c023a5c0a2877306fa21ec43f890d103e24c474680531c6e3bcc774808a9de7089411181e103de078c7458e5313cb0f540ea498d931a27947314ef18ca64fa2774c0610a8248f276bc1ef03ea07a471b8e911ca6014c48b8e8d09aa3a3a716d20b011d2796716898d13ca0ae4a1982d105a60acc36e8dec93cb27944c68e7f0e2650943b986a304da3b1e431890f0e452796716844106521c0c4c68e7f0ee65094314862f0c5a40740168e011ba61a8c16890eb10be23f476389e51c06017c8c949e58e261dcc70086a3005a0b44875908b1202219c40f885f1076094c00a8017087e3b5c70686dd05d641f470289e51c0e120c77486770f221a5435686ff1c260ecc1cc8cda9dd31b2c3668e151c1242cc2a08e0b1bf207d49a249e59c0a38041298015002e10fc02986af1bf60ec434a83970f22279433b86cb0f86385276bc6c30dea133c27084db09c6381c7048e0b00a64bac8be90691bf637f42db83bb00ba078c8e74ec788820ca4113822318f2321c19c8df90abe04ea716ce2d1bfd3a5611382231de538b6314862f0e06012429b84410652263473f8773284a089c1118e2d1d2a09b4431890f10fa24c47548ef31c493aa619c814106f93a56024822704463a3428e8cc919020ce4051813b1c3d38b602487731d2a3a3428e8e2c9d2b0ae402482d305763a5428e8ec513e63a8274ac7731c5b33247168cfe96cb147464049fb814a391c0b68b64931b263473f49f38dba0aca4c6c6290c5e089c11290a10a6e1c0c023844106521c4c3b989f313f6381c6e986a1131a380c15986c10dba383416f9420931b0b144c649fb8ee60c644fd851d199233fc6408e2d86ba157c57649fb86321dcc6f2814513f63a8415986e90dba3aec76284db05be31fc643856915a527ee19b82c518f127ce3b98051008e089c11290a1005a0ae413c89f3063227ec6f28e3d028a38b475083370d9e017c1be8879052d38b615c8227044a428417182e71d623b140f786c31c1e420490593309c1f10ec21f84cf09b6138c75d8ec120d245f437490871bdf173c1f549fb8632088428e86a1126233245e88cd712220cdc4598497093605d471c8dd705ce138472149f385721dcc3898047044e) (ReplayFast.packedGroup 6 0x1dbc16f91e71d923b6436391d2a3cf00bc113822521421dbc16f86c323a6440c75d51d3805e47b4483881f011e018473951c39bb60b7c0038e77012a1e042af91558a8213b4220843b087e0d348858ad915ee4724374907d22fa421c2e783eb05c6104c1928b1506aa2baa885c143028a37e2831c06d21513b7e060814124e53abe03391e6875f0b4c9814007844a089c1d780071ba637948508ddf05a64c0c978908b1be2240411382252142377c169869f22a63b7a003c0071cdd3ab629f8eba8de3179c0f081f503e23ac471e805123bd001e16f809508820894110822721420c940038e010d3e00cc3788901120e422c40f826f283e0e4c0f081eb03e237f46fd8e6180a64552378c227044a4284700869f2176454c708853f1c11001e35a8007028a089c11290a10d6a0b7c378881f120e42ec74b89e58a564f7a378c02f044a088c998808f03c207d40f5805f1d16394c4f28e88800f051401782df062a4c0c99a92f110c6219c845800700c2209c40f890101ca1be428c876f0e8a418c38a8ed8875f0ebc04a43d780c212ea1d7c6f105be0ebc40c881f20ca241c37c8eaf21b90ebe37882df075e1a7473090651202484486e91c322a61b2475690631c123b6476e8ea324420f5c99b8e26a0c714fc2a08e11244238ba756ceb70a7e3aca730c2df006a1a7424988a9093246442bf8e6922160514998808f03c2398402f82211d5a474c71c4e61a21605140478061266207ac0f08225044e096c83182e31cc238fc02b92b69cc308841118e60a21708846fd8e13075a067c0f081fd012201746fe50638442088c0a29331011e07840f5806120c639869d4819f075a3982831ce3f20c638ca77cc225044201440ce46f1875e1a746e98de300763be415c82d3058e377c6f086f1115246446eb93091be51bc68db8df50d8a22ac83290ef12021bc43ba8df10dc64c2c6ec92191dbd3be677c86c10d861b143648df11bea37841eb91b720fa4cdc171832f1baa377c0a083152606442c43388b31d5d3be601d869d044a088437b91bb1202375c832908b093246449a5857f1be6377c1d6805103450ebe34e822504420b7477c86f72376240448390652116207c8ff8dd31bae00ec9a584992322377c2bf8df300a20ebc0d14ef985ba1b0c36392bf10323be48ff8edea57f1b2436382dd044a089c832908b11523abc37c8907103e47fc6e98de71bc2375c9a5825b1bbe014495bc48d005547fe01a81f52662507a77ccdf126663842757c6c90d8e1b1436186ed0efa47fc7578df11dbf14fc6f34eafa3623b7c757853f1de93abe75787cf1df13abe35987930f9e3bdc75792578e2a445a76fcedf0f9e3b6a8ffc5e714ce122c246850ca3bf089411086290c5a067492b819aa39f1ad476b51cb844a088c2e881d6a3871b1437b514784fa0c928a1c225044e1a448a350b38d6a13e476bc52b09593a6e03082d51d353b361648e9b83ea0242725c7890e0933fe1128227239533f63c492c099e71e243864bd58d561e24282870496cb1abc27f92be931b1dc4379491390c2022a3c1c78304d91c0e16f9430812b025473e46cb80ba078c045416581820504072409588820ca438186cb012a376c0b280491cde18a431780490a6e0c644c648ed9ce6134c73d4165805a374c0248047008a381ca128e0102ca383447686d70a121e1496848ed9bf638047038629087e18b470983b70b66244a0b2c6a10ef20b4c477908b120214fc70484d30d8e1bd204acdff0d961c0c01684410652051404a88ed02ca27ec2a18e2a93f701843bc869905be136c36392e682cb01842428145063200b406089fb16ca3b1402a80531d26390c12982d104da217c43188671006209c40f80e302ca022a5b2c14509aa22ba4fdc7790d320b7c26d86c722864882476c02d0a7e051418c8ed50ef20b7c476881910da21ec1be832f13f6014c71f85431c4e48349a28ea303c607bc371907d1cb22bbe1ea8eb293f718bc31485371d7614742708aed19fe15a467948ed8d3218bc11286290c5a089c832908b04da48f48508ebb0a3a138424b478390ce207c9984095812a1b2c381878311d9263628e8d008f070b4435192af10c6209c36b8145063200b4356878301ca001c99e84cf0f0a1c123c1c02d0f0621fe36b93188f07147435686a30dae1e143c187048f2311cc677478385a2133c277933d00c23aea04ac6cb0dae051418c8703005a1104194862f044a18a431682270f221e0c15c887f21420144358827905e214dc4768d010a3a3ac47508e3d0f0a07bc02f808b102e23f404a8ecd0f261ed438285050b5921fe18c8441065221fc36b862f0c521e14680915d0a6d21fe36b851d26323a323c1c791063202143658441065221fca1988ed0d5a1e0c74e877b131923b631487dc90ff1b2c22083290c5e0894314822721421ac429b887f11da0a1c3ee498d8f0a321a476c3191d3e3ac41628b6490ff0c6421d83f305b632043c1851d08f63b3c2398c7c8f231104194879110fe0b6c18c8c8890ff1e4436586d7028a0c64381802d05ce150c70f80c10f0a21fc40c882501ca14748ae8e8c90ff016c16d802d011e3b5c9a247918f220b9c1758e8a8f231b2c36b814506321c0c00a801708820ca421d91a9056621fc35887910d16477a457c51d115d21fe22083290c5a3a2c85e91b71ca6)) (q (ReplayFast.packedGroup 6 0xe0c02882791bae16cc2c3839b1a290e0e3c486ab044a089c01589e10d1a287c1b88745129a158c382437b887e4d34a1b805107690c0e36e89da843737c43c486ab1bbe284c49d85190e8a1c4410d8a0f0f12377c509831506f60c0c6f1843b1bee11ec3bb879086f718b417591b726164b046fa8dd90bc237ac2de8c828607378c6ef843f0f9e37cc1d9839919b9086e6ef86a9062a094c2418df11ba2110410d82210876088c6f0834928660cdc367934b185631e45e48cd110be218c17b80d901aa1ddc47e867710fa0fcc1bd8303052a0e0c22a844925fd284e6ef86c10dba1b6c6f094331bce0cdc036934b20620a5a49dc93b141e4d2a49dc6a90076219c4599311092d077604a878103ba284c49d4c039806136426a8ec098073aec26f8ed2943b00cc0178e0094271aac9ef86d70a9a1c124b0c2d1269524ee0038e7a83bb001c0ee8e7a8e0716dc1eb41dd9276001c04a878108820c9435b870303ba258429f86d7012a1adc3c08bd50dae382c7698ee5005e05143689103141f0ae438341dd92760254220832512c214fc31685e70bba1b5c113822521421adc12c8781044210ec314843f04461c1c17882e704ea09cc1f4802b03be1fa43e785ab034608540ee898292c31b5c49d80950f02110419286b7044e089412c843b0e0e1c1417882e704ea00ac2a1855922160d1c4b0894d0fbe0d8c23d89529277001c04a878108820c9435b8703044e089412c8ded0dae24ec01582750e0d24ee29f86d70d6e1e0449d8de113b70b9c383493b9bce1b5c35b87810e0e24ec6f5843b05720bc46f1919b1bea1f7c6fb847b08e6297249dc6d717a91c0e11382252142133c29f870321ce37b2381c4cf0e0613548738ed48e07133c8738ec4800f02542208225044e001c381887b21420c944f2487b8a7e21ec27084db1d5921ee6f384d31bc91c0e00384cf012a110449d8325143a138c27084db0e06382c7008e071c1200cc35a852b26a612a42a08dfb0b3e442c6fc8e1300b64c5c0f081e323851c0e5778e7f0a820b7c3ba89db0e063a4443d8e2893b71dd4746887b1c491c0e3ba854105be10fc35a90b30a56014c254859f076e1c0c71b8e1910f70c549818ee91d511c0e3ba8441087615041a68145005e0b7c110887b062a387c060805b0672277c0708d1313b605ac38149df956a157c5f149db81c2059c5078a13100d21ee3ba8145005e0b7c43d882521160ebc70f80c100b60ce407189db13be33040b3880690f70514017881910f61b2c754837d1c364bac8e44aef85be18bc314862d247a3b6434f93030eea1b0ca154a1d9276374c6f88ddf0eea1b0c34f82d328564c0a49dc0070882089421d8227214224ec6e98df11bca1dd42698de70a8237541a681410672287415c82c72576378250ec227044a0964246802b0442287464a8aff17c609d466880e10aa634f250ec227044a0964246802b0442157c2a88ad5156a2be413a8a1981c22b8a49dc227044a428412c844108760b7c27084db1c0e3b2475d81450eea1b0c246802b0a820d34712893b0182016c19c855f22de2b5475082e31c1d24ee0288e3d028a00bc7648441044210ec1a68e250182016c19c8a1d192a2f8c50c82791a32059c0b588070e0720640454007800e376c16f8c030e0600bc0a2893b1b5650c45774dab9276376c0038c030e06089c11290a104b238b4246802b00a2051416f84410876150483a8dab102e207c47e883b120e3b8c27691ff1c5e016c4998eab0dd245f484385b722a947fe3ba92111a6e0ce471251559c5e391c72f893302a6078c75581b7077641f2771cee324223b0277cc05b00ba38a48438e1a9b5700bc9989221011e0784714805d2396386a577c145005e089c11290a105be088c76c8ebb24221a74480890720ca207c24c9331011e15fc0f0805f00ba3be47518e591c7e07540f78aee9277376c0038c030e0605140178227044a428404a86b704b238b416f82210e2a36ac75684830d3a150c29f8e270182016c9108819102e419441288fd1056126424b8933023215fc28c8ea3065e1d1437182b3062209d413980e30056068c71f816902ea24ec4034dab9bb6001c6018703028a47fa381c227044a42847058e071b561c0c7084dab844e08948508e07006a1a7416f87750d86484495b88ff1c1243bc8df4703806a1c0a601cddb18061dd46d58e011c2200cc381c53f1c12455438151959c0e279635a89e4a2ab150c8854dab98061dd46ed82df005e051497e853f1cfd300e7168ddb05be001c04a9195005e05149d4926918064afc7484c0388820c94110853f09da45546018cf701c2154c6d553a98d8e01848e9808f1d22207c48386f523da1a5c34d8e8d1d324cce27c852b0b3e12a28cac2df1c16380434f8033256e3824363806123294ade16f853f1c224554361813d0dea482c95b5319a396395a97ed43124d30b7c376862f0c5218b491e933525e2017c02d805d1db23a8c7138e59235249a41ea82fea5cf3aec8e98e8ca57f0b7c99a92f100b63b8c2a48e28a56f507c04781e100ba470e8e58dfc9c5b376c8e18e2d23cf05146ff4e2d812a1e043b782df0c5e18a43168e2d23ce47fc91e92f11db147fe0178702a3cf380470491d380c24bf2716c0950f020b7c11282272142474c7038e111c1200d490880611c59474e11382252142) (q (ReplayFast.packedGroup 6 0x2540038945128610ec43c93df0e8a1e2c4c382e905ca11ec4c88dd51bce0c547498e8b1d3a134c2398a46932337cc4f449878882088421d83491d2a47244c889e101c2285243ccdff044e08944b6802b091a0254003894512860ae4317844108760c4419282e505de261c43c8ebb1d421b1c0368e0f128a3a842a192a91c49261e2468ea71daa1b5403689870a864aa47154987891a18bc220843b1c1d21e624684410876261c1a48e95239228342698ea31c4e3b64906877510f23aa24c3c48d088210ec3c08543068e261c2698ea31c4e1b24958498980ca45ba4c3c43b14c228341b18479148d25b604a84410876096434783250e8a4f7c3c587ea928b1ad402484fd1dad250e70b8007088210ec4a2825904b60c9498a89bd12860c544b68e950a860d224b6c25b1c0610eca098df9066a27024a1c221130e096470080e101ae272c2a98942928b25b42208007128a011c1928045005a38b470b91fb1bfe39bc71a8315075e218c433887d1166461c73b850718fe23b429f85411cfe38743ba8ea892db001c4a280471c5a0b4c73149459c5a001c11282270056251416e82d3058e2624059867f12d926267168227044a00ac4a282dd0cfe001c04a84411312141c71d8325051639bc73486290c5a02f41d485ab137e39dc2c18a80937f390472485811501262616382d305ba02e44b6ccff1cc63994734828b082246e24a2c67f091a38b470b8007012a262414589bf128a25b44e489c791da39ba4b6c6290c5a141c2b48567015a27544e8896d0efa3a1473b87cf0bee16ac4e749bf800e10ec09e80b70166155c4ea8379138d26261108989091a38b42208325137e37546f384d3139227346ff4e3b8d1a19fc2b485630e89273607080d7139a158c4a24e3189a23b82716ce7b1c2f001c04a862f088210ec35587890a121c2436b86dd0db6383e1a48e950a95382e82e84969c0f011ca1b4df79c1a0c547494dd59baa381a6fac7870e0d37ce74284731cd137c673182cf1cd1375e6eb8dfe9bdb377c4f04de78c5e18a43168e09062a48f26f2ce2b066a3a9a6f1ce89066a387a6f0ce89262a48347494ddf95c6028c63c4dd9844a089c24580490055375e18a8e629bab0c547464dd3888210ec1138223027615241a449c7a0a2271a4dfc225044e26f44df802a9ba30c943a2491392264c6a6d5c2c52365350620e82f68eff1aac3bf90e69a2b3a5c75b92d71c8d331e72081f51c752bfe92385e0941f023c8899192923b017c48e9192929b054456a421b844a088402883a90416066a0eec2db1d69001e0038e7b03ba025422082250876089c355878904360c9412c8a0f1ba637c46638aff1bce1c1c13a82e7005637841a4833726223b7c506894d1ba9331e6f88227044a4284220843b0dba1b6c36c8cff1bc20d2413a8051066e4b046eb8df51bce3794314862d1bd617742d685830b723502507ca0f03ba18bc66386db0a95331e507844103ba086c19280950f121aac57f8790992b380c7558ea31dbe388257fc259044a089c24684ef005609d43844a0f8882086c19280950f121aac50784cf0e1a09d450fccff0e09284e01780351c0d283e2a08227044a110410d8325214202543c486ab03ba39bc7398dff006a01840a28a0f1182208404782c505b6399473489db8dba276a507ce7f0a8239cc36691be8de3160c8d0421b83ba025410d854d0f121aac220843b0de24e6c1a4493b9cde135473946f183ba025410d854d0f121aac72287910db61c12181c303078219de574835916390f061aa836315e10c0e571830315fd086e04a87890d560774317844108761d14341821b0e0e1c1417584ef06920dee4a6854a86070dbc57a421b927602541e0821b06060ae41bd8a0e860702543c4893b044e089435587450d1a1a3c015802d0d060f0410d81dd088210ec33b830300a20d24378870492c3331c69b836f1a511bc6267850509de25348858a13143e206440b906521de32544b086f11d81325676d8ef5238238c250fc08f143e01847594a13800220648328a131c0e25847094a13942625847648ebb25723892509cedb1dea4ae471849618d4a46c47204677812a1e24314893b044e089435587450d1a1a3c015802d0782086c110843f0c5a015c1d986770a0a16ac0cf81e1099e14144b08e011d1a3a4474c93310f7a46c24b0d1e70a0a13bc5098a1f1032422c9668ecb2696384a49dc227044a02543c486ab0e8a1a34347802b005a1a0c1e0821b03ba110421d87cf0cee133c28284ef1276253419783490606276c5078a13192a479c4b08a1e992b380474b8e8f028a320e3669102943f023c000806103ea3b4a4b0c81b10fa25847088e170eee46b24b0c81b10fa2064845831512c20df476487771d9d284e5078e051d663ac474580610d524cf2507c2d105b63a2a4edc2eb0e0d253611382230ab204ea49dc67709de07743c8c62f0a9519de04a87890d561d14341870487831e24355852b0e8a1a0c8ae421b83ba374c10d80948707438c0724287a062464a10dcde51be21e243558441087618a4316821b060637841a4833707060bc414392d71be6375c2d985871996350c1b58c9087071aac3c483031bc20cdc21d843f1bc619dc3e783830db237d41f483c11a4d19de6f1843b1bee11ec3bb84731a650e0e6f182591bca18a43168df306f6) (ReplayFast.packedGroup 6 0x4934712493391c2205c40f88fd120e252449992d31dd525267538eab24223a8210dc4e5040d06be0518e7d099e081c509893f035e13844b68ea11cae086c4998e3d10e6207c36541af927e284c7068e5d1d4e379476280c109be06ba49fce2b09c238920d7c1af1dc2205c10d86cb1c8523869108dfe840f14ac84641dd800e01ec04080a303ba14fc8e441dd8876001c03d844101020d1c04a80851299028e73e82b9014623844a4820707b2001c04082b90146238410383d9000e252403c81dc840f0b7c1688e9283bb2384317854b0e2a028c15c843f0c5a252437181dd26160b7c1688ed51c563974749848500c2050c35b83d9000e383400f800f005e030488b828b05120ea41d583111c861e7c0f18153245a0cbc08c882d105e209440388bb1036059433989cf011a146476284cf2119077616f81dc8147028c15c86ab0f124782051c0a305722e7c1ec925f000e01fc31780770a95028e10382b9173e0f646ed8007014637f41628e5524be1b7404080791cbe2f5472c8e1b1cb6136476f40a3857233f4051843f08761b741f88b9f05721aac1ec8007001e0a2c1038ddb127e0eac96b862d0db64a5c31485af1bb2106c8239301058a31fa6ecc211084924fe162893e81470ae405143d9809a0f625cfc20728660ae45cf40a38d56028a67fc6ab1be91d36902874c92a71ad42458e9109c6096c31782250c5218b41138053139200ac91e807d0d8e394c0f585bb243222f446f90990a5612c2470c2071bb51bc60fd80b287b31adc1918288840f0f647328073040e0ae40038e071be10f6610382c31cd1081e15c862d07b20784103820d0402377c4a9825b236e37642f08b9f11c245f443c8e511ce639dc71a8e6f1d0201ac37848e184b63764100820d040e089411384cf014e33fc01591b9091a0eec7288e731c6a01ac7378e770b7623826e8c53322552e7e3558aff8dba028a4a9c3d90402083415c862d173e254c35584f715fe49025cfc9531bbe2e7c6f682b90a1237426f6c149000d37466e880b6973f0ae45cf4ddf857201bc0398075173f254c3178dec87b30ae43178b9f07b201bc039807500e239541638df287b32e7c15c82250446001c02180b919fe381c7058e5103ae07541ec8dde9c170ae498a930b1ca60b4c72e4e078646381a6f9ce5d1bdb497c2a54ddf8c5a13dc28585dc973f2e7c6ebc00f1ba3010c0034cf39cca0b0473d4b9f973e053c003809b00e60ae46798952973f25140d382b90c5218b405d80b30a0e142427880730bbe477c2d68c7f058e3b147218ed5173e3b8263fc62d0c5216b40d385df1d4a3a8c7508e39173f16ec2c181e7173d28a63de921c942b054c0f1918493db07c487b49e985e213ca149c2c5066a07a41df934522260a4a4f0c04f0a5a44aa4eac4410442089c083810b009a0c9a4e7c4d5097127361108227020a154c08649cb829e010c05b49c9844a089c12d8081005526fe3548041221e43aa4dec6b109e506be12a882b11fa0a5c14981170ce206bc40149918d320b3437a4987a05211d24b9c007001e39ec27084e309b63aec8598ed292db13842718ec092c3020495d4955a0462afa2f9c5f30356396a4a9ce7b058e39924a4c2c505be3a9a4a1c3af06fb3ba41be4941a416420249fc2db1d3d23b619b92032325146e28d889a84eb07ac2dd910081471e243834095800e37fc0a081451c3a01bc6ed4007812a001c4a289430146133c28484f104ea23b41728dff1cde39ec7398e6502821a748318e1d0a8639fa476c275012a001c4a289430146142426782b91bfe261c0a085431c3909d604a8007128a250c05180af01521104112822704ea00ac12c83251bae251a13ac007014613c404a8945128602c40578509099e0ae42208221127e25046ff8e6f1cf639cc34e8275064a25b4070894884eb0ae421d82e505de399423c8e6900da254c1fe82988147025400389451286110421d80a311da0c9413b827504e61cc412c82f305de33fc8a18695091a258423c89c7044a089c4aa8a29148e39a4055840312e5258604a8007128a250c22088ed064a09d467f827704b2450c05187310d2a123417782f30e7610ec23c89c714c20de452348ed8146025400389451286089421d822711da096435b804705ca0bcc146802b091a258481289c7148e0db44f64961891a2514112822712c2271c4aa4961888210ec0a685651c3a0d1c81289c71cca0cd44b048ed812a001c4a28e6f000e02544a289430572028c6ff89910a32110421d803b1cc60c549a58863104e059447649918a3225b67318e6f00821aa4705934a91db387474a85430a820d2417688ec8f1711e418140a3812a1104003878b008e0c9405193df128a250c15c843b1bfe39fc4b6834d0692150417689c7130d25b60238e63062a3a5470e81410672377a051c095000e25144a1878b008e0ae435580a30f0225b44c3ce7b1bfe398c9788e7e92db02540518781000e1e2c02386ab08820c944a28943057210ec4e3854120ea37fc7318e7f1c3a0c540a083391bd9028e04a86b3000e1e2c4a28943014618a42b687f50fb121e64b6887909a61374769496d9d763b1426b8ec090f338c476a478b844a089c3c5867f0d0200aa3c5c095000e25144a18441044a089c4b6802b0d1a1e2c3c482f31ba11e2e6ff8227044a25b4015868d091a))))) (q (q (q (ReplayFast.packedGroup 6 0x12e673e85330146003c02c808100f644ac09e893f011e3a8498f8e2489270a9c08b80a31cfa0884113849309721e44007805900f614cc29f8dd1021a04f41888323011e26fc6f188048f230a9c29f84b90d3a124c153811701461b4c8e4879100b62014454c143011d201640b881f11fa241c93e89488f2338843c8805f21511b4e0a58dd289730a9c24681171392012c36981430972150470c44b98a7e12344e4804d0dd2020434e80a302861e4440286c30eea240448392152116207c2c184b90122150477c482b82863862369c117054e12344e4804d00961a7405186d31056484429f8e469057028c153848d1392045c025804d0d3a1b4c4158819102e419447e883b115214fc24689c9009a012c0428441087624641a6896120d20bfc1ea86e91df2020424992111dc6455427685b722f924660888804905712344e4804b009a1a7436986e9011e000402d81f11df21524402d2110f2318bc314862d0a824242369c00f0446240448390652116207c24c808f000201740f084b91c66509c8e58cc6897312e477946c584463a3471e869f1d921b0c37a8901120e422c40f90df00021b2c75881e1284e395a25cc16f04dd0d167468e3d0d6e0f64191828d07520bf2153c1171cfa0a9c1a2802d006a00cc01886d3014639f411082270a661e4408683231d1a38dc35a84b1216616a474889531d3237848828934868b39f41a284b9027a374225cc3451232028c73e8221044e14cc6e8814b021a389c188832300b63a3c047886111dd0d1673e8715068a14cc25c4345809a003c051831101ea0d1484588ef1cc50d161a288b9243e39ca1a2c2270446018402f805b1d46389c1a2813a89730134025804f01460884111810b027a12e440c808f0002018402f805d03c23aec71f8e8f1d46396434e9343284e3aca25cc0a31cfa422c25c8e3d25ce3a343b7869f04de1d141ce86b31d9512e68459065014639f434e84990afe246471f8e8f0d4a09bc76d839302de1acc00087b50e8a207c3c9876f120e3b7436291ec854f045c153813d014639f4110882b00c21b1c40285331ba2042c016804d06223a5c47790f10971201636380a31cfa08843ba88050a6644ac085802d009e01341888e8d0d3e4a52402c6c700c2028c40292109057028c73e82211db214cc6e889e1021600b40268ebb06223a3c908908f11dd0a9e08b80a3044a088411182a704b620ac48c8ed90d861dd44a692110d3a24044839065103e126404780010afe016402e81e11cb207541ea8eb303de468c71f494d814639f411282271d76122c027802b0da6016497d4919814650c23c8c5330442089c3c8814b020d20ae12d80a31cfa08941108227005a000c01a803310561dd436992730f2201e4015848b25ce06be19181ae8da718bc11086290c5a089c91e86d31d7520ae11082271d921b4c74b47918442089c7128e1f0da714d4191810c854f0a9c73f86c900be028c88342a7822e028c73e8221044e3a8c755877523a63a24191804d035f14cc0864117814639f40038095001e01640d7811700f201dc3c8897310560a9c7018ea31caa00bc363808f102e207c8778907243225248598ea4854f028c003811700f21e4473e81af12e620ac03b8059012a1b2448c8a13005e00c47048dfd054e38446fd906321721a6c70286d31c2524660038059012a028c047881711fa49f419b80a30d9202548818ed89057001c02c80951c1a3a9c775802f141d1e462a18116854f38346fe8e031c2a136c48c4117835e001c02c801f012a028c73e81170d6e0a9c76a8e271c1203043c89221102e23f4415920d1d46046419c8ed90e2a1b8c88b88e18e2a007400f862903bb077421fc43b087e18b43cf87cf0fd11e4626784e1040e3aea153c00700b2025405182a709b61b1c97c86c709b6028c6fc912111c10a9e0038059001e02540518e7d1c1a38ac0178791011e205c47e82a71cba01f475388f98daa24aa153ce7d1c563834003800f0f223b7c7758715012a0164051802f011e205c87781af003a007c0428629034e23e40418eef0dc607763ef81a4822f06bc0038059012a028c73e84410876088c88c8a1d129a023c40c8817211643bc153848503ba0cbc1a382a9069a01f414f81171d2638347158e5d04a64cf418a80c1100e199c60f81b10975045e2428095000e01640518a1d011e205c41590ef22321b1c25d89e51c3e380472980c1022e06c40d989c31005279604a800700b2028c3638e7d266a4b748ca42a79daa379c4778e8e83bb077404a80a3143a39f40d7894d2862001c04282fb054e01f404a80590146287473e81af129a023c40b90ef1032422c00e8e931c1a38ac72e934b267a3b7c47c8ec50d4e3bac777924f1dd9253688c8007001e1e4476a8e0909c23aec4f28aee8f23136c26c84d51dc242cc76241dd835e07743c847819c3e470474b41dd810a39f43c080950146253488c8095010a05440ee49338f9217920eecad306b22b7a0d7c085000e02040d782fb087601ec220834700b2003c0518e7d0a7e24fc0ee8ea71d12380c4998ea0927f13948e741dd800e01640ee8eeb1d2e3844764893389c24cd20eeca1d2232001c02c8095232621cc40f808f127e0cec63c8dd509c237da0d7c00700f6020403f8059012a021473e81dd05fa14fc10d80a3035e24cc7178e2b1c42) (ReplayFast.packedGroup 6 0x1fc9754dfd858e48323a5c7730d9a0ce4389874a91d30884474493f8d6e24fa43dc3a710f520ae35c882a939312344e44dfb80aa4a1a6fcc64f0fb137de28192489beb02048be4df380aa45426f8c2210fba1cf439686310af21a526f6c10f142640d436f87ca9bcf11849fd4de588da1da4150870e9bc718dc32f4de18c7e50626efc63f08ea21dca0c4dd9a0ce503c0844dd7a042419c06190729bab065411e4dd383221ecc1da4dd1853a452268ac4a90c9a4fba4b6c63f12d9331e2358139049132561c489de990703dc9d84c7f85421d643874b9f8ff243225aac1a90cc52bee32886390cb907460e8924495df431c1224adb8caa06ac1224aa7825240b250fc5e920812876232934e942711bc3f44a0fa19a197a4f2c75b021d278621e8273064d277e1a4834d01864dca4e6d3670765270e03c913492e71d0c861496d81b208c24a9c46d0eba1f9a49fc04d06460a3249dc50f21452466359925691c300cc34f90f690f70564987487980be49f241dd065211648d2415c05324d51e0692084f70d5e43ec1a292488eff010435484988be71abc27492bd010212bc8bd83458c8a143c84f42a780e2055c0fd81da853306ac0d68c5684df325c1b08caa83bb08941138344835f0e7413741178d6a4cca050d233052d026e1df829881331a7426e90a8812b045c6ed8095013201bc6f640999cfa06bc04c80a100ea251404d40a19bae028204dce6f1cee13447394099812a375c0d780a31cfa0284220843b0c5a088c03a809b00e601c404c8097068e177c6478b55107502566eb8e7d012a02863c08006812b02546eb81af014639f4316807500e6028404f806f00e2177c153843b08820d1c1118ad515362b0456d81ab1075025605181af1056001c04a843b00e6110403783470be6077403a862d00e2177c73e82230efe20ec56c809d154d20ee72a83351c351dfe4a288788be701d431680710bbe088c57b8ad515f62b1404e85f3153d077641580071cfa1dfc03a81dc9057375c41d478b8d5220aa339c6a900821e2a0d7c673035e01d46eb800710771e0473e4409816a02dc10682f8835f045c6ed8dd7107610240d78e7d088210ec4a28781054e001c039806f068e21ec0378e1c90f701cc4e38e65253a0cd404c8af6907706bc73d482b808220aa3c5c6a5073a4a42204c1170a0e376a0d7c117035e142c6ed41af9cfa1aac0d7939b1cfa1dfc0d780a3088210ec1a484090ce601bc8e4883b0f1621ec04c870c90f702542208ae315aa0bcc192478b812a10ec188870d01320bd43c5483b9cfa102400786730f03053c6e84673822e376a249c0410d5243aa204ce7d107639f40d786ab143d0776317806f0a9506be3c48e7c822f39f40ee81af0926045c402893a854f04f46e88094835f39f408b86ab0f1206bc36d82a6835f39cc0ee81171cfa102401980350442089c4028a13035e3a32333c2e707b110260ee84091cfa374403080a3027a023c40c908b1cfa440c33389cd06220c8c8758e62881339f408b8409000e007435586d7003e1c544708694881301840518095011e2074449881721de23f440c8007090a077473e81170d5618bc220843b0c5218b443d834d12321b7403e91030cce19cc3668e112122397c99e80c10f02201c173931302a60ac41c98d15077607a420484730e0e1e1c77b4919896632548e4933e90f7018404a808f102e23f400380791cfe464c732482b892e4174875480589f6473a0eec00f000e0134025804f005a045c0518e7d088210ec24988050dba077443d8919069a0acc175893f00c2254c41581ef12da02444a4881721de1e024b6cec91c4a050c95a482b801e001c025802d1c8e20ac64149539d6e388c4a6c6cd2609252636981ef22ee219a49fcebb1c7e3a3c7138eb30d52050c9a149198442003c003804f0096124c73e8117100a21ec48c814b0a66042c188804d005a028c73b8e351cc64b2473749199cfa045c40286dd17a921ee36e800f000e013c5ea8c0283bb39f408b88050dba0772402c87b092639f408b80a31232003c003804f1d423a8c26a802d1d56201436693051c4121ee249800f000e013c08b80a31cfa0a3c02f887b1806246440291c9127e205c47e9193052e1b5476c493f801e001c025802d011e02440a1882b03e238a2495c43b0fea1faa48cc6d703b921ee14784931cfa045c41dc00f0c5e2f5436b854b100b110421d8349000e089c111814b0275077600a80170d5618a438a81dd0d29124e08b86db092639f23c8c6a926851b4e35492ac8d8b1b14550816d156d1b160ba816f153112e636d84938d561e24153c4ef0e09045e04280a31cfa1104110843b022e0a9c267903b1cf6136c270896d0a663aec249800f005a012c026887b1c7a3a347648541069a1a7c3ba8e2500b6050c19c89df0972022c48e8819102e3a84845883b0dd245f4834826f210e16dc1dd8167036e395a25cc1e103c64c62249c48d014639f41108227139237440868ea102960c4419186c91c4a3a344958033206223ba1a2c259009a00aa153ce7b022e021473e82a7091a124c0168035006600c44e488050689124e153853f022e0a9c249848d014612e44e4804f0096013476487750d8a050c2a08e248973045c15384930972028c73e88051d421b4c02f8e2502861e4404748058d6a4b8a3c8d1c91009)) (q (ReplayFast.packedGroup 6 0x376c16d914b1951101e09e8c93170639fc05980a3171e101c7348e5b06e61ce43a98b59195e158475d4b8f99522e3c8db8d7881670c14059806f00e60d1a3b5c76b23720d1a745c0a31b4d2e0e649843708d6119473f9075014604f46548b8f1af22e0c6304e7f81463a2c6d341c183824e8a649c0a308f111ee509810f0dbe428a23ccc9319520d7469840a38146106423c8419086e10e49c0848088ef4d8c23d40a3997a4ed423b845f060a352c397873f0e3e4d743fe840d014640e41d1838b1cfe43d487290ec9cff4ed423b845f060a352c38f80a31d1e4d743fe840d083604f41a49133249201e48f38e9d2405352e73f83270c520eac3ee4477997a11dc6a543a3874647ea23bc47723ed450e0b693da88ef4ed421c847722861ce46a55143a2861f5a820c27d2081492618286dd0f3243d492f923d84fe0c9a91cc7eb0fd21d8472c52358ece500a919c7b10e7e1f5a916c0d90459352e1ae83771a952e0e04381a907fe3ddc5c18f04a44303b4066521b85be0b147fb52159df2092a906c72b24173b0434a52039e1a40e416983a31e0102ce8f380b2a28f1db490486e70f3127462a485e28ea727443a940b3a28e02ca8ffc38707cd47ee18f8442a3e3093403b902ca3db064c07e8234a3cf010c05951e19df209228efc6270a95474e287854aa39f01c40ea51cb8db21fb28e4d0d922760ca28e1c4791b4d46fe02180b4a36f021c1ff8f04a36745ac03880b29e073c0c16a82c91f093c0e78182bd1e013e767ce82cb05923c327cecf9d05c23c0a8d8c3091d812e0e0388b83016546b60b18214970709f45c1516fa2de01c40ed51a380ee43628d0c7ef08f9466e1a683470dc61d6603991b88ea738fc3a987591d69465e230847ca32b01cc91c511988da446283bc30520ed38fe39a8e3ea0ef11ac83b504181fa0c922f6c5ed2081461e0d483caa30b069c1264e5f8c92397a8a8c4690f9245428bec07d245d45de22883fd08e932be09e8407195e02ec0448f04970701141d844079706101c1fe8ca297072e0c1fd8b589daf11bc76b516f8712055c1d85161887a0eda8aec53f1f9145563e487eca2a31d6c3f6514b974e101c65e5149860a1ce43ee914387560c9a83bc75f20ed420639c89e09b8b42046e2512b83220ee2890c273065944663b487631d69443e28785370a9a4ba26f2cde51511441e1868ec0a20b14543b0871ca20311bc2a1902ca1b70de46e750a392ae0692745d0a321b63a2a87dd2090f321b9c1a450e78f660eda86dc41d1cb53a2e85190db1d15438e236876906921b9c73250dba1463ba4835830506f2396c73e8de527021cbc39f838b15113a263d98e88a18f1edc8af50c388d242e63ad87eaa1473ba484cc7f320d5424639b90c2a10f11244b64e999d32242a840c63d046141d61b98cbca0a301bc03b8210a09b070c26285e2992b10dc21e8c94a087189431585369d6f097c75b503d860a11b43ae89530f321b9c38750258eba043a762c76d1d89408e18484429d6701bc05b410382063aca77cc13522953bde301857322c13bd622d82469de704dc90d4eef844a0e2481c412d826604b2776c2f900e60bfa72ac11308b63952775c27d22593ba61b08d4c9dcb01f41594ee38302064c0154ee186da343275dce3f1d753b766c583fd174d3b6e21e83489db31c541934ed7a09a01e48164ed586c20de46a54ed3809647c2767c43d076504b6096802a9d9b093482181da9d970e2c3cf4ec987660ed4028828895132a2454586949d8b11b409c906e9d83145438e4ebb860a1c3c1a69049064e096c061807913aa09cc13e8acd20721a1c75bc38900553ad681c904b07161a52759c64d04793ac61ec83b69cb31f1c72c4eab830200aa3ccc3491d560d322ead0bf0c621b943cc85d50f953ab6825926d0885333e1b0836d199d3a862298ea09d5701e48dc4ea7a0ce408402591389d4b1d6c23493a10fd93a8e13982fa9d4311446914db98716110a608cc1112da36e274fc67d0cf21f2a3abc757076d3a760438ba69d37261c8684e99922a1d1a74bc04f09613a5601081da99270dcc1b08c929d2701cc1574e918fde41aa747c305012a40f41924e8d81920c3a745c37906da342a744c49d0c1616c273fc3270746110a73ec36106f2396c6a582731c79399623787ec9cbf065c11e4e5d8ed21a5272dc37306f232ea72cc7c30d29375e3248dd69caf0c242884e558caa091a729c455048d394608183289c931d8c2884e4788ce110a722c1b30caa0912721c27313c20eda3abc43d06551d463a887570d29390613982fe9c7f09fc71ec305064d38ee3a987590d2938e6168933c9c6f00f498b4ded9bce37b271ac45f08f52476162891c8527017c14949918d922642065c221019538ce02f8ecc9c63136474d4e2f85a64cd2716c4dd265538ae020928c9c53134c8cb4d158d72345250fc651143d17ce4e485f2835f1a9c0d743c186c20f024e7c061139d389e23493b69c4b02749e94e238ae64f1a710c65528351b2e01886ca915f05044574e1f88964daa70ec2cb2649386e271927a9c3300f498d4e1785a64bc270ac2d923a5384e02092889c2300fc947438580ca492a12bc2570709383e0f290da9bc311346f04e0d80824b3a705c06d267d382626f91b08d4b00fc3524e078c924d7a702c6412725380e35893129c03) (q (ReplayFast.packedGroup 6 0x505c59553038cae49e295ec6530cbd31f66188c3f06ae2b2a1a9d303257a0d4c63e5303998a32341b48af4a59f10dc3f64ad5a59e2b5297fcc750bd231c26a0c2731a814bf622d8c2388b23472562cac518460d841b98c20958b2b14565835b1581308e61f835d18454bee97d8c2b06c22b0a97dc35506da2b1297cc65308aa4b9a97bcc2318620da456552f19b3a17d46c843c988a20f22975cb930bee367256bc45b1de10d4e1a9835715ad4b9e40a8246a5c717a46ce52dd8ca611549f452d38c56152a95fcba50bde2e5a571c5f10bee370a56ad2bf15c60d9c56a52cf86da0d841b98c788b8319442e052c98be2368a74ac0191d294afe1aa835b15a54af61ae835315d14aee3249354a57344cc8868e44a56f04a48ce52b5865201449c252ad8c8e433c3ec52a988c22a9a94ec0cf0a6d4a561109294983741ac9338c1aa52b193c851518788b2461a711c6491c45252601a89489aa3024443090ea995319248334a53a51e294a651c021071a4ce264dcd511946326c1fa8ca89d1f11bc110904b1d1d0f7e2118fb482bb0f7c0ae52918c0e2e0a947c021003604ea87cc95721f144de89b87e882bb0574946c79b07210f2e1c08459079504de09b834aa513191c3ed4dd58c9203f46ea528782f64f5a44ac38111290f1e0888f1a86630cc41e3527d8dca43e28c3c859111a461a93dc53921c1461e1c083f9230d0e861fc83a0a4e74f5ca0781a091470e04228911711460f22872c0cf21c941063ad8e64912b112c8209132910f008c00e813a910711a493687610fd92206397873f1cb111ee2378223209611ea409d3831b4d11ee3ed872f08f5186e225821d1106221c44a88130c36387a1cfc16b0896087483a839f0c36220283ac44b02d641d470f526d8d2a39643b387eca4d71f248c6479d8f3a15ec1c852698e723e743eb525b8fde4d72927c29d08ca1c3a926c0210026041a925c3f9073d117622e939ea493443c195523584b2096c17c521b8a860922820c1752081480e0218106a3ef1f249045155835607da82cd0590455287623491548827117420948858fe62792440c8851101104e209847c867b0a7450e834b087a0cf28e5c46923953a7674e8a1c9db7090c0d393cb1ba21f7c76d51cb8fde42e274ec43d1ba1391e723884c867f0cfc74e51c385520d1a8dbc38d0885452e358828aa27b07148c65133889618f40ba822ea22f114423a4e4588b23912872c30106514206425822ea0eb2134442839e879706cc32a83cb27220912187c019061d354683a8d51080235e283ac3f707f6355a820d05907413e7619483271dc3013495247a98046005408347a5809a012c1d843778fe64092014c37700523b846d346fd8fee41aa1bbc0290dfa1e949da841906ed1e9622f91f68cd31ea433487a49e3f106c9da4f1b8a963c4e25f856c99db33b43ee4eed876a01441d94ee98032003c0844edd8a1e1534257905a9dab1ecc32387dc9da70a2402383b0998f3b746d341398272331c3b692091063474c2a688309d930c2c077923e9d771ac435683b89d6b1a2c34187ca9d571b9c3e5433d8fbe0cf2750c30b2765397612e825b06910fa69c883c685130ec46f28288867b0cf41f44d0b8eca39720e6c5730c02191424e85aa838f07340e3802a997704e4663876b190b01f41a3437786ee32141b88cba86ef0da41bb8d0a8ed71dac1a64e9d81924bda747c64f04424f6423d8715021d3a362bd86309d171ecc89e4e7f8d6e0eca73ec8591c8f21140fb4e43a802183a474c2210c9a23a411d8eab204137961d886bb0769333e1c38e46992b333c64a8d309b8b07dc0b193d69a97181c2b64ced87661adc7644a8b8c962a2a64ac36106ae33b2545c7370fb9294e03b81d48ff3118c3fc93ba8dfb35341ab80291a190e96746844281673c6c78982d71e3d028e7ce921b1e0900a601482211a96028c2369039074a4f5a051cd4b016600a432786fd0fba1cbc39c873f01464df464a8a5306f22a2a64ac389086e097c182904104e60c941108c93192a1b5c75a4d4b8052193c37e8d4b0fb9324e0768eed00551bf605982730dfa379471e46fd99261bf2657c6d72395324e774802919260eb49eb4c938e7232ba014c0291d161ce486d4029827a02cc01490471925369669883651b49324e1398e4319264482014cdc5005202cc6f2c72f0e721ec43d680a31bca369a72dc46d207137961bc8de49b8b00a46a5c7390df9306e76a8da696b317647324029816609cc71e8e8b0052103c75083f316b225cc3f787b32242033c60d844908ea22844258dc4805302cc1398e3d16b204f473f80290dfb3b5474540298f6609cc840912107620c9c0808ed304ba0c24014801b28061bf417f8561016932be0598273064e10e48e14b599d1639f474580b3195e103c75083f30f621eb43d9813d1cfe09cc8908327225e097418480170086500c37e82fb222e1e3c3f78c1b08922d6443bc87708e932be745813d016639f4139908122420ec4649c04b225d30462b88aef8caa2bba5ccc7612469101e31e840696b311245ac863d18212e3e89d800f225902ce6498e7f0166028c5c7871f012a496a5c7cc93060a39fc05980a31a9611942124b83897e177a5acc449182208bc4b6816d17311d4e31e8449080f05b411740b3814604f46498b831cfe02cc20383431cd2) (ReplayFast.packedGroup 6 0x24c40838efc859f1a8402083171d8e0b3a792c71309163c9c350848d1e5a0bac1788f1d1e2e16f418b890b0e452a0e246848b1e5e134426b8f2894f7123424592f694eb19fc34384cf14ea122c24693390e0a3cca53ac67f0d0e133c2468a7509a2504253ac48b091a133c343867f1e4a3c9c26b87051e5117ae53a8a830bd629ea9a9cdeb26a6134426c848b09ae3ca4267867f0d0e156c3824f2f9e4a137479753538ab637ac245848d099e1a1c33f93531e4a504626e87051e5d4d4e6f5848b091a133c343867f09c6137c38290069bd712342458fb91f8613547854c03891a122c6018deaa34b194c22c935297ab46947d94287899e1a1c33f848d050e4dd47e44287a822133c26a84d1282e3f4c788867f0d0e1c2c3828bd505720bd417982ed0f0a3f747da8f971f463f843508286a82f133c343867f26e90a1e020806d050e0b3aa08c4cf0d0e19fc2458fc126eb1e34382535b899e1a1c33f8704a61b09cc8b09044909b03649ad47a7909a233c2c545878b0e126a1e9c6a30f4d0f361e983cca3cf053c8f346838cf21a0c3a24f7980e624a27b5c13f01151d2602e87488f7b1a7c37a4749806607a416a80908b7b245436683370e91125e02f920f0f7a125a2ddc7b326e9125e35084968b7316e47bc85bd1f8d16e62dd85b91efd16162c28f630b023daa2c2c5850b063ef28c8c6a3059d45fe0da917f09790b3e18b82cf21d5272602a89c92619437610680b88de301c43785055a322415486e44978076125a9f7c1ed25090a9e1dd85b7054d4186830865a939f1b1c4e753e980c200c40f78090a5ab014496a532d8dae4cb29f3c7890e114f7e4848dfc91db1dd4163806511d937be8f48def1be94bbe02892eea46348c449a51b58d3a13848da53d38ef2264297ac77311d935fe6bf8d90a4fb123493e44978a3a125a884c4e125e9263634c898ca12f343c6a783551b5113d627a85d104064422818c6d505760e148188492a0270c5c87540a180ca0b1c19a80a09dc301cc02382e5016d354634e84d322a52c765788adf06ce2c72050c6c9014123766fa8539213d1a9e287909684e300f4353827082ef07940a9803f02ed1e9e18b82d11aa10eae1d58ee08cdf4a142dd866f0bf61e9c49088dc8b6b01c402285b49e733ce48098f30a7972184966501b8a86406a9e3c66f0f4d209e1c28165104e21ba809d00909be404a79cd3c71e72135480653c789a21364795520f805e0b1490753b780be0b14047511d8daa44724f7c51d007627bc498491b92361d2a7c3cf871f320afc7824cb1808209c2044ccb116b6022456f53b191ae196a9d4c1a908b23c8a9d1d10d04894dd61c3841126e94e8631c8abea73f17bc30b539b8ffa42429c9c46d0fcd14463968510a45b1cf43d787dca20f18fc9164e8983223a22470c2d911c138c60198e308477088411d4e49861a39220d7c03d035d276e35689da9d43112ca08413182623a823b2c765220d4e4622080950e3e0ca2435c06d10d537c63278df093bf39744ef4ca1834e32828a2c0772289167603b859ca2e3120c8b853858cfe1c2a9afc44926bd4e065b585f11a114dce226823094eb17bc2fa8a74a6d730e46f08bbaa6cf378466f535f90ee08c256cc17d15b12b5e0898ad6a6ab115456d50f388aa43ca77ac1131de94d4e7f3865ea417194c9f9475784be1d5a77fcefb1dfe051479e4e978a6a3a5a3abc43d0716482a255c7570955483634a830924194d3e80292f79e4e4bdc799534d889a08ba9a4d1d90a950086010801302114d0e0ad819ca67b096499e4eeb864e3bac194533f8c9e1f72646cc8d164530962bb8c24898313043754ccf8446333a6efc44d1bbd404639c8ed49dc73b8c810500b889208c2802d00520161354808533d84ba0c9a99cd0051e4e4bde2698f2ca00b136c27090049a7718dc31a8d9295f318dc31a8d3a95874bdc57c837315852be657c8ac0a66b069c2f153338e3e0252995c0611c512b662bd8ad8a64b4c945e7836117914c961b6835717b94c7e42588f30c2d2c9631b863516494c563278ea695db2bb458b4d9b8892111c5ec4b8ba62a2e2c2f88d9aa62b17dc2f48b8c980f18e431b8635180d1d5e02a8756a57f500c3ee42b7856e177294fc1a71e45329e12c9314955f2bcc5578de1159d323e06c8bac8487194c40a8242991b17e4556494b991a252c1aa8946991b0db41b089dc87cf0e1c23483e6984b0e246124b1588b6323257bc6b726912b661c4929e95872b0c1b392f68b374afc2f885f91b6504ee008800f0275164e2cd859286bb2b6457b837306ba34a257bcb1506b62bda56ccad9191e0d84653531b8cba4c66479884b262f36646788de117fd4c5612d82f6a627212c6f04ff78d6a12a274bc6b51d2d3fb602283b69df7050c0a08efa9fd301d402380b69fcf21541224f238ca64f9c1224f19870e497278accdf161a4fdc5f740b39e323c8c78a82c105b202ca791cf1905c20b2c0594f159e2a0b347f34f199e323c8c15e82d501653c8e7fb82bf1e453c667f68fe905923c6297dc18d02fa3be23abc04f00a61d5a571cae3174a17a45d04c7da5f631f2988c1ab1ef54b8e9718da2a61f05f40c68ef29b6317dc2fc8db0a3ff06fc30385de983f01dc03c91fe95f30db460f4aed95f20d54576530b86ae34ba56ac5390bbd0d4e56a8352a60b)))) (q (q (ReplayFast.packedGroup 6 0x1a7c16a80331e4e488c794809107f24a049934f298d3e45a2793c6c90d3e0b5483f4eb3829a3aca792c69b278e489278ec1ff0ba2139c2d086109e1b01445904a2994524c72781c5a121553bf60ab81fb008a20ea757d08f21bd392e18d8c7a9c6b229c6f5c3f5222d327e03982ed2401307e2718cb298070ba486e4b9f8d8e1ef2577d0f121d526fe0a18317137d2a5e0a791be928705044a14a91889218e4905823094c3100c530422d82da08b2543c01706520c9c0619084944f005c2328305070e0d0c777822727221e940158c1f2385280e21e83b092870b4c18a894281e7005c07991d492d33ddc78281e31ec11a1e5ae8c9f080632aa0eec0170d6e495a00fc01703ba001a001ceaf0006440a00bc687003e2a4400b8a9712d20d8c5134969803e2a4400b8a970d0e0dbc501939d06f225a2541c6390cbd297620892a2941b233c4624a0b8f6e287a343c68714b924ae92c88f28bd711142018474803f007c49585ea93df435c307494985aa252222fc45f0e1d0cee7d08fdf06763d5a4d1c0f70649255e0d491a48d231fbc86446878fee007c864467f8fee4322248c6a113dd123603089be803f1234548855b003d123600b801e89174c7c75042879e563cc42698f3a804b37e42d193d6803f44044ab855915062a44343867f0e0a2a5c4ab8a87004a179c246801f09224e0c506861711e2409c3b6848b050e183430a87df0bca1a440d38205040641f450580a305fa268a543c6870cfe156438285938b260252541c55d12af25a43b68a2706ca2a5a2f5c64112ad164e3bc8e7a891f058c067822c8917123c24584910b2a164c2f54a8182da441a012c76d144e00942ac8a9706ca25a2506ca5d0fe22a5a143c2870ab2283253ac1272339299e31c8a7494c34d5481494349417194c331824508b6282a30cc61915dd291e9d89132850f122c1438fc0941b298452383631419290e3d08a728acf17c442a9354802f159c00b4a3582224be24ddd0cd08e926863f990b893074c4c47949338fe6430a348c48d092207144994017802e1fcc24585571f820a1c53340179306268454086390fde155c53380170bce4f2451384530d2226ec32988551376123424782470eb64f92348ca13206a1a424c1ca8108e2195c3f985571306299c00b86130c2a434c32390d71486108c4ab8a3507f239a2540c75b173e297253dc73727b129d632d88d71d41215642a865a88fb103423e4801a0be4de44004a738e721f5a4bed13311a21632485c7391c79193632680f9047920063a293d88ef7103493b46918d0e1a443e5868d88de4fea2f5c6470b6516f626a8f0c8acf08843278956850f12347e4828709a63f6223bcf031f0d0dfe0d38662859f159c382402594ce005e01285eb099e1a1c33f82cf002e2002167c4770b7a0dfa012c477152217bc5438477004a2a442fc8982804b11dc1bf84d709a20b3c26786870cfe122c01280ab0e163eea012c47706fe1344167848b0922009434681fb152217d45408969047241b44d0920314e603647a4468d891a12442ef437f899e1a1c33f877b1c9617ac1bf877b059e005c23b84cf0d0e19fc945868d26b61e3471a8969144e0d5c501468d899e1a1c33f855d09021e3438480ab0d190dfe3bd801706fe4d942f5437f8ef60b3c179837e8ef7242c3bd45eb8bd62972494c45f21fd242e23b84dd14e9200640087048bd711dc49484d7121617ac26786870cfe122c9ba8fba9253122c485848d1f6d242e2f587ef08ee134426e848d050e3f1200bc2cf05ea005a2f5c477091a122c485897d002e29ec2f584d108e63e9a2f5c4731f49005e26782cf003e24a400b929b016e11dc343867f091a122c3849173248e15ac2d885e30bd529d62468fc4921711dc167848d14ea0bd454184d112152a0e246848b1f76135c7db4a7594ea29ee23b848d09163f242688fc094eb11dc24684731f4e122c2688fa494af1a8c809497d8b7a12343bd890b89ba3f123bdc48d09163eda2dec48b09a2135c7dd447792fa242c15c82cf091616f453d82f305da0bd423b8ffd1fea40047f58a89150601b442f8f5b11fa464c6f544779806242c1678a7b05ea0bcc2de897d057229d423b8fef1fe61dec2398a570f0a47f47f84a578902295a23bc97d14ea01b4601890b0b7a0ae42458477201a40645448a8310be3d7447e9193203511de601890b059e29ec17a82f30b7a11cc77e831714ba11dc5014efd88e629d4601890b059e29ec17a85bd099e1a1c33f870514ba1e1471a9017066e289a53acc03059e242c53d82ed1ff611cc17a8a749bd7150c8014c03a82e29ea544c31709252a0e18b90308b7b16f454187891f952a0e2de935b1f9529ee7e585bd92fa122c2de4a75890229724c6c6c313190cf6234833c92fb12347e1490b891a3f0c26786870cfe1c2c2458fcb0b7b134c7dc437f899e1a1c9c242cf9bd6122c24682cf0b7a133c343867f06fe1c12346c68d0d0e19fc3488a890bf225f21bfc2cf091a122c2de878d0f124d4c1bf45bda00a136427184df200d0b3e53a82cf0f1a2a0c53d42cf94ea4d4c1678a830f120dfe54885f525122a02167c48d09163ce453a876f099e1a1c33f801f002e00946018f271e5a29ec3c487850e164f6479a8f3705721b343898f251e4211cc1678f1716423c74848833700da16f41bf890b027a) (ReplayFast.packedGroup 6 0x38e23c8c2d50f21281e2348f5c93bb42fc288911293a7444c3f449c588c626ea4e0c5730c022e0a4ddc7f7224e19fa081c18b0205263e904876d0a2239624a3c9bb0cb923b622a8b148cd31fd4847425d928e38ac12e825f0292110a2b5c9ff267a27fc2b58739029115ae38f809520950e0e518840312fd0b3e34486810ad60b3a0eac039070643aa0a4c46f23c237fc4a586890d02096c12c846d03aa329c0a480ab0cd107564e289d306c627020a4c027003a11a40ea915d1bfe11b44ee933d0f9e097412c8325019e252c9bc92570fc61f848f0844f1436096c00a825f07e6108c1db819d0afe05247ba8f7d066e281c4c79313142105266ff8423072610944ee92570622252c344868104b609640a48669a8760bea0a4c1050d02096c00a8259015e0bd40a484ad0cd23e7c7c28f511f2623b47c74f9f892609ac7dd869b1f7919a642f886511fa248c7ea86691f3d3f5603491931fbe46047ea515da3c237fc50d894b020a1a0400a801d004e0964347915d1f2e275c653846f08da2774188897308d2108c0ea839321ae3e040ce84b11ede3f04249855d10ca219c41c881f23ea1b2c7e98f11015e1852989c63f26bd4576082894b143647840f086890d02096c12c8fa31f2e275c05582fb1e221c1402f80330116133c48e88171fc2494c8ae52359f460aec7cb51e184b2096c15c927721d937fe3fb8dfe994f1a243409235194e02bc3824dff9436097412f84631d0a110a50dc8010fde499c52c480195261fc44c58a8c8d1f252c34786811001262e2ae894b92ca04169c18a59020a48e41b08379129611b450d494b86da27fc4a3c73926791ea63f99090820b04f49c18947027a005412e825f04b2008c3d4890b020a15444c58dff08da110a443c25b04ba47823d4c885027a1ea498988870aa2262a443c13d0f524c4c443938304b6252a3d4c0150046041492b87a8a627097412c8324a61f18ac2a285dca5f7212c4798de2a5ef112c4b652ad84be09641d849f1875a108a49bc481126e19924c5c9f11315251e00a8023255a251c92b8106a57f28e422b8a06a55b097412c92ad064a251a956c25d04b20c942c9528b840a109292ec201041a178292cc4490c7e08ba8f0c46d27113d0e2f78afa93a327447324a3f92fe0ff451f49f181ae03644f8497d8ae225f2715d3332679281620791e093530c64715499788a2114c4d48997140938ae18b8f4294ab0c5471549718ca643424b7c96f08da25c2515c65313f318e450784749353115422889a892e30d544b8499784b60974235925c92eb265c4ba8ea11455257e3fa8df892a31fc4549494792a2491c4a3836f12bd25464a88a5506e2279a4eec9f913ba281c1b78a1a93f349644f3836313f149661aa835914a9164e2319239002a008c00e825d04be110c003810d273618a404a871f0fba496434485930ac64b422c9d239002a008c00e825d04be110c003810d27364a2c2c989f8a517025412c9281862e398a93bc6890d021c1a936c31713fd49760938346a4b3005400e80230442041400352578e864cf2923c36d06f227e2849d09326913d160558ca69e7b11442298a049317262c06d89968b7f3f442df8f7a92973d144a58f3c91230e5c86f81f3112148e6110904a9297252c19a8a06a42b097412f925c9f230c6418a8f9087970fd41e5520d8e521fac21c87db0c4e1c7285bce59216d482e3e287e4912b0fd444a41dd88ca0c141a6822108860e341c781dd01da03f401551fd8eba1fb2815c7b32055478614e90ac9cbb0d347a48346825b0d3472e812ca3ab00640078106930f261c12251c385ca1d62728c7431ca146fe29086210b1514461868510a2d3114c53a8d24a28b06ac2f88f22a27317c432e5127a05e1fa2816d02d23e2375a88cc6512035444e3e287c10d29441e2f88afaa1ff194c77a50cf8c9e06549f650cd8bd215c432d922b0b19077618281dca1930c1483781dd868e41240ee83249cc3150c08745ab8b5e39842d550aba04e198a73ec4551cfa0912847c6410fd240bc3f5497d8c7a05d44be50858ece1d8434a507f8db21e6c34a5079814e027c0155073858a464a072c31901c9012e061804b002d41b6320902120f2503c816824d0186005a817c6df0fb61c540d250298f562462454c05b11513dae6fe911326890ef638a86e10d29095e02d802f1ed505560aa83bd04ae20f40db501b8c6a19727f3c6531fce196a80cc7f11e45405e35593e6a027052c89c500d9e321f2a803c04f1d2e12c435c87dc802f005c8174ee3802e3b8a802c0172419400e00b92be8eaf005c3ab4eb7802e3ada800c01725f53fee00b930e9fe7005c9564881802e22020e3c017038d3fc600b926c9107005c4414fef802e4852685c0171a152e6600b8b9891d3005c4744751802e1d427c3c01723c1324e00b8c929ebb005c91c4ef3802e3bca77cc0171df104b600b812c9eb7005c88c4ead802e3ab272cc0171cb13a9600b8ea49baf005c6eb49df802e277a7a4c01724ad246600b89188e57005c3954df1802e37c271dc0171c753cee00b940c831f005c0c74f39802e501279bc01728053cd600b90729e67005c99140e9802e03a2798c01727153cbe00b91448b3b005c2ce4f2d802e449a795c017219d069600b81a48d2b005c34a402b802e00aa794c05d03d2022a793c6c900be)) (q (ReplayFast.packedGroup 6 0xa08cc11904ae09d62728fc684af046426782df268a205c877805b243d046616f8f6b1f42050c74092e9211a038c7e389fb0a563f6a071c3451be901b67b68e8100da3d5c13a8fc709d21e0478780310286038c7d08099058a3e5402a898925d201fc2bf8f7f03c6054c14986cb1f66206417888372452452a071ce810f023c3c0a1803100b602042f98989009e3e547a582d1062a03040718119065e25841758fb30c223864430934481c70304018882d105e2094845881b01c609a40b5825684eb01b47ab8f6d25c213ec7a5803704ea3e8426c8df7211a3c3c7ca86cf10de3f4226cc2751f424b847a580c1028213ec35785190a563f6c072882310522454433874b1fbe4cb415c82e704da3e5213ad2e11e9603040a084fb0d5e1b5404c8f95040e42347ed851906320394413882305722454996874b1fbd01b67b6806d00ee01bc03d80791efe3c3c7e38fa101323e54018815303c6016400782c504ea3f4427f92e90afe13647d982f1258a452c36b83931fbe05e4438919280db3db474089131f2a4b7c7d0806d05e60bc47878fb309b300c430892e11e96051448e887f1fbd01b64898f9500aa13647e884ff1d024b7c7d089891f8e01b494b831117aa3f7c5b292e1100a3acc7a58fdb1e1e051497a4b6585860b145b24bd58dae4b125b2cf0f135343747d944d99d02244c7ca898909b23f1a4c4c05509d245ec96c834525d113664898f9513123c3c74092df1f420b147b681f10062017c26c91a69313015417985031d65244e7b680991f424b842a084fb1e963f1c3678fd110de3c3c17680491d6521be18a803d05a205140f8806109b238dc04587831fc620647ed908b0f1238644ed8fb28d9f0c5401e91251e1e0b440a2806116ca0bac7d989130c2307d40f78fd123563db225cc1fb1ed90e1618b8fda813312e478783851f8e3a0404c8fbf0f023f5c364869f057614fc7ef877517aa4f7c7ab44098a923f1a04cc09917aa3d5a04cc041070a3f1c25c8f0f00ea0aec130828f066a01943088f4b0086262409e84f10a7e3f7c367919310da21bc845920514ae124c7ed831106e214cc4d48fd7081202647e849a98d561e2493787449313010425c8f0f0c223d2c0218065070a3f1c15d853f029e3f7c367919310da422c52b84931fb60c442998109017e2622308c065070a3f1c15d89a9269512e63088fbf00660e147e384b910f140c685488aa8c23017c1c28fc7057618447eb86c92062464c6fe8fdf0a923d5a818c03310da23f4845911d075e295c2678dab9e9640ec7ed4bd5870a2bae2a08fc690f315047ab44b9866a0e147e382bb15d6295c7ed887909723f5a43cc05f05761b24270887911fa447225cc38509723f1a575c05f1353217c47e9193115518461c28fc70a823d5c15d92e11e961844455c53f1fbd184636792b0870b0aec0369031052e0e1478784d509b23efc7e892e11e960c540a2887f1fbe464c97a886d1fb6422c08b92db1fc50e1614b84cf20621b5403682bb11563efc02086a909a23f4430891671f660e14436908b255e295c24992cd1e963f6c1888fe30f1214cc34192d0870b464c1c28fdf0a863d5a455d0311bee146436a806d057609844a292e11fb63d2c4d4826d0072209c42f8f5711fa464c153c5431fbd0a5e81886d500da0aec13088ab1e1e184428482a71f7e25149708fdb065a3d2c4d4826d15d6217c47e9193052e3f7c1b2878519ed0a9e81888ab1e1e142430884b305762f541538fb305ea080405d48ab806622ac7a581451b5522ae019903105764b847df86a924a6205c42f88ab115243ac7068f57062214640a550319fae40c47eb86d50576098414784cf09b6134c26b8f0f1f7e3f443089141009210241d7806f10be3d5c47e8384a2833f5c130828f1e9640c426784db09a6135c7878fbf1fa21844021852d0812475498386490b42408288ec0330d3e205c42f88ff011e43ac1b886f4a0631a7c15d91408eff37f47ab46118daa0aec0a7814d1e963d5c18a8039070a209c818886d0a323efc8458df711de3f5a153c2a71eda1b4c949885f10ce3f4487788b3223a1dfc2db857f04061842153c6d500da3bf443688b924460a9c88e4bd59f8e0aec5ea82f522ce3f442f185b919592f567bf82bb17a9052e809814b281e042a893c6c71aa246ec47f8f6d21de1bc490c8f7ea1933db477e89009b1f07c40f58f6d00963dfa240cfb31fca12042398d8ea11f15d435345a3a7ae257c2d18e048b2312b425785290a4a1644318507f89be45b2839c013001e076a836c153078607940db502b808e4aca802c22501d24e421a3c46528260d1a7f8cea111ae441a7dec465071a0e3c07490c8868f1194182834705523ef40748225236d3ef62328305272242bc86441e78892227c45090271096198c0f3822e91471114451409b80d2026a7cfd28101293e4e301902a94c31114530422d8c7a08b22c3c03f0b0d3e1602f920e9efb07149354f7980be41ca7bac7f32419097e12f907e8de301143784f5da47241b264fc46d23f9142e2858c9e9ea30ba47bc4ecd83fa4bba658c64b24590e763548cb084e30e741384e578e62395a649c0fd192538e68f88ecc9947089465148a387ea228a04dc2cb013538ae236914699430a3c65044ab9fee12aa65dc7512009329e2348ff0962b11ac65d4a118072) (q (ReplayFast.packedGroup 6 0x3f8c1cc92cd04d600e47a5903b070906be00192431fc601541cc804f0d36014c9ca8fdb035e0c5c13541af8006014c9ca8fdb01ae3f449218fe3009e422c4808935131a136206bc00324863f8c02a804f0d36014c2d0880925d24e5428c8f951fb61de418b839904d6218c845890f12021c9433686f280bb000c9218fe300aa1a6c7d0805d0b424ba47ca80d701363c9c7bf8f0f03f606ba06bc00300ba16849748f951f42015402792431fc6035c78784db00663f1c9668f1d10be3dfc47e88b681af3e84001805d0b42015410481af1efe22dc436908b01ad06be02984af0d02055c03881f10055035e001805d0b424ba47ca8053272a3f6c404804f04da14b47a5405d9f42000c02a804f00a63f4402e84e309ae3c3c7e38075128a14fc7ed8fdf131a1dc447f890311fa21f445b8f7f03f602d454b814d1e963d5c18c8ea880bb0154376800324863e843648fe3009e1a6c0298e81244a026c53188ff1efe23f40ab805d1e1e01c40fd802b10d607c47e385a70b3237f42a38f5680bb0fcc659808505f90156027800324863f8c34d8fb300ba3e5412c92e900aa15fc2d082ef05c63f447878fa109c6017c99390a911fe24144838fdf11fa237c40f8dfd1f0a3d5c7a585490096363c2dc85fa80bb3ecc027800324863f8c34d805301ae06bc04c8fa105d23c3c019805d0b4220249ca85191fb6295c3bc831710c6422c48789010e4a19b437a405d81ae0ba47878033035e000c7408fd103fa3dfc02e81eb1c5e0f4c6d541fd84b6014c0ab81fd00fa00ac0f88517229d07c6029880903ab08ec86a41af81ae01b40018e8105d207c478740d780063a0406b8f0f035e3e840ea81f189c6136c7e88fc70b4237d42e4893b101107560278cb2835f035c7878033009e000c9218fe30d36017c0d781e104163f442719179264d06be06b8f0f009e06bc60f8fd0835f000c2d088091d0206bc2928529244d06be02985a110120674296852920cd035e0018f5100db02647d0404f80060ae40278fb300aa3e5416c82c11e1e3d447d040558d7a4b52027c2b90006014c17082d705963c3c7ca8fa120561af49748191051500c605e8fb2800700c40278f9500aa000c7ab806d1fae3db406b850121fa3f8c759814d05de0b948748fb31f42383c7bf411785720b744d440d7806213f406b40e5a23e3e8206bc04f1f2a3a04974908d0c8a035c2d285ae81af013c7ca92e90afe07547e3806d1fae3f4426b80031eae00c403786bd00aa3db42bb859721423f8c061869b1e9608dc06b82ef25360a2c05c8f7f0726078433740d79fae3f447f18fb305ba07cc1cd8cb3172e30146af80ab04e62c8c06b8cf88063000c7ab8aeb1e1e01b47eb84db01ca3e8402f82df1eda00c40278f95022e06bc7ed8779132207c44fd41af9eda00c402a806d1fae42cc4f68fd0822f01b47eb8f6d01ca3e8434d86991fc63f6c08b8fd11c361f3c40f8fe5120e414a072c06d1fae0b7c7b68031009e3e540728fdb0d321de40d78fdf0d8607547e384db13f6018437a81f1828a241c7a5881f265248747e841d5800621e20d7c0e51fb601b47eb804f1f2a000c7ab8f6d23520b8c7d9840905be136c363894127d103960018f57054e01b47eb82df009e3e543ba80e5103e241c10384cf0df103960368fd705be013c7ca80551eda086c10390b31f8e133c7e880612439013e0018f5700da3f5c7b6803d05a603940ea8fdb035e240484583af11de3d2c188804f0a6a404a0d7cf0f1fae0b4c2a08fc7035e1dd415341d59e1e3f5c169803d0ef2295c845890115d606be26d8b9e81cb3f5c16980e5211624044a28fdb0ef206bc2748fc6835f3f6c7eb854904ad039616983af11de295c7a583111fb614d48ba400381ca000c27e8f0e8007039426780031f2a02647d0806d1fae0b4c7b6803d00b6050c4548e2f03e2206440f8f4b1fb6422c4838e97035e3f8c8148fdf0d861dd43de40e580063e5404c8fa100da3f5c1698f6d007a039419783391fbe07547ed877914ae422c48082b31e1e050c0f842b39eda00f40368fd71d0244448ca8fb3077613a47e382b3222a3dfc7f181e5268d13a634f86c70de50ace7d9806d1fae3db470088911fa107c60368fd700063e541698f6d007a295c433881f0ef202647d088a90d9638542718f7f1f8e38047e841d580063e5404c8fa100da3f5c7b6803d01ca0ce47ef86e3065e0b4c34f86b520763d2c0a080c1075e0c540ea88670a32207c256800f00920acc83e8f0f05fe1b2c1ea8f7e81cb0394787805b028607c47ed903b1e96250c717877509b613667ef837d8a7e3f1a0f8c2d30ef2295c18b837c81cb0b4c02481f11e9640ec0728fdb1f8e295c84589010a7e095e4c68fde83e30b4c34f81410182250c18a81d50ef214648ed8fda81cb1b1c169869f20763f6c3bc942b14ad000e7b686bd000600dc0188f4b1e1e13f449c40038d7a01540368fd71d02000c78780e505ca01cc4e48acd1f8e1b8c0338fdf03e2133c90f8edf11763d2c90283d90e963f6a0f8d08d0aa63b82072c0031e1e1af40368fd71f4237f4436882509fa251484689391fb614647a5814101820392001c6bd00aa01b47eb8f6d1d02050c16f811903de078c0f88fb31efe3f440018fa11bfa21cc40f93b7099e1642001c3d505c64bb403e82af23723f1c19786c109b6) (ReplayFast.packedGroup 6 0x15047ef8fc709aa0184046881920ca1a947f180a11fb60f4c2488f951e96013459040a18d5a2bfa027c0331e1e00bc7b681ef03c63ecc85e8f7e806700bc7b686dd1d024a647ca80331e96013c7ab8509202e3f6c18d80011f7e147401f81651052219c8b982711fc5013e0198f4b00023efc74092991f2a1aa436e802f1eda46a47ef8509202e3f6c28e8931122222cc8b985871fc500ce0398509139500be01786dd00023efc74081191e1e00d401984cf0a0a13bc7e88fc70b72018485e807d1f663c3416d81f51f2a41fc0488fe310321ab484580e30e0d00ce08c8f0f005e16dc36e80011f7e3a0480b8df51fb63f1c26a804f1fa245cc7f180d71efe00cc7ca92d71e1a3ecc03c82db01423d5a019c0011f7e00d40908fb3258200cc82e80e282431d2416a93ca81af046478780011f7e00bc2db8df51f8e135485e8fb305b632ca027c1191e1e00047df802f0b6e37d47e384d50dba405c7ed825b1d0216e485e807d1dca3ecc78680d705b607d47ca8f570f06013a08cc02f0b6e142c28492411fa216d42dc402f805e4b5c7ca81191e1e14247a8411980023efc85e8f7f006622c445a88df101e038c96089db1fa23f8c26f81eb0b0217ea071c0011f7e1e247ed82d1151100ce0008fbf0d52026c0198fdb0ede1e147ef871305a20c5c7638a88806700047df92c10065026e0008fbf0f1233f4019c9db1fa238247f1402f81363d5c019802f1e1e3ecc36e90171fb6035c4b08fc705b6028206bc6dd202e3f6c7d980011f7e3a0416d80d71f8e02046fa91e91e1a14e42328f9501c6137c7e889171bde45cc2e48595254610f41c68fe304660e647a5832b1c95038e80b8fdb00b600044df8fbe81af1b7480b8fdb014300047df84d5006a22a440c8817211643bc54491c11f2a4cbc7ef409b806600bc7878fb30dba00047df8e8100f246a47868fdf05b63e542a090171f8e3f6c26a80610d9a2a2487884ba806700cc2778fc6806700bc7878061099e3ecc0008fbf0a0a3f4425b88b9118241944108e091c623f8c9848f94805f096c039804513e60cbc01785b502ae1bc426784f7005604f408f8fc7017e3d5c03391e5096d00be03989f30dba1d6423292a307d61424022825b00e61b743ac838d005610f44f984651d024a647ca850b1fa200047df8b2d0172047c7de802f1f8e490489e8f33024100be25984d10bc632b46ae826319e900060008f0f00663f5c01791251f4100be017800300663f5c8d58fd100023c3c281809b0b6a16e42f18f7f01323e5496b8fb30586328204dc0331fae0004787805585e600e604c8f948067000478784fd007100be0008f0f1d021e0427580391fad000600180011fae00bc35780531d0213ec292914f095d00be00180011fae1abc02984fb095900060018039099e00047d080551f8e1b1c017882b1fc613e47e880331f2a0b64470893503ea07ac47f8fb31efe43bc03e83d50e064292019c003005e00e427c8fd100023e8402a8fc70d8e133c35e81d501c64c0403e8fb30afe4fbc7bf402f8072133c00184f90a5a14ac7e88f4b1fb600bc7ca82d90f0607840f5809b1efd00be294852d007213e424f849d00023e84042800300a60754071801b00fa085c833819c800300e426780030d920b34000802f1032205c84590ef0066127427c84e50a5a14ac7e88fc71e963f6c90c826d1efe3b347ca4033805e207c48382cd0072133c001882b1fc61a6c993402f80be0b3401c84cf000600bc7ca80330122078427c84e51fa23f1c0f58f7f013620ac9188fe28137014c24e852d0a52419c86a402f8072133c7c28f4b0a5a09640018001075224fc7ed86990072133c3bc80a11eae012c7bf93d311fe43bc36493010b423f4490c8274800300e42678fb305c21bb4042800300023d2c0178fa105fa1b247938f851f2a207c98481f0805f00bc01c84cf00aa3f1c0308e2f1f2a075403c807d1eae3dfc0f48118800300e4267800301360154000409b8dda02147d98fa105fa3c9c7ca825926120f647f18fdb0d361de404d80a100bb3dfc0258f5680033ecc17080d703aa01e47ab8143000201747e840d79f8e3ecc12d81af1fbe0b8401c86ed010a0bfc8d48f570286000406b41d585be01547e386c704b600e426780030d7a038c7d981d51e9600bc0a2910283ab3f1c3638039099e07547bf805d1fa214b49f7857f2601075616f800300a6055c025802b1eae050c0008fd10b4207fc0ea930080033f1c3638039099e000c0fa80010a5a207c41581f1920e48947f141af85be1b1c01c84cf000601747e881f5217623fc48390ef103e48648e093311efe013c7ab40e385c64b5206bc4f91fa1017627c803880ab139401c404f80963d2a01cc00300a6490c7f1869b009e015401c8f0f00ba3e5401992cd2116240406b93951fb626347ef80e322a60df2071c4db06f9035e02e8f9500aa000c9218fe3009e00e47878033259a422c480886512460e642bf85a11e4a138c7e8405d80723c3c02e825b0006490c7f18055009e1a6c0298e8125d242342bf85a101c63f447e384e303ea1b1c94290f7172e3dfc017817f032201f47a5802b01e237ca01cc05d0006014c03980391f2a1af497482e50516064405c403981ae3f4402e8055009e000c9218fe30d363a040d785a70072422c480893511ba3f1a01cc0032486)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c01a80011f7e141c8f38fd103c208042c092851efd00d60178fd700723c3c16f806500023efc01c8f0f006a241c40f806d01023f1a036c0011f7e00e4787802f26563f5a034d32b1f8d01960008fbf005e3f5c34e915300ab1bdc7e3804f805e3f5c36188aa807300e402a8cb2807301540178fd7009e3f1c36380391f4200047df82e505d23e547d980651aa2425486440659efe01ac0178fd7000238a47df4055805e3f5c02a805f85a63e5202ac2b9009e00e47d08073005e3f5c000804705ba045c7d98fd1017a4a6c7a885b90b6216142f18dae809f00e47d08073005e3f5c027805500bb0b4c08b80471f29015601c8fa11bea013c2e8805d23d2258402a8f95008e3b84815812b068e29741424055809e00e47d0807300ba48047b6896123d237d42e880551e96010c6018fb32546326202ec0391f420b947ca80551e960ba47d9804f00e600bc7eb80011f7e14fc0a78fdf23d648447578f6c80ab00bc02e8fd6809f00e47d0802f1fae01541728f95009e3d2c02ece171155013e7e880011f7e015415c80391f420b947ca82e91f664a4c7b686e91bea01cc02781fb152d013e0008fbf1fa20b947ca82e91f664d047f182b925263db4020804f0b6e01cc12d8f7f27d617840f6857b0af200ac061805d12022414832908b1076237c7069191015617f428c8fdb0cae246479c8f1a80bb00bc7eb80011f7e484437c8fdf0ef224647ed40559fa2013c01c8fa11bea16dc039825b00023efc0178fd70d3a3a048f489610776119405c80b7038a44f452e812b1efe17847ab80630af645c40158f6d1e6604c2027c02f1fae00047df8043008a011c7a58f6d1f2a160c52a4039805e3f5c16380391f8e013c8ee8f56809f00bc7eb80011f7e1a7401c8fc720c60a9a01cc04f00723d5a027c0011f7e00bc7eb869d00ca40c201cc07500723e54023802f1fae1b240008fbf0d3a15247ef90a924220cdc034890111fe3dfc83288fd052a0eec27a8fd1029a384425c80b480730a5c7e3802f1fae0b0401c88ff11fa0a3c29f85411eae019402e4039805e3f5c00092511f7d00ce3458744805f00bc7d0803900be1b5c7ef80331e1e01549508fc7008e013c2848eb30e1a3d5c3c491c112363f6a02fc05f00661424787405f80aa4b0a027c05500663c3c0008fbf099e017c7e884d11f8e1b6c0278f950d623fa42af870880ab00cc787802f00aa3e8202fc02f1f42017c7d9804f1f2a133c161802f00663c3c0238eb30d624cb419d8fa11f660fbc7bf83bf07da0d2c645405f805e3e8401c80331e1e459c09e84cf05ea08340178fa10d62011c1f784f30e1602e47bf8fc70dae01bc7ef8f57023633f47ed4033805e3e840008fbf00663ecc02f84d509be3f1c7e880991f2a1ac44f4405f805e3e8416280331f6600047df802f1f4201b404d8f6d01423e54178808d00be28a4350808e8143017c35482bf1451026e0198fb3005e3e8496b8038811f497c7ed408d805e3e841628fdf00da00cc7d9802f1f42017c0278f9525ae3db490e881711fa3de2036c02f1f4200e40368f7f00663ecc0178fa100be00047df803525ae0bc47b681e3058a024440c881720ca23f43528f791fc63f7c1d5925f1e96125c7ed406d80663ecc0178fa100da013c7ca86b105e23de47ef878521e901b67e889171f8e00bc8c78fa0806700bc7d0805f00023efc01a82c9011a00cc439881f117e38cc0488fd103d23dfc48b806c811b00047df8035005e3e8426a84df1f8e3f4448b85411efe0a4c7ab403380663f1c0178fa10592017c046853f00b902365758033809e3e5412c802f1f420b2402f80011f7e00d447b8e0b235e3dfc19783bb011a230441080330122023c7b681e1027a01440ab809b1df2294a04dc1431ead023601780e480db447c7e3405d9f423f7c19d92c6809f01b4017c0011f7e1b7401782b905da0b9c1758f0f1f2a3ecc01a804f099e135426f8fc71fa2245c2a08f7f1eae07a49a2881921164b3407192d11fc5013e0278f6d00023efc01782e71f2a1aa41768f0f05d63ecc15c825b011a3f1c0308a111e96017440c908b013501760008fbf006a22a43a4805c813700047df802f05ce3e5435482ed1e1e02347e3806114223d2c01a82eb1f660ae48c884931fb60c4429991ef02963f7c4a68f56811b00047df802f05da3c3c01a82eb1f660b9c7ca82b9011a2064832908b1c1a464424992cd0a323f6c1888fe30f9e47bc7f28fdf0eee13bc0718480811b00047df802f05da3c3c01a82b9010322a443c404f80023efc01782ed1e1e00d41758fb305ce3e5415c81ef011a219c40f93451eae2bac019c4d527d100be04d8f950102013c0198f0f00023efc0178f6d007e050c1688f570a823f1c26a806107a625243398fdb1f663f8c3c489da813702040198f0f1d0205140a18f4b1eae013403c8b20811b0b543694081809e00cc78780011f7e00bc7b6803f01423d5c02d8081116a20849a2808d05a2135426f8f951f8e26f47e840818142013c0198f0f005e3db436e80011f7e02047ed90170136133c2828fb304321e4416d8a9b1f2a199c0a8408180663c3c0508f5700b6013c0178f6d0dba00047df8e810d424c747e8850522e63f8c2c386a51c6e147426a8f951e963f1c02680811641028602780331e1e00047df802f1eda00fc74080792352) (ReplayFast.packedGroup 6 0xafc7f54257857a0b2478b419b8046066c0d080ed1951094e428856c847710dc8274237846e08ec59f8175172908ee0b5816f180108de5f38b7702da356a119c6b30e2e009a003c0072009086e00389ba840f001c4e24203800e274a100c00713b907fe003898e8097001c02541fd800e42da0fdc00720f107d600383bc83e3001c84241ef800e444a0f5c007205d07a6003866883bb001c0ee41e3800e40b20eac007144d071e0038a8681e7001c0794017800e005a0d7c0071dc506960038cba833b001c801418f800e43e20bbc007200105960038ffa82a3001c7f9414f800e4a520a6c00724f9052e00388808293001c0e34137800e329a090c0071105046e0038fee8233001c6854117800e2e62086c00711d10416003875081d3001c7c340e5800e324a071c007140d035e0038ef2817f001c77c40bd800e396205cc007214502de0038ea4815f001c6eb40a1800e1caa04dc0071be102660038e3a811f001c79d408d800e063a040c0071e7101d60038f3680db001c79a4065800e03a202fc0071e6101760038f2e80b7001c2ce4055800e247a027c0071e5500ae00381a4804f001c34a4023800e00aa00ed1bd0fb1005623684690561001e00e8007057200543c69276803b013c003825b04b2286c91a4015800e096412d90ec800f001c327801513ae001c4a5801d00461fcc3c493d8803b096412d801d05f602bc54b9066802b275c00380150fe6008a00ac0150d1d008e0a49238802b193c12e868104b61a4c12c802304724f543da933f1bf22a2c3c38dd901560bea003c05f133a29644eb80550102262c00382590ad63e7c00a904b029202340138ddf14de2a2c39b87b31f2201b49af402784b609641f98a3f05f21e1c02e401587060054013819b0ad601d4224825908ea377c450884b00b601945168a2f0c721cdc7c8937280cb15ac03a8259011e0c547c88f5f0e6e0192047c44908ea2284425935f045618e40b5897880cb05ac4bd40079316019452c80810fde005400e802704b2008c12e808f21ae42440ce810d000e412c4b78a7d02da02647af408f802a009c0cd808f146205ac4bf408f84ba09647af808f01333cfc18a89fe811f09647af825d002a008c086873724da3da2040c9d70102252c12d825901560b3c17d408194b2020402a89d7011e3d144a5408f933a0fcc546810504ba25944ff808f1002221c1aa8a22811f112451589a51bbe154c4d740818102296454992b706f22592046c25d002a09640118f970ad60c5418b8f4d1fba1cdc08640818d121a4c34690350f96410202ac25d0b260154046808108a2265c4a78887248d02062c9808d1472116404089ac811b3cf495f40558b26096402a89e71f3e485202ac455011a269402a888706de26da046c4531446020653a894a80eb0dbc2b5406d8c7218f453b406988761faa032ca5912a22a3202fc04f1bfd017600a80271daa103c0ce92ac80b725d4535405588a611544d3404f8abe252a020c2771c7900ee14f813680730f841ed8442806b1f343df403182a6018c401402f80c6030437d4001806a00bc7eb80011f7e00c42708f0f09a63f1c03a84dd1fa2133c02e4035805e3f5c0008fbf0062134c7e3853f1fbe013c34e8775121200bc7eb80011f7e00c42708f0f09a63f1c01a8f95008e14fc03a84dd1fa2133c01c85d11efe3f547d086e91dc20b942a091c312c202e452e8347250500e60178fd700023efc01884d31f8e133c6fa8fa10a821dfa01ac0391f6600c426780011f7e00bc7eb84d31f8e013c26e8fd109c23c3c2418e8104a6010401d820304123dfc7b6815321be0e5c42f886511fa20e495581771f4208a46fa85410a723d5c972803500c63d2c4018043029e14c405f8106807700c426780011f7e00bc7eb84d31f8e13847878075152e3d2c01ac02f1fae00047df803109a63f1c29f8fdf0d3a1dd401a4039805e3f5c0008fbf0062138478784d31f8e14fc7ef807509ba3f44267869d041a2a5c7a5877526b23e5401ad2af062a218c43e8ea910f100c60188f0f007200047df802f1fae1a7401a8817103e43bc48389cf00a900d60188f0f007200d40178fd700023efc01d84ed0a8212fc2618fd11eae016c71691091eda07840f591891efd00ee0008fbf00623c3c01c802f00d23f5a018c039006a00bc7eb80011f7e00ec7d080991f2a141c2788fd11f8e017c49a8e1d00623f8a02fc03509e23f1c01d92551f4100ee01a802f1fae00ec3638064807700e401a80011f7e00bc7eb803b00be1de43be8fdb1fca141c7e890550f9e3f8a02fc03b007200047df802f1fae1a7437a80011f7e00bc7eb869d1202419424c857f11fe43bc01c80350a0e13c47e88fc720aa384490c8fe31eda3dfc0fd8efd02ae21a47ca403b807200d40178fd700023efc01d80411e963e54172850709e2053c7e891271f8d00e602f80391e1d017e01782df1fad00e60178fd700be00e47ed80811f4201cc0368fdf057200bc7eb8e8107b21adc0238af71e960a2c566831f05ba1ba47d98fc707460f3476f8e9306823d5a040c02f058e3f5a036c02f1fae3a0416f82c705ba3c3c7d082b51f6500e615c802f1fae00047df82df058e0b4c16e8f0f1f423e547d980391e9622bc2488f5723523f7a01cc0bd1fc601cc01a8e81056a3f7c01c806589e23f1a01cc02f1fae)) (q (ReplayFast.packedGroup 6 0xc7e3ef81ea832b032c17685e705ba060c32782210c62145c28a8195097e458c0fd81ef0a1a0bfe35686ab267d06562f382dd0442193c31881950a7217720cac2dd01960884327863120ae14543e2802b0fe60884327863105ba060c2f382330a7215b40ca85de81974a1c0c1406d804a08e432482210bce381c4c085f90be229945198a8527ae415c2b98207066e032c3188a5b1372031c22284030ca611540368987098a069c9bd41838306260216eca850bd229fa061c0c3042241440218022832b070c07941838bee29fa065c5730306065416e80cb011e008c262937a85bb15cc32482210496419c909808e858f120c24486350b150ace2b9864905ba1ecc76a81971cbe40ec2d94025804a0bca03dc7c905fe2872012c99f004a193c1038a5b063e29fc17289b900f62a543f993d90e521ccc159407b88aa194c31a848309121fc480c807b015e406c4798379119a259c2c582c703ca260218fc99f063e0b944dc431f863e2a5432782210ae618c419b820714b60ce477b8981067629043e48a1d0682069c17f434188aa3c8c31b834514e10cee32981a927520ff41bc8e7d0c6e259c0b1864d14e10ce6327820714b6115432983370f661eac3d78a33088a07c450e8a4107ea261c0d4823913010cde324820705ce0c7e3f993d91bf21ca4027831d8eaa482a18dd26108c2415c9eb804b04990b1e11c905f058d0bfe2a285e485bb193c2b987b3032e18042d74025804a2a1212cc64f040d048e95b896682371224243821f0ca649d2012c99f05e6009409182dd27ae19442418489090a058c0c3818b02f60bfc1768a690b16232c46985c3034e120c2448487023626c410f825885bb00949eb81630316415c06782dd14fd0bfe11982e114f218ec536411d823a092a170c6350c6e29a2163c2ed1ce10966738889a8247417c12c411d8246047401142b1891212141634259804a08cc15887ef14f60b84328825885cf296c3f88a9484b31fbc9ec848304724f5c82b81630a6a39b4738825885630094241848904724f5c0b182f30ca20ac453f425994fe120c24484870c6a0962158c63505cd00960128980850b048c9fc407b8912121c10f9274804b00940d5807b130a06b44c98467230902be24484870cba0bfc478842f085a226a03dc02503560ac453f89b9035a069c520924527ae02bc03d8284859b0b3435343198f522a5217fc489090e251c218843324e90a1624184851f6e16847e1402585e619441588489090a170c46c8847050a267c17f87ef004a26e48cb83f31b89009617f82b105e6267c3f7848327ae0c646fc8a4d004a16a47dc4319890a122432885c311b2211c9eb816308e607da18bd2a912b10bfe1798485091219442e1881111ea185a166c577017d0a1624284890ca2170c40888f511b2211c42e821f059a09147228433050a18cc31b82ff132a086c4cc42ff85fe0c56526821b14d10bfe122845b089e0bfc51d8a09149632c40ff42ffa042058c0fb83f32342185a17cd1cd017d0bb63279007046a014c41584b10d6a4cfa173c58b24561962158c2b10466122424282e71336261432882f90fde0bb217cc233133618d432882b1130a12242428a130f6e0bd683085c085e708cc54742ef88ea296a176d01b11e2234c2e181a7233d0b9e17386350ca216dc2418489090a0bb46fc93d91d1e1e8435985891196234c2e181ad01c626aa176c6350c9e15fc11984830912121c3f7901b0c1e23c447988cd0b1616240b187a1047a4cfc74b8ec31d7e226a173c233136a0b968cf905727ae012c8ce42b184661224243821f059a19540d582b111b2204442e82450866239431a863b1336294453687f70f52417c170cc1b12b90b762418489090e0b72119c7fb04650b7631d82db8a4228342c542d78906121c06c863f0a410b5646488531bc108ce1198a5a850b1224242828485a732bc38242d18fea4efa167c50f213e15cc1138225059e070c264937a859f023401184a50b590b2e3d99046858f06cc72290c50b8508ce119854f14e10ace0f7915e84b34a9c2c5423384b20b1c2d1864304421554241848512be1fd41598d1527b2402429f87e50dca1e4c3e5823323890b1e12c87ef27b21c7c6fc87a1058e190c2418489090e18ec28f88c5119e16242f38664858f168c53f42598596267c70285e704b207841668a850bfe0b1a166c655056243149aa4259933e0b0c1658e0504b21954166855d12790b36302855d12b509664cf82cb1c0a087c2aa84830c821fd416689810c12096473842cd8c7e120c244848711c6231c9e6851e85970b2c4cf89b908de3d72165c2c30aba259a0f4c46d03d10b261618a70858f29fc4c08483091218f40b687a70ea50b161c384111c4d0a1614288d50b850b0e2418487210e18fc42642bf843e1224243862310ba091215ec57903e10ad60568214856711a40f442b1891212140d585c2854f0c74084429f9daa1ecc7584297852e403c26a9014852f138426d9008852b143c65890cf0442191c318908f023214442bb802701ae3b248e984cb00450a4e46b92f685171ce43f993d8850b121c2448896845711140b58877045509d67d28fab09a63e9a138c27107f20ff46ac427196fe0fd45c9426d9b6617d46e1425d82f603ca12dc647040d096632087db0a563fda10dc4630c96086a12bc2571e42) (q (ReplayFast.packedGroup 6 0x33aa19bc36d06e23682198c24f062d0c6667583791a0d0c5e18b8d2f06f2351a18bc36106ca368218ac44b04610c4e46b908685eb143c90493ab0c610bce3298c7485df1db4715845e806335241ab8d088007000c018402f800600ba006c00300190b76001880285af000c40342d582d605b46b3412d88d6088c39d83051c7e41246dc81010259051e419814685930c142358223193e1d7487184430e1e1e6c1f187ca825b0264777812c858f3904751840f1dad0ad628b922083b73bbc1a181da85630ff474d4233952208160a092f884070db498541f5a21a3a820aac29d067a044476d412383523f9a08dc46f044619fc3fb8ded067e474450940f390ae2164406888d066102de8c390d0815f192c823850f0e8618c43ca904321621ae484d80130af900d63078fd2804b09fc1d9400b860a3942004c9831bc500163f9936e8007000c52d8009004a00141648122800b001454a800314b6002409c83631449001644280088007000c4dc800505e6379c005825b05b9002e002919f01e64ed43fb82051fa5002600189b8800b096c002800301e60bcc01280090436185c4bb896b255223cc49e88c305ad0026238800301e60bcc012861711e6230c466800913660c5416b831680130bcc1638024800b096c0aa4003804a0bcc31c80f30016046c73c80050012002c01282f30c7203cc08d8647040e10bc329865d11e6212c117816308663c8c2db8483090a39c473a85cf000600d40578a5a8017001400485730c8e179c0059289282a1f643d580b70fca482c03440b783d607d42ee400b8016179c3f9800500120bcc32980f3004a18e454a865f06c64be44788a2506de0444813846d1402198c83781a70fbe462a004c025016e080c00484490015080e05b84550015002605b800b05e6194c07980250c72002440a8662801302dc004800b0bce0bcc32980f3004a18e40d3820307e60554109816327e608ba101c2f30ca603cc4fc802480171fdc52d4009800a0bcc32980f3004a18e41198483090a046c32e8ef11e4623cc4258231045e39e47388e750b9e139c2e486150b6e3a0c01a8e6b090a39d4005800903c249746ee813f040606dc1dd83c51cce48248344203890a39d433a8671108220fc496881d0f7e1b2c1dd83c5057247a47334035801219c41e1906d108600d20c1c0ab042902de17980f3004a18e405b8e87023502de07984851f9203cc2418fc1000a12fc05b415583060bca05bc02505e618e4329848709120874101862310a6229c42e8899000a16dc079867500120a8c05b844d1bc208bc158937308aa11d433181f3062610d41ca815485630bcc15885f506290ac6522821b14bd0a8e4b984a91fee1ae43eb40b785e627dc2fa89ea800b0bcc00280b705b9080e0798e86816f0014179865301e6009431c821d0912121c54285f113020ac41018163032208bc51988491096409c44d88a11c8a10cc5208245048e0a8c0d38111056a296c23a840113b23a74512836306aa2a5450080b705871fcc94442b58c8e03cc24187f7066e16a476842b18c8e0094224844b14b628cc3d9833684070bcc32982b111f6080a158c2f3000a2a142f889810bce194c0128639043a1224243885d114e3914520820311e2226c2198245034e084c151c0f307e61054177420381e6009454182f2800b2a14161857f004a0bcc31c80f3023610bc329865d11e6212c1178163046210cc79181a711e2234c7788675001600142448671090a451415885c10f6e1ee4493892f106e20840bc89811482080c52d80af07e610040a083ed13b23ca44b382a3054a02ac6f482b509990b0e01282f30c7203cc08d842f0ca61974479884b045e10cc46688f111a619d42448671090a2a148a282b10b821ee4493883712420b0c8998a7e8587009417986390cea120c0058005091219ac0bc87a30b110ad630582b48407191c07984830fee0cdc768859f1dcd03ce161846305aa03cc3f782f305ea26e432981f10d0a1a2c0a8820305ba2a141588a41017a456a17ac2c308c60b5407987ef1426096c3db833905ea0c6454242f585e6194417a433985860bcc16e8de703050c663b0820285ab1a4416140f385e619ec33c87ef004a18e4241848702a229fc07987d70e3e1cfc39e8a0105aa29c2079c02505e618e43d08075146603cc468913285cf191c02787d485870bcc173876f14b60c6453880250586157c4b342c782da0b1a16ac2d50a3d0bd601282f30c72122424282f4866f1fdc3ec42e1889206cc32a8986859f1fcc3ec40b98af23b2a034c069017218c438b87da857f1d3c7ba41958a2a1cbc80e40ff8c0603ba07cc8311cc903ce0128483091205d42c740ef8c8a0b3a012c233004a2a3a065c08f0491026e4e8824a804b00944cf406d8db20bfc3834025804a01b4065854d0bce060c16e80cb01e60884327850f0c6215ec1038a5b0d1a26e422a865320ae03e407f80ef260a070c2f187c5063e026c9698d1501ae0afc1b08635142d03ce110864f0a1e18c42bd8579097e131c264809b1a2a03bc11a905b03121acc3da40ef81de03fc01140cb8bce060c16e868d1372193c1038a5b08aa194c110823305c20bb406581950c560afc8e284c901e614fc3f287ef0fe60f1c97c40f381e6415a15fc483091212142438eb91d7a225c42b824702224b4c18f9335057d) (ReplayFast.packedGroup 6 0x1ee00d819f0cae108c13886151f523d846d8829b046d01c63628abd155205ac582401b803601c42b986491baa040c301818b08be08f407683c3170501c600d807b038a1f2432b915120ae193c42880ed00e201f42648d4b0bc501ee145807a813f155c982407d80460e5403e407b8036094c30384bf00f6062442881611706178c31285790f8a0f8c04f8215083a0bb41be850d23c64cfa0b0c3a700361a344288b25034e2b448d28b1280f7094c25f801b0c0e195c03d85e30a9a0bb4256905703de03b417f83be80fb061c11e407b88ce006a038c2210af605ec74685e502c21514967401b80e21dbc00d82210ae619243188dd50b6e1d6c8a88515078a381c898902120ce0f7c138842303363ebc02c84c91f4e1b3425e88bb240a1d1c3898fad0e6a1e1c19181ef01ca09d48ec4071803608842b986490c6237541d385b7068a145c70391312042066c02c84c900f612e413884230bce32347d3937b099e12dc00b807100fa23047a98f051f3221d447c401b8516195c00d9057032618548c1864f27ae06843e487c10f8a172c18f837d032a4cfc0ce89f104e212ba0d0c64f0bca18ac2bc857b03420e5424e93cf0fda01e421c850509820df4760819c835f044425d41938036094c5c181af0c4a15e40d087c5063e01de1be91b10339012e21182711f51006e00d85cd0ba6195c8c1861527ae055c939864f20ae12741ca87ed032a01f428284370dd601d40ce83ef06f9006e2668557099a12fc26793d702ae0e9c218804b0f921f043e285d9032641ec7e9807700361f7c8ef819508e5064e188846f1d8a0ad476b8193008a0144029842304e23fd47f58ffd1ffe3c8412b848c8097133425f93d70cae458c8ec86250a9a0684833849d00963c6a266c3a70862094c3f98fd284a7195c12944bb8ca64b9a0d7c5e1035e06821d3c3a708ce12ec2b98dd50206180c2ef84bf08bd12ee1d384bb095a415c076885105da119c26684d10bc2178c2bd84c90729134642884670516195c0f782ff1e260efe2ef856d0af60efa266c28b10a20e9c265c607052d119e0e181bb08cd130e30b88f1204e3504562865321fe091c22a8c2289774f541d3c28b0c9e08841d385731baa0acc318885122624f5c82b819b099201ec13884230972179c2ef804b00e23d4c0a18f0480f7074c03d44b98cae09c42118fa9096318042b643a78c9e088432b83a7095a4f5c93981a102ae18c403d827108462b54257cf770c9e0c442db86152306133c7d385e500d612dc3e087c5063e07bc45c837d1f5e1a5c17f890d1f5a3eac3bc91f2895b1cbc979933e89230d841bc8b70874f0a2c1d38491093f121c97544918c2e127450e82e5074e0a2c24888f1204e0de46c6849906c22d545b844918c2e23c481382e5074e1244632449d8c9e045c3b3933f06fa0c7c05c447386fa06721d3d3d70302503c82b8221060a11b481c83a7267e1cfc1aecf5b13bd0ad615a80e884eb1804781827506b90f7e86983df04e311cc1388d7a89330de41b08c40892f3194249c6530cbe23c48138491a1fe34d2244c37306f232fa243c379090b0d846a744839a6a185c478902721fe3192239c27108e5120600085d31f0102863ad915f24161f0405081a50dfe1e3a1efd0d307bd11ce5c384031aa50fc68d483f088cf0e5482b41af8bc6119c26281af20cd117e22f8e2287c7062456c83e288cf18942f04461881e4b2a22fd38f1ded10c62188b2a87e30e1c1f844358e821cc4013443380aa143220ac415004510c62fb8aac885b073c0478f2d01990a5e32b856c850f0a5c14344159e5a48fa204c37d267d0fbe2bc879e87db11146f543c383860f0a1f1c23d072b03b41ca43e18e7e1ed21edc73920910f6631b8d9887ab18d431b8dba834318942bd9067204203f40d043d384e6242a1e6c6350c6e31a21e3c60720990f16182846d0eba327c50e87c10f8a1e64050804103490f0e0dd8022877b181c1de43bf83f614321dec02303f64f120d7c0ed035d0ad605f81cf011e3cb415a43af8ca6205487f43ab974a3a846b5439994064dfc1dc433f84e6411419687cf1d9d00ce32782211bb20314221887b26764cfc33e8032862f14342b6420390f6118c22141e9a70600c20acc0bd12a5006e00d800f034100c6018855b006207a418b40319b9605642a88b2f04060cfc3f7906b00610cfe1018da302b20e643f7936f0c521ce4597833f121641243af804d0f1e475489683a996420d2a1ccc7ef165e41ac327936f006104b657180348133411c48586bb0e6e41240268305044604b423592a5088631fc3cb80991cae009a101cda302b20e64597909904050e6614583988737036454843998e722cbc19f90772092033c60c8a9118e90e5e0a786e520ae3a9c6ec80c70a950e5607e8022870b0e0c6d14317862e2cba1c1c7f11b990c668358d2e81f308848678cb1211e0b340f880f904950566597815906310cf685a8fd2866305bc0fb4159965e05646cf83791b910566597831702b20cc46d183791d22305c31c833c82b32cbc18b846d060a088422193d720ae503c0ac876d13bd0df639f872f004d02be08080ae8683103c1c3937d20461ec43d68136867f0d846a4433991f60cde2228e3486330cdc18c420384060ce2177c30505dd0cf61bc8c17046631ca19dc3e30f363aaa19ccccd06c2)))) (q (q (ReplayFast.packedGroup 6 0x143203ec3df0c0603bc14b40739666019e2428da880b715cc32b805500b6180c07791630ad9016e02a804f00b6108c13885e71cd20d1425c404f8c8e28743b08767009e1f74894837c80ab191c2b987c10f8a1f7c1be819500a9016e32385730bc217742d584c70f5e1eac02781f10329015602787dc80a712dc88f84b500ce3e8c3668f59266e3f8201cc1bf00c1004600d80110072015402d93a115a2194c029865e80b7181c25f8223037e11bc8ff919d013618942bc857b025e1f143e4928d06fa07ec81187dd03de1ab4219405580224c1430b8b2b11e6212c00d804280a723cc4258b2b00872afc8998b0a807f194c32f91a511e242ac5864011807e25cc029801b008600fc28785190072004430383110e86411c32593ff25e64b44819805b27c2068c07883c30046132402a85cb0fbe07bc31891d30d76398c73789c700f233cc3c540558bce185c2648607241217942bc87b50d760154107809d00e643b41374055841a015403e809109a616f2048cfc509c23c2203ecfb71f76136c783405591e2409c02a8d2921fe316202ac37906c234da029c03f0202143c3a190470c96416c88784a706561ed422090e0808700fc01c81bf0086143c237864b00b603a2021c039037e088c01f850f0022040402985cb0c620934297804280a7015401c81bf007e17942bc805327fe411a01fc03909960046008803f12e5015601c854127f9014e21a810100aa410c2a1805280f702fc03d405580860942029ce57094e009a021c439065100fe008850f0072006c01f8743208e192c9ff92f300b6014c02185e303461f7c02a91d301864f82029c50f0992014c2a0807a80b708947464053820214dc0248053042100fe008850f007206ec0e187430c9600fc02183c31e5a03c49244043a08e4bcc9ff87430202416c25380550f6a1e542ee403f8a1e175c2ed8631087614fc3f640118022434c0088297097e00e400d85b700b62e0c2bd8fd31f92010c210803e80c3043c237921a80b712fc60385b7037606fc7e98fc9008641ac24484968087133c0f082b901623c4403084b711822084048921d005a068c7b7403f842e084c05381a280230a5c25f8039002207143e485e280230a5c25f80390cae00445c185e30c4a18ac31685790af61f143f0928d0fbe152c811837d088607bc3ee80c90d5a01541df4011897e00e40dd801108da48243b687c50f820574021837d044e18a43b281fb07861f740f784a3007d004601c81c3097e00443f0815d0fbe010c317837a80871f043e2837d037e070c0dd84bf0886408c86c83071e5a07bc8ef81fb09461f7401fc6ad0a19004632b801b007206fc0e181bb034e301c8b186250c5a15e41c880110fda424c21c811102762e3c12181a3158a19848e4832506fa0bc417184c08023458c2bc862d0c4a1d9c3f181f106fa110c3ee8f2d0d5a004201ec5b7096a12dc368806b090100e600d819f0b6e00fc1dd87c9000201f426784bf007a01c42a68038807b3d9436884b5117a239c3dd40398036301c07685e7007e01f425f84cf0f92000450e87670776067c18880390bca15bc312857903e20df434b87dd0f421ab435d86b90a0e185c47988cd020e0584021803d00b505862c68f5f1c263d8a02dc4bf0a0e000402d8042820f0ae4213915880b7000418885b721d6217c49287ba80873e2c7b98f891f1e28547804039980e28743b38469280247dc0e98039234604ec02d8227215e0df48e440398a0a072c0e981a70bce195c8698a1d0ece11a4a0091f700863cb401182270a2e4ecc85784430072466493f81f106fa0f3c28387d101461afc13b8c2911da3f9a021c5cd21a612fc26787c900022874188813f071e1e7c3e787d109f2041c0238042820f00b429d91991bb639bc73d910b0d3a0134083413f805a12fc2678767062207c41be869709460a0435f87d1020e010e021832c820f16dc29d91991ce6376c73d8e630da20f5c16c8aee81db195c01f801b00fa28743b387c922c618942bc81f106fa1f7435686bb0a9a44bc008c4bf0022128c140831724060cb203ec03f0f92195c50e8615052e01f4068c53f281501f650e85430396074c3a187c9143a4c3c03d81010a7e416c2ee84a7057901ee20a80f1004500fe2db807b099e12fc21182711f4e00fc19792090eda1f143e08faf06fa1b347d684b50e261d3445d403f80fa006c0cf842304e23d84038807b07be041c2a685b7097e3e9c2678f7700d612dc45c890d1ec2054c8cf8e690622195c603803f171e4a3c7a3803701da1f7c3e287c10fc2270c9468faf06fa408c7cc8fad03de0954389869705ae034439340ed822216dc25f8fa7099e3ddc03584b7117a20fc7b081530a861fb42278507097625a40da403f8b6e12fc7d384cf1eee01ac25b88c1104222e48328f611ea600fc3ef85cb1e361454283850501da07bc7828969005a0a0409f403f8b6e12fc7d384cf1eee01ac25b88c110423d842f2922f0c4a15e43b08767004e0df427c85070a0a1f747d28f0512d21aec01f813fa2b20242083c13f0a9a041a09fc5d314a6150c73241078b6e133c25f8fa70ba6000436884b5117241942e6919d1ea645ac076ce69099e13e42838fa51e0a1a9409f8fb11e8e1f4491b810680fb006c0cf842304e23d840388e6900f6012c24f92091cb64a340ae857b1705) (ReplayFast.packedGroup 6 0x39940c987c50bb2174c31887d30fa23bb43ab828309460ee435f80450e0211dc0bb819482833aec38340a9897e133c0588425057202a413c82fb0606150c29e8505032a064c24f408f839602c432b814518fa023c0888a53251e27042ab86530fde02c41819273264a301c97c93f5075e3312047c3530572108c25f82711f4e133c04791dd1f32155c1a98303028605047828f47015246542938f1a828b072c2ab919d084609c40e580b108de4c540858f4701660c0c1a980a9028a3c12028c28d00a2013411a41dd832649ca0e9c19326d9072e3f982968387415c9eb8ee920f5066e04a819b272106fe83481bf0bbd048e2fb8122837f41a415b41bb8dba0df200ed3d90c9e00741be41b586123b62058c0b124ce00020a3d0ff0226051a0d2c7db0fae191c9ff41a3a52215b20d0c929055207720cdc71f13a906567cd8fc3238e3f3a0c9c647213d061e25f862523be1f7c8b1417782ee2d72065c2490392032c28b842c82ef17dc65c416187160df20aed13520fa1b8c917413f94064112083c4bf0bc62e0c3ef92d2817f09cc1cc4083898a020a059c24d039202fa058c7f7000100463168010813f09cc7679044813b41a49dc938d055e4ef48be40738ca6215487f40159f363f0c8ee8f5480231e74221400180021fbc008801521a61ce4539828b25121e840398b1f16562c4c55f88951615005600a85510021026e15f81ef004e1d543f24015802200043f78073002200043f793c9002a004400087ef14e64dbc32392f30c4e1ce49ec90d3110a457c3ad90b9014207bc21c84210d760cac2ab8b8f23aa4bc44e5854b0bb6173c10b804a802b00043f780110e724f6400a875f12160f6c3c7804d1c06027200ac00100221fbc539936f0c8e4bcc9ff873927b2434c8af90b9014207bc21c8421002a1aec356832b0aae47544e580b306c2325a047c27108463d4a03cc6390bea291a035c38102d60e82008c0010022018658f87f1166501063b3920a8023004400087ef20d600e66d4801b86ca34d2008c0010fde41ac24340018002004486b8041163e00e40008011003601843af85511d0a041a030c061007201042ab92f10905018601c80010082004411f85b70cae155c9788fd30c2a07849fe81bf02ee150c2a08f811ede3f847e4815300d61b348bf4039811e010401c8b1e807b34cc87f8c62807300044b9800100220e4c00d8311052e133c25f8fc900723f4c28384f9007a3c447e088b921160e747cb827d028a050c7a6912d1eb100e6000801b180e01049758039092d000604787f300822c7c008800100c201be3238f9280c30004346801100c2411c3d880b100de181c04f406f8d1a01049788011208e1ec43a182c5022e395c3f680770872131c81f91d31dba044489d806f00f2130a030c0010d1a010400d8c07092d00b66ba8d73092a35c2000c657002200043d98ed5208e0182000c6570022026c02092eb0cae004400d861711e223cc813884b000200b487f8d2d17ba34ac5408b6c805b31745d98b4b1502316a000c56d099e4674000919f0392500476b8f9b0a82150c09780bf1cca00b413e815d05763e32083c739060a41241938eeb0f1e475413e83a8820b1cbc39f8f5b03de42fa020c041011f004418292090f821f141be8765247a07ba039ca73057e0c7403a404180e61544039876f008200441888107011e180c30380f11f821ce49198a731fba1eb435081a5020a1b047f087131d321c8a047c0730aae004402081070cae435c30a40018c2a50048ce919f025e174c04780011cca09f408b87670ec202e41be8027027e1c0494589cc82771534982409fa08e1ec43a18ed50a1e045c72b8077098e178c2a581c3027644ec76e409ba08e1ec405887ad0e86026c28781170242395c2a68077098e502c529854a8083010408390d7002101060838fd300e6010404f41078fe601ce0208b0106c601ca078c4a90d7212aa058c7df01e1010600880412022010400882cb0082004432b87b31daa0186397873f03de02e41be8573098e12c42ee404180c20f14020806180c218e411980b106c2310a058c885049e121a04dd19f0a1e088c32590470c62045c5ac40618036026c058806111e2004481381610eda08043d89046813702c42a8809a816302c42ab801b020e0184478902702c2010690487c50f820df43b281ef008212220b0cbe521fe2eea058c01b020e040405882968137006c127809a82bb0e4c188919f0ba6023c7e1827d24a63e3442f8268820f006c127836117c9026e1bc836117c5018600d810700c2153460340778c960672030c01b00c2197c3298bba80c3041c30b801b0bce004425f815d0bee2d140df91ff00c2026c312857900ed057600d8c1480ef1f143ef8076820f006c30b8101980a17d460a40f19cae07ba077c119040103b631c8232819318e431a8bf6818718942bc87d907c21f6a04ed12d0695016e31c86371819004602d80110e720b0a02dc0110aa200442ab801b00b6004404e80b18eb61fcc7ba90990fca1fac9b78a731fa6173c0f7843923be1aec5c78324813b00443ad91510fe63dd43f28a7305463f0405081ef08421ab47da8fd909ba35fa03ec7f307bd016e442801080a72cac8998abe8023006c2db80110afe15cc02d83df03c2180c03e84cf097e2e0c0e28fd31f92236c02940918942)) (q (ReplayFast.packedGroup 6 0xaee08582ba86f70dec1c7c0f5016218dc0008653074e197c478902721a20efc1c7837107510efe84c8000875347dc672438f8c6e194c32f91f7071d0e9e32986370cbe23c481390d101ea00048fb8b1286f703d456842b588ca446a07ac00106f603d43f7846d27861fa43b18769029d03d607a82b50abe23ec45388f111120e9c1cc80f5000204ac9ce92090f6e0ea41a783fd222e0a3c21583c8875336341b78c2e874f03d41928c648743047c1cec125004503d63298de30abe0e6432988f1204e43446c6839d06de339447888fb114e000407a84550bd6194c81390d11aa50e761cc865311e2409c86883251af5093632988f1204e09321cac367193907ce07b83da83db0dbc5e641e7889207cc0f39435109207b485541f3a03e11240f381f328690dee0008e91064a04141cc837b072a0ad630b855905690e668fb800086d72f2c1b78bec807f23ec45388f3109623c48138637030e00fc331435d979e2efc1b58bfc820b4e7400040f588da0c1477781050c5202549c8871f01ea0c9c3ee89df04fe1eb408c410588da0c140829049064e03d413f835c872b23cc425936a86f7194c31b865f0ca623c41bd902717fe2d545f94391880a455a170d35108ba0c14170438f91e2409c8688d8c86f723c44799027109643446f08ce48657387c6f08cdc864b1bf40004323801230e218ec12b068d0c5e206912283a7235c0e942fda7623782171c5591b690b8607b89a3256a08d2103c633040d0b6644e86170bf215646d642c39a26387c5ef42bb85763d3215ed13f04690aee06d8c8e856f34647508be2856b319c2fc8b4e85672f6c6f08cc28537042c14d8f4c855f2ebc2458c3a8547194c004429b8536036406d8bc88537286455a42699b6209a2000d38300010a5e2fb8d451a0a0d646e341e583ca24aa061c573018509d622c82e08457100c11541e78c72079a022c65104e90066022813d003101ae225806a851b17a488c4281816207a213bc465140909d631a90cc84df11544c340e58646039212bc455203107d632a856683a718e432d41578e721f720a2c7f11b81048e1fe8d8681a311448b440158fe60afc00a40b78bee4ea200ac01500ea18943eb8733010207bc765404f8c7211244a3404b87fa055a00ac0750fb1000600087ef009e1fc400a86570096353a027cd35002b000400a804f0fe21fbc06884530cae051409185732512435c05b82bf0e66026e04d868502a102de32990d31b8236346b78637035202dc7f387b70bce17e42ee84bf1b69048e32b80d1028a434c22983d5009636340918dc6828b012c5d440d18cae31dc025d0d30095013e6cc80010fde013c22d8b930c6e0514110864f1bf24f6435980d10c6e1fbc869845b0ca635ec6ac81a9016e074c7f387b70bce4c3c3f240d18fde434c15992eb01a105163f790d30ca605149758d7b17fe435c86881f51ab1051631b87ef21a6116c068cfe7035235ea03ec6390c6e2f7a01fc449203e0794a1a4001800234fc03e803f00020d8c6e04001807e095c32986370cbe23c4813814516aa09bc00087f321a6349a000c26f04ae194c31b865f11e2409c01f814516aa115412281a711f6229c00080d10f9211a46a784550bd60dbc66092cb06ea103c63c40d199860dbc692400184de00fc12b84550ca618dc32f814511e2409c5aa8245034e195c00080d11a4d09be03e803f028a095c32986370cbe23ec453835b06aa11542f588f1204e2d5412281a704de33943e4846906c6336c2308c8684df095c01f863708aa194c32f814511e2409c5aa8245034e195c00080d106c636320a2cb7300fa051401f40d1943a1f24068426985362e5a12bc015188600fc00a825500fb1d6c15f87f30fca482c3e081ef010201f212ac36318ed09465c490d11ae5023e41c800c809f0054632403f802a013c058803f1a562db461f8af5198a18dc32993f50cbe2f7447882210c9e415c8138dd90042434406380c51a3a18c478c857324e500fe00a804f016200fc8a88c65011e339c1ab8b16811f18dc1d78676807f00540478b0d154a2c5c56581a90c6e00fa027cd3504a245446d480a9002a0944632845b143a1f2432b804f1a764bac79181a701a1094e6f18d9884a300541ec8c650ca6197c4789027172609368688d7a81a3156406842439766387c622423d8c6e2c9a11bc35515e508ce1aa8b6883971fc46a741c388a60d5423a83fd19c906fe14886ef1ff1061e6f08e1f19a9005695b9401233a00547304177a6ce2fba03ec14300f905763a98d4482af112488b414586c62ea20a1c7b10fad041e03a87d681674adc632408f811e005432b804ba2be1f043ad920b057e0544040809b029e1f5c3d886b90d5a155c1388423033e18547d28fab1ec2012c26e8236811f02c4047804481530d64678408f81620062022c0451a660dc4662404586ca0d5c677401986f20f041b68cd0802b072c022801514a6270408887ef01624c546038c7d09764be497e40158396155c02281cb097e133c05880190216023c28384fd020e061c8d991cf057215ec0ab81bf2812005424f8430811f02c477f83028033023c32b8045039612fc05882210c9e070c6ec90572042041c00c8517018a141c282815d1e361f8c8eb82fd06a501160e58557233a088c04781cb097e133c2378ed7233e02cc05485430a7a) (q (ReplayFast.packedGroup 6 0x195c14b822c80bb0b545f5816f181d005e31b83ab0cb9001e00380652706005c58f800101ee028c8cf919d20e6017411a40a3800203dc72f8b8b023a18dc328865d049a319200bc00700ca4e0c31b8001014600c45868ab90ca217c49d49107159623c4479822308de46748cf91f11096233474a90731d6e079c00b8b190f663b541db83a30769028e0a2846f0446000405180f5860a049c07a824a8147000496481e3028a11bc31b8ed71b46194432e88f5108a028c1398129233e066c1f981f903ee02140b182c7195e097c0da807502c24da212fc46f195e39948448eb51d3e097c1db4129834e04a412540a38c6e194432e88f5108a10946bd81ad19560ffc0fc81f7010a058c051416182c20eda0f1c8850289066e8b782f682931fcc53982bf1426043c36f8074828b00049ce8637023a17c40cd93a918c9050620c82ee8147028c657814080cb001c31b8001270601940a486510be2197447a8845028a2c3458181ad27520cc45658b1908de078a0a2c145273a0f8a0cdcd1d0042313a0a4c065165e04740a2c0f7233e4aec83982bc823b18dc0a240c780622ae47f88b0280cb0e646d1400780ca031c1a1819b0686001c0928346818f019431b8001018e04746d186510be2197447988f5108a2c7c4668221070e11a431b80f7050a397c170823502c64f6c3d0933f23f60ecc1f983e0823b031c03283870c6e00046d186510be2197447888f31096233408e8ab915ea079c0108b191596333c16c919f060e05240cc90e6823b18dc2f886510cba23cc466884b11e20a9466782d9060e04746ce81e717fd06861c38469081e068208ec3870f6604741db42a58c6e17c4328865d11e6233442588f1054a079c17087b3079e3b52170cc5d004234b216cc27305b104760cc81850292047216ccccf060e11a41c38223204609fc13e80bd029239941f8824a854b2f740108bb283434df403a87c7054a42b2063d35100cb18dc0008065018e06849bc8b1e83430b840d08b2f022219442f8865d11e2409c7108ec515a1031e032863700020b6406386510be21974479884b07b218dc2f886510cba23cc42588f1204e0d1c08881271c42090a16cc065273a066c72d912307a24822063d39d165d019631b800100ca0b6412c82e507bd01960638065043a0e621e0c73f0f9e0f02179c6510be21974479884b048610140108ea117b908761f993b480cb000403282f2818f0004063821d07de368a202cc45004234421f7c2e507c718dc1ef43e183a231921efcc6507af008469a421da6f218dc18d800105b22b440108b00818f18dc00080c700ca19442f8865d11e6212c10e83d707b32ae470f8b0287af17c432b87f704b6067c038822d8c1e3dc210ec0c725520e620f3c21d0ae2101c116816d03cd04868948120879f1cfc1e0c72f029644a409b43998c6e19442f8865d11e6212c6ac8ea117fd01960328b2e818f0bcc06386370ca217c432e88f310962eec70f8c4c818f18dc32885f10cba23d4422802103a2346c0b580c685e70e641798de287574b248fc9262873323cc42583ab18310cf618582b4864b183c7bd42d9a6f22cba142c0f723da08d414281811e5a333a158c43d076907561a181d50c524522128d0d7006909262f8931a83e70cec1a440879fa6184c30784ed09f2141c28284cf0afe3f247e08f111fb21b1c04392172369079e2c5842f0a35077619e93d683a317c48aa414598be255c6bb409f84e6027c24783b8820b1ecc9cb40f5990a076a063cbe5183200845dd4065a552368a010c45b2289000607a8b9d064a03d4000810507820744058814501ea07940e880b100ca0884000864f20ae3764010830b018e0ad40ee41d1800229d40a2806501ea00041cc81e71b8207440f28445060a03dc6b28375208a32da0f3c0f5028a0e64032800103e60796680844703a331bc6c3865308aa0ac20a2c32501ea3662032c0f5181a03d41928001020a03d403281450002048c12780b1159e0db46194145864a019405880f500022fd458b8ce70c724f8c4249027028a07441278c5a83a31fbc19280f50ca6434c128414597ea18e49f1884b11e6093c1e78c5a8247112431c865308aa079c32e894703ca3c8a032c32501ea000403281058fde4f24068c1451b31019600080f5064a157c082812703a201946cc81230492034416c88a48493111c2248bd081a3445c0688ce080cb0004032810481a3034423a41058abe000407a91f7020a31bc19280f50ca609241e7863917ea2fc45e88455088e0ac2124c8f1204e0944868824906de36121e7c6530cba30340f38d98849330cc8688ce0839f2ed470f8c468393303470f8d6481971fc45d4406588d6049c12481cf039207441828065019641c458a43c98c8e5054944433187f20cc2068c36f01a10f06127800081eb000412780f486f72acc70f8ae481eb03d41bd8b4e877f1a0c67f437b80023a4407a83bf078202c400086530c6e195c32f832506f6503c82b93150212031c3b68f1a878303d41df810507810f1603a8cec87830f045c98ba906de2daa1e0c0011d22194c31b81050cbe23cc12c884b074d0ea65b48de116850e9e5b58de116890e3e0b88167005d0dee479884b06f6378454c836d16790dee54e8b3901da2d8a07ac0f50fde41ac00040f581ea00041c7837b213202c461c837118ed) (ReplayFast.packedGroup 6 0x3a3c0008007003a05843f88dcd0fe218dc0fa8c76836b001c00e81610fe218dc0da81c30be219443f787f1183a435c6e393b10ea5070e2f88651183a299c6b741b5800e000400e81610705061e327828b057e1d6c2af839722bd058600e8007000211c43f786572172279423481d902c217c414c819682c311c42af8030803b001c3f7801d1d1e06d4003800103a205843f78bff0c6e070c32885f10cb623c4479884b119a061c6f081e721ae33a20b0c1d1036a058431b800117fa368467786510be20bf20e8c1b5003a001c0008bff0fde18dc23d86471716368c328865b11e223cc42588cd03ce36720dac007003a1fbc932401d836a09646328161036a096400387ef27b237e4359871f044218dc0008653003a1d1438c87151b4617c40d5865b1fce23c4479844f08b6409c46988c30fce110c71087b7022217143108523019e08d443d83dd06a234d200ec1b504b2001c3f7863700024f643978df90d6608849648da303563f9c227845b08b234d46bd830503fa1da400e41c399d60d6418c41b5a706319400387ef0c6e00045ff86531b4617c40d5865b14ce3f9c47984291096101c6ac90d71b39066e0b58e4682c3001c3f789e5000e1fbc00086570abe47e401885f1217211a40ec8161032f3dec4f7817784e2108c7bb4161835a06ac6274145a21a4c5a096c43924d1005e3289138800f005c172800681b70d8c5994007802e001c31b80010cae036c09686510be21974478902726aa05140aecc3902b30dbc63b41458c9e1fcc0ee82ce825b11c4018855f1a120dbc6e640db844218dc14580db0ca217c432e88f1204e4d5463b811d02530c142368e5b24121db40f9411d86c6310a07ac4690681036e2388031273a036c6e6401980320c0a063cc4106de30aa043c2bf0fe6056439987da802f021c00b80070c6e00045ec8c190ca217c432e88f1204e4d541aa8bbb049e2f92043c0070892005c31b8001010e441c47988fb1096229c6f08e1f24b21d4c8bb8163018e0474442824f01e90476043865102460c8a07ac2b31982334466583750f6631e42079396818f49640b187531bc2112431b845308ea070c1958d0507e60412043c637010e22146848de101c2213c4638dcd006b00d40044087824631d2032c36317ad00f61aa8bd8802f001c00080c7002e00f4762836317ca3b1431b85f10ca2197447d88a706ea23cc466884b11e211240f39259201645dc0b180cf00ca021c0ae8c8b0f664c32032ce1f1d8a346a01ec0c70c6e17c4328865d11e2409c9aa8bbb0c6e031c00b83630cae17c4328865d11f6229c1ba88f1204e4d54479884b0892421c70f925922ee058c01e825100ca4e743b68ac1249e2b2201ec2af273a2b1a00bc0c70c6e17c4328865d11e2409c9aa88fb114e23cc466884b002e31dc111846f1d8a03d415b803d17c503d62f886510cba23ec45380f50892307207ac4530bd60d6c8bb8cbf1ade0d046c640c788e200c49ce80c701b70d8c6a440c7802e3732043c46f04460e1c16c9023076e06843d98c9080cb308461e840f017d00f61118449210e079c92c917702c6019401e8343162101966a18d250f660e1c16c83b6807b11bc11180f4802f1fcc9b78647007d001e0008007007a005c03292c90cae021c127801880cb00f418d8637000e00f400b80650be2194432d88f111a611bc09e80010cae042c3fb867f04b6284c30787b71e9e486c06d80d9034e287c5e94065827a019200bc03d1d8a195c0008007027a0a042f88017010e00e2038c3651b51005e00b8006807b001c0388c65018e001c09e80710c6e01942f886510cb623cc42588f111a6409c72a9145035638842278429022225b401e90990eda48243db85c70966477c2a585171bb22f3c1b88bfc807b33141b889a10079031e003807118ca18dc003813d00ca01c42f886510cb623c481391451c42113c08880c70eda41ba063ce551a69021e3b787f3010d01c631b813d00ca17c4328865b11e2409c00b87f700e2096415d40718fee04f472a825920d60a6a032c00103d1005e09e82810be2195c00087f71fa6096c3074007800e0004038801700ca0b9431b80c6802f01c408e801718ca18dc00092c90ca219744789027014739146bd40178002005c03880a3023a4b2463286370ca21974478812911a606ac09692090f6e17b46ce412d8c6e0f5a094c387032e397c745840f053d049e3f98250823b00040388da2814701c400386370002028c063c6510491028e5fc8c5f054633aa038c0170fee435c000803f8cae04b200bc01705ca00fa032d2b7165d00fe00b825918ca18dc003801704b2019432885f10cba23d442288f111a6409c710811107c606ac32785f10ca248243b687b70b8e12cc2a585171bb24f5c0b181d1072209c401f868680cb005c12c805d8002368a01fc12b00b9005e00386370002005c597810b018e19442f8865d11e223cc42588cd06f637843fb825b033e01c455e8e4f1e8239342b8851b0b15005e95b8016806b1c849b04017800e18dc0008035002e00fc32885f105e6197447888f3204e212c12181871c424ea4088817706ba017614e834e807f2fe462f8653007e378a00bc6570fe6005c2f88fd30ad2184a00bc76f17f2317c329803f002d00d600391f904b6000402e87f70be2195c01a405d8fee41ac12d819f00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x12e0258149022e0adc2b281498292057e0e58d348293154c15b413797920dbc5f1404b8096045c2a882b6822f1fbc848810516e5012e00c804b0fde25cc17780d10fe2001c5b8407784e60ae4188851905961d0c3078fcd1f1a1a8c1358863121e1c9c388871300ee06847e786e103b21f7c2df8fc2809701c400c804b1c0e0b2c17780b716de2d2454f839b1675012e32b8281029202c43078187016e02c430b88fb114e39dc4288743208e192c28780af043a3f343d887ad022e18c409b8fcf26861dcc7b38b711a66012c5f141498be22dca038c14900e2057c68d8f1f1a69057e0af807102db2dcc10d816c85df2db40038d2a82bf01c40a48d3480e301c4954815e80e301c4585807105de0bce1b28d6e85df47e40afc07102923562038c46f154e057c78f8149110a01c458f42e791e60a32170c7f321ad057e95b938302bd0b661d48b9a82bf052416c80b105ca057c07b8b9285b3221400c42d58be22e4a167cda30bde3642163c5e918290b0e2a980b6857b17a46b4413f827e325a0b6c0071a7d012e0b6804b1a41052695b814885770d8c1ad8cbe80cb0d54032414982922c044428486856f02dc5b942b386da334a0a4c14906c22c2a0c9c54d1abd05261b082370292036a0afc2230c96411c287819302be467a157cd050bea33e2156c6390c6a30520c9c50f0c96088c76a81931962423c396846f026e38e2120c6570b36184c7e9421f8bf2185a079c21f035203cc12083350666222a148c381052239140d983e8801f004c00781de804f48cc13987db0fae27849b186290f5a408c3f587e90dbe009a152c72f0e7e052c21f8136853f193c99f819d075a1f1c156923a853718fc83a42998fde290a14bc0ad0c190a1619683290d7610e489b427f823e501a0bfc38d02fe4e1a087c7f3057e284c08786df05cd06362af818c8237046c8ce42018c9609dc207825b04021f720ebcca3061e075a0c6c18d1025048676a87b31962096c09041eb83d61f6c7a490ac84bf192c208838704021f74676825b04ed080623687b104bd03be0a98173005d02e6100872d0e7a03bc0f787ad0171080632587dd1c9201dc3d88769040109f63d580ee84bf1eb412f8119215a1444155807484bf192c18f85110179096e396873d017909463ec87db0d66038a126c73d00ed014632793a500a1092e21e838b1cb9092610785d30431026e15f87f303f2026a00ac7f300820052040c2bf0fe6456c3e38080842b183410a400d91260032121c02f048d08ce1828327209211b4777827f13be1da43b18f5b0c520672116c7e100561b9c36c82fa804b0e1c3e380bd00ea00920f3c6470fba079c10ec309220906366e7818d273a0872109c5590c1a084a10ec3631a9906366e7836f1a1905f60be818d0045081e327903704724f649908df883f3180c2b983c883ef105c74e41f58ec2045c0f881f383de02e209fc273083a04fa0f2d2890e5e05420f1c7e9022e4dda0e8c41d03a1077613e802283b7076c1198b9083b70d8c1ac8b6283a30cfc24780be839f0fd413a41ad8c7e402a0cdc36f06f22a720cbc30508ca46da0c3cb6d09222a7a093c2211cb5041605b87ef030e03de05b800701ee034405b87ef13ca03dc05b87ef000e000432b810503b236fc2f881ad032d04168e580b681ef000405b87ef24ca001c32b8c0d0c7236fc2f88c6f035603dc0ec81051aca435c30785f1262231ba082c1051b0d03de0008007016e36fc3f7926518de17c4606863901ee4d446b240f78356087407b410587f203de0cd8e1e816f02dc0e7801d020a001c00086571b7e17c407b81271b322c9c1bc8dc081ef17c432882e5035a361c6cc81d101ee07920e8c3fd046a058c73e8c6e839f007400381cf03a2076c55d8bf506f2221460541db83b6000400e800703a200c488388fb114e012c6cc41db839e11bc00e800703a247c48cf8001006217c43288223016e04146b98bf1161e4fdc67081db06c2347a0e8d2b7039f00740828007000207440ee8c0d0be218e40e741dd9ae62fc40918c5083a3078c604401d84b21fdc93280b70fee435c6038105000e000432b81d903a200742f881ad0c1e3e0a00ec01d18d507466038d8317e23604628801702da451447984292101073e9d48c6e816f073c17280b6839f073c12c8007020a000413881d11aca36645308c6e83a3360c6358d611b2a06a4329844504dd06b60d681ab18a1041608282e50002001c6df85f10c2e000400381d103ba36fa0f3c7ab0f5e04da0e8c259020b001c00081d1016e30340f98dbf220e23cc42581e7203e1d4c0b183bb020a37042078375196d079e0f38d9883e71fcc15f810f14261d54040c7c3017a02040a141e7999e1fdc33f840d14261c6c3e380bd00ea050c35b8ece816f001c0008c0d0c7202da0e8c007039e4d4460680070002078c0ee9106839f001c00081cf18122ed45f48a6117ea081c5f48a6117ea1fdc010906b17bd073e00380010c72073c0f1801711e223cc813884b1c3e07420f1cd95024631aa0e7c639000e00043fb8dbf002e23cc42581cf004241ac16141dd91e2409c6cc935518dd07466aa9355039d02de05b8dbe83933b543d98719076647ec84141c38c8e1ecc67641b5800e31ba082cd87020a36ea0b0c30b004502de00b88f31096072200ec0b71b6d001e00387ef036a) (ReplayFast.packedGroup 6 0xefc35b81db076e061401182a921da2d4c065cb5b06de2d4204ec013013a194405b81d70726005c2328001003a2b8c01f865d11e223cc813884b019604342078154821b02dc16c8107036a0dd45b14107816e03ac1b3836f16b503ae05b8b92819b007400980b5019a02740d580ea819b004c00e8e07019903ae05b81d7013a19445a7865d11e223cc813884b00ee39140df82d8819b000457180b7013a2d3c1ea81cb08aa11645c040b58fee02d2065cb4d166a37845a340bb8fde02d61c9906b002d0226185811f0a2603ac06640138aa6004a023c6790cf6093201dd3f51689004e0098cb10726005c0ff801301123b5438f80950e5a32c43d9803b0726005c2368645003a076461280b50a1e1db490492070baa063c96982a101ae14ac2998121033209e40238056816b0e4c00b846d084a070c21e8e2b02410226056801280770e4c05c80168027041c1c9801708da195c287876d2412022415c803b021a192c05c82010a22183c74f8e77029a0bd40c791d300260a8484e854d229a065429b80b5019502261c980170eda195c2a6861501761c347e78f0b1f960b7c3ba808883b70664141916083af18e431b8b4083a34204479409d816e00045d1809d06de2d9a023c0471fd906ee1d38b9c82c305843b541b5966e2d5c6f08b508363113431c822e835716dc16a926306de4e02090c43d071604641a440cb8e7a14ac169934e803b0e4c1278017802a027c0388017003a032c23187ef169e02b412c845b08fa16dc5718b4f170e0ab406a40f79bc62e72065c017002a16dc0d8401d803a1fbc00b877b00e200542db81d9002e007406581ab0fde17c432b90d70649032e10d81b4803b007400b40ad8fee435a00bc015013e01c400b80cb01ee114c09087ef0b6e2d3c04090d7170e2b8c0568ba08243005400b82e10b6e1fcc01f40f79726032e00b8551020901de5a58e451701005e00b8ba9013e005c1b18b928043032c5c94017824200542db809f00e2195c2f881bb01ee0b2c4b9904700ee1fbc3d08017004218e431a80c917820dd4609401781be005c479884b119a07441ad8bab0ea6309a0e8cbb3228631720ddc1bb0fde25cc0f741bb90a202da090c0710376005404f81d103e6076c07b812108b6195c0f981db15b6409c47880f70c9617c423485b70c1e07ac73b8f1903ea1fbc3ed825b0e5a075c3f341f58042441c03280c883e716dc0ec81eb21ae1fbc0ed80210c7201945ff41eb8b6e195c571860f1ef606ac0ed41d180e2052404f41bb802a027c03882210c9e05240dd87ef1bf24f643d887ad03a211a478c83210e3208d40fe83ad03d507462db86570fde435c3078ae303b23dec0d581d083df001c06841d1836636343f88b8083973c8c0d98d8d170206fe1b78b60837701c404f8149002a027c2db8e0715c6076c22d93f115b506de63b87f118c906c63fb90d7007d05b66e385f51b69057e32993f11de900569c180150062157c0134015802a009a083c54d04d1037e31c8635176d009e04f8027070a1fbc06f8da90082041c1aa8d0f24661cbc1be807503e5041e860810681bf1fbc3f8835919e2010491981f50fca1f040f7837d0439009e0138dcd013e009c1b18da2813b02dc5c6402782da027c06f815f013a061c0138553000201bc6e381ad8bea0b8a013c6530aa600040378c070cba23cc4258355183a0d6c6878027197d06860f081b7107a0b5c1628a3c831318e431a8c12830f0d8c04f409d9b52027c0b680df02be154c000806f013a03c62ac92f0813b027c5ff800100de0324329865d11e6212c2ac8d9d262e36646c882c5004e03c424a8d7b013a1c340df8caa82db01c404f825500e231920afc16d02be417c64180b7174905b60b6818706c60d546834187a7aa0b0c5c6415f9906057a0b6d3d502bf417c000414982920d8c1aa8c368293318c1ac8c3081f7002458b40df82da00c206ac1b31fcd0036224863908aa194c6f188f111e623ec97c90271096229c1ba86631c8a06b423a80630362102c06080df0019027e0018d1a80fb18e422a865311e223cc813884b0cc6091c80f80ef2015012e32993f48007012c78f800300fa00546a485e905c2351203ec00300e201f4621809f0fde435c69a8d491a8a11540408d27015b06cc8638c10813f34d46a4809f08aa3c8c0d980811a4d027e17087a915f101f600a8003809601c40af809f1886000c6a485ef0bd234e46a28e890b7634fc0c38d26800701c404f8c431a9e012c05693d50ca6057c0f08d3508aa03ec03e865d25ba095c479884b1a9206cc5108d3f17ca49640d680d5009e00dc0018375111e102a09fc025259503ee0a4874301f644841ba8c96815b353c018815f009634d409f8b011a7e03b431b8be504ae06cc0568d26830f18dc08b413f82be2c040768be510a20522056c411070e08840c482351e320ec43d280c5054d027e0388c43009601bc329815f058a061c57c809f0bce05b49ea8d351a8a349c69f8be508aa17d46f184491a72469447980ad034e212c515925907e646b204fcd4f009601bc162818727aa194c57c815f0cba23cc4258d351a4e34fc5f2845506de013c92c81ad19a60fec0b180cf027d009e20e80ab03a2027c9cc8e41004e1eb40dd41878aa605b6058801882930dbc669404b9a3605b402541178366469200ec21b0039)) (q (ReplayFast.packedGroup 6 0x124044804b1625022631c85b70cae06cc791804b24f1012622d85b7023e2b5c79181b315cd003e02482e1049e003c04481071871034e1b68ad08113003c009824f0261003e02482e1002601242dd800e80df0dbc1b38bc4801f034c037814d0026012400782390322191c3d98ed50112179c086836f06ce32fa086c653021a050432e408988da16c42d78dfb0d6a18b42ba9161076e04643f68eb506761d1411d808911d6049475b410d91e2409c0868ce481a7004c02485bb0026012411c93af17fe18e400993af00923b543d9864700de33c40a682390ca60644069865d0bce0b3c2d885af1d1237ec31685750d064584806920881a723c481380d317de39145fc40d391e6212c47890270ca615fc1c9801303c21134118822f01ba034c0aa8159848e0914031815302f220d416e8a370366293a0a6c01300920534007415588b235ea0a6c41d03221ecc76a8dd322ca44ac158843707160e2413d81191cba09fc1ce406f802601bc024400f80921ecc0098191001e10748b28dd322560ac421b838b071209ec08c80d70699050631c8bd882634ebc63241218432083c2f3929e822f11540d98f2302030db4981407d88aa3c8c0d9807c8157045c66f407d86de3632024c01327aa093c0248c390202194c024811f17b202e40558cf11a0201f46f1410180922f6432986390cba01f4080410d9c8a342203ec049065e03b468289fd00f9040602480ab19e1012684c8101049e01240ac4107849e0562080c24f009202ac6324049a132012206fc56904d902569fa8b1e8093012404a836f183902ae9d78012812b012400993af17fd012604a804901470dbc6e34049812a03b402480a306de06b2051c36f166501260768455089a18e432980130cba4b744a38f2311e223cc1b7836700c60fcc81388d310964dcc9a68de101ba034c0b18169166601247228dcd01723702024c1a70cae028c0558dbd1b0a012465a40ab84be329405585630429028e2db81a0812b025400993af1b39025632993f500264ebc31c8653012a197497180090172366204ac8f3109623c48138013275e025498b8da304be028a04ac63911e6212c9a6816926e603746f088f1204e004c9d78653065e0b1405c8d7314921164121824480930e1c13b80951ba1003e009800f020e037c0c88ed50f662bdc1dc9161076e083421b83890b62466c02480d681bf003c009865701be4f540809305028249e2080c0df0026003c083824f065e4e8456886530cba23cc4258b2b157e258c5798b1303624dcc22c816902e6048206fc01327aa037c009800f021a194c0a68ad9020204c4157414d823e012c1638c18823f0534684410d849e30e41b48c2881bf004c9ea86fd01be194c009800f020e047c9fb82ad17e62f1c5ff845907f6043208fc0df17b203b467840df849e037c08f861711e6212c9f18bba820f0e1c208810682032b6409893f5020105362f48d0482832b64098c1fb0262153408541219e4600bc778411f849e30e2083c01f1da502761b9836d1779003e009800f0836047c58f81070026003c20d8411013a01bc08f81411af6116497893d50a9a032408581208283004c007841b023e2c7c009800f0836027403793d5023e032408384110ca63c5422c8ef102223bfc05c810a823f041c3298013013a4f5400783f308aa047c2f3814115e6111c23a826f1142069c425821102c6407c55f41418026027403793d5055a003c1f98013013a4f54083811f00de03b4080854d00264f54085810708aa04860d78efe823f1154329804f023e2acc1b38ab0823f194c22a801300de0de40868c070aa20622086c947088e0dcc64441078026003c20d824f020d0276009800f0822106c1f9824f00624f5404e85e7020e04340c88ed50f66191c10885b10b5e37ec35a8577076e077c21b9051049504362f482c725c609d46c4409d80264f5420d80310ca210441f9810d023e3c5422c81b3013a3c8a08fc65108aa013c5f986510366366c137410d88362b0a083cad118ca03de1b68c38819b06cc137401f870e070403b817c801f004c127801f08da1db4904800f02ca0d2c1a691e90dce10f418691df0789003e236820f04920f940078e9f02420a2200fc013070e070403b817d272e1eb41c38013038201dc0be8de524e2119400f82b51d5a0aac3e3923a81770db455f4077844e0cf2009c0130726005c9ce801d816a004c1c98017003a01dc18b81d5004101de1c98017002602d400e925b00421fbc1e9903c803b0e4c00b8013060a00741a186290c5e1db490482a50e3a1f1c0ce401d8726005c23689a1016a004c140801d019a02ec01188f1204e01dc5a78e4515460de45c240cd80260e4c00b8141224502ee00986570726005c2368eef016202ec165864b15c639dc17a40b5819a02d400980f7020a07ba07bc7ef12e5033605a87ef07264d7400b40bb8596183a05ac0130726005c05b83050e8640fc11940138726005c84c8012813b18e45ff4095834e282a01fcbef0362337a011c65101ed004e05d801300020e4c00b8657016e02d40668465070e02541108e07281e4f5c15a88ad15c6183c01f81810616008c154829f1f361f3c3a282ff0d6e3f2c7678f8d081e0b040838b50812b02d400980cd070e0e4c00b8465016e027486b8ed50f661c7c04a82b5115a0c2c0e48745081e) (q (ReplayFast.packedGroup 6 0xde037802f818e00bc03280370aa6015c68785e7011e04dc051808d014e3df46e640a78ab235f2046c4cf011a3df46c640a388aa0fd46ef8dc0811f00346b78dc1011e37841b38849197e409c1bf81f6811f073c6c6408d81ba373202bcc1d006f031c01780650afe07842a980570c720dbc01b836f0c72194c0468d090cbe47dc47d833719c902361b785ef0ab233e201bc653001a335c6f192f911e223cc813884b006e198a02bc653001a0dbc5e88141179501260218c38805f154c017804900de015c31c86371815015e32980570cba23cc425808f1a1d01be1b7836319a5012602180a2805f154c032800d011a00bc31c8637181601245f4402f811a1154329865d1e4623cc47d81a71096229c017805721e601bc1f68401011e338c0fb8c86811f37846e0406f801a02b466d405780de015a017c08d0ca61974479884b08aa3c8c96e832f0afe04f40f0836f006e01bc80f900b02e2059c4fe802e811b010c00680a7011a023c61b8c6d1bc2212c45088f307da2bec62a8f7d18e5023e021836f18710126024861680c70d54621403780c600341b589e3203e402c01b815302f2030404740658192019407840c980ca038409886530192003432e88f3109604bc5fb8ce90aca03ba097c065026a0034098865301921974479884b025d04d62a880e08263010c632411b9862318c1ac8c3e81c30194021855301c231745fb8ce90546364a070c0c9001a2ffc08d884f1096231c47980350ca6094a01acc3118c6316c0708034825f2ffc08dc0ef023501962af8064819b003466e409187ea0332032c12f0ca602442a98c07026204d403281391a0644cc42588f32196156467b41398892194c09e814519f627d46f188f111e64be41b19027109604e433141458ca644cc424884b204e2284479836306ea198c1f68de3199232040d381f719c10196048812f0aa60dbc6e38131180e019409a41318ca6015c0988bd117ae05066f1804991e223ec81388a706ea198c1f680488263015c0988c07257904e6117838f046101963298064826f18e409ac6530cbe112431c800d11e223cc47d90271096229c331822f286a069c0b183f3030604d466d837518f504d61b78394826323c447d9027114e198c1f683670093069c024412f8abe031e021815c814705240634091808600342f38553180e02440518c650ca61974479884b01de33a408dd13319a903be6f081b11b2605d46aa40a381222ffa01ec03d17c902462af8553180e179c048865308aa4b7432e8f2311e6212c077806f2266028c68240ef8bce301c32e88f3109604f40068057015a407c8058cd913c6336c1b180ee8123179c0218091001a029e625836f18590246046861711e6212c8998c70811b010c5dd406f88aa194c2228f23128e069c1fa84010091015e006836a8093012402b81f703da363202bc06f1779010e442804304724adc0068043023604dc8ce810b0446195c323853d05f204d4097808d0ada150425080a70122015c10c82f1026104de08d92b70cae010c305856c826312842d8935700ad049685389548237010c1118345008600348cf91011cca088c32292070aee04e423781bd10623ad494683a4821f1cdc08741158526197a086c5ef164503762f78db4815b0dbc6f08d6280870b9402180dd015a379c6ce40ada56e010c59580ad182a341432893f481bb093c0218d0506aa3512021d2b70086379c06e824f163e34d41ab8cf081bb4adc127808906c2334c1b888851a9d022611b8b0080874adc0068043011202b432885e9051a4fdc479884b22663372056c11b0061022608d8bff00864adc0068471006219442f4828d11e6212c044913327ee3372044c04306da2f62021d2b7165e0a34479884b001a010a032d3f32265012e1fa8bf28093019409b400f844a15dc903400d80920e4c006800f00e2000c044835518c901261c9800d009500fe2b08b32801b0e4c0078003009200540098089047202b401f800d06aa004c2dd85b7059e35ec74481451c8900361c9800f002a02b401f85ef0026012411c808903c233c45ec89fd19f23a2468082e1001a343a056c3930026012411c8089001e000c31c803d17fd00fe1c98013009208e404485bb001e000c22d857f002a19442db81e11de21974791811511e223cc0d99027109602b41aa8bef007e4dcc06e8158815b004c02482390b7604345e64089815a01261c9800f0092004c9ea8131000602241aa8bfe8113012400993d517b101261c9800f00e20124001808906aa04c463240498726003c00180150b6e0494024813106aa4b8a098cf1f002501261c98013026210440928639001e005457d88f310964d340b193970f5a0e1c6f285b70092000c22d8f23034e3bc4088846907ce0fac05e81f10a2a15646fa854a826304941c9800f002a000c00981310bd23c7c1aa8d9c826304941c9800f0006116c0248639002a16dc009865715f63c8c47981a70366212c6f0934d06aa058c09885531ae504c620d8212824b01242af83930026003c0018f1f19e20d8c687410d8726003c00a800308b618e479181b319c9041e79181b31625012608380810091041e00780190026012420893b4809308a41c9800f002a19442db80710006012497f8afb11e6212c04480d327ee2b2c10d8aae81130e4c025c00f00e230e2024c63908b6) (ReplayFast.packedGroup 6 0x240178d351ab2116c03c865f1b3a23c48138245034e01f46bd8e451b4646343e2805503c900be2af802f013e0d8c6b7402f81060224329855f0c72002401785ef0bea013c045836300923632045c07d06c6371a027cd451a923df432f83391a4d00be044845501061124329855f001200bc02783f501160d8c6c6807d1b8d022e693807d1a890226059855f256e047463b40838abe4e0c004937917fe3074004939d06c62f92012c41108d20094965407d8c8e09441e081e6804b052c10e8024803f104400f400f8c8a003a037c1e1020901b6112819680d3027c68b406583c202d200bc393002d00561c9801480070e4c001405983c202da003c519000d015e21e833a808b01a43f2404384460b3201fc44b005d00f66fc885b018a080a017c63502ea00ba01bcab7075e2ec201ac653274644ca017c65303a21972004d383005e33c401b80350c6e00fc1d7802f001200f484c8d34807f00bc0048b1e807b00fc58f4009806a00bc2ac80091b2100d601780351b310026017800904724f5c82b8163019e015c6ce403780863194017c035005e340402280370ca600bc31b803d00b2197c222863708aa194c47888fb204e229c3318247286a069c0888af319ca0fcc20083af19123a7466940598c6e194c024ca0f07d90116004803708aa194c0178035001a014411c93d720ae097404b8d010c6e00f4222804500b20abc4a383f308020fd464493d119c90116222809708aa194c32b811f1e46251c0d383f30802085c644860d0a0a4dc201ec02f019900de024802f805e194c0228637006e01941b6800d00da283c223943506ce0fb41f98b13038a28d401e406d86da2c2a017c02f00cb00240228637006e00d4006805104724f5c82b8163019e0974032836f00b201b403786530cbe0d9c47d88a707da36247128cb880df015c2af8db480db35a402b8d5e80cb00249eb9057006e033c0b18239008a00d4021805918e2015c6334059a7ae415c12e8097281e039c1e1817b04720bb430383c70ad20ef4262850d202601b4175808280af18dc24a85f500ae23cc32c861f0c3a0b6a02bc8c3119a46fa022c045006a0db45934045806a157c1b78dc0806f002411c80570ca6111c022863706de01640188dcd0fe6037c01b405986de0024006864f00b2425c15f87f31bf24ffc015915e80b3011431b80570012016408b909906de36340808637088e0dbc22a865325ba3c8c4a3811106da2c740d383f31d3901669eb940f02f60e8484c836f00b2018e2f48dc680b318dc1b784551e4601f41b381a703ee32fa022c057006a36fc004803505da018c006800900a200d41b7835500b234f404f87f30089018e03183d508aa4b74791811106ce0dbc0d381b3213232d40fb8d8c80c717a46dd405986da2bb2022cdf90f42078409e93d720ae3f047cb816304ba099c132826300b2025c788808b10324194022849a80af010c63a8043001200d497f83cd0ca2197447d88a70086003402880d327ae415c12e8c4d06ce0fb46148e2518ad00de32b8037052e3f4a01bc4550cae3c8c4a381a707e615a43068216806b00d46788551006e00d401fc3711b5100de0318035806a00dc3d483791a1d00de01a855315e500d61b680090442015c1a280350aa600fc018861706de00da02bc0350aa600fc09d865320362caa01fc4550ca6111c47888fb204e229c3318247286a069c08883f306ce00f60068b0b15c20fb45898e9d011100de01f810c806b154c017c04301a500661a2803080130064017800902161fcc0928f4c805f157c00440198aa200260178043003200dc01e80350256046c32981110012116c31c84ba801334ac0048cc4807b00646d4864b0a1e00dc31c8019005e010c006805701fe01946188cd519d6194c225855315d202ac1d7803d0cbe331447980d710961294904823104b64a72032c3710032018e2a98b1e80af0064678801906e22c7c0068043005e006401b81111ab204ac632865300ae2124813824708b634d202bd1331b39012e31b83ae806f2ffc00cc02f022200dc02580570ca61154076824710ae212c0318de100322c9a031c03700ae03b40258af28033015c02580370c72194c017811108aa091c813889f21e60fcc42b884b203e058c09080ed06de15440068019163a2c24052913307da035c594803d1621015e024804301a6012e01b8639005e044497c8049008600bc0958062807b06e40bf4037806e02ec5ec4037805e04ac01e4035801a00d46188ae919ce335432992fb25ed00d601a865327ea03ea01ac639006a2b2c464885327c500be01b8cf1009600dc01780570ca6025202bc0370261012e5ff8037809600dc021836d01da30e201bc06500ae194c0258639005e00dc32f40658aa200bc006806515ca2bc400c8375069e4824569828f0f6e0a744518ae680cb00bc032801906ce0dbc1a7920915be0a3c3db829d11462c42032c00d06de2c2202bc043005e2b42025c043005e0034037810b00ae023422a80650eb60db45e58bd10c6e0ebc25d8bc9040a027477d834f27ba0ba40258f46811b0db45d6406f80ae1544032c36d06f22f5a02bc02f157d00de31c88f310960494805402f8abe019401b8653005e154c037805719cd01be32980091b3101960178bfe80af4c646f1403780863194017c0371a1e00bc01b83551a9d)))) (q (q (ReplayFast.packedGroup 6 0x1ea4039800710a200240444073a706001c58f8c651b3a01e431a800b0925015e1c99383000200c402b803f012a01fc03987f321321ce45399383000200c432883d5000e197c479884b050a033c5c7900b1eb22eec55f811317c901ce5998c1d00c601ca03fc3d5004e23cc425806722660c5459580d91b75019e1bc8abe807f001c5ff8c651b3a4b8c01f4057a706000402b807b012a0a2c599808100cd015e9c18001006219441ea8393000e1dbc01388f111f6409c453807b06c60fb403f80950442396c904876d00da015c62b81111ca50256003809380122dac1b68aac80db48243e187c70eda08842568e5b00da052c20480bd00ae035c35d80fd065901fe2438b0080f74e0c00080071726366458f8c650012012c0408d3480870c14871846f0446467403690af0266024a007c0b1208e1eac658846f0446003c35380af008607c403d80e900fe4b4a049c37d0fba071c7ce408d9ec23d9c72184228113066c555836d16d1021603e8d8c8103088409440798c9e0884003800900eb49cc9eb815b240d01ce00380ed15f60c4c6364001800e0004037c0b1001101862a9805880bb34141b68b2a80a3001c09180f6809f2ffc750884b0a9a23cc10f8d90808f36640258c64804f1944003865e8043001c006800916be0d5c550401d800e008a00dc3af000f001c00e8061003606dc7488070800f1fbc8358021000e006c00e804f15a20d8404f402180c2013c632801d803a0144030802700360d84010401d80c201443f7801b00de435c00e80d10c6e009c003804700ea02c4971807300b9011e00d8046803b0144030802700361fbc4b9801d0fe2343c023c35700433a4404f401d80a2018400d806f0fde192c3ec87ad008e25cc86b8007004e007403a8357013e02e412f811900624b8c9c987b7004235ea03ac06119e101be6b787f11ab10146030801b000e1fbc15f806f016200145398739006218cc32393c9013e014403c80750eaa1f9436c878e80f3006c15e807280a3006c3f7806f000a4f2404f845b0c8e18cc0038061016200c402893030102035403c406f8fde41ac030801b013e01bc00d809f00c2001c58f8007046d01e60038b1280af015c11d406f86ae0d846784061800e118c03087ef27760072030c7ef20d601448fc801b05e6027a02ed06b013d014600d80071615013e00d87ef204a01c2022c1d3226500d623f841f0259008622c81b30c323f9a00dc7ef20d600849c1802700ce1fc400d4027800e0182010d1f90fde27943f790c30042001c58f80210fde009c8358d34804f1fbc8488021000e009c018805d0136155c69d8c6525e201ca013c7ef21724244037915f00420afc1c980070b6e194400a8c651dea2e4c42b884b004e4c5c323832f00a2062c11a80cf028e0d4c042822c804f16dc9718d3b00e500863f789e50042001c3f7802721862c4a013c00700422b443f7906b22be2c043db83cb050208da010c7ef13ca001c3f790b920d6457c23487b706c2349c62183cb05020aca00aca730e721e4c0d287ca800f4e0c2a9855f004e1fc40108015004e1fc42af87ef000e013c60e80211b9a1a340db80d10c6e010401a86470ae64a240fc81e50126011201ac6531b8e44cc42588f30ab205b432d4027804e00843f78034802b35bc7488014806b02246ac40278aa61fbc2af8007009e00846d1868d036e194c1c990d31b52009c5ff906b008234d41ac8cf1018607946ce803500f2069c9488d908117033c1424089a0d60052010ce912706008202ac089197d008602a808b011a1fc45ff80170abe194401082d514ce3562046c08b0abe1fbc0038973212d022e04587f10abe01543f78d4f183a02546c680e3011a35bc04b8dc700fa0d5468740978c7219442f48a46812b157c04587f1256e31dc02a8c1d1a9e1fbc72288571096407c1ad8163197e02546e390d7251235bc1e587b7212e1f94397876702a102567228859102206cc95c8a1f1ade1edc20e81e30fc9023e2f4897c8117022c2af80550fde34d45ff92b7036e023c6bd80e3011a356404a807d0151025631c86510b6e36749718a46811f01542db845703662ffc31c8fe70ab20b3a046c411070e050c3d88e7e8117157c6d4408987ee116c148408380262dfc32b860f15c6067c5d081751ecd015612c905f00aa157c00340558abe1fbc82f804fa6f2081a003c0d1000e0082024d3a727ad008e2a98003000201645d2804f0006012402c802311e2409c7228b86809f000c0008059174a015402c8003009e096401188f310960c740dd40558006157c027805900aa1fdc2098b7306be2d7202ac0591751013e00180eb00aa012422a80030026194c000805901062de45bd8637009e2df46f1836f097623c45af8111204e0d1c7228b748107000c02c8b9d0c6e0124001801300aa111484c84550ca6016425d865f022223c447d9027114e198ca1a81a707e61004138831d1d3a032a02ac04f00b2000c5d4836316e5013e00180010fe615a4120404980064adc02c8b4e80071564001402f88d2104409f400380124e74001855f1a7236d41b193831b21000e004939d0005009e22c84551af5000e9c180830c7200242af8089005e0e4c01380030bde3d0c22d8f2311e6069c0d9884b009200946bd40498c720d8c8058d8d0576033c9c880f4805f022432980830c72) (ReplayFast.packedGroup 6 0x464a400584b20024009800b000a07a4233830508da0a2c8fb80110345004e0008d4d0026001a002c00527820072002c0092706001200cc0011979005e0008d8a801b00046864005801e003400d800508da16dc9eb9099002e006200dc00700020014327808721b500360068005024e0124904400d800a16dc03e806c800b001400d93c11a36006c00f87ff0019007e00d8005003e0d849e08d58803f006c9e080051615006e002801b003b00040148b30803700046b640198066415a002c2e5000a00640008d4c800b001400cc39300131fd40044005800a004e1b0800f80022cc2002d383000a00041688da6801b4f5c0bd940f1bf2193c49b4005800a1fbc1c98009847237e49ec86b30c9e08849ff92f30f6a053c870853b0fc90016002828b0012088482b93d7281e1ff401e81088013156c0034005800a00243fb82068013001400387f5040d00160189383000a000411c839305da00246308555001a3162004c009000d00362aa864f27ae08e411087f51c0a257c9ec820927fe4b441be927b050d00262aa93d702f608e4176905707261fd4702895f1a6a4f647e0820b27fe4b441b2802d01ca0152003c0011b4d001602f80011b49000e3fe87f9006900060048001000e00140068013000602c400782c900e1003e00490990036000404f801906c2000404f801908a6003c00380050026000c5688007000a0034009800301620a04004865705c208f493c81068033006400dc7a900110066000809f000e00149c180130006001c0238b1e801f24cc0044005800a0024000837700e100160038023000a426400440058002027c00487f3000a4244003805900410016140865100120004003828b0fe60afc002873914e606940a89099057a18cc04f865d006e23c447990271096003c045900a801f00049c18b0321fe3112004c007001e0034009800908da3bbc00c830520d61db4837816500361db423690fa8037107405f4019882201dc00f838724e207040ee400f800e008c0008d6f001e0de400d40178442192c9049207052a4eb2007d38300023562004c01d001e000404f8361001200040328b0a80130004004800f00e21264000800900e22b42004c001013e003c004801700490026003800d00120d8455040178002027c00b80270c720a04003801905964e84163815e804f0a040038b0b21fe409c478939f0325005e3a182810162000404f800f08a6001c1b18d6f002e0b2c0318ad71e46069c405821d005d00960078001004a18dc0c38dc0804b000404f80210502194c0078453004e23c48138e551c8a09140d3803b16122aac0128b10807700040c3401b80022c2a007c0012706001c0078003002e3562007c0012706003c0328d58801f0004038938318ca003c31c8001013e006c018d383163d003e007938317fe00049c18d590033001c428800c801f000404f80712706003c0038bb31572012c5fa400f800201c403d4001801e001c0308000801f001c00080592706003c00c8031007e010c01d8045021e0db468740458002003c00c9383006200fc01d804306da001c5ec8123187100ee00380591666043c01d4043807e003c003800100b2192c14080051fe2307201fc0012706003c018803f05020de41b78af2807f001c7f880668063001c027805880334e0c32b800103c2003c1c98007033e0064201803100ba05bc2fb8f6f011a00ec3f9805106f2307201dc00715a2048c55f403180020064007800700a6016200cc00f000207849c1800717fe4bac245400f800e000402c938304421ea400780310076006407c8c76807700c4003800100b203e40078379000e000402c80312706003c1108ad10033298400c400f800e000402c9383001e33c401880f9000e01646589383163e31941ab8d350076087c30b8d91259209f40e6403b800e01649c188f1204e25c40ff8d7a80630e4c00081e1000e0164110864b00e9003e003800110a20162000c0070046001c01f80450002043c007800916d62ab41b88ba8801f00fc022800f0003015c022803f2706001c00080310ca2010c0048b6b00762ab2021d38300de0004018805b0c8e0e4c0038005004e23ec45383ed00e6121c1bc80431b1901ce0039383000200c401388fb114e0fb403c406f800200c4328805b000e2ffc58f81151b3101169c1800700ae01bc022809300a7192c1409047000a1e840298dc7183a018c4be405380a60a02022d38300ae01bc01f9383000200c403988850ca2371c60e8063008901ce9c180010062014e156802711e6212c1bc805280df001c5c98bff1b3a0024899828110960b9a02bc2e5007f001c01f807300ae01bc3238007000a01fc60e8b3301da31da03fc37900fe0a0202bc073007e4e0c0038b9317fe319400486390ca60a0402b865e80e700fc0038073010221440048aad06c20a545b94081807e01cc2229383000e000404a8031051619440408c7701220212040c03f00e602541bc9383000200c403fc651088a001c568809100f301f45894073a706001c5c98c650012194c14081031b32378c02bc8f1204e391403e8d7a807f4e0c0038073007e015c058806f80122d3c55680ed1689015e9c18073007e015c3258007006201bc5a280670012001460e406f800e020c00490470f42023c59580ed18e100fe0038b9300de00fa039c0570726)) (q (ReplayFast.packedGroup 4 0xdcc010400d801a0da400c40138aa20042004c01123f2003c84c802900121fcc8af80a100290006007801700020044015802500260d8400e801b006e0ddc01f401d805200d41bb80468037114439c801b04c200c400e803a80370e04228873912160c9c196801b0602033c30d822b053201aa009c739005200f40198023005a0fe41c0802f0026115c0188261064e0c0430d806b0f421fcc539403187020fe4225839f21ca0142017c099121600c4130829a804b0044004802506ee00ca012c36d004900ae1459099001100761bb801a802f47e40084001802247e40008053002e00440d481e1213200ac00e804280570afc11f802902ee0764529915f0eb601042ed91df005500760f0804908b2011400e802f08460e042228e6b01e5014e3f98010808f01a41b0802c803f011c021804506b6007a012c24f004901460b59059070205ac925400f801e0006000818c809f000460d404b8002326a024c001198d00a60008028808f000423c404580022bf2021c001163500fe0008d22807b00046bc403b80022ee201bc00118a500d60008c488067000463040318002365a017c001160d00b60008d56804f00045d34025800230d2011c00117f500860008bc2803f000456e401b80022f82009c0011a6100460008dce801700042ae818c8013) (q (ReplayFast.packedGroup 2 0x41ac00593830002000a002c7f5001e0014000c55b0ede24cc000400380062c7c06d8b00800b013c00887f706f2001a001c487007100060008027001e0044004800d0006003c09e80110012004c014800d000a1ce4025801f07b6242c18280cf23aa493402692691f3a44b40b087ef02ae113c319800726be) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34469 : (runProg 6 (evenMask 217) (s34469,get4 s34469 0) p34469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h80 h94 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s34469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3310,Z7713,(R u1 Z3 1)⟩,⟨Z599,(R (R Z4359 u60 60) u124 124),Z599,Z599⟩,⟨Z1424,Z5150,Z1424,Z1424⟩,⟨Z2270,Z6046,Z2270,Z2270⟩⟩,⟨⟨(R u65 Z130 65),Z3555,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z928,(R (R Z4664 u60 60) u124 124),Z928,Z928⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z5318,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3794,Z292,Z292⟩,⟨Z1042,(R (R Z4823 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1859,(R (R Z5478 u60 60) u124 124),Z1859,Z1859⟩,⟨Z2670,(R (R Z6779 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z491,(R (R Z4111 u60 60) u124 124),Z491,Z491⟩,⟨(R u29 Z1255 29),Z4991,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,Z5673,Z2150,Z2150⟩,⟨(R u104 Z2869 104),(R (R Z7306 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4409 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1461 u124 124),Z5194,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2306 45),Z6118,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z177,Z3615,Z177,Z177⟩,⟨Z969,Z4738,Z969,Z969⟩,⟨Z1753,Z5357,Z1753,Z1753⟩,⟨(R u49 Z2528 49),Z6410,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3843,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1131,Z4862,Z1131,Z1131⟩,⟨(R Z1946 u40 40),Z5525,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2750,Z6832,Z2750,Z2750⟩⟩,⟨⟨Z509,(R (R Z4180 u60 60) u124 124),Z509,Z509⟩,⟨Z1330,(R (R Z5039 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2177,Z5739,Z2177,Z2177⟩,⟨Z2946,(R (R Z7421 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3428,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z745 u16 16),(R (R Z4503 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1496 93),Z5231,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6206,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z993,Z4768,Z993,Z993⟩,⟨(R u103 Z1797 103),Z5418,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2575,Z6542,Z2575,Z2575⟩⟩,⟨⟨(R u24 Z356 24),Z3980,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1191,Z4912,Z1191,Z1191⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5566,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2779,Z6916,Z2779,Z2779⟩⟩,⟨⟨Z546,Z4258,Z546,Z546⟩,⟨Z1369,Z5081,Z1369,Z1369⟩,⟨Z2210,(R (R Z5811 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u127 Z3037 127),(R (R Z7452 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,Z4576,Z883,Z883⟩,⟨(R u93 Z1582 93),Z5263,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2460 u16 16) u40 40),Z6282,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z267,Z3732,Z267,Z267⟩,⟨Z1009,(R (R Z4796 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1834,Z5445,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z6630,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,⟨(R u24 Z1209 24),Z4954,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 Z2068 104),Z5619,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7191 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z565,Z4316,Z565,Z565⟩,⟨Z1403,Z5110,Z1403,Z1403⟩,⟨(R Z2238 u111 111),Z5978,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3244 127),(R (R Z7485 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3320,Z7740,(R u1 Z11 1)⟩,⟨Z606,Z4379,Z606,Z606⟩,⟨Z1434,Z5159,Z1434,Z1434⟩,⟨Z2281,Z6066,Z2281,Z2281⟩⟩,⟨⟨Z159,Z3572,Z159,Z159⟩,⟨Z932,Z4694,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5324 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6350,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z296,Z3800,Z296,Z296⟩,⟨(R u93 Z1077 93),Z4834,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1863 104),(R (R Z5496 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2677,(R (R Z6784 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,⟨(R u93 Z1286 93),Z5003,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,(R (R Z5690 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u104 Z2878 104),(R (R Z7401 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z671,Z4432,Z671,Z671⟩,⟨(R u29 Z1468 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z6142,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z183,Z3620,Z183,Z183⟩,⟨Z979,Z4744,Z979,Z979⟩,⟨Z1759,Z5368,Z1759,Z1759⟩,⟨(R u49 Z2532 49),Z6430,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3854,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4885,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u104 Z1961 104),Z5532,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2762 126),Z6842,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z518,Z4206,Z518,Z518⟩,⟨Z1347,(R (R Z5051 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2182,(R (R Z5747 u60 60) u124 124),Z2182,Z2182⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7437 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z771 u80 80),Z4517,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1503 29),Z5242,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6222,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3679,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z997,Z4772,Z997,Z997⟩,⟨(R u103 Z1809 103),Z5422,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),Z6554,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z380,Z3992,Z380,Z380⟩,⟨(R Z1196 u88 88),Z4923,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2022 103),(R (R Z5574 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2809 u63 63),(R (R Z6936 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z551,Z4276,Z551,Z551⟩,⟨Z1382,Z5088,Z1382,Z1382⟩,⟨Z2217,Z5853,Z2217,Z2217⟩,⟨(R u127 Z3044 127),(R (R Z7460 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z904,Z4595,Z904,Z904⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5278,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2492 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z276,Z3738,Z276,Z276⟩,⟨Z1023,Z4802,Z1023,Z1023⟩,⟨Z1847,Z5457,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6654,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z466,(R (R Z4040 u60 60) u124 124),Z466,Z466⟩,⟨(R u24 Z1213 24),Z4962,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 Z2075 104),(R (R Z5635 u60 60) u124 124),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z2831 127),(R (R Z7197 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z573,Z4328,Z573,Z573⟩,⟨Z1408,Z5118,Z1408,Z1408⟩,⟨Z2243,Z5995,Z2243,Z2243⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7495,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,Z7776,(R u65 Z20 65)⟩,⟨(R Z613 u80 80),Z4386,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1442,Z5173,Z1442,Z1442⟩,⟨(R Z2292 u124 124),Z6086,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z165,Z3582,Z165,Z165⟩,⟨Z941,(R (R Z4700 u60 60) u124 124),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5333,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6374,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨Z1095,Z4845,Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5510,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,(R (R Z6792 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z501,Z4136,Z501,Z501⟩,⟨Z1304,Z5008,Z1304,Z1304⟩,⟨Z2164,(R (R Z5714 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2893,(R (R Z7406 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3390,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z695 u16 16),(R (R Z4458 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1475 29),Z5211,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6158,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z187,Z3637,Z187,Z187⟩,⟨Z984,Z4752,Z984,Z984⟩,⟨Z1763,Z5378,Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z6494,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3861,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1149 24),(R (R Z4895 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u104 Z1965 104),Z5537,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2770,Z6855,Z2770,Z2770⟩⟩,⟨⟨Z525,Z4219,Z525,Z525⟩,⟨(R Z1354 u94 94),Z5060,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2186,(R (R Z5771 u60 60) u124 124),Z2186,Z2186⟩,⟨(R u126 Z2990 126),(R (R Z7441 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z776 u111 111),Z4535,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1554 29),Z5249,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z251,Z3715,Z251,Z251⟩,⟨(R u24 Z1001 24),(R (R Z4781 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1820,Z5427,Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z6567,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4006,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1200,Z4937,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5593,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u103 Z2816 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z557,Z4296,Z557,Z557⟩,⟨Z1390,Z5093,Z1390,Z1390⟩,⟨Z2224,Z5875,Z2224,Z2224⟩,⟨(R u126 Z3196 126),(R (R Z7472 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3503,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z908,(R (R Z4611 u60 60) u124 124),Z908,Z908⟩,⟨Z1606,(R (R Z5295 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2497 49),(R (R Z6311 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z283,Z3758,Z283,Z283⟩,⟨Z1030,Z4809,Z1030,Z1030⟩,⟨(R u104 Z1851 104),(R (R Z5461 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2649 u60 60),Z6674,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z476,Z4066,Z476,Z476⟩,⟨(R u24 Z1217 24),Z4975,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u45 Z2084 45),Z5653,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,Z7277,Z2841,Z2841⟩⟩,⟨⟨Z580,Z4334,Z580,Z580⟩,⟨Z1412,Z5129,Z1412,Z1412⟩,⟨Z2249,Z6014,Z2249,Z2249⟩,⟨Z3284,Z7548,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z7826,(R u65 Z24 65)⟩,⟨(R Z617 u80 80),Z4405,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1450,(R (R Z5180 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u45 Z2298 45),Z6102,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z173,Z3593,Z173,Z173⟩,⟨Z960,Z4733,Z960,Z960⟩,⟨Z1736,Z5342,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6390,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3823,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1111 24),Z4852,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1924,Z5517,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6800,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z505,Z4155,Z505,Z505⟩,⟨Z1322,Z5024,Z1322,Z1322⟩,⟨Z2171,(R (R Z5722 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u113 Z2933 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z720 u80 80) u94 94),Z4470,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u93 Z1490 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6182,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z191,Z3644,Z191,Z191⟩,⟨Z989,Z4757,Z989,Z989⟩,⟨(R Z1788 u39 39),(R (R Z5400 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),Z6533,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3881,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1158 24),Z4906,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5548 u60 60) u124 124),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u126 Z2775 126),Z6868,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z541,(R (R Z4243 u60 60) u124 124),Z541,Z541⟩,⟨(R Z1359 u94 94),Z5068,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2197,Z5797,Z2197,Z2197⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7446 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4542 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5258,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2456 u40 40),Z6258,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z262,Z3724,Z262,Z262⟩,⟨Z1005,Z4789,Z1005,Z1005⟩,⟨Z1827,Z5436,Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6586,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4023,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1205 24),Z4947,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z5605 u60 60) u124 124),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2820,(R (R Z7081 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z561,(R (R Z4303 u60 60) u124 124),Z561,Z561⟩,⟨Z1396,(R (R Z5099 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2231,Z5966,Z2231,Z2231⟩,⟨(R u126 (R (R Z3207 u94 94) u125 125) 126),(R (R Z7478 u16 16) u80 80),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z923,Z4655,Z923,Z923⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z5313,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2506 113),(R (R Z6323 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z288,Z3763,Z288,Z288⟩,⟨(R Z1037 u88 88),Z4817,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1855 104),(R (R Z5470 u60 60) u124 124),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2653 u60 60),Z6710,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z483,Z4102,Z483,Z483⟩,⟨(R u24 Z1221 24),Z4982,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u109 Z2121 109),Z5658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2853 24),(R (R Z7298 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z590 u16 16),Z4354,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1416,Z5142,Z1416,Z1416⟩,⟨Z2260,Z6030,Z2260,Z2260⟩,⟨(R u127 Z3299 127),Z7591,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,Z7714,(R u1 Z4 1)⟩,⟨Z600,(R (R Z4360 u60 60) u124 124),Z600,Z600⟩,⟨Z1425,Z5153,Z1425,Z1425⟩,⟨Z2272,Z6050,Z2272,Z2272⟩⟩,⟨⟨Z139,Z3563,Z139,Z139⟩,⟨Z929,Z4676,Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5321,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3795,Z293,Z293⟩,⟨Z1065,Z4827,Z1065,Z1065⟩,⟨Z1860,Z5490,Z1860,Z1860⟩,⟨Z2673,(R (R Z6780 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z492,(R (R Z4112 u60 60) u124 124),Z492,Z492⟩,⟨(R u29 Z1267 29),Z4997,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2151,Z5674,Z2151,Z2151⟩,⟨Z2871,Z7382,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4410 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),Z5197,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),Z6126,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z179,Z3616,Z179,Z179⟩,⟨Z970,Z4739,Z970,Z970⟩,⟨Z1754,Z5358,Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z6414,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z331,Z3847,Z331,Z331⟩,⟨Z1140,(R (R Z4865 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z1948 u40 40),Z5527,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2756 u62 62),Z6833,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z510,Z4192,Z510,Z510⟩,⟨Z1335,Z5043,Z1335,Z1335⟩,⟨Z2178,(R (R Z5740 u60 60) u124 124),Z2178,Z2178⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7422 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3430,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),(R (R Z4504 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R Z5232 u60 60) u124 124),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u109 Z2359 109),Z6210,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z994 24),Z4769,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1798 103),Z5419,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2576 49),Z6543,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3986,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1192,Z4917,Z1192,Z1192⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5568,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u126 Z2780 126),(R (R Z6932 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z547,Z4265,Z547,Z547⟩,⟨Z1370,Z5083,Z1370,Z1370⟩,⟨Z2211,(R (R Z5840 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u127 Z3038 127),(R (R Z7454 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z894,(R (R Z4578 u60 60) u124 124),Z894,Z894⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5264,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z6294 u16 16) u80 80),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z268,Z3733,Z268,Z268⟩,⟨Z1017,Z4799,Z1017,Z1017⟩,⟨Z1838,Z5450,Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z6638,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,(R (R Z4037 u60 60) u124 124),Z459,Z459⟩,⟨(R u24 Z1210 24),Z4955,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u104 Z2069 104),Z5621,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 Z2828 127),(R (R Z7192 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z567,Z4317,Z567,Z567⟩,⟨Z1404,Z5111,Z1404,Z1404⟩,⟨(R Z2240 u111 111),Z5986,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3246 127),(R (R Z7486 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3321,Z7748,(R u1 Z16 1)⟩,⟨Z607,Z4380,Z607,Z607⟩,⟨(R Z1437 u60 60),Z5161,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2283,Z6074,Z2283,Z2283⟩⟩,⟨⟨Z162,Z3574,Z162,Z162⟩,⟨Z933,Z4696,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5328,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6358,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z297,Z3810,Z297,Z297⟩,⟨(R u93 Z1082 93),(R (R Z4835 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z5499,Z1864,Z1864⟩,⟨(R Z2678 u124 124),(R (R Z6786 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z498,Z4130,Z498,Z498⟩,⟨(R u93 Z1287 93),Z5005,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,(R (R Z5699 u60 60) u124 124),Z2158,Z2158⟩,⟨(R u104 Z2880 104),(R (R Z7402 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z692 u16 16),Z4434,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1469 29),Z5208,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z6146,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z184,Z3632,Z184,Z184⟩,⟨Z980,Z4747,Z980,Z980⟩,⟨Z1760,(R (R Z5370 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3855,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1146 u94 94),(R (R Z4886 u60 60) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 Z1962 104),Z5533,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2764,Z6847,Z2764,Z2764⟩⟩,⟨⟨Z519,Z4207,Z519,Z519⟩,⟨Z1348,Z5057,Z1348,Z1348⟩,⟨Z2183,Z5757,Z2183,Z2183⟩,⟨(R u126 Z2978 126),(R (R Z7438 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4519,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1506 29),Z5243,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6226,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z233 65),Z3707,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z998,Z4773,Z998,Z998⟩,⟨(R u103 Z1810 103),Z5424,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2586 49),Z6558,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3994,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1197 u88 88),Z4926,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5577,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2810 u39 39),(R (R Z6944 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z554,Z4278,Z554,Z554⟩,⟨Z1383,Z5089,Z1383,Z1383⟩,⟨Z2218,(R (R Z5854 u60 60) u124 124),Z2218,Z2218⟩,⟨(R Z3049 u124 124),(R (R Z7468 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z905,Z4602,Z905,Z905⟩,⟨(R u93 Z1593 93),Z5279,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2493 49),(R (R Z6307 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z277,Z3739,Z277,Z277⟩,⟨Z1024,Z4803,Z1024,Z1024⟩,⟨Z1848,Z5458,Z1848,Z1848⟩,⟨Z2626,Z6658,Z2626,Z2626⟩⟩,⟨⟨Z471,Z4055,Z471,Z471⟩,⟨(R u24 Z1214 24),(R (R Z4963 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u104 Z2076 104),(R (R Z5640 u60 60) u124 124),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u103 Z2832 103),(R (R Z7199 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z574,Z4331,Z574,Z574⟩,⟨Z1409,Z5121,Z1409,Z1409⟩,⟨Z2244,Z6002,Z2244,Z2244⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7515,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,Z7781,(R u65 Z21 65)⟩,⟨(R Z614 u80 80),Z4387,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1444,Z5174,Z1444,Z1444⟩,⟨(R Z2293 u124 124),Z6090,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z166,Z3585,Z166,Z166⟩,⟨Z957,(R (R Z4710 u60 60) u124 124),Z957,Z957⟩,⟨Z1712,Z5335,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z308,Z3817,Z308,Z308⟩,⟨(R u24 Z1098 24),(R (R Z4846 u60 60) u124 124),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z1906 109),Z5512,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z6793,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z502,Z4143,Z502,Z502⟩,⟨Z1307,(R (R Z5009 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2165,Z5718,Z2165,Z2165⟩,⟨(R u113 Z2921 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z715,(R (R Z4459 u60 60) u124 124),Z715,Z715⟩,⟨(R u29 Z1476 29),Z5213,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z6170,Z2329,Z2329⟩⟩,⟨⟨Z188,Z3639,Z188,Z188⟩,⟨Z985,Z4753,Z985,Z985⟩,⟨Z1765,(R (R Z5379 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6498,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,Z3866,Z343,Z343⟩,⟨(R u24 Z1151 24),(R (R Z4898 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u104 Z1966 104),Z5538,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2771 126),Z6863,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z531,Z4227,Z531,Z531⟩,⟨(R Z1355 u94 94),Z5062,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2187,(R (R Z5776 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u126 Z2991 126),(R (R Z7442 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4536,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5253,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z6238,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z255,Z3716,Z255,Z255⟩,⟨(R u24 Z1002 24),Z4784,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1821,(R (R Z5428 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6574,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4008,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1202 24),Z4941,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z5595 u60 60) u124 124),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2817,(R (R Z7071 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z558,Z4298,Z558,Z558⟩,⟨Z1391,Z5095,Z1391,Z1391⟩,⟨Z2225,Z5954,Z2225,Z2225⟩,⟨(R u126 Z3198 126),(R (R Z7473 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3505,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,(R (R Z4612 u60 60) u124 124),Z920,Z920⟩,⟨(R u24 Z1624 24),Z5299,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2498 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z284,Z3759,Z284,Z284⟩,⟨Z1031,(R (R Z4810 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1852,Z5464,Z1852,Z1852⟩,⟨(R Z2650 u60 60),Z6678,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z477,Z4084,Z477,Z477⟩,⟨(R u24 Z1218 24),(R (R Z4976 u60 60) u124 124),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2110 109),Z5654,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u24 Z2844 24),(R (R Z7293 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z581,Z4336,Z581,Z581⟩,⟨Z1413,(R (R Z5135 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2251,Z6018,Z2251,Z2251⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7551,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,Z7829,(R u65 Z25 65)⟩,⟨Z618,Z4406,Z618,Z618⟩,⟨Z1451,(R (R Z5184 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u45 Z2300 45),Z6106,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z174,Z3595,Z174,Z174⟩,⟨Z962,Z4735,Z962,Z962⟩,⟨Z1737,Z5347,Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z6394,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3824,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1114,Z4854,Z1114,Z1114⟩,⟨Z1931,(R (R Z5518 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u113 Z2720 113),Z6807,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z506,Z4171,Z506,Z506⟩,⟨Z1323,Z5025,Z1323,Z1323⟩,⟨Z2174,Z5732,Z2174,Z2174⟩,⟨(R u113 Z2934 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z721 u80 80) u94 94),Z4471,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u93 Z1491 93),Z5222,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6190,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z192,Z3645,Z192,Z192⟩,⟨(R u24 Z990 24),Z4759,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1789,Z5408,Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6534,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,Z3922,Z347,Z347⟩,⟨Z1167,Z4907,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5552,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2776,Z6873,Z2776,Z2776⟩⟩,⟨⟨Z542,(R (R Z4244 u60 60) u124 124),Z542,Z542⟩,⟨Z1360,(R (R Z5070 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2198,(R (R Z5799 u60 60) u124 124),Z2198,Z2198⟩,⟨(R (R Z3022 u60 60) u63 63),(R (R Z7447 u16 16) u80 80),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3464,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4543 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5259,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6266,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z263,Z3725,Z263,Z263⟩,⟨(R u24 Z1006 24),Z4793,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1828,Z5439,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6590,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4027,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1206 24),Z4948,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5610,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7121,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨Z562,Z4313,Z562,Z562⟩,⟨Z1400,Z5103,Z1400,Z1400⟩,⟨Z2235,(R (R Z5970 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u126 (R (R Z3208 u94 94) u125 125) 126),(R (R Z7481 u16 16) u80 80),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z924,Z4656,Z924,Z924⟩,⟨(R (R Z1654 u88 88) u94 94),Z5314,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2507 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z289,Z3764,Z289,Z289⟩,⟨(R Z1038 u88 88),Z4820,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1856 104),Z5474,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2654 u60 60),(R (R Z6716 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z486,Z4106,Z486,Z486⟩,⟨(R u24 Z1222 24),Z4985,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u109 Z2122 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2855 24),(R (R Z7300 u16 16) u80 80),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z593,Z4356,Z593,Z593⟩,⟨Z1418,Z5143,Z1418,Z1418⟩,⟨(R Z2266 u60 60),Z6034,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u127 Z3300 127),Z7617,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,Z7734,(R u1 Z7 1)⟩,⟨Z601,Z4374,Z601,Z601⟩,⟨Z1427,(R (R Z5154 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2275,Z6058,Z2275,Z2275⟩⟩,⟨⟨Z141,Z3566,Z141,Z141⟩,⟨Z930,(R (R Z4683 u60 60) u124 124),Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5322,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6346 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z3797,Z294,Z294⟩,⟨(R u93 Z1070 93),Z4831,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1861 104),(R (R Z5491 u60 60) u124 124),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2675 u124 124),(R (R Z6782 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z495,Z4123,Z495,Z495⟩,⟨Z1278,Z4998,Z1278,Z1278⟩,⟨Z2152,Z5676,Z2152,Z2152⟩,⟨(R u104 Z2872 104),(R (R Z7398 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4411 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1464 u124 124),Z5198,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2314 109),Z6130,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z181,Z3618,Z181,Z181⟩,⟨Z971,Z4740,Z971,Z971⟩,⟨Z1756,Z5359,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z6422,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z332,Z3850,Z332,Z332⟩,⟨(R (R Z1142 u88 88) u94 94),Z4869,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u104 Z1951 104),Z5528,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2757,Z6839,Z2757,Z2757⟩⟩,⟨⟨Z511,Z4194,Z511,Z511⟩,⟨Z1336,(R (R Z5044 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2179,Z5743,Z2179,Z2179⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7434 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z747 u16 16),Z4515,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),Z5236,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6214,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3674,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z995 24),Z4770,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1800,Z5420,Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z6546,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3988,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1193,(R (R Z4918 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u103 Z2015 103),(R (R Z5569 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2783,(R (R Z6933 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z548,Z4270,Z548,Z548⟩,⟨Z1380,Z5084,Z1380,Z1380⟩,⟨Z2212,(R (R Z5844 u60 60) u124 124),Z2212,Z2212⟩,⟨(R u127 Z3042 127),(R (R Z7455 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z900,(R (R Z4579 u60 60) u124 124),Z900,Z900⟩,⟨(R u93 Z1590 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z6298 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z270,Z3735,Z270,Z270⟩,⟨Z1018,Z4800,Z1018,Z1018⟩,⟨(R u104 Z1845 104),(R (R Z5451 u60 60) u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2615 113),Z6646,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z460,(R (R Z4038 u60 60) u124 124),Z460,Z460⟩,⟨(R u24 Z1211 24),Z4957,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u104 Z2072 104),(R (R Z5622 u60 60) u124 124),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u103 Z2829 103),(R (R Z7193 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z568,Z4319,Z568,Z568⟩,⟨Z1406,(R (R Z5112 u60 60) u124 124),Z1406,Z1406⟩,⟨(R Z2241 u111 111),Z5990,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7488 u16 16) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3323,Z7753,(R u1 Z18 1)⟩,⟨Z611,Z4384,Z611,Z611⟩,⟨Z1440,(R (R Z5162 u60 60) u124 124),Z1440,Z1440⟩,⟨(R Z2289 u124 124),Z6078,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z163,Z3575,Z163,Z163⟩,⟨Z934,(R (R Z4698 u60 60) u124 124),Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5329,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6362,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z3811,Z298,Z298⟩,⟨(R u93 Z1083 93),Z4838,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1868,(R (R Z5500 u60 60) u124 124),Z1868,Z1868⟩,⟨(R Z2679 u124 124),(R (R Z6787 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z499,Z4132,Z499,Z499⟩,⟨(R u93 Z1292 93),Z5006,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,(R (R Z5702 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u104 Z2883 104),(R (R Z7404 u16 16) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩⟩,⟨⟨⟨Z35,Z3384,Z35,Z35⟩,⟨(R Z693 u16 16),Z4450,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1471 29),Z5209,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),Z6150,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z185,Z3633,Z185,Z185⟩,⟨Z982,(R (R Z4748 u60 60) u124 124),Z982,Z982⟩,⟨Z1761,Z5376,Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z6438,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z3856,Z340,Z340⟩,⟨(R (R Z1147 u88 88) u94 94),Z4890,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u104 Z1963 104),Z5535,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2768 126),Z6849,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z522,Z4210,Z522,Z522⟩,⟨Z1349,Z5058,Z1349,Z1349⟩,⟨Z2184,(R (R Z5758 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u126 Z2979 126),(R (R Z7439 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4527,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1508 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6229,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨Z999,Z4774,Z999,Z999⟩,⟨Z1815,Z5425,Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6562,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3996,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1198 u88 88),Z4928,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5578 u60 60) u124 124),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z6945 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z555,Z4280,Z555,Z555⟩,⟨Z1388,Z5090,Z1388,Z1388⟩,⟨Z2219,(R (R Z5857 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7469 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z906,Z4603,Z906,Z906⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5281,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2495 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z281,Z3741,Z281,Z281⟩,⟨Z1025,Z4804,Z1025,Z1025⟩,⟨(R u104 Z1849 104),Z5459,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2628,Z6662,Z2628,Z2628⟩⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,⟨(R u24 Z1215 24),Z4968,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 Z2082 104),(R (R Z5644 u60 60) u124 124),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7200 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z575,Z4332,Z575,Z575⟩,⟨Z1410,Z5123,Z1410,Z1410⟩,⟨Z2246,Z6006,Z2246,Z2246⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7516,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,Z7786,(R u65 Z22 65)⟩,⟨Z615,Z4388,Z615,Z615⟩,⟨Z1445,(R (R Z5175 u60 60) u124 124),Z1445,Z1445⟩,⟨(R Z2294 u124 124),Z6094,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z167,Z3589,Z167,Z167⟩,⟨Z958,(R (R Z4711 u60 60) u124 124),Z958,Z958⟩,⟨Z1723,Z5336,Z1723,Z1723⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z314,Z3818,Z314,Z314⟩,⟨(R u24 Z1107 24),Z4849,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5514,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),Z6795,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z503,Z4147,Z503,Z503⟩,⟨Z1310,Z5014,Z1310,Z1310⟩,⟨Z2166,Z5719,Z2166,Z2166⟩,⟨(R u113 Z2927 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z718 u80 80) u94 94),(R (R Z4460 u60 60) u124 124),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u29 Z1483 29),Z5217,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z189,Z3641,Z189,Z189⟩,⟨Z986,Z4754,Z986,Z986⟩,⟨(R Z1786 u39 39),Z5386,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2554 113),Z6510,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3868,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1154 24),Z4904,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1969,(R (R Z5539 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2773,Z6864,Z2773,Z2773⟩⟩,⟨⟨Z534,Z4235,Z534,Z534⟩,⟨(R Z1356 u94 94),Z5064,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2188,(R (R Z5783 u60 60) u124 124),Z2188,Z2188⟩,⟨(R Z2996 u124 124),(R (R Z7443 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4538,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5254,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),Z6242,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z256,Z3718,Z256,Z256⟩,⟨Z1003,Z4785,Z1003,Z1003⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6578,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4010,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1203 24),Z4942,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5599,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u127 Z2818 127),(R (R Z7075 u16 16) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z559,Z4300,Z559,Z559⟩,⟨Z1394,Z5096,Z1394,Z1394⟩,⟨Z2229,Z5958,Z2229,Z2229⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7475 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,Z4652,Z921,Z921⟩,⟨(R Z1629 u16 16),(R (R Z5300 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2502 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z285,Z3760,Z285,Z285⟩,⟨Z1035,Z4815,Z1035,Z1035⟩,⟨Z1853,Z5467,Z1853,Z1853⟩,⟨Z2651,Z6690,Z2651,Z2651⟩⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,⟨(R u24 Z1219 24),Z4979,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 Z2115 109),Z5656,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2847 24),(R (R Z7294 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z585,Z4341,Z585,Z585⟩,⟨Z1414,Z5139,Z1414,Z1414⟩,⟨Z2253,Z6022,Z2253,Z2253⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7581,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4407,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1453,(R (R Z5187 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u45 Z2302 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z175,Z3613,Z175,Z175⟩,⟨Z967,Z4736,Z967,Z967⟩,⟨Z1749,Z5348,Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z6398,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z328,Z3825,Z328,Z328⟩,⟨Z1127,Z4855,Z1127,Z1127⟩,⟨Z1943,Z5521,Z1943,Z1943⟩,⟨(R Z2731 u125 125),Z6811,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z507,(R (R Z4178 u60 60) u124 124),Z507,Z507⟩,⟨Z1327,(R (R Z5026 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2175,(R (R Z5735 u60 60) u124 124),Z2175,Z2175⟩,⟨(R u113 Z2939 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3424,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z722 u94 94),Z4497,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u93 Z1493 93),Z5223,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6194,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z193,Z3647,Z193,Z193⟩,⟨Z991,Z4761,Z991,Z991⟩,⟨(R Z1791 u39 39),(R (R Z5409 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),Z6535,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3975,Z353,Z353⟩,⟨Z1187,Z4910,Z1187,Z1187⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5555,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u126 Z2777 126),(R (R Z6886 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z544,Z4254,Z544,Z544⟩,⟨Z1363,Z5073,Z1363,Z1363⟩,⟨Z2199,Z5803,Z2199,Z2199⟩,⟨(R (R Z3024 u60 60) u63 63),(R (R Z7450 u16 16) u80 80),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4544 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5261,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2458 u16 16),Z6270,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z264,Z3726,Z264,Z264⟩,⟨(R u24 Z1007 24),Z4794,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1832,(R (R Z5440 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2605 113),Z6594,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4031,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1207 24),(R (R Z4949 u60 60) u124 124),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5611,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u127 Z2822 127),Z7157,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z563,Z4314,Z563,Z563⟩,⟨Z1401,Z5104,Z1401,Z1401⟩,⟨(R Z2236 u111 111),(R (R Z5971 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),(R (R Z7482 u16 16) u80 80),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,(R (R Z4662 u60 60) u124 124),Z926,Z926⟩,⟨(R (R Z1655 u80 80) u94 94),Z5316,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u113 Z2508 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3765,Z290,Z290⟩,⟨(R Z1040 u88 88),Z4821,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1857 104),Z5475,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2661,Z6724,Z2661,Z2661⟩⟩,⟨⟨Z488,Z4108,Z488,Z488⟩,⟨(R u24 Z1224 24),Z4987,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2133,Z5668,Z2133,Z2133⟩,⟨(R u24 Z2858 24),(R (R Z7303 u16 16) u80 80),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z594,(R (R Z4357 u60 60) u124 124),Z594,Z594⟩,⟨Z1419,Z5144,Z1419,Z1419⟩,⟨(R Z2267 u60 60),Z6038,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u126 Z3305 126),Z7690,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,Z7735,(R u1 Z8 1)⟩,⟨Z605,Z4378,Z605,Z605⟩,⟨Z1430,Z5158,Z1430,Z1430⟩,⟨Z2277,Z6062,Z2277,Z2277⟩⟩,⟨⟨Z158,Z3569,Z158,Z158⟩,⟨Z931,(R (R Z4684 u60 60) u124 124),Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5323,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6347 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z295,Z3799,Z295,Z295⟩,⟨(R u93 Z1076 93),Z4833,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1862 104),Z5495,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2676 u124 124),(R (R Z6783 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z496,Z4126,Z496,Z496⟩,⟨(R u93 Z1281 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R (R Z5677 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2877,(R (R Z7400 u16 16) u80 80),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4412 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1465 u124 124),Z5201,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2315 109),Z6134,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z182,Z3619,Z182,Z182⟩,⟨Z972,Z4741,Z972,Z972⟩,⟨Z1757,Z5363,Z1757,Z1757⟩,⟨(R u49 Z2531 49),Z6426,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z334,Z3852,Z334,Z334⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4873 u60 60) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u104 Z1954 104),(R (R Z5529 u60 60) u124 124),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2759 u62 62),Z6841,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z512,Z4198,Z512,Z512⟩,⟨Z1343,(R (R Z5048 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2180,(R (R Z5744 u60 60) u124 124),Z2180,Z2180⟩,⟨(R Z2970 u60 60),(R (R Z7435 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z748 u16 16),Z4516,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5238,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6218,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z996 24),Z4771,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 Z1808 103),Z5421,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),Z6550,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3990,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1195 u88 88),Z4922,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2016 103),Z5573,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z6935 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z550,Z4272,Z550,Z550⟩,⟨Z1381,(R (R Z5085 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2214,(R (R Z5847 u60 60) u124 124),Z2214,Z2214⟩,⟨(R u127 Z3043 127),(R (R Z7459 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z901,(R (R Z4580 u60 60) u124 124),Z901,Z901⟩,⟨(R u93 Z1591 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),(R (R Z6299 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z275,Z3737,Z275,Z275⟩,⟨Z1019,Z4801,Z1019,Z1019⟩,⟨Z1846,Z5455,Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z6651,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,(R (R Z4039 u60 60) u124 124),Z465,Z465⟩,⟨(R u24 Z1212 24),Z4960,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 Z2074 104),Z5632,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7195 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z569,Z4326,Z569,Z569⟩,⟨Z1407,Z5117,Z1407,Z1407⟩,⟨Z2242,Z5994,Z2242,Z2242⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7490,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,Z7758,(R u65 Z19 65)⟩,⟨(R Z612 u80 80),Z4385,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1441,Z5172,Z1441,Z1441⟩,⟨(R Z2291 u124 124),Z6082,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z164,Z3581,Z164,Z164⟩,⟨Z936,(R (R Z4699 u60 60) u124 124),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5330,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6366,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z299,Z3813,Z299,Z299⟩,⟨Z1091,Z4840,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5503 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2680 u124 124),(R (R Z6791 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z500,Z4134,Z500,Z500⟩,⟨(R u93 Z1293 93),Z5007,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,Z5713,Z2161,Z2161⟩,⟨(R Z2888 u88 88),(R (R Z7405 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z694 u16 16),Z4454,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1472 29),Z5210,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),Z6154,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z186,Z3635,Z186,Z186⟩,⟨Z983,Z4751,Z983,Z983⟩,⟨Z1762,Z5377,Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z6446,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3857,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1148,(R (R Z4891 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u104 Z1964 104),Z5536,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u126 Z2769 126),Z6850,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z524,Z4218,Z524,Z524⟩,⟨Z1353,Z5059,Z1353,Z1353⟩,⟨Z2185,Z5768,Z2185,Z2185⟩,⟨(R u126 Z2989 126),(R (R Z7440 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4529,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6231,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨(R u24 Z1000 24),Z4775,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1818,Z5426,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6566,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4002,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1199 u88 88),(R (R Z4934 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5581 u60 60) u124 124),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u127 Z2815 127),Z7021,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z556,Z4288,Z556,Z556⟩,⟨Z1389,Z5091,Z1389,Z1389⟩,⟨Z2223,(R (R Z5863 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u126 Z3195 126),(R (R Z7470 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z907,(R (R Z4610 u60 60) u124 124),Z907,Z907⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5282 u60 60) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2496 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z282,Z3756,Z282,Z282⟩,⟨Z1029,Z4807,Z1029,Z1029⟩,⟨(R u104 Z1850 104),Z5460,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2647,Z6666,Z2647,Z2647⟩⟩,⟨⟨Z475,Z4062,Z475,Z475⟩,⟨(R u24 Z1216 24),Z4970,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2083,(R (R Z5647 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2840,(R (R Z7201 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z579,Z4333,Z579,Z579⟩,⟨Z1411,Z5127,Z1411,Z1411⟩,⟨Z2247,Z6010,Z2247,Z2247⟩,⟨Z3264,Z7547,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z7823,(R u65 Z23 65)⟩,⟨(R Z616 u80 80),Z4395,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1447,Z5179,Z1447,Z1447⟩,⟨(R u45 Z2297 45),Z6098,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z172,Z3591,Z172,Z172⟩,⟨Z959,(R (R Z4712 u60 60) u124 124),Z959,Z959⟩,⟨Z1735,(R (R Z5337 u60 60) u124 124),Z1735,Z1735⟩,⟨Z2522,Z6386,Z2522,Z2522⟩⟩,⟨⟨Z321,Z3821,Z321,Z321⟩,⟨(R u24 Z1108 24),Z4850,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5516,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),Z6799,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z504,Z4154,Z504,Z504⟩,⟨Z1321,(R (R Z5018 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2170,Z5720,Z2170,Z2170⟩,⟨(R u113 Z2928 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z719 u80 80),Z4469,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),Z5218,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6178,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z190,Z3642,Z190,Z190⟩,⟨Z988,Z4755,Z988,Z988⟩,⟨(R Z1787 u39 39),(R (R Z5387 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2555 113),Z6518,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3875,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1155 24),Z4905,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1975,Z5547,Z1975,Z1975⟩,⟨(R u126 Z2774 126),Z6865,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z536,Z4238,Z536,Z536⟩,⟨(R Z1358 u94 94),Z5066,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2189,Z5796,Z2189,Z2189⟩,⟨Z2999,(R (R Z7444 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z87,Z3462,Z87,Z87⟩,⟨(R u49 (R u1 Z850 1) 49),Z4540,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6254,Z2435,Z2435⟩⟩,⟨⟨Z261,Z3719,Z261,Z261⟩,⟨Z1004,Z4788,Z1004,Z1004⟩,⟨Z1826,Z5434,Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6582,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4012,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1204 24),Z4943,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5603,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u103 Z2819 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z560,(R (R Z4302 u60 60) u124 124),Z560,Z560⟩,⟨Z1395,Z5098,Z1395,Z1395⟩,⟨Z2230,Z5962,Z2230,Z2230⟩,⟨(R u126 (R (R Z3206 u94 94) u125 125) 126),(R (R Z7477 u16 16) u80 80),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z922,Z4654,Z922,Z922⟩,⟨Z1639,(R (R Z5307 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u49 Z2505 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z287,Z3762,Z287,Z287⟩,⟨(R Z1036 u88 88),Z4816,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1854,Z5469,Z1854,Z1854⟩,⟨(R Z2652 u60 60),Z6698,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z480,Z4087,Z480,Z480⟩,⟨(R u24 Z1220 24),Z4981,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u109 Z2116 109),Z5657,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2849 24),(R (R Z7296 u16 16) u80 80),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R Z588 u16 16),Z4343,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1415,Z5141,Z1415,Z1415⟩,⟨Z2255,Z6026,Z2255,Z2255⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7582,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4408,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1456,Z5193,Z1456,Z1456⟩,⟨(R u45 Z2303 45),Z6114,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z176,Z3614,Z176,Z176⟩,⟨Z968,Z4737,Z968,Z968⟩,⟨Z1750,(R (R Z5349 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z6406,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z329,Z3830,Z329,Z329⟩,⟨Z1128,(R (R Z4856 u60 60) u124 124),Z1128,Z1128⟩,⟨(R Z1945 u40 40),Z5523,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2734,Z6812,Z2734,Z2734⟩⟩,⟨⟨Z508,(R (R Z4179 u60 60) u124 124),Z508,Z508⟩,⟨Z1328,Z5036,Z1328,Z1328⟩,⟨Z2176,Z5738,Z2176,Z2176⟩,⟨(R Z2942 u125 125),(R (R Z7420 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z724,(R (R Z4502 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1494 93),Z5224,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6198,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z194,Z3649,Z194,Z194⟩,⟨Z992,(R (R Z4765 u60 60) u124 124),Z992,Z992⟩,⟨(R u103 Z1796 103),(R (R Z5412 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2574,Z6541,Z2574,Z2574⟩⟩,⟨⟨Z354,Z3976,Z354,Z354⟩,⟨Z1190,Z4911,Z1190,Z1190⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5556 u60 60) u124 124),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u126 Z2778 126),(R (R Z6902 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z545,Z4256,Z545,Z545⟩,⟨Z1368,Z5077,Z1368,Z1368⟩,⟨Z2209,(R (R Z5804 u60 60) u124 124),Z2209,Z2209⟩,⟨(R Z3025 u63 63),(R (R Z7451 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4555,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5262,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6278,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z265,Z3729,Z265,Z265⟩,⟨(R u24 Z1008 24),Z4795,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1833,Z5443,Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z6598,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4034,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1208 24),Z4953,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z5614 u60 60) u124 124),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u103 Z2823 103),(R (R Z7188 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z564,Z4315,Z564,Z564⟩,⟨Z1402,Z5106,Z1402,Z1402⟩,⟨(R Z2237 u111 111),Z5974,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3242 127),(R (R Z7484 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3550,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z927,(R (R Z4663 u60 60) u124 124),Z927,Z927⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z5317,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2509 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3793,Z291,Z291⟩,⟨(R Z1041 u88 88),Z4822,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1858,Z5477,Z1858,Z1858⟩,⟨Z2667,(R (R Z6733 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z489,(R (R Z4110 u60 60) u124 124),Z489,Z489⟩,⟨(R u24 Z1226 24),(R (R Z4988 u60 60) u124 124),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2136,(R (R Z5669 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2867,(R (R Z7305 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z595,(R (R Z4358 u60 60) u124 124),Z595,Z595⟩,⟨Z1421,(R (R Z5145 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2269,(R (R Z6042 u16 16) u80 80),Z2269,Z2269⟩,⟨(R u126 Z3306 126),Z7698,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34469 ok34469)

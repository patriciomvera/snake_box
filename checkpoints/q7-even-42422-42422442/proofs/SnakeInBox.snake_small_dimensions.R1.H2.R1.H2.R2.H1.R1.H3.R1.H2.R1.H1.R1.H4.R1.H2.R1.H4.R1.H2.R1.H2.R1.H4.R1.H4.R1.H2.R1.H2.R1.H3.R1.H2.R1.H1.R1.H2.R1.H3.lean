import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s42120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986815065) (lf 140749300727828) (lf 57349)) (node (lf 101716168335525) (lf 13691805772) (lf 140753998102616) (lf 101716168335525)) (node (lf 125907840344261) (lf 131955086458956) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 1130531059885998102) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13355901063) (lf 3293443) (lf 828759099465728036) (lf 13355901063)) (node (lf 8707655931444491223180) (lf 918844280247222307) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 954855486422417448) (lf 1663051) (lf 1663051)) (node (lf 7047258153) (lf 1130531063778312272) (lf 7047258153) (lf 7047258153))) (node (node (lf 1225023080250851340) (lf 3440961) (lf 1062940778773020710) (lf 1225023080250851340)) (node (lf 134702591025331) (lf 1134999473395925008) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192721) (lf 918844280247222336) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167084) (lf 8560172030501967134728) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 303139) (lf 3408241) (lf 8560181064089500958776) (lf 303139)) (node (lf 1007677) (lf 98967589650476) (lf 1007677) (lf 1007677)) (node (lf 53332287348821) (lf 1144052852273938528) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445818464107210014896) (lf 738668410120208398) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1597575) (lf 2089211) (lf 7231871356900223533078) (lf 1597575)) (node (lf 128105521225897) (lf 16107724912) (lf 128105521225897) (lf 128105521225897)) (node (lf 98531217821732469624815622) (lf 138552827412566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 101166881374235) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111943) (lf 3244301) (lf 7674737337554715590692) (lf 110512261111943)) (node (lf 97318524477583) (lf 112156629106755) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 900814489917128748) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1049465172316979368) (lf 140754334580840) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1243039680132456466) (lf 3342663) (lf 1107986675215024184) (lf 1243039680132456466)) (node (lf 1499191) (lf 100059853537296) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1135023662652096576) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291535) (lf 1153049057083326472) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99517413531813) (lf 3441021) (lf 1153049060304551992) (lf 99517413531813)) (node (lf 2056363) (lf 112161863598126) (lf 2056363) (lf 2056363)) (node (lf 778267) (lf 140754333794312) (lf 778267) (lf 778267)) (node (lf 8389566579) (lf 96766553423886) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630683653) (lf 2089087) (lf 1098975076168925206) (lf 4630683653)) (node (lf 15772000427) (lf 954870334661230632) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 810740298346299432) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 1130517868027969592) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217674763) (lf 3326231) (lf 891809494383247398) (lf 42334217674763)) (node (lf 97318524526761) (lf 116559172075604) (lf 97318524526761) (lf 97318524526761)) (node (lf 8117504253868195217548) (lf 95663954706478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 1152999579059339272) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1237015) (lf 3211609) (lf 114361021169744) (lf 1237015)) (node (lf 135802102669479) (lf 1080973869248479248) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 1080973869248675912) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144046262788341934) (lf 7674674273965792755724) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 88859811084653856798556166) (lf 100066497314832) (lf 1062957271447437380) (lf 88859811084653856798556166)) (node (lf 4362592303) (lf 131953475846196) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 1130494775464869902) (lf 6510321741) (lf 6510321741)) (node (lf 1135041812513980596) (lf 8560172033800502018062) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2617319431) (lf 9445881521099197104318) (lf 936831191771381782) (lf 2617319431)) (node (lf 97318390292645) (lf 95662746656814) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 8855337967672552390696) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1130533261996294212) (lf 6912794663) (lf 6912794663))) (node (node (lf 43431850270731) (lf 3506477) (lf 7305793449980110340134) (lf 43431850270731)) (node (lf 12148170899) (lf 13422362640) (lf 12148170899) (lf 12148170899)) (node (lf 44535523155985) (lf 1135006070466150452) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057873101) (lf 828759097586679816) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237129) (lf 3309923) (lf 1099008063262589036) (lf 1237129)) (node (lf 35737953558569) (lf 1135039055815114768) (lf 35737953558569) (lf 35737953558569)) (node (lf 103366625961301253300994070) (lf 9298239989218691383372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192074449) (lf 792714907807285262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1384489) (lf 11678277678) (lf 1107999865461997648) (lf 1384489)) (node (lf 581699) (lf 14227767360) (lf 581699) (lf 581699)) (node (lf 8523604055) (lf 1130504671472320532) (lf 8523604055) (lf 8523604055)) (node (lf 140204310421719) (lf 792716007721582612) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 155655) (lf 7852597305) (lf 1153022669609173012) (lf 155655)) (node (lf 97318121824393) (lf 14228414548) (lf 9076870070726705397868) (lf 97318121824393)) (node (lf 125907571875973) (lf 14362001486) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 138000521805862) (lf 1876163) (lf 1876163))) (node (node (lf 22541129293831) (lf 3416479) (lf 1044931881579905060) (lf 22541129293831)) (node (lf 1433647) (lf 963880284506996808) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 1134999473396383784) (lf 15772246155) (lf 15772246155)) (node (lf 7047028777) (lf 1130538760359821392) (lf 7047028777) (lf 7047028777))) (node (node (lf 1543675923) (lf 3547567) (lf 9076843010646034153510) (lf 1543675923)) (node (lf 103916265447589) (lf 94564442800144) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027423944) (lf 1135017065582231616) (lf 14027423944) (lf 14027423944)) (node (lf 9298240007367613317292) (lf 8560181037701221892104) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1351843) (lf 3539313) (lf 8707800052675719594040) (lf 1351843)) (node (lf 1007679) (lf 112161729380396) (lf 1007679) (lf 1007679)) (node (lf 6510288983) (lf 1130494775062216712) (lf 6510288983) (lf 6510288983)) (node (lf 9445818463007429755056) (lf 6789149494732342476814) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1335443) (lf 14020088513050675347548) (lf 8560036930209727168534) (lf 1335443)) (node (lf 8560118009301034123428) (lf 17046986878) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127007083520135) (lf 17046683744) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047258149) (lf 138001998282822) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812293645844612) (lf 3375377) (lf 8707800041680603316260) (lf 900812293645844612)) (node (lf 131403519221903) (lf 1080976073842098252) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 954857685445673004) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 1108015258960576620) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147925139) (lf 3539277) (lf 107763951403076) (lf 12147925139)) (node (lf 30239992635415) (lf 100062001020944) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 7822338331533634011208) (lf 48933972369477) (lf 48933972369477)) (node (lf 110620845065368920025317422) (lf 792711609138135052) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99517413499013) (lf 3359103) (lf 9076897063737167347768) (lf 99517413499013)) (node (lf 8389140541) (lf 11677728814) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 138000521592844) (lf 1810643) (lf 1810643)) (node (lf 8389566517) (lf 1098975075632054286) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074084997) (lf 14093884496544902398014) (lf 828744800714293270) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1135014319756378152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 819747496393097256) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 1130534360702631992) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 3309861) (lf 1098975077242667046) (lf 81000834017446539126980612)) (node (lf 97318457409704) (lf 131952334995552) (lf 97318457409704) (lf 97318457409704)) (node (lf 8707854109071898083468) (lf 819754094670823476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 792723703497785352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777044238822162438) (lf 3162463) (lf 1098992670099800144) (lf 10256777044238822162438)) (node (lf 135802505322663) (lf 112156629106704) (lf 135802505322663) (lf 135802505322663)) (node (lf 990909030104334484) (lf 963882476215320652) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129856946257) (lf 882782498684698636) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96218610196615) (lf 5235040272) (lf 9076861041537218084932) (lf 96218610196615)) (node (lf 8523341871) (lf 109963377180726) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1130504671069667342) (lf 8389369933) (lf 8389369933)) (node (lf 1135041811574325428) (lf 9076689875064563744782) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4764852231) (lf 141304291885296) (lf 9076843001849941131286) (lf 4764852231)) (node (lf 130303739125925) (lf 1144009973803499566) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 7822338313941447966760) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 140754334285892) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723237347941498886) (lf 3457327) (lf 1153029267886997542) (lf 81605370723237347941498886)) (node (lf 8929043885775664726162) (lf 14362001424) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192783) (lf 900819987475267638) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307900154029) (lf 1098975075229401096) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1515669) (lf 3309929) (lf 1108016362028974190) (lf 1515669)) (node (lf 4362543157) (lf 100066832859176) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 117654187327566) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507191877809) (lf 6051207674188580175886) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31338833174537) (lf 13087703092) (lf 1153049061915164752) (lf 31338833174537)) (node (lf 1630403) (lf 16912449600) (lf 1630403) (lf 1630403)) (node (lf 17047478486) (lf 137998642118676) (lf 17047478486) (lf 17047478486)) (node (lf 140204310323383) (lf 6789149498030877360148) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1106053) (lf 1693418338862825528) (lf 1153030366190682132) (lf 1106053)) (node (lf 128104447402121) (lf 14362001475) (lf 1153056760912593012) (lf 128104447402121)) (node (lf 7822338331541218279556) (lf 17046683726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 1130517866820010022) (lf 1892547) (lf 1892547))) (node (node (lf 9740061023700435124228) (lf 3547567) (lf 7231952429390097743908) (lf 9740061023700435124228)) (node (lf 11142328850567594852390) (lf 1135017070347386952) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 42336231399437) (lf 783720899605282860) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 138004682096728) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013723795) (lf 3260741) (lf 882806693846089784) (lf 12013723795)) (node (lf 103915996881045) (lf 95661806960656) (lf 103915996881045) (lf 103915996881045)) (node (lf 131955422757064) (lf 112156629106752) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856897103) (lf 8707800026287440527368) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1351717) (lf 3424633) (lf 1044936275599753272) (lf 1351717)) (node (lf 1548467) (lf 11543511084) (lf 1548467) (lf 1548467)) (node (lf 5973385289) (lf 1130512367248523272) (lf 5973385289) (lf 5973385289)) (node (lf 16577896691) (lf 747675609374965774) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 872488965) (lf 141304224719085) (lf 1153012774138593302) (lf 872488965)) (node (lf 8560118009301034107016) (lf 810740302842593320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1035937878814244998) (lf 7379472340983537303592) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 138004548419692) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3522833) (lf 1153035864822644772) (lf 9597722763)) (node (lf 105015105872015) (lf 116553870327875) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 7896026214343152943150) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 1130538762373087342) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220741) (lf 3178833) (lf 140750643134532) (lf 1220741)) (node (lf 93696104730989123407855638) (lf 116553870213136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 963880277192065096) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192058031) (lf 792723703766220812) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8412490009117514285188) (lf 3473791) (lf 891820484265033796) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 100067638165556) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 1130517865075179532) (lf 1827019) (lf 1827019)) (node (lf 139104664576213) (lf 7305739393590442262542) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221601413) (lf 141304358953151) (lf 1153022669743390742) (lf 13221601413)) (node (lf 59926403964941) (lf 810742501865848876) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 918826688061112360) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 140749837393976) (lf 7986815079) (lf 7986815079))) (node (node (lf 11610988683) (lf 3227943) (lf 7305739406784581795878) (lf 11610988683)) (node (lf 131953275027624) (lf 138551552344160) (lf 131953275027624) (lf 131953275027624)) (node (lf 61028197523471) (lf 1135006070465888308) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792429613) (lf 8560027915313891016712) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12282159239) (lf 3440993) (lf 129754184122456) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 131948912164880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 1144026463994495052) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1657386792662171728) (lf 1062926485121859596) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 100617059360903) (lf 10939531280) (lf 1153035867104346182) (lf 100617059360903)) (node (lf 139650796011694) (lf 117659958689846) (lf 139650796011694) (lf 139650796011694)) (node (lf 16980353229) (lf 1130531059349127182) (lf 16980353229) (lf 16980353229)) (node (lf 8523800679) (lf 1044913185855569934) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 9597689991) (lf 17249042672) (lf 792724804888477732) (lf 9597689991)) (node (lf 130304007577765) (lf 954862087988478004) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 9298077839840896450600) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 1130533262130511942) (lf 16577781959) (lf 16577781959))) (node (node (lf 11678113930) (lf 3424565) (lf 9076689888258703278118) (lf 11678113930)) (node (lf 31339638464533) (lf 17046683664) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 963870381587415094) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091597) (lf 7674674271766769500168) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220749) (lf 3309933) (lf 7305793459875714990136) (lf 1220749)) (node (lf 12416639157) (lf 11274928168) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 138546787385422) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303419347153) (lf 7231799294908138962958) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 57728185999397) (lf 524323) (lf 1153055658985029712) (lf 57728185999397)) (node (lf 46734412161093) (lf 117661166649416) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 1130537656821645332) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1144050111280365750) (lf 828759098391986196) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1597573) (lf 1024123) (lf 1153055654958497812) (lf 1597573)) (node (lf 101716168319113) (lf 786499) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 138552693194836) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1130534359494672422) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152083120300038) (lf 3260681) (lf 8707691955289546227748) (lf 9740205152083120300038)) (node (lf 97318524510375) (lf 112163272900684) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132458639373) (lf 819749696624312364) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789159081) (lf 1130533264412213352) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801122323) (lf 3211591) (lf 1044936280431722552) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 98961281417232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 6443089984) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 1044909887320686600) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 88253503491431971867082756) (lf 3219847) (lf 1107986671322464312) (lf 88253503491431971867082756)) (node (lf 1564843) (lf 98967723868206) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 1130533257969762312) (lf 761931) (lf 761931)) (node (lf 16577880243) (lf 828759097989333006) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 9445872513900345131196) (lf 936845489583292438) (lf 1409392645)) (node (lf 7181017131) (lf 918826688060915747) (lf 7181017131) (lf 7181017131)) (node (lf 44535120453701) (lf 783718700582027304) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 17181311003) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3293461) (lf 1153049058962374692) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 131952334995534) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 900815589428756526) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 140754334695542) (lf 1941613) (lf 1941613))) (node (node (lf 14295670933) (lf 3391829) (lf 1062958375522631750) (lf 14295670933)) (node (lf 135802102669491) (lf 918844280247222288) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 954873078608461896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374758) (lf 936845488912203788) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 30239724216359) (lf 1335312) (lf 936856480538820676) (lf 30239724216359)) (node (lf 16980091053) (lf 12080234548) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 1130534357749841932) (lf 2056395) (lf 2056395)) (node (lf 139104664461493) (lf 8781478919489890746382) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 7231862348606289805445) (lf 140204310388927) (lf 891795195497594902) (lf 7231862348606289805445)) (node (lf 11068532865973856059428) (lf 954857689941966892) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333810761) (lf 900812289685913640) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 107758045659163) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758734477) (lf 3457321) (lf 8707691956389057855526) (lf 13758734477)) (node (lf 7717953587) (lf 11677319184) (lf 7717953587) (lf 7717953587)) (node (lf 100949364644900102929432590) (lf 918833286473154612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630956) (lf 7305658325498614562824) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 963870385950048390) (lf 3539297) (lf 1062977067220303976) (lf 963870385950048390)) (node (lf 1515577) (lf 1144030862041055248) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 963882476886474828) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363565) (lf 9076861010750892507148) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8486322024707362447522) (lf 13087604776) (lf 1044949469739286608) (lf 8486322024707362447522)) (node (lf 175926223028284) (lf 139650191573046) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338135) (lf 140754333843470) (lf 6510338135) (lf 6510338135)) (node (lf 7986667575) (lf 1153051256509267982) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 747687704002871332) (lf 10134610055)) (node (lf 130304812884133) (lf 963877534855512118) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 1080956277062484008) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 140754334302278) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 3391803) (lf 9002947947960004640806) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 918826688060915728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843418129) (lf 9371909859828724056118) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127590573) (lf 1153022668803866632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1810573) (lf 3244399) (lf 9002893914660080746552) (lf 1810573)) (node (lf 516157) (lf 131952670539816) (lf 516157) (lf 516157)) (node (lf 1108007568553951382) (lf 9372081013107238862932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419314353) (lf 8559964868217642598414) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10920940896786378440740) (lf 13422362691) (lf 1108015258624950360) (lf 10920940896786378440740)) (node (lf 97926090784102505085681668) (lf 13690847308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 138000521674774) (lf 843877) (lf 843877)) (node (lf 9372058511608756486326) (lf 1044931880506163220) (lf 9372058511608756486326) (lf 9372058511608756486326)))))) (node (node (node (node (node (lf 90117) (lf 7986815033) (lf 7674674278363839266836) (lf 90117)) (node (lf 92919941079177) (lf 1335374) (lf 9076861061328427384936) (lf 92919941079177)) (node (lf 112713432342661) (lf 138552156323916) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1130537656955863062) (lf 1892581) (lf 1892581))) (node (node (lf 13356032135) (lf 3318163) (lf 891809494249029668) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 918844288233209928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302231115) (lf 8855392010868080934952) (lf 5302231115) (lf 5302231115)) (node (lf 7584161865) (lf 1130533262801600592) (lf 7584161865) (lf 7584161865))) (node (node (lf 1225023080250851336) (lf 3473729) (lf 1107976775717814310) (lf 1225023080250851336)) (node (lf 99517816152213) (lf 1144006672784883728) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298487368) (lf 109956397858880) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8855504637150434525356) (lf 1153029265873731592) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 319523) (lf 3457393) (lf 1153030368606601272) (lf 319523)) (node (lf 516147) (lf 100067101294636) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 1130480481410842632) (lf 48934106603593) (lf 48934106603593)) (node (lf 8892402629997261095088) (lf 8560027918612425900046) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1204363) (lf 2056435) (lf 7305658333195195957270) (lf 1204363)) (node (lf 128104984289417) (lf 16912769148) (lf 128104984289417) (lf 128104984289417)) (node (lf 98531217821735768159698950) (lf 139652339056726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 101166881923128) (lf 7315726437) (lf 7315726437))) (node (node (lf 11342520453) (lf 3293453) (lf 891802892078989348) (lf 11342520453)) (node (lf 131403519221927) (lf 112163273048140) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 7822338316140471222316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110232232) (lf 1130534364192292972) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10182981059645083369476) (lf 3391821) (lf 140749837828152) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 900819985864507408) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 131948912312384) (lf 16309182611) (lf 16309182611)) (node (lf 69826438094895) (lf 9076861008551869251592) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 125905692598437) (lf 3473789) (lf 9076861034940148318264) (lf 125905692598437)) (node (lf 1126004373065187498) (lf 11677581358) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 680011) (lf 1130481581190922252) (lf 680011) (lf 680011)) (node (lf 7852679253) (lf 1044931880103510030) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4630814725) (lf 69826438225983) (lf 1107982275423682582) (lf 4630814725)) (node (lf 11745452171) (lf 963877533915988008) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 819747495453573160) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 138001058037816) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 3178789) (lf 936845490657034278) (lf 42334217707533)) (node (lf 132503030849709) (lf 116561319559252) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707800064226900869260) (lf 1080959575597514798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930661) (lf 6124994647185017716744) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 47832446984211) (lf 3359067) (lf 1044949474571255888) (lf 47832446984211)) (node (lf 135802102669463) (lf 1135017065582231568) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 1135017065582428232) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144045712696983726) (lf 828739303156154380) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88859811120682653817520134) (lf 109962102112272) (lf 1071964470836396100) (lf 88859811120682653817520134)) (node (lf 8523358271) (lf 138550545711156) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 96766552924174) (lf 8389402717) (lf 8389402717)) (node (lf 1135041812513849524) (lf 7674737325460087685134) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4764803079) (lf 9408965512754617893054) (lf 1044917583902081046) (lf 4764803079)) (node (lf 97318390292621) (lf 107214061289518) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 9298059825442386935848) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1130534361507938372) (lf 16040927463) (lf 16040927463))) (node (node (lf 25839664226311) (lf 3522861) (lf 7674728331454972461094) (lf 25839664226311)) (node (lf 16308936883) (lf 13690830864) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412361) (lf 900819985864589366) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873069) (lf 936845488643768328) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1515671) (lf 3342691) (lf 1108015262517346412) (lf 1515671)) (node (lf 4362543159) (lf 94569274638376) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 9372026965513663807564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 7674512145478718750734) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31338833174565) (lf 13087653934) (lf 140751447720016) (lf 31338833174565)) (node (lf 614467) (lf 14362001472) (lf 614467) (lf 614467)) (node (lf 8523604047) (lf 1130511268542185492) (lf 8523604047) (lf 8523604047)) (node (lf 140204310421687) (lf 6789140490831622602772) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 286727) (lf 7852466233) (lf 7305793440084505690132) (lf 286727)) (node (lf 128104984289447) (lf 14227767363) (lf 9076897092324469669996) (lf 128104984289447)) (node (lf 125908377247941) (lf 786510) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1130504672680280102) (lf 1876131) (lf 1876131))) (node (node (lf 40133315338247) (lf 3449251) (lf 1098975077108449316) (lf 40133315338247)) (node (lf 61026049810471) (lf 109957605818435) (lf 61026049810471) (lf 61026049810471)) (node (lf 1053954476615417994) (lf 1144006672785342504) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 108807456308923179341512744) (lf 140754334384208) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3422740499) (lf 3178821) (lf 1153049059096592422) (lf 3422740499)) (node (lf 101716973625493) (lf 1080958476085461008) (lf 101716973625493) (lf 101716973625493)) (node (lf 131955422757064) (lf 1144024264971190336) (lf 131955422757064) (lf 131955422757064)) (node (lf 1957999) (lf 1153030365385375752) (lf 1957999) (lf 1957999))) (node (node (lf 1368227) (lf 3359091) (lf 9002947957855609290808) (lf 1368227)) (node (lf 417835) (lf 11543363628) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 138000521560072) (lf 5973401673) (lf 5973401673)) (node (lf 1990771) (lf 7231871352502177021966) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597587) (lf 14020088513050675347516) (lf 8707610882799672016918) (lf 1597587)) (node (lf 8560081976655523119240) (lf 17046683715) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127008023044231) (lf 138554572243056) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 138002669371472) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3408145) (lf 8781587017975575740452) (lf 1138699)) (node (lf 96218744414351) (lf 1135019269370642508) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 1080958476085887020) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960523) (lf 1130538762238869612) (lf 7449960523) (lf 7449960523))) (node (node (lf 14295408787) (lf 3359055) (lf 1044942877501489220) (lf 14295408787)) (node (lf 34638307581975) (lf 109955995140112) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133264076821) (lf 8855355999663247949896) (lf 51133264076821) (lf 51133264076821)) (node (lf 140203907735787) (lf 1152999579327774732) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 125906229502117) (lf 3383707) (lf 1153055657374416952) (lf 125906229502117)) (node (lf 4094074925) (lf 131953073193006) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 1130504670935449612) (lf 1810635) (lf 1810635)) (node (lf 7852433461) (lf 1107982274886811662) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221568645) (lf 14093884496544365527102) (lf 8560117995003019984918) (lf 13221568645)) (node (lf 1417261) (lf 1144006675268616232) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 819747497601056808) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 1130537659237564472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797121270329483274) (lf 3326245) (lf 1107982276497424422) (lf 9887797121270329483274)) (node (lf 1080961229026328744) (lf 131948912312387) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 61028331806791) (lf 900818886352961588) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930605) (lf 6789140484234552836104) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1252047979033059334) (lf 3318163) (lf 1107999869354557520) (lf 1252047979033059334)) (node (lf 135801968320663) (lf 1080976068271767568) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364884) (lf 112156629123148) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913489) (lf 9002893890470824935436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 127005338443943) (lf 13086867472) (lf 1153055658179723332) (lf 127005338443943)) (node (lf 12819292335) (lf 112162400469046) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1130511268139532302) (lf 14832804045) (lf 14832804045)) (node (lf 2023543) (lf 936826793724870670) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617434119) (lf 17249059068) (lf 1153049058022850582) (lf 2617434119)) (node (lf 130303739125901) (lf 819754099167117364) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 7896125290236420390952) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 1130517868967493702) (lf 16577847527) (lf 16577847527))) (node (node (lf 95667109314694) (lf 3522863) (lf 7674737338654227218470) (lf 95667109314694)) (node (lf 1482805) (lf 786448) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 9371846809433940754486) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091621) (lf 140749300629512) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12416360585) (lf 3342697) (lf 140753461706862) (lf 12416360585)) (node (lf 3825639465) (lf 11274813480) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 1080981565829988430) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303419347177) (lf 6124994650483552600078) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 57728185999399) (lf 12215148598) (lf 9076861048134287851600) (lf 57728185999399)) (node (lf 1663171) (lf 17046683712) (lf 1663171) (lf 1663171)) (node (lf 53332555800657) (lf 1130531059751780372) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310192311) (lf 7305658332095684329492) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1138821) (lf 1693418338862694456) (lf 936830092259754004) (lf 1138821)) (node (lf 101716705222821) (lf 14362894422) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412634141899923931268) (lf 117661971955796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 137999850078246) (lf 1892515) (lf 1892515))) (node (node (lf 9740205138888510980100) (lf 3178761) (lf 7674674287159932289060) (lf 9740205138888510980100)) (node (lf 11142328842320922066958) (lf 1144024264971190339) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162629) (lf 7379508371979579588652) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 138005084799064) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161436819) (lf 3293509) (lf 891813893100847160) (lf 14161436819)) (node (lf 134702322458773) (lf 819754091852234768) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 1080976068271767616) (lf 5839167571) (lf 5839167571)) (node (lf 62129856897071) (lf 8781587002582412951560) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29140078370853) (lf 3449251) (lf 1062950674377670712) (lf 29140078370853)) (node (lf 1548459) (lf 131952938975276) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 1130517864806744072) (lf 6510288969) (lf 6510288969)) (node (lf 16443662547) (lf 8560036925811680657422) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1409359877) (lf 141304224719069) (lf 828759098526203926) (lf 1409359877)) (node (lf 1400875) (lf 819747502097350696) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 7822194198753371848744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 138004682637422) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3178773) (lf 1044925280483475492) (lf 11476770955)) (node (lf 131403384938639) (lf 117660831105102) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 819750796135940142) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 140754334629998) (lf 16040943819) (lf 16040943819))) (node (node (lf 1482901) (lf 3211601) (lf 936857585956028486) (lf 1482901)) (node (lf 93696104703966975552176150) (lf 6442975248) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 109957605867592) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735727) (lf 7674584201973245181964) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8412526037914533249156) (lf 3506559) (lf 8560181070686570725444) (lf 8412526037914533249156)) (node (lf 1548469) (lf 12080119860) (lf 1548469) (lf 1548469)) (node (lf 2056415) (lf 137998105247756) (lf 2056415) (lf 2056415)) (node (lf 139104664576181) (lf 7674674275065304383502) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074183301) (lf 141304358887647) (lf 7305793441184017317910) (lf 11074183301)) (node (lf 33538124849165) (lf 819749701120606252) (lf 33538124849165) (lf 33538124849165)) (node (lf 57730333745221) (lf 92364211748904) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 140754334187576) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758472331) (lf 3260711) (lf 7674674288259443916838) (lf 13758472331)) (node (lf 131953275011240) (lf 139648916504672) (lf 131953275011240) (lf 131953275011240)) (node (lf 100949364644900102929465414) (lf 7822320306140008218676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 59930162339885) (lf 1153011673687425032) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14429642887) (lf 3473761) (lf 134152230699096) (lf 14429642887)) (node (lf 9076626847213796245654) (lf 138546787237904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 954875277631717452) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138960) (lf 1098955282677694476) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 127005875364007) (lf 131952334995472) (lf 1044943972181147718) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 12214599734) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810637) (lf 1130533258372415502) (lf 1810637) (lf 1810637)) (node (lf 8523800663) (lf 140747018534926) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 10134560903) (lf 3162371) (lf 6789149506826970382372) (lf 10134560903)) (node (lf 103915728511117) (lf 1135006073083625524) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 9371864816135868874792) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1130534361642156102) (lf 16577781927) (lf 16577781927))) (node (node (lf 11678113926) (lf 3359031) (lf 1153030367398641702) (lf 11678113926)) (node (lf 64325255864357) (lf 819747494782369808) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 100062001217590) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091565) (lf 828737104132898824) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1548437) (lf 3342701) (lf 7674728341350577111096) (lf 1548437)) (node (lf 12416639145) (lf 116559507521576) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 9298122900026426048596) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419347121) (lf 7305586271203111387150) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 57727112224777) (lf 1335360) (lf 1153056758496673872) (lf 57727112224777)) (node (lf 55531042086981) (lf 13422559304) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348688) (lf 1130538756333289492) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1144050111280234678) (lf 891809493175287828) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1138823) (lf 1040507) (lf 7674584207470803320854) (lf 1138823)) (node (lf 128105521160357) (lf 1597536) (lf 128105521160357) (lf 128105521160357)) (node (lf 47834058006599) (lf 139652204838996) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 1130537658029604902) (lf 1990851) (lf 1990851))) (node (node (lf 9740205152083120300036) (lf 3293449) (lf 9002839860469435924516) (lf 9740205152083120300036)) (node (lf 97318524510351) (lf 954875276826345507) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 900814488306450476) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 1130534363923857512) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801122309) (lf 3227975) (lf 1062950678941237304) (lf 46732801122309)) (node (lf 9002839869819446395028) (lf 954862082686615568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 131948912164928) (lf 16309199059) (lf 16309199059)) (node (lf 69826438324303) (lf 1098953083654438920) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 88255274378863047984037892) (lf 3375485) (lf 140749837107256) (lf 88255274378863047984037892)) (node (lf 2056383) (lf 100067235512366) (lf 2056383) (lf 2056383)) (node (lf 1007709) (lf 1130534357481406472) (lf 1007709) (lf 1007709)) (node (lf 16309182643) (lf 882802293517877262) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483134469) (lf 9445872513900345000124) (lf 96767090294806) (lf 2483134469)) (node (lf 7181033515) (lf 918826693899681832) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964805) (lf 8855220874082240544808) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 17181925552) (lf 15638241477) (lf 15638241477))) (node (node (lf 909820592747806859) (lf 3162391) (lf 9076861023945032040484) (lf 909820592747806859)) (node (lf 8781505959783715651726) (lf 131954482479182) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 918829986730311726) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930667) (lf 792710509358055432) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12147925125) (lf 3424597) (lf 1098987172541661254) (lf 12147925125)) (node (lf 105015777091751) (lf 109956397858832) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400518164) (lf 8855392028460266979400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372026984762366017710) (lf 96766419206156) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 30239724199943) (lf 548880) (lf 8560226106682844512324) (lf 30239724199943)) (node (lf 2072765) (lf 116560312827956) (lf 2072765) (lf 2072765)) (node (lf 1126021967398977738) (lf 1130537656284774412) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 139104664330421) (lf 9076626824669780443150) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1105927) (lf 9445881521099734106334) (lf 8560181045397803286550) (lf 1105927)) (node (lf 11068532857727317475340) (lf 94568939520044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933703852041) (lf 7822320299542938452008) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 107760394633284) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 3522857) (lf 9002839861568947552294) (lf 918828891447050372)) (node (lf 3691405331) (lf 12080021520) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 98962489589812) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 747672310840082440) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237141) (lf 3162467) (lf 1099005864239333480) (lf 1237141)) (node (lf 35737953558581) (lf 131948912312336) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003847) (lf 1080976068271931468) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192107217) (lf 1153051256375050252) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8486285992611741450374) (lf 11544059948) (lf 1062963868517204048) (lf 8486285992611741450374)) (node (lf 175926223028280) (lf 13422362688) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510338127) (lf 1130485979774369812) (lf 6510338127) (lf 6510338127)) (node (lf 69826975260727) (lf 1153052356020912142) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 130303739076749) (lf 1144021519950659638) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 1134999473396236328) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584161895) (lf 114355115524123) (lf 7584161895) (lf 7584161895))) (node (node (lf 44531361882121) (lf 3350935) (lf 9076734924254977064998) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 92364211552272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192777) (lf 1080963973644025910) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307497500845) (lf 7305793433487435923464) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1810621) (lf 3285391) (lf 1153029269094957112) (lf 1810621)) (node (lf 499763) (lf 138549740404776) (lf 499763) (lf 499763)) (node (lf 1108003719927611542) (lf 1135024762163822678) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132506789224625) (lf 9076473702282449567758) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10920940896786378440712) (lf 13423370312) (lf 140753461166168) (lf 10920940896786378440712)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827459) (lf 1130504671606538262) (lf 827459) (lf 827459)) (node (lf 7986913385) (lf 1062946279015677972) (lf 7986913385) (lf 7986913385)))))) (node (node (node (node (node (lf 155653) (lf 7986683961) (lf 8560117993903508357140) (lf 155653)) (node (lf 128104447402149) (lf 639043) (lf 1153055660595642472) (lf 128104447402149)) (node (lf 125908377215173) (lf 139651667968076) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1130538756467507222) (lf 1925349) (lf 1925349))) (node (node (lf 7305658333200028598407) (lf 3326211) (lf 936845490522816548) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 109956397858883) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 9298113868637915480104) (lf 15772262603) (lf 15772262603)) (node (lf 7584161833) (lf 1130534362313244752) (lf 7584161833) (lf 7584161833))) (node (node (lf 1225023080250834952) (lf 3506497) (lf 140748629147686) (lf 1225023080250834952)) (node (lf 134702322573477) (lf 94562295316496) (lf 134702322573477) (lf 134702322573477)) (node (lf 101553901283135817486237712) (lf 954873077803057216) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298240007368015970476) (lf 7674737322161552801800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 352291) (lf 3482023) (lf 936849883469054008) (lf 352291)) (node (lf 516139) (lf 11543248940) (lf 516139) (lf 516139)) (node (lf 5973401685) (lf 1130481580922486792) (lf 5973401685) (lf 5973401685)) (node (lf 9445818464107209818288) (lf 1153011674090078222) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1335435) (lf 2056427) (lf 7674593214670058078230) (lf 1335435)) (node (lf 128105521160329) (lf 16912449603) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 16107044960) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 138001058758712) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004101) (lf 3162383) (lf 936838888352776228) (lf 13490004101)) (node (lf 105015240155279) (lf 1080976071694614604) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114897932) (lf 918828888426643500) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992018976014504) (lf 1130537662727225452) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1243039680132456452) (lf 3457357) (lf 891820490170613828) (lf 1243039680132456452)) (node (lf 65424767508519) (lf 918834384642424848) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 138546787385408) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110621361578709332567834702) (lf 1153051256106614792) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 99517145063557) (lf 3506557) (lf 9003083065844430651448) (lf 99517145063557)) (node (lf 4362575925) (lf 116559910174766) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 1130484879725854732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329415221) (lf 1062946278613024782) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 9463472261) (lf 14093884496544902529118) (lf 140749300744214) (lf 9463472261)) (node (lf 15772016811) (lf 92369916264488) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 7379517376979811090472) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1130531062167699512) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652990688889487364) (lf 3195173) (lf 96768164036646) (lf 9887652990688889487364)) (node (lf 132503030849705) (lf 1135023665269669972) (lf 132503030849705) (lf 132503030849705)) (node (lf 8707854109071898132620) (lf 1144009971320225838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722662989) (lf 7305586267904576503816) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47832446984199) (lf 3391835) (lf 1062963873080770640) (lf 47832446984199)) (node (lf 135801968418983) (lf 112155421147152) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 1144024264971386952) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 9002839847275296391180) (lf 1974385) (lf 1974385))) (node (node (lf 88859811120685952352403462) (lf 112155286855696) (lf 140750642413636) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 139650057355316) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 96766553710606) (lf 6241820749) (lf 6241820749)) (node (lf 1103514964915290292) (lf 891790797451083790) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1543626759) (lf 141304359002353) (lf 1107967979624792086) (lf 1543626759)) (node (lf 130304007577771) (lf 95668451147822) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514274869385) (lf 9371846801737359360040) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1130537660042870852) (lf 16577798375) (lf 16577798375))) (node (node (lf 43431850270727) (lf 3359023) (lf 882796792335859750) (lf 43431850270727)) (node (lf 12282388627) (lf 638992) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 100062001102902) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127639757) (lf 96766150770696) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12416376969) (lf 3178857) (lf 140753327489132) (lf 12416376969)) (node (lf 3825655849) (lf 95668786282536) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215052822) (lf 116554675683406) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303419363537) (lf 666610816082149390) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 22542605918217) (lf 12080930868) (lf 9003056057440805912656) (lf 22542605918217)) (node (lf 680003) (lf 786496) (lf 680003) (lf 680003)) (node (lf 12913288357932668993614) (lf 1130512368053829652) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 135805995245751) (lf 7674584206371291693076) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 548871) (lf 7047159865) (lf 1153029266679037972) (lf 548871)) (node (lf 101716168335497) (lf 14228676692) (lf 1153056760375722092) (lf 101716168335497)) (node (lf 117111747289221) (lf 16107044942) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 1130511269750145062) (lf 1925351) (lf 1925351))) (node (node (lf 22541129293829) (lf 3482023) (lf 1107982276363206692) (lf 22541129293829)) (node (lf 61026049777679) (lf 1080973874818842696) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 9372026945722454507560) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 138004279394392) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3195205) (lf 9076861025044543668262) (lf 10134659219)) (node (lf 134702591025317) (lf 1135001672419213328) (lf 134702591025317) (lf 134702591025317)) (node (lf 16107839692) (lf 112155421147200) (lf 16107839692) (lf 16107839692)) (node (lf 62129856929871) (lf 936823495189987336) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1400995) (lf 3506547) (lf 9076734934150581715000) (lf 1400995)) (node (lf 94905178124558540946620442) (lf 116559775957036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287332425) (lf 1130504670667014152) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986913395) (lf 7305658328797149446158) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 7158066364012550996100) (lf 14020088513050675216444) (lf 9002758787979561713686) (lf 7158066364012550996100)) (node (lf 8560118005452542083208) (lf 17047249022) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575462789314) (lf 139654083887216) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 16845766744) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3457297) (lf 9002947946860493013028) (lf 1006739467)) (node (lf 131403384971431) (lf 1144026463994478659) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 1135001672419639340) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 140754334613612) (lf 16040960235) (lf 16040960235))) (node (node (lf 12147925139) (lf 3457359) (lf 1098986073030033476) (lf 12147925139)) (node (lf 65424633159703) (lf 112155286831120) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 9298077857433082495048) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192090799) (lf 9002677717688710758412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6641602578041397330052) (lf 3408255) (lf 1153056756886061112) (lf 6641602578041397330052)) (node (lf 8389107765) (lf 138550143057966) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 1130511268005314572) (lf 2056413) (lf 2056413)) (node (lf 68727329300533) (lf 140749300678670) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 10000375941) (lf 141304358953199) (lf 9002839852772854530070) (lf 10000375941)) (node (lf 24741897609229) (lf 1144006672785104936) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852101) (lf 8855256902879259574312) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 1130538758749208632) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270128132100) (lf 3162407) (lf 140749300875302) (lf 9887797121270128132100)) (node (lf 1080961229026328744) (lf 131954482479200) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 44535523106831) (lf 954862082686713908) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722466349) (lf 7674584199774221926408) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12282159251) (lf 3375457) (lf 140751448440912) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 1135019264605519888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 1080976068271784012) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129722695761) (lf 936825694213242892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100616656707719) (lf 116553870237712) (lf 936857580050448454) (lf 100616656707719)) (node (lf 17114325175) (lf 12214452278) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 1130512367651176462) (lf 16980353237) (lf 16980353237)) (node (lf 8523800691) (lf 8560226076996030562318) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4764917767) (lf 141304291885296) (lf 9076861016248450646038) (lf 4764917767)) (node (lf 103915728511141) (lf 918833290969448500) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 918826689403387944) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 138001997561926) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597698182) (lf 3375413) (lf 891803991590617126) (lf 9597698182)) (node (lf 64324987412517) (lf 16107044880) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434513) (lf 918834384776822838) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057823949) (lf 7231952413996934955016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1515657) (lf 3178861) (lf 140753864360052) (lf 1515657)) (node (lf 4362543145) (lf 109962437656616) (lf 4362543145) (lf 4362543145)) (node (lf 135804653068487) (lf 1144031961552699470) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057856721) (lf 792716007318929422) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 57727112241161) (lf 12214362166) (lf 1153051260938453072) (lf 57727112241161)) (node (lf 1728707) (lf 13422411848) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 1130533258775068692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 135805189939383) (lf 7674593213570546450452) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1204357) (lf 1693418338057388088) (lf 140747421188116) (lf 1204357)) (node (lf 97318121808009) (lf 786467) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 14227865684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1130531060959739942) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 828752497295687716) (lf 79791760605864921497911300)) (node (lf 11142328850567594852366) (lf 1144024269602144328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 810742497369554988) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 138005219033176) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 945853788350218387) (lf 3342661) (lf 936849889374634040) (lf 945853788350218387)) (node (lf 6936804533563976614036) (lf 98960341893136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718215763) (lf 1135019264605519936) (lf 7718215763) (lf 7718215763)) (node (lf 69826572574799) (lf 9002947931467330224136) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 29140078338053) (lf 3539321) (lf 1071957873766629432) (lf 29140078338053)) (node (lf 2056381) (lf 138550008840236) (lf 2056381) (lf 2056381)) (node (lf 12691792317210438565960) (lf 137997836812296) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16443662515) (lf 9076545759876487626766) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 141304224719037) (lf 882802294054748182) (lf 2483101701)) (node (lf 3154485291) (lf 92369916002344) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 774711501327269928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 138005085290612) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3195157) (lf 140748494929956) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 10939531342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 9371765740242601426990) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 1130538762775740532) (lf 16040943787) (lf 16040943787))) (node (node (lf 1745045) (lf 3244369) (lf 108863463030854) (lf 1745045)) (node (lf 93696104730989123407757334) (lf 131948912050192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 1080973869248528456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773485231) (lf 792724803277864972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8412526040113556504708) (lf 3539327) (lf 8781541999571487998020) (lf 8412526040113556504708)) (node (lf 16980091061) (lf 109963242962996) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 1130531059214909452) (lf 1728715) (lf 1728715)) (node (lf 134706483601589) (lf 828740402667782158) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221666949) (lf 141304358887615) (lf 1153029266813255702) (lf 13221666949)) (node (lf 59926403915789) (lf 900814494413422636) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 92365419708456) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 1130512371275055172) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988677) (lf 3309863) (lf 828753596807315494) (lf 11610988677)) (node (lf 1466419) (lf 11274616848) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 900818887963639860) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 792724803009429512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14429905047) (lf 3490145) (lf 135251742343256) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 116554675683344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 8855392030659290234956) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792527921232) (lf 140746884317196) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 127005338427527) (lf 131954482479120) (lf 140750776631366) (lf 127005338427527)) (node (lf 1441187619047702584) (lf 131953610063926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2072797) (lf 1130534357884059662) (lf 2072797) (lf 2072797)) (node (lf 8523800631) (lf 1153049057485979662) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 7305658340891777351716) (lf 11208302727)) (node (lf 130304007577741) (lf 100066497511478) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747652) (lf 954855485617061928) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 1130537660177088582) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3424567) (lf 936839987864404006) (lf 9346855575561)) (node (lf 64325255864341) (lf 92363272028176) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 954863183003811894) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 8560117987306438590472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1810581) (lf 3162479) (lf 882806687940509752) (lf 1810581)) (node (lf 12416622761) (lf 117659019165736) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568553951430) (lf 1080980466318442580) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507057660081) (lf 7674521152677973508110) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 57728185999369) (lf 548928) (lf 1099005860212703320) (lf 57728185999369)) (node (lf 46734412128261) (lf 138551887888456) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457315920) (lf 140754333892628) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1112522164304265398) (lf 936845489449074708) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1204359) (lf 1007731) (lf 792724803948953622) (lf 1204359)) (node (lf 128104447385737) (lf 16107462768) (lf 128104447385737) (lf 128104447385737)) (node (lf 47834057990151) (lf 14362083414) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990819) (lf 1130538757541249062) (lf 1990819) (lf 1990819))) (node (node (lf 11342520455) (lf 3326217) (lf 1153022670682914852) (lf 11342520455)) (node (lf 131403519221931) (lf 954875284275494988) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947140) (lf 94563235004460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461608) (lf 1130537662458789992) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1243022085866012676) (lf 3260743) (lf 1071957878195994680) (lf 1243022085866012676)) (node (lf 9002857884217955877012) (lf 98962489376784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 138546787237952) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324271) (lf 140746615881736) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 88255274414891845003001860) (lf 3391869) (lf 8707908139066776682552) (lf 88255274414891845003001860)) (node (lf 1466539) (lf 11677466670) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 1130537656016338952) (lf 761883) (lf 761883)) (node (lf 9224480056519836713138) (lf 891809492772634638) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 9445872513899808129212) (lf 1044931880640380950) (lf 4630618117)) (node (lf 11745468587) (lf 918841537642201128) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 7379508369780556333096) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1130511270958104632) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3211543) (lf 1153055656032239652) (lf 1155085)) (node (lf 8781505959783715618958) (lf 139648916504654) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 918829987938271278) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722712141) (lf 792711608869699592) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14295408773) (lf 3359063) (lf 1107994371796418630) (lf 14295408773)) (node (lf 135802505339063) (lf 954873077803057168) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470319301) (lf 9298113886230101524552) (lf 134704470319301) (lf 134704470319301)) (node (lf 1080995317913796782) (lf 1098975075497836556) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 88858040197222780681601030) (lf 1597456) (lf 1153035866970128452) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 117659824472116) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1130538755796418572) (lf 1810525) (lf 1810525)) (node (lf 134705544077493) (lf 1153022669206519822) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1006706695) (lf 9445881521099734106302) (lf 9076689879462610255894) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 107213927219244) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874249) (lf 7896107275837910876200) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 138001863344196) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 3391789) (lf 9076626837863919976486) (lf 1171471)) (node (lf 7717969971) (lf 12214255632) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412365) (lf 954862083492184116) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824868412175078228012) (lf 8560036922513145774088) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10134659209) (lf 3195235) (lf 1108013063494090856) (lf 10134659209)) (node (lf 31339772813353) (lf 138546787385360) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 1135019264605683788) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107185) (lf 9003083041655174840332) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8486322021408760414342) (lf 13087637548) (lf 1071971067906162768) (lf 8486322021408760414342)) (node (lf 175926223011896) (lf 13690830912) (lf 175926223011896) (lf 175926223011896)) (node (lf 8523620447) (lf 1130494775867523092) (lf 8523620447) (lf 8523620447)) (node (lf 65428660084791) (lf 1153055654555844622) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 13355835527) (lf 3260675) (lf 8707610890496253411364) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 112161125400640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249747592) (lf 1144006672785195048) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7584161893) (lf 114357464399952) (lf 7584161893) (lf 7584161893))) (node (node (lf 1224988445433233416) (lf 3375425) (lf 1153035864956862502) (lf 1224988445433233416)) (node (lf 93091568025198314593337364) (lf 92365419511824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750363153) (lf 1135007169977778230) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127393965) (lf 7674728314962298044424) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 120958896734348) (lf 3309935) (lf 7674737348549831868472) (lf 120958896734348)) (node (lf 499755) (lf 139649252048936) (lf 499755) (lf 499755)) (node (lf 1108007568553853078) (lf 1135039055815114848) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419117745) (lf 792723703900438542) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10920940896786378424328) (lf 13691543628) (lf 1108019656671527000) (lf 10920940896786378424328)) (node (lf 97926681115941660810297348) (lf 117661435084876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827427) (lf 1130512368188047382) (lf 827427) (lf 827427)) (node (lf 7986913369) (lf 1098975076034707476) (lf 7986913369) (lf 7986913369)))))) (node (node (node (node (node (lf 90119) (lf 7852597337) (lf 9002839851673342902292) (lf 90119)) (node (lf 101716705222823) (lf 1597518) (lf 1153056760107286632) (lf 101716705222823)) (node (lf 117111478853765) (lf 14227767374) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1130517866685792292) (lf 1990885) (lf 1990885))) (node (node (lf 1122313) (lf 3350935) (lf 96768029818916) (lf 1122313)) (node (lf 8707709976289488437388) (lf 109964249645128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 1080956277062631464) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 1130537660848177232) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1204243) (lf 3522881) (lf 8707908129171172032550) (lf 1204243)) (node (lf 134702322573461) (lf 918828887084204048) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579145) (lf 109957605818432) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298226494919463764140) (lf 891787498916200456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 417827) (lf 3506545) (lf 8560226100085774745656) (lf 417827)) (node (lf 516123) (lf 109962706092076) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 1130484879457419272) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445818464106941382832) (lf 792724803412082702) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1597579) (lf 2072701) (lf 747680007421476886) (lf 1597579)) (node (lf 6789194545579406164104) (lf 16913031292) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 118210990497927) (lf 16912449632) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 138001864065092) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490266249) (lf 3244303) (lf 8560226089090658467876) (lf 13490266249)) (node (lf 131404458762415) (lf 1080976068271767619) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082885) (lf 94564443078700) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 1108015258624950299) (lf 1925227) (lf 1925227))) (node (node (lf 1220755) (lf 3490125) (lf 936856486444400708) (lf 1220755)) (node (lf 65424767508503) (lf 954863182198259728) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 918844280381472840) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567834670) (lf 1153055654153191432) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 125906229469349) (lf 3539325) (lf 1153052358839484472) (lf 125906229469349)) (node (lf 4362575917) (lf 117659421818926) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 1130494775330652172) (lf 1827037) (lf 1827037)) (node (lf 8389566549) (lf 1071953477867782158) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10000343173) (lf 14093884496544902529086) (lf 7305739397988488773654) (lf 10000343173)) (node (lf 15771984011) (lf 1080971124227833896) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745223) (lf 7527091329569755938856) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 1130533261190987832) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797105876965343236) (lf 3260709) (lf 1044931881714122790) (lf 9887797105876965343236)) (node (lf 132503030833321) (lf 117660831187030) (lf 132503030833321) (lf 132503030833321)) (node (lf 8707854107422429315212) (lf 7379517383576880857140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722662957) (lf 6125057697579801018376) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1252047976952643590) (lf 3539291) (lf 1071971072335528016) (lf 1252047976952643590)) (node (lf 135801968418967) (lf 954875276826345488) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364932) (lf 954875276826361932) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856946281) (lf 1153022669072302092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100617059377319) (lf 112163272884240) (lf 1153049061109858372) (lf 100617059377319)) (node (lf 8523341879) (lf 12214337590) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 138000521609230) (lf 8389369941) (lf 8389369941)) (node (lf 9298262528114529304756) (lf 8560181040999756775438) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2617368583) (lf 141304291885296) (lf 140747555405846) (lf 2617368583)) (node (lf 95119232770189) (lf 107214061436974) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 918826688195428392) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1130538759554515012) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863553039) (lf 3408175) (lf 8560172046994641551398) (lf 43433863553039)) (node (lf 16308953267) (lf 14227767312) (lf 16308953267) (lf 16308953267)) (node (lf 44535523123217) (lf 7896107283534492270646) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127639725) (lf 1044931879700856840) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220745) (lf 3211625) (lf 1099009162774216814) (lf 1220745)) (node (lf 35737953542185) (lf 98967321215016) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164807) (lf 1080980466318344270) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419363505) (lf 8559955861018387841038) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 57727112241189) (lf 12080144436) (lf 9076843033735778336848) (lf 57727112241189)) (node (lf 1614019) (lf 16107044928) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 1130517865612050452) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323415) (lf 792724803814735892) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1693418338862825560) (lf 891794095985967124) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 14362632278) (lf 1153055660998295662) (lf 128105521160359)) (node (lf 8412670172896167502018) (lf 16912449614) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1130512369261789222) (lf 1990887) (lf 1990887))) (node (node (lf 40134926016521) (lf 3514795) (lf 140749300858916) (lf 40134926016521)) (node (lf 11142112669538808283150) (lf 1135017065582231619) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551710789) (lf 9372080988917983051816) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404841) (lf 138004547862616) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013707411) (lf 3227973) (lf 1153055656166457382) (lf 12013707411)) (node (lf 134702591025301) (lf 810743593928343568) (lf 134702591025301) (lf 134702591025301)) (node (lf 16107839688) (lf 954875276826345536) (lf 16107839688) (lf 16107839688)) (node (lf 62129856929839) (lf 8560226073697495678984) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1466531) (lf 3252619) (lf 1153035866164822072) (lf 1466531)) (node (lf 1564861) (lf 117659287601196) (lf 1564861) (lf 1564861)) (node (lf 6510288981) (lf 1130511267736879112) (lf 6510288981) (lf 6510288981)) (node (lf 111830139851395719213236274) (lf 7674593210272011567118) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1089541) (lf 14020088513050138345532) (lf 9076545764274534137878) (lf 1089541)) (node (lf 8560118009301034123400) (lf 774711505823563816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 963880284776317062) (lf 139654889193596) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 138004279984232) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 3490065) (lf 9076734923155465437220) (lf 2885787659)) (node (lf 131403384971407) (lf 1144026468625399884) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 1144008871808598060) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 1130537662861443182) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408787) (lf 3539279) (lf 1107993272284790852) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 5235015696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 9371864833728054919240) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735783) (lf 792716007184711692) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8412526040113757855906) (lf 3441023) (lf 7674737355146901635140) (lf 8412526040113757855906)) (node (lf 8389107757) (lf 139649654702126) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 1130512367516958732) (lf 1827027) (lf 1827027)) (node (lf 68727329169461) (lf 7231952417295469838350) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074117765) (lf 141304358953183) (lf 9076626829067826954262) (lf 11074117765)) (node (lf 59926403964965) (lf 783720904101576748) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 900812289283194920) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 140749836845083) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270329483268) (lf 3211559) (lf 7231952430489609371686) (lf 9887797121270329483268)) (node (lf 131953275027628) (lf 138546787385411) (lf 131953275027628) (lf 131953275027628)) (node (lf 61028331806735) (lf 98962489475124) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792429645) (lf 738665111585325064) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14429642899) (lf 3408225) (lf 127555160834136) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 1144026463994478608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1135019264605536332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792662171752) (lf 1153035863212032012) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 127004935774343) (lf 116561319460880) (lf 8560226107782356140102) (lf 127004935774343)) (node (lf 17114325167) (lf 116560447045686) (lf 17114325167) (lf 17114325167)) (node (lf 1810645) (lf 1130517865209397262) (lf 1810645) (lf 1810645)) (node (lf 7986896951) (lf 1153035863346249742) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4765048839) (lf 17249059056) (lf 1153055655092715542) (lf 4765048839)) (node (lf 97318390243469) (lf 918833285130903604) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 8855355982071061905448) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1130531063107223622) (lf 16040911015) (lf 16040911015))) (node (node (lf 95667109314694) (lf 3391797) (lf 8560181054193896308774) (lf 95667109314694)) (node (lf 64324987412501) (lf 16912449552) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 918834385984782390) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 7305739390291907379208) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101165137297544) (lf 3244397) (lf 140753998577782) (lf 101165137297544)) (node (lf 101717107974313) (lf 112161460944936) (lf 101717107974313) (lf 101717107974313)) (node (lf 122609976533143) (lf 131948912312398) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856689) (lf 6789077437138304417806) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31338833158153) (lf 13087719478) (lf 1153052360450097232) (lf 31338833158153)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1130534358286712852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1144050111280365782) (lf 8560036929110215540756) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 1335429) (lf 1693417238545760312) (lf 9076861015148939018260) (lf 1335429)) (node (lf 128104984289445) (lf 1335392) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670172895966150788) (lf 131955623329876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1130533259983028262) (lf 1925315) (lf 1925315))) (node (node (lf 9740205152082650513412) (lf 3227913) (lf 8560118002699601379364) (lf 9740205152082650513412)) (node (lf 11142328850567594819598) (lf 112155421147203) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162573) (lf 9297969755648862617644) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 17181925464) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1220629) (lf 3162439) (lf 101166881636408) (lf 1220629)) (node (lf 9002857885867424759972) (lf 918833285130780688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933395) (lf 117653516173376) (lf 5704933395) (lf 5704933395)) (node (lf 69826572574767) (lf 1153035862943596552) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 55528894341157) (lf 3187075) (lf 1098979471933505592) (lf 55528894341157)) (node (lf 1564851) (lf 139649520484396) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 1130531058946473992) (lf 778333) (lf 778333)) (node (lf 16577880275) (lf 1153012773601722382) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630585349) (lf 9445872513900345131228) (lf 891809493309505558) (lf 4630585349)) (node (lf 3020251147) (lf 900827139132686376) (lf 3020251147) (lf 3020251147)) (node (lf 1646665) (lf 783718698434543656) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 138005219508342) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3277077) (lf 8707908128071660404772) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 13087014990) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 95663954591790) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 140754334679156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147925125) (lf 3375445) (lf 1044943977013116998) (lf 12147925125)) (node (lf 101717107957927) (lf 138546787123216) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 1144024264971239496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773452463) (lf 828759097855115276) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1368103) (lf 131952334995523) (lf 1153030369411907652) (lf 1368103)) (node (lf 1548461) (lf 112162266251316) (lf 1548461) (lf 1548461)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 139104664461525) (lf 8560117990604973473806) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221798021) (lf 140204310388959) (lf 7674737329858134196246) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 94568939372588) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259970569) (lf 7527172394363048755240) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 1130517868833275972) (lf 7986864231) (lf 7986864231))) (node (node (lf 13758472325) (lf 3326247) (lf 8560118003799113007142) (lf 13758472325)) (node (lf 3691421747) (lf 11543085072) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 7822338320538517733428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630988) (lf 6789149491433807593480) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118209782145171) (lf 3514795) (lf 17181311064) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 1135023662652096528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 9298113888429124780108) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 9003056020057410568204) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715398561535624495238) (lf 11275624488) (lf 9076861042636729712710) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 138550679928886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 1130537656418992142) (lf 1826911) (lf 1826911)) (node (lf 7986798647) (lf 9076861011850404134926) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13355786375) (lf 3195139) (lf 7674593222366639472676) (lf 13355786375)) (node (lf 103915460010125) (lf 100060793167926) (lf 103915460010125) (lf 103915460010125)) (node (lf 936859236700815496) (lf 92365419823144) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870068535266164902) (lf 1130538759688732742) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898509) (lf 3359035) (lf 8560226090190170095654) (lf 44531361898509)) (node (lf 64324987297813) (lf 900812289282998288) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 8855401025763917086774) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590605) (lf 9002839845076273135624) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1548429) (lf 3211631) (lf 8560172056890246201400) (lf 1548429)) (node (lf 101717040857256) (lf 11275075624) (lf 101717040857256) (lf 101717040857256)) (node (lf 999917328870719638) (lf 1135023662652194900) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303419314385) (lf 675618015336906766) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10920724715757726105608) (lf 1597504) (lf 140753058463832) (lf 10920724715757726105608)) (node (lf 97926681115943860034904130) (lf 139651399532616) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401323098192) (lf 1130494776001740822) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1144050110474928310) (lf 96766956077076) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1335431) (lf 2072827) (lf 6789149499130388987926) (lf 1335431)) (node (lf 101716705222793) (lf 16107044931) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217785703672605851654) (lf 131955757547606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 140754334040102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004103) (lf 3195149) (lf 7674728330355460833316) (lf 13490004103)) (node (lf 105015240155303) (lf 112161125564492) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 94564442964012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 1130538761970434152) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1243039678052057092) (lf 3293511) (lf 1098979475960266808) (lf 1243039678052057092)) (node (lf 9002857885867424645268) (lf 1135006070465789968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 116554675683392) (lf 16309215443) (lf 16309215443)) (node (lf 61030076637231) (lf 9003056017858387312648) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 88255274414894044026257412) (lf 3416479) (lf 9003056044246666379320) (lf 88255274414894044026257412)) (node (lf 2056371) (lf 109962840309806) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 1130538755527983112) (lf 778315) (lf 778315)) (node (lf 2007157) (lf 936845489046421518) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 9335178535360133824700) (lf 1071953478404653078) (lf 2483200005)) (node (lf 11611234443) (lf 107213658636328) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 7822230227550390878248) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1130512370469748792) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740152582155) (lf 3277079) (lf 828759099599945766) (lf 24740152582155)) (node (lf 8781505959233624260750) (lf 963886881576763476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 8855355985369596788782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 7674485120582419595272) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295670933) (lf 3490135) (lf 140750777352262) (lf 14295670933)) (node (lf 101717107859607) (lf 109957605818384) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 9371900862525073948744) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144046262788374702) (lf 140749300662284) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 88859811120685952419553314) (lf 94568939094032) (lf 1044942872669519940) (lf 88859811120685952419553314)) (node (lf 4362592311) (lf 12080382004) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 140754333827084) (lf 6510321749) (lf 6510321749)) (node (lf 1135041812513980628) (lf 882783598196326414) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1543577607) (lf 9445881521099733975230) (lf 1153030366324899862) (lf 1543577607)) (node (lf 11068532865973856010252) (lf 1144008874291871788) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745161) (lf 900812290893873192) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 1130531062973005892) (lf 7986798631) (lf 7986798631))) (node (node (lf 25839664226315) (lf 3457325) (lf 1153022670817132582) (lf 25839664226315)) (node (lf 12282405043) (lf 524304) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 1080962874132398132) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 1153012773199069192) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12416376981) (lf 3228003) (lf 140753059053672) (lf 12416376981)) (node (lf 3825655861) (lf 139646433230864) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 1144026463994642508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419363561) (lf 1153055654421626892) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 8486322024707295297670) (lf 11677319203) (lf 1098992666073038928) (lf 8486322024707295297670)) (node (lf 565315) (lf 639040) (lf 565315) (lf 565315)) (node (lf 6376054863) (lf 138000521658388) (lf 6376054863) (lf 6376054863)) (node (lf 69826975031351) (lf 1153056754067488782) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 1153012775078117412) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 112155286855744) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249731208) (lf 7896161319033439420456) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047258185) (lf 138002668650576) (lf 7047258185) (lf 7047258185))) (node (node (lf 10035389073414974177288) (lf 3408193) (lf 1044926379995103270) (lf 10035389073414974177288)) (node (lf 101716973740197) (lf 1080956277062172688) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843385361) (lf 1144014369366736950) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368016167116) (lf 882780299661443080) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1335331) (lf 3375473) (lf 891813887195267128) (lf 1335331)) (node (lf 499739) (lf 95669054717996) (lf 499739) (lf 499739)) (node (lf 9076798001593970114710) (lf 1144046255204073568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445818464107210014928) (lf 7674584203072756809742) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 97318121824421) (lf 13690830915) (lf 140753863868504) (lf 97318121824421)) (node (lf 117111747322053) (lf 13690994764) (lf 117111747322053) (lf 117111747322053)) (node (lf 843843) (lf 137998776336406) (lf 843843) (lf 843843)) (node (lf 7986913337) (lf 1107982275289464852) (lf 7986913337) (lf 7986913337)))))))
set_option maxRecDepth 524288 in
private def p42120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc84044808b00be0184031817b206e40747b6846703160ac407682b3055640ec81e8023207e193c3138df9001a000428687450d16259c43c890d07fa14bc2968fe1208205cc09983a30f2a0ba205cc0b901d905ee0b1815b01160184031817b21823f9c86284670a5e21fc863417b800e14343a2816302b60fbc1908089011602f402e808700b63fd40e5869908f60fa421a85731362126c061817b1f423d847d1852f10fd05ee1f7808700b63fd434c847b03960fa421a85690ae615bc0a781630462062c0ad82b101da0aac00980b91fde16b40bd8feb0746490492582e90ee21e548af8ffb20eb445c40191549ff721fc297852d1ff921fe313800d001200041fe891110fe22dc08f880d1fe13fbe2dd839502f93fae2d6817b0b9e0e8c5c68fef1fee454429986431fd6454a7f7c52f0a5a3fec7fe863f1fd70c140da49b19ed226c415992a91f413da688c914f100a45724d8c00d0002189c1fd890d10f2259c34586518c9e19448b4400b9eea0a84812400781f602f4003824b07de0c84044808b00c2018c02e805b0ba6002c7b484c1090e03b47e18f8f0cea062c0ee89b125493da6044808b1ed2143c1628b6c9ed3174c1f7832100be0184031805d00b6141c16989b11ed2408c7b5846701da409c81480b9098e201c816928720613da62e9848d07de0224045806100c6021c0ad816302fa0e541d98f691fd611ec86892ad20e93da6043805b07d2119c11681891ed210d40ac8603002a06d27b4c5d300c2017402d856f0ae615a42dd848701da3e4c7c888011f2926c624683ef0112022c02f805d010e016c0c582a1040e082c0ff81cb13623da49458f6e9363174c0ad817d00b211ec1ca83e9086a053c2b78569249200b2005c5d3091a017c030806300b626c47f7850f10f6056c0be838f072649bc9528731001549be006800900023fcc9379134a54b0fa42184fef8ba60fbc02f806300ba016c2838fef206e3db423380ed207640f405c84c7100e41148209287906221c27f7c5d307de0184031805d010e016c0ad816302fa0e3c1c98395250e3fd486082b70cda3fba943c48d07de0184031805d010e4a9c0e592af1fdf174c02d83e908ce10d42b785730ad216ec24380ed255522861058ff490f740dc1f492a4801719d415b4007891a0fbc19080fb0112022c05e805f00c2018c043805b001a001c00085d3019a4a1c450887b121e0fec31386351fde0edc0be815b00160b0416192b1099209c480d52b18a1e3fd4811846720513fd60c58ff48017017c030806300b626c481b901d00164a8e1f492a29fdf123402f806100c6017402d8fef13622e1c005c05f00164ac4233815b20793fbe2e983ef1fde130424380ed1f863e3c0c586751f0607727f7d2b30a0e3fbc169815b1f0641d481452b398620b142874fef8a0e0b4c7c18fef20eb119c10b90749fdf43fc2978fee9f070a840ff820b1f054ac600584671ff214bc8a752afa22611ec7f9820521064ab6178926a9feb0774334867508f5002e1f7805f00c2018c043805b0016002400090372182056c0c58ff308f644d4334852f03ba047c10288b7210621fc31a88c7033520a640c88289363003400480012072056c7fa926f228124b64d8892ca5573e849548fa2a54f4a9c86152a990023eaa953c22f08ce43027b8c2a11ee14a9681b901d254719d421852a18ce6077294fc18b03bd4a7611e82c105754a6e5f092998b9e04d40be5297847a0aea943c00d000e0004066928707f14a562e58548a52719c4948c3e908694a3e93885f2a51b062c33a81dea5170d7c93552898a32153a943c90f250b263c45052658c4e4992941c5cf026a1542495c9ab12554a06091891124ff25ec45b496f931e25ba93ec7910f7d499e9338594a4f7207c41e52799332243293bc67503b949d64b7898f121d49ce4a6893d935624f246ec99f11b949c690f894e927f255c49f526f8a5e0fe4936c91110fe22dc08f526b801a002c000863507f60674489894b119149a62e884c6a4cf24344cc8940a433180490c890aa4cb18b43aa485d90422172931c90d1332259a930c7a9075a20b292fc6850326422292ec6ad0e0125fe4bf875091e323c44c989a0a4b726a44d588eca4b308f415b46a58c061fc2351c6a30c061a9292bc60f0c2a1ce292ac6030c0a1ce24c1c66b0fe125fe4d489ab12fd22364468982a4a748744cd48459036178c38a8844a4a30d5c927c39d057d49360c6818f0745492e11e8282a42f206c38a9216a493121c2dd5247903e0ee437e883ea48b1a143a9522b877e48aa921d22d07a922be4828101111f223c457524183420ec413e523f91fe23be4cf88eea47b0fac1f685baa47716142898538a473144c2b1523785fe48c24c0c9810ea948d6365825ca4670b7c918c23d07620e8a917c81906d21ea41ea882b245b487c47f522b85ae0cc2914c22105a1489e3228414a44b230c4adc99711991d0605e81008e7f1cfc306874081e303c400d80f2920f26d41ea88919122241a475c89111d521d643a895b0c0123a6474884a936326144d848e99362261447448e593562392911c5190a9548863a8882f1303260490fc99f133948764d589a8a4370ec413f5219932e256a90bc3c30bc6212c90ac3d9242726a44d588fc8bef13a41eec5db0be50f6e1ee837907b517d62fb85970be9) (ReplayFast.packedGroup 6 0x1a6c102846d210644941788f7124d50aae15080f282e702dc15580ea8013008c076400782e60fa407d808b00c2016c00680090002056c0b18fc1000e3fb486990f5100a203440590fb21ee43f487c85730ce21de431c84330d3a118c10b90e320ee14bc285456985ce0e8a003c16302e6018402e805b000e3e247c88805101a3e547c9857307d2119c3338432800f3f040b1817307d2001c0448061010e016c07880ed01723e041528013004600942b4902b086a19c481f90d721aa200486e503fa07e43fc4029108a07f20344019102a05705545b445699f020fa411682c505823f342b48435205605622b4c56f0ae615a42dd8e131c2a200470e502b8c0619c40da902585be0d3a7e6c5d30a193f060b1817301f6018402d90c3217e43147c0880d218d21fe1d483d882e705cc33a887e896312c48c2918710024632258c4b123b220148f344b1901a200c8f0417382e612c433a818b01f6017402d928d03ba0a8410582071f663f344068fca82e712c407d81729f5f092c167487f87d2016c43f44b180b612c433a83e910ff055421a44b1896219d402d818b03ba081c105887f1ed2017402d92a51f5e3f0243fc67507d2016c43f84349ff714bc43c890d07f921fe2b984b11ed219d402d8f8110fe05549464fd19ff63f444018fb49ff720144008fb690ff0224045805d02aa062c02d887f03b93f9e1d3921690c72084431487f858a081c0ad887f1ee312342864f69854203c2258c05b0cea0fa421a857300b63e040b1842f9ed241d4400880d2241001e19080fb00be0184031805d00b6001c21784b11ee640dc81182a120b912c6190805f00c2017402d84b120724094005928c89630c8402f806100b612c48108461254a19c4817806100be016c7c090291927200481344b180be017402d8675251a49b47b89034885f0c8407d806100c6017402d842f09623f0c89990eb0542062c0ef81d70cd2081c8e7917d101a4732258c06100c610bc649800721c2018403190ed00ba3e34190805b01da058c01190d102b212c42b8880521e13f1e25987750a1912c6190805b00c2018c02e8f8d01da008c0ac816321a2004c05c90ed1c1e12c440690ee89630f9c236863b096210547c7c5190b75324e217832100c6017402d818b1926077c0eb86730cd203c47ce8fc91f8e081c4018fb0992710bc031805d19263e740c583211f17018c02e805b02c63ec47e28f8b205607727c5c06300ba082c7fd4c9385420acc1558063085e058c889815b1fe6001c89283e71c52062c190808b017a016c07680b90026008c0ac8f8b08da18ec33484b1082610540ee84b30a32152c10291390d6e420c140861f05e209543da8c929f17018c89a81632226203489b442f800e0c8407d806100ba016c7f3928d085e03c47c7442f86424a340788f8b1b8211841f492a5085e180c306856f0ad212c42dd84a70916004c20944b1896214227f3d169000e03ec030805d02c63f9c7c790d321ea0c8402d903f01d9439e2318f669fcf058c030805d21ce3e247c8806100ba016c7c08fe6a1cf058c1f4832100b603b405c8f810026008c0ac856f0ad2439c23092a50c06104c25885bb1c16384c4068e14a1cf4394867880d21cd3f062308fc0a2d30c8402d818b0cea077400380fb00ba058c8b492811f3e3f2c7d9820b101a3f32940c05b0cea0a8489391412502450c23192a4a50f266445a52818542203488a4975932e25d28b4c32100b6062c33a81dd000e01748b482a104164a049368fc0a50319d400391690542058c02e8faea4df37542dd4faf80b64a942308fbf101a3eba936c461254949263248057082545a60b1805b0cea3e04952846122524444406912aa2ab252c4894feb8ef648a2003c007064203ec02f806100c6016c7f5915520ae4a34812515581f60184031805b02c64554875917d239a062c0ef8669101a473a8aac0fb00c2017402d928d1f1e43d486980eb207f008c0ac8573100a43ea7f5c0070642017c030806300b63fac81f9037204641760c581df03ae19cc334820720ba416c4019046a07f0c840038feb00be018402e805b251a03c47b54feb82c63fac078903ea2032664462503f80c2018c02e805b1f1a3f147d8818b03be40ae3348ffb901a3f1a7f5c05b251a018402e805b1f0203c47c88f891fcf20347c94f838f221fd27c0c4671ecf199c9524c518c4e003400480010a5e49b41fe48cb901a3dda443c8871195228614f82990745142e31a82f102f74a041fe40078642001c07d805f00c2018c02e81730016058c0bd850b1f860a84875450b80b60fa421792a50ae619d433390fb21ea200487b417b87de03ec030808700b611fc23b866707d210d42b988a121a643ec40290f482e7017c030806300b644cc81c90c307d2058c33a9115228210d42b988052295001e00383210112022c02f806100c6017402d817302f631447b2850b254a1dd416286752056126c62b4f658a1a26c63be82c5136131467b982a1204526c61f7805f00c2021c02d8ff5206105ee0b9800702c605ea43fc1ff136221fc7da8f65255a3e024d8cf831f6e4ab47b3487f900220347dd417b87de0c84044806100ba021c02d85090a1a1df43ba82c50ef63fd423d8f97064203b401181590ae605ec24d910d220e2004880417b98a20d8c86f4173800e142402d805d000e)) (q (ReplayFast.packedGroup 6 0x42ac85892d9119e235c4cc88fb12ba243449083fb08424a9c35e8553215e1804335884d0f161fba96cc18303864ac40e08321215e0a24335884d20be185439d52d784ea036c24684bd213e00dc1fd52d58022006c31192d4a5a709d496952d5a152189c13a909f25a712f406d52d18cd61fe430a8742a59f134485552cd8066056c7f252cb8c2a1efa964c3df0c6214b41fe52c788fa4b161059084a58721348584ff3a0ae3dfa2bec3e908ca3fca2bdc57b0b5e15f2960c08325454afe28c8578a57b1e4495dc6450c3d4ae60b38fe4a56f14bc1fe52b587be01b421e855d254e4aa69548148a44f0f9c91352b380be05240028096a5630cb493652af901a201c849830f21594ab601a80311e654aae1f08421028e4aa68a2891ca54f19742ae8420a51725a404b83559296226a1a9c353072e0d52940c04520d13e4e0c08f92a4ef1efc1718708a4db060c8f3526b931e229a910c18303d207048fed029012d479e32a806b038546661f4842ca31b060c0848323038605248b4c8d3228b25ec45f431f80fa10c218dc31f07220c6a8a1c08324ed44f609a85cf0a95325e1d483a5074e325a89dc5ad0b4e0f3442f47c98312013c0d647c381ce2d92384c7c90c0e1f0a382c7090c0a1c1289cc8190b92030c7bc86d504ba268c46fc98511bd44263d487ab1a41238e48488e2a20725944cb90fb919a245c0e080e7207143e611a8294a1ef19240da50f18a7e16ea877c7910f8143ae3c886450f81438e19e8339074504b61f38649036a04b409f802d01a6105a86ec3cb0699420e84190e321ba4762871d083230d437640591e49a9713b428084f91a95434e8ee91d90e8e476a474c295103623a2868c8fb12d54306329865521d5066e0c0803b04aa066a841d08323be20248c25083901a201c8c55075827e0c62835c0b101d541a605880daa0cb208440f886a8fef1e443e247f38fe6183c3fb5063a28a451c3a391429327062c0efc67303bd08fe077823f01620a1247ac99311e9417e335884d0fe141763f887ef069615da82dc51b0f39415e05880eca0a3063411f802ca09f26a404c501f80c6407a825c3250385411e144873ca07f007c30f50398cc240de1f0841ea06b40d44048807233140d68d4880d23f940c615482d0a05f0f840378420a05b0b7c1d1502b831619bc30f502992b6224a58fd029163e1e9c58d50298f521eac5ab48c5918a409e4cc8894a043256c4b2501f87c2107c04a89a9922e265c4494937935226ac49b4009803a00224d0ce350ff638da49dc5351342264c49d4ff3809610527f6c61f10461e5c2dd4fe18cc61a724cec3c107a922264ce8889129e17c27e6c9a11323204c445c88b13213f261d4882a9f8b0f7c1fd4fc3932e245a7e0c181033520ae40c882a9f6320641d6882a8f27208c3c94f9587be189c22783fa8f271e4c2dd4f9385e218a401f819c816f08f405b80ea9f231eec41d4f8d8906170424f4f6f9ede17c27c5c8210bce1fac42f4f8990ba0d0415e487f878221fa7bdc7b70f62187a7bcc3af0daa20ba7bbc3a90b8617647b9c5f31edf0f64252c95512ae2412250c4a10b3212927b5c5c90d92488241ec5d110793d9640f883b107a1e4431f861e992706240248647061a08640d94879912a003c43c887698a31acc2454435810210d24d8c5f3109622e690e894c886b0fa42b986710869220e1e788628117062c19f820f03b9002e314819a800f001c02f800b00c6016c0309023206e01747b982a11ee2416c07d90570116081c823880d20b1022e045905e906b0f3442e408b8efa0b42005c00701f6017c030805d00b6022c81c8f75001603ca05cc8831171022e030808b000e017c02d805d1ed603cc030808b000e017c02d805d1ed63e04814901d054a0a6c62880b9204e37dc4008807205e40c481683390efa21c441a83a28173001c045805f00c2016c7c0902901724a943388c93205d02e602f8061000e022c80e805d1ed6016c7c09029017a11848139021100e26c47b29031205a21c405c883124d13146030805f00b63e04814901f101a409a465c77d0a1d21ee230850e8a171da439f408b8cea062c003805f00b6022c285928d1ee2076c10383e9086a232c8259063100a41a443d906a9197232c8248801209e21ec82848cb901a200c833906510f71df43f5886e8a17022c003805f00ba016c150850b038e15ac7bc88cb1ede0d047bd88011eed15ae3bd84670d45142e33a818b03ba082c1038f7911963dba045c00700be0184031805b10f63e04230903d207640d4003805f011620348198c5102d23f82003c0fb00c2018c02e805b000e142c7e19133055643aa2a0c2a901e1142e003806100c601742858f8d2182016c2b580f307960a6c8768f891c1e201440690f121de43cc1a3877b10e20eec1d1453d8a7a15042dd4f8982c643422b5c00700c2018c02e850b1f1a430402d816321a2383c07680b9004605648768805101a43c487785710ad61dec7e685ba8a17001c031805d0a163e2419f834b1f623f244028fc49f13001c031805d0a163e740c58f8a8a17016c155850a9ee3062c334820b03b5142e285800700c6058c8899135101a20144059137227a44ec334834b1f05142e02d82ab0316001c044808b00c6016c0ad816302aa3fcc8899135101a202c89b913f227619a43bb863903ba) (q (ReplayFast.packedGroup 6 0x18c854862b215a4294000889d11f6248496c90af0f2217ec2fc889d113623ec4a5892111aa108497885530aae4bec83b408ba14e022c96e532f88c61a7a32ec05f265d022e045863703c21974333931a8cbb022c9a090af0c6e078404390a100c619749a186110cd241dc0f49093210a1dbc35190a508ee4b6448f89171296265c46a889326920ddc049802f00664ab47f284bd0272105a9a4c18306424d1e0e2828905a14d164cc895d0c014d0e31b81e126354d0631b81e10cca4c6a97bc18b03b9439e873909e8117022c33381e1214a4cfc84f8037268241dc03093430d3a18e497b90aca6874ccc84253418116429433392eea67f199c23193378c761a82977c18b03c2076c84282a11efe0174977863b0c72427c856932f806e4bde964902701254bbe97b90b08117428485481e1265e424c045907725de183c30186630cca42ac3549336a67b4ccc3515337a15e19840c1806307c2429496c8919122e26644cb895d11261804049878d006e00cc856909f1fca4c5e2a2830f0f894bbe85490a503c242140319337011641dc33093390306018c1f092ef012600cc9568fe5262e108448c891f1332252c4ae897d25a21fc499d80370d3a18ec84f533b90821d143b190ab0d521c942688ff2a5df0f8444a889d133223ec4ae892125a24bbc21053398642018c998901b06864cde85792d9122e265c4498093006e427c31d9334a663018c1f085572662108299ad3330d394b46303878b0d3a18043b192d0a6671de4858408b80c60f840c586690116077480d8321068242bc953855d2663245c48e899712f6224c45f8093000a0522997d0a100c60f840f081e920ee42140c5866903b6430497c82a1051242ac7bf8659083e245c48d8997131e224c45380e90006024a98fd09326234c443338637263d4cb60c180612097197c825409b8d5a1c0a000c0990002026a995c4630d354ca61a081dca64f0f7c01b83fca64b1ab439e532391aa4bd298bc557262d4c863ab86630e794c76330818303820a241f0931ca58f026444e88fb12424c840ee92c726221a6a990d2d9215e19a41f086370696406c2ab84210cb242ac3ab86ad1fc2071c39e531fa62a1a7298ec66525e218543c586010e3e42ac3ab873ca6374c4434e52cba5961bfa98cc79110621efa988c76b21614bee3fa834b20354b7685392dd214a4bec83b80612622424c04c85ff912a266448685ff1ece118c84f83df006e0ff429793131fca42bc196931782be406a98ac22121094c4e1ef93128bff01840c18895113626644a5890d11aa070c2ff865f215e3d9c231909f262700dc1fe92c90a5e4bf4856830f1fc94c46852806101324c3e44a8999121a226c4a588d500c2201485890af261a0c8419193070ae6406a986c183038606f432d828921561d7c426873ea5f74294333818b25f6424c045820f2036077402f83210682026485788930ab2265c45d930b82920424984c1691fc94c1e33383e908661fd42318791213e4c048565305a13e4c0e2318430a04f409c4865301806e4b2297fc1711e654bf601b83fd2592149c85686390fed4bee852880b216242b431c92f721094b7696e90a6a5f3430415090ab09a23dfa97bc66904161de434e52f5830619840e152f3933e253c2f752ed83060c8c0e192ed11994b7e332866103060f8444a889d11364b7c4cc88fb12961d8c4ae892111aa42ac97886a90f161802978c3e1030619840e1842106424bbe2a987f4a5bf19840c183e1112a227444d899911f6252c4ae892111aa10840e0855305124b7c3fa504fa142429403190af209e4b62976c99711260262972c91f25b6070296ed0a125ba4b0a96fc6150f161cf430092d18d5242aa961d077214a018c1f086610132227447d89210842060c44d894b11aa07040e183210aa64b648579039051203c47bf84d121564b0c96852dda142018c8528099113a23ec49092d9215e19a40c592dd20360d2c96281dca5bb0f842ab84210cb242ac8609084a5b30f8432e8555084143061518f708d7b016c35e8ecd00ee01cc03a80712142406c83b90c11efe4b6422390a4a5b34b7496c90a4a1f7060c87d52d983060f842ab8421123e252c46a896903821a2c146874525b11af635e808725be07840fa81ed2126421483b80830cf2007c00880211c0e429423e8801100e42bc85690b10f2219cc1a0864520be076495e84130532121435b52dfa5be4b8e22f90a4a5bf42a402d92e30106020483b901b0caa4b7c7f2803325c94b6685592d921614bae0b49092a5c74b8c850865307c2016c8528097113a226c47d894b1242235481b842125d6155c80d52eb80b601fc03c90771efe060c07381c0a5d3224c04b52e380663f9496fd0a502d220348494ffb82b6406a35ec6bd25be424c84f8ecd08ae016c971808320ee07b47fd52e783da1954972c0972162227444d88fb129625ac46a868b0e8a1d1c96c90aa9ff700dc1ef8169012e42947f28ffb1129098e139826307454b8e96f909302c6428432986bd25be424c84f8ecd08ae00dc02d901b25c30f7c0b490a51fca155c297842107fa49e448c52df901a429235ed09f0d7a010495c46bda13e01dc85080711efe01d483b807320364304854805b0d7a4b760f5816d21254b6e4a588d4a20716c425f46bd830610f48818183087a0f7c34587450e8e) (ReplayFast.packedGroup 6 0x248446a809920ee43ec0e08f7f1ff70a24078409981323dc2079d21901561884079800500663f94852922920ee4bec7fd52298cd24cd2079c063015617e404b80f3113a41dc47d8f711242026290cc0ab0bf2082c110907721264b34079504ba5b24b6c45b40f380c6025c91088930512265c87d80f31efd22de0c1904a8bff3dfc07a8f3282f7025c0199348815717fc0f08089011a02ac79980f5269e42147bf9077030607a484988b70cce4cfc84f90a507be05ec19092d1215e197c91482890552071485588cf2432266434e890d0ede0fec24d90a8a4530f7c168876f2152126c1fd927524514b460f49093030607849a093132152244c24d894b12e2235491482890552071432d90aaa4530b4416487450ec6092c855895d8d521b6a45bc0ab1e6642142ff934f20ee07a48498183011a02240f090a10cc24aa419088b7215e257414481c5263a235a45bc1e9212607849a09229116d4aa61f0837705d605a40b190a51fca406c2ab8109084224644cc88b5023948a6144866107c2060c1908343038a406c8fec8d711f624842108557214922de33282c9116e0ddc0bd83b102d2427c14283e7073a063412092bd063922de33083e106420d0c80d8169214a3f942ab810925521082055c5ff011a02240f091fd20ee07a48499085015622dc914521987be18e431b90ad21521e3496486a9243148a68529077215e197c99f909f07be060c0bd832112ba0a240e288cf133224341fe852f2611257699982d082f70f7c1bb82eb02d2058c8528fe520360424297817a916f17fc0f080ab267e427c1ef866723fa41dc84281e9212602340448e07268242a48529313122624444a5897b12c223544be88b712ba3dfc393869d05a618e4856852d25a20ddc175816902c63f94914901aa5a30ce419e82628e4f060c3a287632156196c14686a925a20714393832110821fc24aed0a5267e427c0c1906b05120aa4855865b038a0c841bb82eb02d2058c7f2901b021214bc09140ab8bfe47f404680890156428243bc5530fe502ae83b866107c242140f49093030607840b48163214a3f9480d81090aae4b84210909f1232247c48e863b00a226644a5897b12ba243443b897d117e003c0a480ab06420cb496b90af21521994968869d26761fc2956c109029148a60848122a3fb17fc0f0818b0cd2076c0ee83cb210a0a6485292291c0e4ab419b91fd07454ab68578805212548a6334818b03c2076c14c81dd1c0e4b0c8fec27326660b4a860d0c1215619a40c581e103b60a2404390a126864be404c8659261e42a22ffc5ff00ba001c7bf90571e6517fe2ff90af269a41dc91492ad26a6406c8fe865f0306070c192816321254c8e110933ca4534d3483b9323214217fc857930520ae3dfc84291fd0cbe060c0e081c305120a3419290ab21261d8c91453538cbe060c1969351a3fa070a9a6d32321424d34982c66707d24c129a6d34f269a3cca9a7c0f5210a4d2c7bf534da6464284842809704164cfc84f83df112a2664852890d07fa14bc9a4534b85423dc2991d32300664ab49a4c1711fc94c8e2ff80632646025a9a3c3e1065a4a9c97a92dba5b6247a991d0af113a4c7647d8921209e4292987c91f0d52252c4be87290e8a4c1e34e86a30c7611da2ffc6650bfe18dc84292f10ede41dc34e822121264c1c8509323261d4c1e84286650bfe18dc978907700c24c749a392cd800a4b3498390a4a68f018404b531d912a227444d899911f6252c4ae892111aa4c7481c5339921a2664995c895012d4b7e25e8412a58f017c04b45ffa58e41dc96f90a10bfe4c8e1f486651c0e00bc01b92ad213e18ec23184330826159c2b684bb897612b42dd45ffa14a018498785ff21254c3e8528061261e025a98fc63b26554c1601b9304a5fb159c2dd45ff8bfe025a96fd2c720ee018485490a5210a4b7c97e531b82d2025c0198fe4a5fb018497e5307a5f6406a97ec097000a4bec966901aa5f71984030855725554b7e44d92df12960c8499152ef80664c2296ec28901dd4b1e3328e0703164b1c85090a5258a076c0ee933f068a0d2c84f901b07be00dc02f8097112a266448692fd25920ff48568527210a18e43c887bf076a2282963c18b0cca018c96281db03ba0c841a5901b25ba025c00290a50aae052445f897b123a4b1a96ec063113a23ec49092c7a10a026686092f92156196481b408ba14e022c04c81e10c4242149638667267e1a7484f876f0c5a42a2963d2dd01324b1c83b908503d2424c0f090a1215e01842fe85f9214a4b6448f89171296265c46a889325de4ccc9a352efa15e0184196901b012600cc0af8fe4a5bb02649639077210a07a4849806103c218842fd85f90cca4d0435090a90c5618b4856909f08c6429485093391f06154c2108377122e0c3c4cb8fe5112600cc04952c7813219a497790a4a09f018c96c40998bfa17e496e904f25f642bc963907700c2026444d894b11aa070c192931ea6071e541d152fb8bf24b7482790a50bfa4b1c83b80610132225444d89991296243446a81c306424c4498390930ae64bb480d52c7a09e199c96352f184161dbc34e52c3868a0d241d1504fa09e4b0a963d2dd0c424b1498d52c3a1424b7431092c3031642948508063010e4b1a96ed0a90c5a427c1f392dd0cce4c0a96ed0a125ba413e332904ea5bb)))) (q (q (ReplayFast.packedGroup 6 0x49b44b590770aa6022c4008807215e42b485885730f22406c45a8fe5255e25ec84f8627006e4b9c854863f10621f024b5d26d25da4294842820721a122d63c8808b0066381c0bd8109112a2274190899911f6417c48688b512d642ac32792b7213e4bcc85486230e8e1a2a979c645263220c429390eb05d6048a95bc3df0c4e4ada936d2ed083e154c8528ecd011642841f0865300c6108448b89971126201c8568e071fca022c40090af12f6427c44dc037012d107e97690a5210a3b3404586791002201c85790ad21621e44979907703061954030926d20360d0c7c1905f0ce242ac850847d07c2057c7f28e07113a226c47d894b124225ac46a841f03821c6434586230c4e42a484f8773106231841ba90eaa4db022c40090af100e42b4979907700c249b470380971fca00dc4bd909ea4db022c97990770caa227444d88fb1296248446a926d06423e0c33890a113630f844d852f38ce60d047c150f18a8643c2976d0a52126203404552e5a156134469852df8a660ff61ef83fc8387060c0e145fb830619542fd52d7876a0e8a96ac183258a0a34972518d909a1fba8a1c0f50129077e03f818b0696077a35ed0851d9a022c00d92d525ae1af20bdc05f1c0e05ec956433f83160cfa868c08b0316450c1a090a7900242ba703c033012d26c62ab842092fb01844be818b20ed25f6030805f20ee406c19fc33f228514de29b92f3127125ee3c88645262d25e633993288cbb1ab4426873888632274868868a8297434444e408ba14e197433383e9011610dc0a584311d9915b68148090885b15b497e414ba14e1974045814b267e10b24bbc8d70c0223ec4b1414ba14e4c540a5491384461de434f48f780d6463245fc5cb0a95229611188a4829719748538667011610dc1f4814b086301dc218414b9d9a022c853814b0c7610b684f84552149052e8498ecd0cba244c040901b11ee41dc19181e900c2060c853866707d2022c21b86a10d36089c3b190ab0cb6070c469897b117e10b42a9814a9227197404584371ece429a47bd0a70cba199c1f4808b086e020c21848cd8bba26c2452c7630d3d22664cb88a48e4f263c4bc465da142022c21b90a7214a1124766908504464cf219ec9ab11ee0e320bdc8bf12f62262045d0a7011625f40bd807d1efe01dc76680812036020c83b866700b642948428221267e427c9918427067a42bc1968559266a0f7c310809926110cf61ef8221067a1dbc854862d2626244c48689991296233c4bb89610e4d0cf61108e070d3a181c32e87f501ea0ce419e8f3304c60b4a0bdc08300fa3dfc03b8ecd0102016c83b909303d2406c191908502f6197c32d90af21561d8c466909f006e025c44d894b11aa4c3485848cd8cce4c7a0bdc1e90646060c97681c301ea23347998997112605ea4bec08b214e25f40b692dea5e30424297804102454b7e85392df01154bbe1d983a2a5c31e443f752df92fa058c96f907712fa016c80d8ecd214219841f090a50aae108448b899711264b8448e897b117e24644cc88b502d23f94019810902920c841bb82eb02394b860f0931aa5bf25f402d807f25bd4aa626892a925894b7e80d820f0cd2428485293070aae42143b1816921563f9432c810925554ae601981092432024a4bed0a112fa01d483b8661212601cc80d832307c2016c95c4ff38aae3fca460c8fb11814b1632c84d1206d486644988bb932e22ec0a3497da14225f403f815302a241dc8498ecd03d2429482590af0cca1fd43c8880b215925f676690932142016c80d897d214a05bc2ab8ff3243241da7f9c3e11fe54866766807b1efe03d497f497da142486480d8ecd2126016c00f92c520ee01ec7bf90a11d9a429496290770cd24c1c84287450cba155c33483e125e21d8c85490ab0cb21344354933108420c8448f81d912960a244be8728a59b0ed418a4ff383d23fca32ec63b0c72427c32e90aca58b07a433092eca433406c84983e100b607848528557258a41dc7f9c661259a17f619192f48117429c0458ecd25a2022c76690a702da42842fe90931fe6429490c90849fe701b47f952d187d2199c23584308aa3062c8a1454d8a9a16a42a8504b80de412a95cd0a50aae108448e897b117e052408492b8882b0f9c20a52cda5b61082954c0e924d6246a914c6050e7948664058805216242b485787790c7247f6332869ca1f716d42d88574a1cf0e7415a4ff387c2078410890770306198419191fd038517f60b0901a815711c499b4099808214bc08483fd0292242c046c9971175022e853808b013202340559311215218b48734099a126023498280ab01323fcc7998007269e025c83b889b1296235486088b7203617f4857409983d202627f9d0fb00ba3fca87dc0ab011a43ec80d85fd215e4c1404b889b1296235445b80988bfb4c1433383e90bfa17e42b9843308c6427c31890ad0f221fd4190834b20ee01849a850fb81560234982805f012e226c4a588d52182026683b90850cce188410592f1267e0262860c5fd0bf217ee19181c281e70f9c02892de81334304854408d813203cc83b81e921264284852808d03c2018c05585fb0bf2058c80d8557084224744bd88bf25520c8498550c18c5a427a079d0a10132421403190c08133428484280f321264bbc03180ab0bfa17e404b889d1136224c47d894b132e) (q (ReplayFast.packedGroup 6 0x2a295bd31b261540c60389031240642c4111910d015211ac8eb91f90cc205b40b08167234641b495b9016a0630a1c81891f8850f193432a8287221940c698b931123d64c3c8185311a622475c0388469263e02a2988c65326214c8e406930aa63f087c98ed1a3263720348fc5319854203aa98bc0b100e203b2988d311262b3f0c4d8931382c241b2988c90b1212405c406816b23454c3e10f930d901a468a818cf5924661d143a592092062458a985c16d23454c2632a81ed0381132603081ed1c0d130e26185ab09914b8e02092e2a60f4b740e053058dea1e0a7c6c2b31f1948ce919905ca5ff148c3cc8114936301b44d852eb8d624baa498c03d092a24c291ac5f1126721f44a749318a0a24cc49892791f8648d297dc2df06294be6173862ea5eb091430f52f38a8a105a976c6b525d702cc12452e7829a00b27f9c03d1fe53e562498f94a5cb49b428252e38a5e0fe2970c55725594b561e683a2a59f01ac2fd505d807a4172962c63107f94af61c78356a573199435052b78aae23da95ac32321814abe2979220a5571d7c34d52a7842201d405452a38cca4b827f2cfe521014a862a485b509814a3610480751f2149b649a890ea44f1514913526195f6138c57e40ab8cca02aa928c4870175003e8a2800ea4930f2c928488191022352923c4951f8948d67e285f9206d48ce9319138a45702d42568c50a44344e4313804112ce49e41fe51e78ca640da89cc6270d15430681c90a9a5b6434282ec4951f293fce24a83f89fcb42240f590709f230a8c7c6c66f03b51ca693f800e8e4f1c9c39444338cea10ca7c4c67320b90d2e335834a83bb081c0ee4f7980c24882096c18902593dae40c8f6a93570f347c443fb87be0fea4cfc65925a926660378ff2932f0ebc89c498f875e48d24c6c3e72151262e03d90a0914b198c452498580d643024b1c3e72579258603793468bfb01bc2fe400b8302002a4afc8191ef1255e40f8f9092ab13747c6419f8302067a0ccc181033106760c0819c87ef0f7c1fb43f987be0fe24a5c35b245507160c181c4837b060c0de442187c210820e0c183038106fe0c181be908f206c4234849903621224a4c81924c120b640c882c88470f84211482f903220ba425c81b109524262298fe491b7242446d48b1921222c2493c95712a923ee4ab8926910b23ec442489d91f62272440c94b1101247e4a5891e9147252c4514925930a249246cc98511b122b64c288ac90fb267c43e438d933e0e32491c99f1245251e4d5894691f326ac47c48f3935623ca49ac98f1269227e4cc889e8bcb265c2f24873932e21ca3c7c98d0f1d251e4c5878e8c03258c300494592c218024a1c95f0c0117964a485e48b4b251c2d248f99286169243ec9450b490e3647c838c801f21f4007487390e6003a440c881001d2216442800ea31b19840379169899a40da87bc0692589434603792f4a09f1124827431f87d20c7a82dc18921ed18be411905a833718bc0cd503980de40e2628c3eb18a120f640f883c9f2707c47c9417380f605ca3cec8230f3909260c6824890b7208442d485f9042217a430c82110c1076e0c581da83b3062c0ec448b87d6122a0dac189036906ce0c481b2835f06240d741b1831206c20ebc18b03ad10461f38410882f0f9c20b46b7904a1ada41dc81f107520e640f8838906f207c41b443387d210ca174c18f05d114961f68524835b06240d6483f903e20fa209c3e70825103e1f3840e82bf01fc0af50b180f64d2a7c5c3cd1f1542be041928ca15b0f9c92450ab8ba2491a854c4b50825429e1ce8399069d429628c8574a1430824054428780ea062c10482a103b50a061408393050d424e23292a4a10b01ac0c192ad22d2479a83bc453256d408603b92a49fcb010495b4f7f8cda4a92799c077254503ce32080f29d9b0b4491882d292fb0f2c919420d80ea08344bc48d791f6235a2fdc1eb0bf5245e24384c4921b0cdc1d143fb807a030c1fd48a78cd6463235ed0210d15022e976816d0115107e08492b486970f9c3c892bd0e6a1fe20afc18b06964a82045c08b1d9a107c0f081f52126057c031897d214117fe23f92a482bf107c0f08ecd011607d484981ed20ee057c0418979215e2004852415f8d7a3f9404590a10ca60f84766844b1e66154c210891b131e229c48b8997112624644cc890d083e07b483b81f521260784842815f00fe01ec2ff857b1efe024c80d800305120a8c96780e882bf022c766841f03da41dc0fa909303c225e40af857a8d7b022c850865307c23b342258f330aa6108448b8997112624644cc890d083e07b483b81f52126078401990a5012617fc4bc90a68bff022c766841f03da41dc008807b0d7a17fa799c08b1d9a107c0fa909302c63cca80dc18b068219cc0ec4f33a0363ccc7f2808b1d9a107c0fa92ea83bb062c0ee81db066e2282799c08b1d9a4284225841f03da41dc0c581f5212607848428679215201ec7bf8f33215e0d0433981d9214a11f4151855725c93cce0458ecd083e07b483b807b1efe004422583e1254e157448c92b9133203d448686bd1e6542a67668109011642842258653083e07b483b81f5212607844bc90af0aba4aaa4bcc18b12f1107e766808b25c6107a84fc083254925ae29a8939929e22d64cf8938883f3b344b5907700c23b34852841f25da) (ReplayFast.packedGroup 6 0x4d4c33a8fd703ba017407a826d0612024c0d788950c8e49e496f920a854b0784904800f1e463aac99e8f59054a4d5c85d9361240607b40fa844b221a468c8b1935d23ad4d869ab90bb0c7a07848b1935fa3f210dc0078f230892116c8eb91eb0cce4ada9abc00f1e4610dc0f981e5240644349a791d701063d9a9a7c00f1e4611248fc42a5801e3c8c01881e11d564d3c8eb82a51fae017407a8093112a224c44f889926ae480c0f681f503e644348d1916321764d76041867503ba4d6e136830903594d5e0078f2301ea02b402e935721760794886916301063dc4144935981d2133c7c091eaa6af199c0078f230062078431e81b1049603242469355239212548f584670d3e1dec8b1535588c6104a152c00f1e4600c40f0935324060a948b191eb216203ec88681e500c207a485d8093234618f444a81b324f20c34905933f23924b248fc535380fa07840078f2303da44348b182a126a319d40ed534f83c2003c7918eab269247ac9a58fd7054a480c0f681f503e644348d19163217601ec15081d703b60cdc19d8603269b06cc0d883091fd709841d142a583c2003c7918eab22c642c488681e503d242ec8d1863d036606c4136826105fe0e8c1528feaa69700c407a933aa69319640318031099603ec99b9036a67b0784904800f1e463aac99e90bb03e607940f78035240644348b191a3216219a47eb9349049609cc0ee808323ae4aac87b891922024cec07c91eb0ef60b440e8869d06ee1884175819ea557003c7918437088a10fc955533b80ba4cea9a4c00f1e464cf485d916303e6480c0f0934785a648363bc920ca6871dec169533d83c2003c791934723464cf488681ed26854d1e0f0800f1e4607d49a1d16324064d06137930aa67b0784755916304ef09dc13781b10f92180c30282ff03ba228400d81d904920cec1d1533ba1ee4cde4d4809284ef0c2413b5335892a315a999cfc524c61a2a998c04105e20672994c06b0646070a991c64703654c7e2d38578a62b180c0d853138762492a987c13924454c360a78114a61718f40d852e5922a221c0ce52d18a5e0ff2007c00f22c509de13b81aca55747ac8e4928d8c76263248ec55708821082219c66325550a1e334863d00cf4bdc0ed81b312fa06c201cc6490365003e033910d00ea08240078039086647248fc84530876480c0a4c56b23ad00e68f591f9001e019c886820900ea11642269203261e4722007c067221a4a34904820900ea0a1c7eb800f23ae01a487b84d1123649ac0a48f59015a00e48f580f701d20a240eb8321123900e68fc8067221a01d410484332392059c80b81491eb200e41438fd7251a482400791d721ee246493c852f20ee0ff490186210cd211cc95bc77b0d3d10ce025846f015105261438fd700ce44349469209001e475c87b891924f2082403a8167202e0114054814908e611bc90191f9121247220a4c067221a082403a8045050e3f5c9469209001e475c87b8919220213440b3901723d610cc987920323f21d2c0b0816d20da15ec8d181490aae3e4c1908d6b2176075c1618f338c9206c2219c433123b4c4c0a4c2871fae019c886928d2412003c8eb90f7123a45140b3901702120522219c067221a082403a80450152003c19092f70cd211d20a4c0690292155c8fc400f80ce44341048075001e3d6402280a908d647e49919202801f019c88682090aa20c8403a8167202e0a1c7eb80ad00723ccc23484330152154c025804902aa472485d906d07be06040328109001e0522799c067221a4a349048167202e0a1c7eb91eb099e03dc799846508d647248fc9203121212543a592e48e5309bc0d8406782c24adc901906d00ce475c03b92d080cf059c80b91f90e520a1c7eb80670cc226c42ab891d228a4ab4191930aa56f47e495b81eb03ce468c98f90baa56f47e498682871fae059c80b8729256e4c5485d91f9263f324c98dc80724154c5632a8067007e18a498a800b04964c6c4b2895b03820a24164531b8d161d1416953158caa230c880895b12ce070434582890e8a0b42452c19d2175221602481ac8e5310dc1438fd700ce059c80b91f90e52480c223865508a6475c8e48077009602a40f0821f042a468c85d8f931186256c0e0828d1efe4822394d1f9262a47ac21b82871fae019c0c18167202e088c3bd8885239210ec8eb80770cce02a434f8049008a18e485d8f5924160bdc056931300820f7c084872925e1221698a91eb0ef6088c21b82871fae019c0c18167202e012c31d930f131a229434f807700e63d64904864d23ae41b4056803907c213440848557110a24842115315886e47e422c84412406475c988c0771ecd40c63b3920c9ed301dc23580a8850f4c7c038903103c23da48e4930f2406012c054846523ae47e4143843702c241b40368557136224748a292ad064205b48d181eb221a0a840eb4f69a61640c498890bb262a480c0f58f6922194c5681881e100924c6c21b90b108d611cc31e910d23f2475c8f581b10cc209bc7ac8495262a4c7e0b39016a62b4b8c98a890aa63740c40f080710152012485d816d23464c460f881e3240642c48865031a0624ade10f91a304464c6c901503180e247e40b39017256e480c98791c9008240c402490bb0c6a05b48d182f1033a231c93f92f1262540c603880a9086e40c2987c04b08e2))) (q (ReplayFast.packedGroup 6 0x3c8c0319209054a3fec7eb899f21ee4434490889d15f6025a955c20705a509de07492031d5609bc0ff81b104ee191c8d1880924152bee9048fd709a203a490182a5001e3c8c01a92ab217647ac3a580f915f62d440ff8782a55703a4901800f1e4600d401b80332176472480b8649096a105c2a29247a63647e2906c03302e2405a7fdc0b1001e3c8c031920901d2480c32782a502e2405c70388931ff6443403d80ec81d303a48b1501f8c7611b44c64faf80aa489a4c6c05113190a1e10282868cb318ec9aa456d843618f41fdc30b036508fe17986588293003c0488f2281d30a94904800f1e464c1c0748f5900620524105910d0cb608fc1fd8fd701ea0a342b681c08ad702047b343fb801e3c8c9a791d70ad64d1c8f5423fa4120524105910d0cb6003c79180e91eb200c498382a507f608fa7c0c6351f8915ae333931887f7196c01880f51f01052615280e91eb2003c791814923d615ac8fc845b07f618ec904934923ae199c906869e8cb318cc0ce43fba3d63d640078f232392130c2289334829347e40078f23256a003c79180e91eb200c498382a5241205248e4863b25561934333866923ae44344cf823fa03e3f5a0a4c00f1e4603a47ac8031260e0a9499c823f217618d42b5877b001e3c8c0748f5900624c1c15292c90292482c44a863922021a7c7e0866707f63ebc8eb456b847e42ec32c856b23d5196621b800f1e4603a47ac8031260e0a9490480fb012a225493c86592652472232cc635248d15ae21b8658847f003c79180e91eb200c498382a5241215ac11f864d0cce19a48eb910d133e3f5c983800f203e3c8a11fc63d047e47ac3bd869f047e47ac2b58659801e3c8c0748f5900624c1c152920908ce475c32c8faf01ea3f5c858910d203f4ba47fdc95b1ff607027d7d2090cb21dec0078f2301d23d640189307054a025480f889309a2256c7eb90b1221a2bfc38c81c0847f3ebc8e4800f1e4603a47ac82a509b608fa7d7c56b0c7a03a47ac82a52412003c7918faf255647ac07d8af72653118c8eb928d8cb24a32955c77b08da1a7a7d7c56b01d23d641529209001e3c8c326866723ae4a348f5846d1f5d4a3601880fb0996407a7d7c77b0d4515ae31e935e859b121435b427385be0d4211fc4c301f6125457c4149801e3c8c0188097012210dc21f80f523ae4d647eb40e9801e3c8c95580e9005e00d49a090ba81d303a4955877b260e0a94904800f1e460524886865b047e224c04b84371f5e475c333831f0d3e3f5c31e828d21764a340e0423fa412196c2b591a3255603a43bd9307054a256c99481c120da0a2414682cd1fae09bc1398079047d052607492ab0ef64c1c1529209001e3c8c8588fd72676025c4498fc321ee052299dc4370d454c1e0078f2300c2017488690b11fad4b760078f23256b4d7c22a93428ad705a480b933d001e3c8c01991f9001e3c8c02f80e925561dec15292090ad61a8c8eb84370cb2025c4d489b0a5574824105910d0cb6003c7918061042e42ec11091a301d20a9494681c126520a24146906d1fae01e4835528d801e3c8c01a88d506aa025c21b926ba3f211548e4805125193ebe0078f23255610fc02891c881d3003c79191eb268e03a2468d27f11a503a690480e90416443432d800f1e46018410b90bb006a08848d191eb054a4b7c7eb80b111a2025c449895b265241b403c80ea9ee33ebc0cc48d1801e3c8c44cc2891ef103a68f582a52412003c791933b11a2443433490b11fae017407c84cf26a647e40008895112649e47e1889921ee475c0418f71051203a4001926b24164b248e4846315ed49ae90686390d3923461529209001e3c8c030865b256a3f5c07c84cf051a070446888d524d60d54074800301214ad6904865b001e3c8c8d182a501624d4c9ab92b523ae01f423191c9006e4b747bc52b5a412196c0078f2300c20a942659037256a248483688d700f24c1a9abd35726bb01e482b535980fa3d9a9abc1b7234641b41a9832318894d4e0078f23268f116c8fc533ba3d64d4c904800f1e463aac9a3826f04e642ec01a9357221a19a485881dd1fae475c07c933aa6af003c79191eb26a64d1c13790bb006a092c152920900c2196c04b800f1e46018401a8895112644044ad819903860bac9ab41dd810607729a9c00f1e4611449af93438c76472296fc65b00c203e47c0c28d012a40a40e042a5a412003c7918eab03c20a94008802f25be480c9b08f811eb20144027804d239242ec80b81e503de18d48869163234619a485881dd1fae09cc02e934323d603e4049889524f24b448fc52a9a392003c791845523f13e068b192df240600bc008801303c2003c79192a9221a07940f490bb2346015c02991c9202e4d4c954910d1f02475c32d800f1e4601848fc934b01263f5c44a889324f2256c964920b061a03bc14481c526af0c841bb5353801e3c8c008801301ea03b47eb533d82c641b27c0c00f1e46199c7c080fb01ea47ac7eb931988ce0c7a7c0c00f1e460184049889524f23e048f5849525c647e2954c00f1e4642c47b88fd70512017405680f52552475c049889311324d6296fc02f0022004c0078f2303da07cc88691632176015c029804f2392405c7ac845725be475c0078f2326964c647eb52df8c4e003c791845703e642ec8b181f5234607b488681e11d56) (q (ReplayFast.packedGroup 6 0x92c0628199217515ae8188006818b003c7919017006603048868253234607a47eb805d01f2024444a889f049609bc7ac80ad0189052624c85f9202e003c79182532346030488681e900663f5c02e85e522c6052404b8f79112a0a2444f9101059e092c0cc870d2175066617881988293458c80b85e5093218840078f2304a6468c060910d03d200cc7eb8007086e4834901866302921a7c44a8893042e44044ad90bb0ad60bc41448f708933405c0078f2304a6468c060910d03d200cc7eb805d0d6a480c24c8ffb012d1266060910d0d6a480c24c91eb22c6405c2f2800f1e46094c8d180331fae017444a8893113e44044ad8f93261242ec14482cf04961c361378f59015a03d406246b5893247ac8b190170bca003c79182532346030488681e900663f5c0a48895112644044ad8529051215aa0a4c00f1e4601740a4809701ea10dc9358f588ad70304886800f1e4607a47eb805d038206f4330832323ae41b4233856a8bcb001c3b491628933405c0078f2304a6468c060910d03d200cc7eb805d000e03e4048835512d212643a291630ec6480c32a845d0d1512668b1800f1e464d1c12991a3018244340078f2303d2405c0198fd700ba03e4048889312b622548808499240614a414481bd000e198c7e19279231a475c8fc92d1239218ec231869f1656085c1ad88a48a530b44167821704963f0485d4499801e3c8c80b80330182443412991a303d23f5c02e80f90122224c4ad8895220219547c99309038642ec8b1828905a20b3c1af836303422c52129c00f1e46405c01980c1221a3f5c02e8253240607b432a916323f2117c264889511260d5493c910112b625a483b930923920a2424c868b0e8a0b4416782130496002c85d44998c4218a431290bb2416015c218410b8c92042a129c0c1221a003c7918529217607940198fd700ba094c04b916304421262129c2530442458a129d16304a6126696e91f884a7001c3b1889524f247e40078f230066094c310863b093114a6003863d0436458c3b18fe089334b448e4441180a615b2165c79505d10aae0078f2300ba10dc231916923ad0a960298647062606ca13bc05108210306060916284db192402b841684c302d462840c1800e19bc0078f231d560a8c06081e103b6076400d801104da1d8c90181f503e6468c85d833b066e4d6c1d182610d6a0922136c007054619bc9148007054619bc0f081db002207640078f231d5609b490181f503e6468c85d833b066e4d32136c1e104a73f8400340c1800e0a8c060920304161d8c16840c1800e19bc7eb800f1e46030412984370896427c8eb4253801e3c8c02e84911eb2094c85d8035012d094e0078f2303fe09bc02781b10c92226c8e440c1800e0a8c337800f1e463f5c02e8eab11263f0c06090bb03fe076c0ec80110106475c2258653206e13348f587690a161cf41e686050d6a06c40d9826d20590306060931c81d3185430287c481832254880800f1e4600d4005824b0c520d544b48007054619bc10381db0106475c22586530d161d141654007818203a49019209054a4ba400390bb0c52193c129868b04ee3d648b18529221a1d140078f230062126444a910123f2002c406824b2556468a060c0c120da458c1298529221a01fc0078f2300ba0aac7eb4253a5d209dc7ac82a5001e3c8c4b483550002003c79182a504ee3d6497482528a53003c7919209054a018497482771eb203a49018007217618a4018864f0d161d1424c8895112644044ad800b04962482248c03100ba450a003d1f90922001a19fc201067d001e97482771eb20a940078f2309320006003800089334ba40078f2304ee3d6401882a5012d0306974800f1e4609dc7ac8031054a017c04b80c1217647e4248d163093212448e44499912a49e4974800f1e4609dc7ac803101d2480c31392d12592405c406920b00a60c4c8d18647042606ca248c0e92406458c3248057101a201c8d1920b0863084c18681b28217015c20a40c1801e3c8c02f92e904ee3d6490480e92406193c1528629021647ac06091d70862224c7e189b123f110c615292e9001e3c8c13b8f5900be00c404b425380624a2a085c0310c9e03ec3a584310129030607492030c5206040078f2300be4ba413b8f590062482432782a51d4e3aa48fc8097112a224c1aa9279220225a4005819d0d1609341298745101a201c060887b239103061ef92d11f8a0ff42488499018214a42c7858510e6042c17e88ed11f2251c19e887510861c342f252e981d2480c906c00f1ff63c8a13bc0e92406003c79182771ff7117c8fc4277a2c6003c791827700ba3f5c030910d00b60a84835427781d2480c13b90bb0c524834904864f054a003c7918097112a224c1aa910112b625a4005868b04961d148b18921221a4aac98e492181d2480c0078f2326120a241674277a41a0a940078f2312423f5c02e809712423f5c13b9162924324847fd91d684ef003c791805d009e03a490192091126256c13b910d256b0a34984520d801e48347914ffb80fa415a57dc461131924860078f2300c6482407492030c9e0a94490802f00a2013c02691c92176405c3138afb25161a2a57dc2a5001e3c8c0318afb06aa381a57dc0e92406458c3a28627054a003c79188d511924cc400591a304960b4c167820705124c248864921801e) (ReplayFast.packedGroup 6 0x4f8e3b786370e054f86335873ca68709c49a144318c8e10c244bd285112d4f7e9128fc0a7bb15e494853db886206cc9ecc30b0a954f5e31181ed0d154d460419350a7ab237c481528d888a4a324ccc44913314f4e2ab85f8a7a3198447b53218d5a4c829e7c15502dd4f36107869ca763014c9d853cb8cc61ce230ac6150e0d19763ac866b0cb900060188000a793018c21053c78d5a40aa9e2c3e707d211ea443c1e9012d129e44386008337129c0cd409380c603ec04949578b9a0ed44ab53c3861a06ba9e0c1c706e608ba9dfc13906ea05ba9dec6e10dda187a9ddc3ed07d215da9dcc3d711eb23d448046b3904a1acc2dd53b7831a062c15a53b58a0e100c23f53b38a3215229d8c31326f54ebe12182baa75b0f9c1f584bea757170495553a98dd61b7c30f53a78f661ee430f53a58bba24fc45c85f091d308d407388e8a747183c30187c4a74311fc23b8667252123a61e4872311d14e7e37884c6a73b0b140e390dd045e0e743af82b6927f0f1c49f539b8bea0404458c8b112b14e660478104a72f05f47d784c2a72b1a342128474882b19147d784152727035c0be425f8b6a16c42bc425b84be0df412d5389858a4e229c8c5dd17d54e3e8dd8f0f087e473a04dc75b01354e36228844f1e414e2e8de8f0308ba471a9c4c1c705714e1e0e68352a70b0eec41d538384c216ea9c0c67904554b262ea92c8a6ff04cc18d537d874e4b5a9bdc64703690af60e4822685730af41cc82b8a6f3144c47c5377838e0d4a9bac73326d54dce016861909154d5e3f59356998f0da41b18cc6a6e31c248b6536f826a15229b6c1c7214e0ada2d2c8910b494dae1e78860a6d3484c4244d3d8f521eac69e536791ca0a3a9b2c64703614d8e33981d8a6c3170c4a4535f846a265a9adc12726b3148408a535782aa0d4298ec36b26394d563428816a6a704cc18a534fa23620c488f534d83224d1e05e8256a687190c0d848eb852a23ac26b44998c7e126438153418b9220ba99ec7990a514cee8479165266f190c0d7533583720a3a997c8f105f54ca6251859f0bd94c760c9825926370e2c17d531991ca0a52983c5bf0b1e17b2974c6470c8620fa49fc5dd127d4b762c78538a5af08d412e52c9877649ea4afc5c912bd4b164488928a557120c25145638a2616142b152a98c7e026a4bfc5e312fd4a2e0e890dca4d71bbc371861ea21b17848865247878621228a1c5e3228548a627c8750a44f0eb43d7882c926f144c2c287d30a7224dc424520d8e2e212a905c5b109894826916882ca407190420a51f9a48620b28f5c6450825475e33781d8a3931ccc1e782b700f60aea8d1d21d1095466628e8114a2d307948635163912226528a1c715109544363e98848a177190c0d9509f8d0a1d5283bc6b9105d41b60998318a06f20c413f503183420c5a811c88d0ea5405e28c85769ff706e41974fd78906135a7c6c07b00593dc638b897e9ecf1bcc93d4f59934a249c2f6497f92fe212a791c5890be93b66391884a935b26b4762d21f12913b0e425892d09ad3aae18e839d04fd3aa62e387a710593a9e2f1894698a3494c41649af9026222c4d74565883615924d4c7df1091251e1e3893f8faa2122490c66903b123ae475892e91db24fc4d948e78ce24082452c647035d227e24585ba90f7268c49284a2893b0fbc24e484380a606b2386c1c705691ad631e81ae8d3f0f2c48682be8bf717ec34f806f00da3b0a34fc5fb1db201ac76245fb80be018403190228bf301842248661012e26a421045e58c7a15b602481b08ad718ec99745438cc2070229fc7c50f7e0b7c96b4529821e0ba2007c629006a2254449910112b6002c0ce9309075608d400744a791920d54000c001012d003e32a80612612070c16b83c5094d001e003800f0a520aa48b1452981e2003a253c38d11ce0a52248c07d1efd0aae3b0869e84a700dc99c92c8818f00cc703902720ed031629992c4818301ec7c6400f801e3c8c060910d018a031c0f2825300a642ea063c0c502d2468c155800f1e463f5c02e80c7239200dc24880951126256c44a91010182443400384a720da0c8c2fd8985037a480c14491630ec614a2253c15b0189126630a87c4892347e4003800f1e463f5c8b180f923d61da406282ab018e472401b80c1221a017404b889312b605a40ad91a320da26642fd91d72406119c28742ab818e4aa2129c0c5018244340078f2303ca07a40f690bb234615b490140c7818e3d640b880c4818f031402a80c72406094c913924684a70304886800f1e46031c90186551fae07b421b84911126256c02e81c30556094c8d142ab81824434062832302b641b2129c1690189031e7eb800f1e4603d401880c1221a01748fc825323ae198422480c708da47ac99b82aa818f03148fc800f1e46094c8eb84490c76001c3318fd701ea02b401880bd00aa10542098543091a126426287610d3e07842488895113e031a24cc63b018a015420991f9001e3c8c12991d708923f5c07a80310182443402e84a723d64cdc8c642538c760314003866300aa118c20a853f04a616c47b39199010215e2129c0c50c76015423184150a864d5400380bd098a1d842874149809e06c2062d017001e3c8c12991a3018244340f480331fae017424c85f9029247ac07c8091112a224c880895b0382458c144856b059e))))) (q (q (q (ReplayFast.packedGroup 6 0xbfe410872b0e5e1d843af8765109a215442982fe8f87039c60542ff876205a40b6943d278a11fc92682ff04fe0a041ce922b02f20c743c992ba85ff0c3417f81ab04da18bc30f4761a46e03c43e18761229a3eb407c816d1dd51f0e078837506e205b48eb8eeb22be3eb486681ed0f8631da91bc3b110420f3c161823d246e09faa26c16108f93fae1d882ff1fd5512e0288416a8930dd4169456b8ad62f9289fc4b70a19250623f847500ee4a42388c07503ad165645688d9020a07f405e8191050915ae1ac843707521c4435c887128920f6c47f921f105620bc2e3837505a605a40b6816320023bac822915700660494943927f128224442ca922f0aae201c898913f0ad6457aa24c6b907520d641ed88ff1206487c446882f0b920dd435c9449284631b46a5909ea893508c6ad5447847a0ec491b827ca88b03646ad54438a1a352c8a64ecd87160a42388c87106ea1c42490c3ff097d1c4649082d322ca0b4c1ac83db1206223447f921f075210dc0b6816302d23bac822900122ae00cc0848c250d9630d465386851d5213b48af8123229a1d4c45984670e223f0c4d8913e92430ea41ac83db11fe240c90f888d1d9a0dd449053fb8f960ec42e7813f02fa098c06880d505aa0b8c17083310fea00b40a08427202d248621b82d106e205b40b181691dd64114800915700664fec9a0943d124150e633591f2924331b46778cbd0d0a06e48af892121994fee0848cc319f6321c75481b90246433445990af03b23f0c89f864d136147ce120873c9d9b20841e7823d288647cc160943926822084636850d1a963aa43428d5323d21d4c76681690e160c0442e854d080a4fea8f9c2c11d5235d409c94391d5235d46b78d5b0a1a172427091e3105a201c3fe879f23d247cc2a6840523f9510e1d8827f28830bfc1d1543f827e05f2a1ec3b10ba603640be830b050150ee39b861ea87308f41d880d924620bfc14254378fc6187aa1ac1c7014e08baa19c0c325571384955540d8daa5032a18c241059950be1ff9282a85b0efc921542b8e661a641628782a8531c6466d54238ba6508aa13c3b701b20a0aa12c7350599508e1db80d902d205f24cbc3a912be265c4d38385284322441ec541f84821adaa04c699281150761ac83da8e53013c394541b876206841638ff30639260636484f913024d063649340a83304fca0a54178802192aa0ac3ff0a99504e16f906ca8230a04142823d05a1503e0c8825aa81b030c12e540b82e20c52a04c2c7014e0684118540787620b0c0d59405847a09fa9ebc72d0e62187a9cbc5d3272d3dc61e48f70926310e449848cd9036233219ac43d06694f3632a93d6a6e70fac9b9488780c2221a0cdc03b03354b762df92dc818f114c06341dd8cea0772919c44f246504b602a812c881f1914207520d8792483282fc5d920bd4f0e33493cca6af0f349ab53ab8a324dba9cfc4dd275523a62f188e8a69317449cf506d876641b2818c3b12061132622f84c8833300fc0cc52d3888a4d2248ec06d12394ad603092b4a5a30104968481d80a24b4a3c7c81d0f1d4c6e160931a93530f1c4d44f8180863e022a1c06f0a854c0632393c2a44f171c913456b8cce15aa917c4552601031602080c4a06b0ea49174307a06a1fec4018801232d043e183810e8e4b19143924f3380ae3cca9c2c5d52709179610e85e4a0b7015c82d53fd903e0eec41f86f70dca16ec28f861ea6370f3c39b81cb24b14c462e084f50be54c2698d8256a5e704f40be52e3876a04e43dd8318a473071c86e49a98bc226a220ac3a707a5103e20785d3082944062ee85f09b6736cc2dd50f186c20f6a850c5f11172212282fc58124711c361e5870c9fe70e741c881a104fd3e3615b82bb01623e327d5c3a91d513e961cc838f058e1bd41414f7d89f204026e2c05521e2480a6e1c6fd107925ee1e7873310b912e603a90a0895712ac25c85ba866b00dc3138653012e225444992791f860ff42c293c886670cd41c1833292eb0f3c078410f821e0b2a3fbc06126111c9602a92f28d4f11c4988430f9fe63ca418784931f4a4fa47be80430c6a0ff2187d2e307ee3d8431a86311efa0a947d4400f801e05b475e400f80c21a9c7be80350c52003c175819d11920d547038f61100e0c3c7d4400f8c5200d403086551b8637143fb8f61099222544498355001e44044ad897512d24ff40e081c310021a2c7d483211f563eb438787190ce21c923fbc8011f56201c4bd8fa88d4f018402b86490d4e06cc703830b1ec11a9e030889524f21a9c7cd80370c4e031c980880d10020ff47b08fa91f323eac293830b0c8e1fda353c65500c2224c4ad81c306424c241aa896912ea062402b880d1002201c7cc8fab1f5a3ea418686710f224dec4b186a721d6417c37387251f4e3e9438c93d68e4b1e4487587f120be20c44208fa71f4a1d1c39254039d7a3e8c0f68f86a8033df47c381e51d794ffe3368738a59718fc96553fd85ee067235ec6bd03814fee11091fca55f114c95753f980a211ea4cfc06f133d411e330806f12b6411c0e0503f804240fa998c635266123163208afa8017231400553f78c4e3f129fac7eb0afd4fce23093f0a51f4a3c41753f1896642b29f7c4270aed4fa602793e8a7db015c9a153eb80a211e29f4c64304f606c29f3c47501514f9614684d11745) (q (ReplayFast.packedGroup 6 0x48c4142830302f9077639a8737079e2084091c3b124624934171861e801f2f946148bbf0ad6003c091881d03ba20744d5901b207e1dac7c652bb8ba605f280dc81d0d720ea41ac83db11fe237490f882f1f5616f42e4901b197a329409f937d07664a4605e817c93571dc481f481d903a141c4d5876f1f1926ae3768733079e4a443b586990d1a4dac4bd89ab1f36169c2f3839d07263e0c099817d25274fa418e52918a0e3e327cec7e9286d3e362e983b3026605b40be84bd08fd20763998f8d0eea1dcc3b7936b12f6179c2d383b3026605b40be847d08fe2074338801b25213e367ce8375079e20841d9924d0e660d647c6876b0c6e1a344bd870713561ac47cd4f8d87661ae41d483db11fe237490f882f105616f42e485c70f3e2a8c652901b027e05f405e93e904ba0c7411982df05c20adc15d8f8d0aa24a049f54f9d8e660f3c26d87710eda4dac2d383a906b20ecc1ba8371026605b43c0817d07a63e74447c88f1209406e6a9895f19513e6e15b8f9b057510261d982df0a45048e6148bbf0ad6003c204812303bb0dd4164412390420f3c39982c502461df43bc837125260d641ed88ff243e0f3c1d48821076604cc2e9924d02fa05b49d680d701a611fc23e8f3307fe077495d831d0f3e406a95dc39d05c20afc03e802c8acf208444185bb0ce21e5c2b387f4a5270d647d183b30266173c0be816d08fe11f420381dd01b641a412182be8a470f3c41087e90fc648da091c2c50e664dac4bd85a70b62179c1b881230a0e12fc3bf8f330d1a3e0c3fa82e3076604cc18e412387520d64399878107a6240c45688fd11e64dac2f385a70b5e25ec16283cf10420ecc099817d02c605b4091877f0d1a3e0c3fa82e30a460c74008930a824702f492687cb058a136c3bd810101ba2f4c8eb83a3022a090c06d80112526048a91bd24d25ea0e8a8ebc2d5073a0cbc0db82be8f030efc5e9440998522efc2b5800f0f020dd41ac91d706e205b40b492370f061a340ec840901e21d845bb94010766174c9c9930a881310247d185cf076603c43b0817d28024a5e027930aa46f0ea47b683d3120622b426d85071f46173c1d987610e831d040be51d786e2475c81f875f02da03c43b0940316ed40fe07887611f593db61e08f6c8f032efc1ba87809f473e8c4cb83db1aa623fc90f8faa9f470ea464c8ca9077e490c7d5478198522efc2b58733079e0ea4007835906e205b40b483b30f023e8c3c186930d1a4a5c15d82b9073a09142a892f708ee40fc7999236a52f0f3c1d48f9b056e0e74121824501da004481f930b246f0c743cf87b507b623fc90f901b905a171c60a4fa387661ccc1e783a906b2136c283877707b623fc481921f115a3e740be85a70b7a220c416879f1f460aec15c839d0aa20c747d4cf3308f53e8e7d182b7073a090c18e80ed1e6601f423d4fa380f625e27cec0bd020203749d782b901b615449fc478187661ccc3c0936b12f61a4c34685a70bce05f47c187f505c6052418e4f9b80f64bda4d5c3cf13560d043f182b70486091481f80ec9f0f4eec30f45238f221f8418e8f332741102661a899718d9048e23d93c51e6600b418e8407081249f2007cbe502461ae4007875d04e21dcc3b782c3058e0ea41d8835901e2148c1cb83bd07a623fc90f8169063a1e7c4154f6d877e32ca007c6b907520d6400787570f0a1d847d08fad07b61dac47f8fa3243e201c4154f2ba07e187c01380ee8f0b0f3c94b4757904203c41e7823d288e472482b400f886e1d5c3ad873301e21d841ba837102da475ca01847f08fa3e847d1800f1f0d0bfe17183a282470bfc091430f8c0e180c3fa42ff858e48dc17f87790d1a1dec07887611f9e05b41b88ec116ee076407d8f971e5607941378f8485ff0bfc91b83a907620d643b0830f07b623fc481921f115a3eac3c2839702d205b4a11847f1ec20c743cf882d0b922ffa7b0c26f04da24762e7817c8f0b0ec4410816902da0dc4a11847f08fa4f147f5878510c616bc2d3817d017a098c0808301227a35942708d528f0b0ec492686710f0a0e74120896306391e1633883b1249a0e8c14282e305c2035406887f5084e00b2187d23705fe1d8407882c707520ec41ac84db0efa148c1cc83bd07a6240c4568101017a3f54142830d061e3f4a291c3b11042218442e85a70bce406c926816306e205a40b6817d278a098c06a80d105c60b8401687f50ce2021217fd2370ece1d8c395872f0ed215043b082ff10b23f547ef88011fa50bfe3b085410762208417f85a702d205f413183011fa63f54187c8071fb90bfe1d8882110be0dc40b4816d284611fc23e924d1fd6258c18e839d05c60a143fa826102f24bf2091d23705fe148c3c286990d1a1ddc1ac83db11fe487c21b80f10ec23eac7d38f9f06e2058c0b4816d03b23db47b08ebd1f423e1c08480330cb6048c459927f1f86244448e830f1f3a118c7cd47c38ec204023c2c78309b648dc1ac83db120622b407887611f46040405e8fa10502201c1868fa88ec31f0c5d44523a46e0ea41d883590f021e1434c868d09b603c4239846706e207640b18169010a1d841cb8399077a09fc14183d3031206a405e80d1120622b408092bb005a045429185210b5e1fd442d52bb956e039c53347619042218442e924d0b4e179c0be87f501a2035430d92ff0059) (ReplayFast.packedGroup 6 0x4483454358a9650ce3cf882ca833447471090bf05160cf2a05c3ff27653e8e2e985cf1f4550061d8826728154e0e0bc80d927054d9e9b28a67079a0b7c1d48821076604cc83683a3062a1e7c119819107b223fc46e921f105a16f40be934717214d961d883cd05be2084099906d07460c540d081ab04ce05f42e787bf0c1e1f8c1a7835100fe076a93ac3c110fe08d49b388fca3af1efc18c484fa4ea1b6a033c2c3280e019a376c84f062e30a40078bbf26ca2e443c08733079e0ea41d9813328021f2c4cb83d911fa23cc5e9836317fe174c0be80d30dda0b1492e82d523ae0cc4076814125df027c0b746ed8a0e1ccc1e786ed0d3250ac35c92eea80304cc5c8873312f6220c2d385b10bce265c5ff850717a60d8ca0082c50ee6497425f82e308020ffc79987bf0635500689093fb8fb230729b2c733079e0ec4161823d0f0a4d948e4888320ae04cc9f5c5a702f94d96161823d24b219cca048f9aa5df0ea41ed911911fe487c4158807222d1bb637692e586da0d8c62546ed8f960ea41ed88ff1202487c44592e50f061ae4376882b0f3e4bbca238673073a0ada972c6790d261a34408879f25dd2b063cf8812909f0c5c614800f177e32a45608b91132e4b944279364a75b1a641629434a6cb1f8c16f8821076641b409983150c8e148c3df944f15454b9616f8ca91722265c39983cf11060d3c2d381c717fe49761d9906d026605f418a80d726c93dae18d8f330a9932a616f83cf104248c2560c733104225f456089a711222e444cb8bff0a0e32a41ed82c5159132a63c3869922462b261b68b7695832084399936b12fa25ec2d385af05be0ea4564899717fe3eac56086b910561e7c8364ac18a0e25ec3f187e90e664dac2d885a7079e20843bf84bf275a1a4c1ff9403158250947ce4acd8d7220aa564ca5d1f5632a409c854b0f7a10222b5c5c90daa50ca18bc00f177e30a42b58871062e5062533c3c117510c5e43883a910423dac42c88570cd64b947b683d911fe487c5649341062e0b3c92e9458862f208442c88570cd62b241d8831714ce0b440d083a91eda0f6447f921f26fe0e741d8879f10561ae414280d920351b0e7d58d52862f0ec492683a91eda0f6447f921f0d860e8c12083170f2241b2361d123075210dc8ab86c3101645b2361c2e3073a0ec433586c3060a1ab413f4ac987523db41ec88ff243e23f44798ac9159a33ec7d583631aea448c9fd82cea5cb3dac33588590e1621c441082df0fc64faca0082cf25ca269c448887f1922265c365925d22c94b961d4934124ba515c8b2525d886e1c1492e86210c86100431b92e4a8030b7c1d88a67a8720e8a18bc66b075210dc89183170d86269c448887f14ce187c1b68639280230e218bc3b120620c5c18c81ab02ce187c7f093c48d874d043cf8963105620b436185bd247a187c0d5863925c94fae66183c110fe23f447f88e5243e3eac6ba945327d632aaa29c3b10746090409f93f903560c527b5c8711ed61d8407894131f793dae16f83cd069e19bc7b5876101e20b3c7d6545183424dfaa27c5cb24794d4e0d09352a83330943b080f11fb62ea4a0bc71918154fae11a829523e7039c6b7516b84820e8a7b5c3b110420b7c1e691f3074515ae0078bbf18520f3c2b58f6b10e24dac42e85e727d6181c30187f505be45ac31c863d282d45ae30183cf10ba4dac2f386070fea0b7c8368603079e21749b585e70c0e1fd431084370c7e191c322916b05a6071ca27516ba2d6457c8b292e50e8e1b54655541787660c5aa09c36317a54fae438936b0bce169c50d83cf10ba15ac1d49413076610243c083d911fe487ca0b8c250fea1834339870128b20b4c9f5937f02660afc0d2817d20d250647d58c14a82f0b8c836541394360f3c42e83a90f3e504c3f4878107b223fc90f8c2528ae20aaa09c3cf10ba1e449b585e708121fd2a01c39d072648daa00c1a7014e08c29f5c39d20d94bbe7cd839d0726511a7b5cc29177e003c2b584371ed61234438940125de188420093eb2826500ca28945905a6069c34b9416a7d71004310848d086e514a977c8711ed61cd439b856b079e208438093eb05c61f8c3c8940328b20a749775459a2ca448c36583631931500e67d8363235650643d38d74a80321c47b5848d0e6a1cdc385856b079e0ea4410843710be16bc2d385b1280251549f586210802500c3c083d912062234612945928a3190c31b9450a8b312fc26d875128af1b2c5c8540385be500aa2ac2e30f3950061e78f6b091a1cd439b856b104210dca0093eb0c421004a29c6470c72514697282d30546513e053822ca8031e7c1d482e30f6a50041a7878107b223fc90f8c25105620b436585c71951511e18b8319287b014c0d85437877e0f62a01c34f28030ab497752e5a11e448c898915f1f02010c0f892e4a7f32b24566861ea7d7286c50b861e9ed71c2c2b5870510e214341d492f51a963dac8f693af8d96329297acd5b132e32aa2b5d2f5079e0ea4410897d14361e042b586b90dd21bec091931b07b2240c4468c2518162ddc276909ea74320bc97ed421134d4bd6410897d07521e04811c3d911fe487c80dcc2526822ffa033c23d0762496415d931304fe062c058807b034206a403392310c223e36170802c9357174c91e481da046240a2b5c3cf104208f41d885d301b2))) (q (ReplayFast.packedGroup 6 0xf2c83683150f3e191c34383c307b22b3447e88ff038e487490f834f105a1f2c2cb88488d0f048416f906d076604cc18a864701fa0f2c0338a1b0d0e071c1a7840918511a1e0d8804f172205f44cb8d7e8243019c090813307660ea43c083d911fe237490f8b9112be2ffc2e9817d184a02f43658ab68243019c07e83b302661a1c42083c302420b7c1e5906d062a1e7c3238acd058a071c91c834f02aa4a8c0b093c0959b0ea40d883d9009e23fc0be921f0b7a20b255bc82b159a096a090c0fd00ce2adc090498182fa02f44c04ab78d0e019c55b8b91132e35a46bfc5d317fd35a609983b302fa02f407e8067058a029c34c823103221a1c1e188410752209c1ec88ff11ba2e444cb825b17fe1ae4283886b0f112ade1e1813307660ea41ec88fd243a2f4c5c889a9132e2ffc2e9817d24ba034c06b818f05c235fc55b8d69005a054c9774d7f8bc6212450d8c1d0f9600b4654c153084e15ea343c06701fa1a1c61483cb05be0ecc41087330746090c6549239271205440764ca985be41b41d98133062a191c21a8019036126063c08bd316ee24741b088ad12060f4a343c0fd00ce209c175800f024104962a882be824304cc1d98981058a2e444cb8bff0ba605f405e81212826448a090c78107520f6448188ad28261a1a002c125000a0482343cbf31816139c3438104959b06443cf937e93031e041d483d9120622b41d981331722265c5ff85d302fa02f448ecbf316ee302c2739398911f16a42da84c68207139c0814687810e44549f5877725824464225911280cf019c34383c3075247ca3a0c3a920351a1e07e82c300ce1a1c4be90651c751a1e1d483c307b223fc90f81330e820b0c4208827111d019e1d880fd0752209c175800f00ce24746a2886d1afe13fc09992bb0a22357c8a6898105821a1c6454595875243c41b088ff1206165490f9076923b209c033813301fa0f3c410923112fa0ea4654878107b223fc90f8acd123932a641380fd00ce0ec409992bb104225f416082eb001e144443892e5231e2ffc6a584f31a812476438891c959b06845664c918b4e482a033c0fd185220841e787331952019c35c878102660ec41d483d911fe487ca2b882e81fb2ea464880fd10fe23fc46e921f076604cc96b8c2481fb32441d480fd078647ce1ec88ff243e0ec409992bb203503f61d88c9101fa0ea46628d7f10fe23fc90f93411abe45ae09992ba992303f4648916b05be47cc5d483a907860f6447f921f11ba0b7c1d9813320da0c543cf8b91032220b411a82570b7a4a428f9c3a9198a32bc43f8997046a23fc6af88dd076604cca2c516ba8b632427f9c5c924113d86412916a99232ea464880fd18522e444748c0a8d87174c2e786c2911f21ac48e410386c2023c1e9888f020532465d483a910fe23fc90f81330e820ec407e882728ae20bc416879f26fe4aec43592e52012448c1378f6102fa3d1c8bd85cf0a66126c6a9498f80e202a23a0c3b1058e06847f940fd81fa514c3a082df079a20841d48a6707b223fc46e921f076604cc83683a30f3e08cc41685bd02fa02f4612898f17211d067b6945301fa0ea41ec88ff11ba487c3a083b3026647cc9a092d7192232f436585d3105605f43cf80bd2837503c9bf52d787522e4480d86cb28364df23a0cf6d01fa0ea41ec8903115a23fc90f88dd28a6209c1758841001e0ecc0998c2526821d04365882f0b7a05f405e92d717511d066508ca509fe174c3a05453a8a6516e16f8a6707620ea41ec88ff243e04cc8369457286547ce8f98cc2a577036495d545381fa04cc07887611eda0ec41d483d911fe487c5e99457105a1e7c18d81a105a22ddc1b08f98923b4b9489140fd9752209c1758841001e03f43b083b30266247443f536591fe0f6207ec82726ca03f4078876128263ef43b38f9881fb209c1758841001e03f43b081330766299c1d483d9123b23fc4818923115a514a07ec0fd104e4d9207ec761123a03f45e95459862a174c0c89275a68e05f207ecf6d07520f640998ba907660d8c7d1817d017a2e4407e81b924e9514e5f98b911816139c2b5810117fe506e05e92ba81fb240c45680fd010e23fc46e83a901e22e445bb8fbd1f3208d493a877904ae06dc0c8822ca7d744543bb822e8837139c20d84d4923b2ea41d493eb283624745e9541b9eda0f6248ec3b11eda0ea447f921f0266515c417882d0d721e7ca0d92e520da24741cb88630bce4fea7f9c315159b0c6c7f9879f1599513e47988e503720d84a2753eb904e0bac420800f27d62ea2a0cc79f2813146489e53eb9eda0ea41ec890311b223fc90f87cb076204cca2b882f105a1ae43cf937f28360644972891d189633a40fec08f0d1207f248ed06d05aa23f4479832f036e04cc47f921f11fa23cc1d883a9103241b49bf82d528323fec137891d28a54d9e1638ff29fa30b5419e428b87160a2c1974fbb85c248c27dbc1a9026e0c6a376c13b272510d616f83b3026641b418a86470a4606c4441804f27d50c5e5f2800f801e2efc61483170dda4d9c3b08fb7282603c47cc82c902661a640538f9902de3f447de8fbb0efa10d423e4fb7a8124b941d880f10ec204cca2b83a91eda0f4c47f921f1f323ed47de882d0ef2201c7db54578b7a17240be80d917fd514e7d58c80a89f3fec1c5828ea88f141c9825439a0d6) (q (ReplayFast.packedGroup 6 0x1f54865426b8332003c13583c307b20e9c5c8426b833204cc34383b50baa05f405e88fd11fe23745c8826b074e0b7c18a819104ae08d45d4426b801e0f0c343813303322e441d383b50baa05f405e881f10820f4411d82d5243a206c5d48bd3046a1f5419e85a1109108ee1d38acc83331a1c09983b50baa05f400783c310824aec06a819906b20dd41b883db11fa2404445823b04d621bc4ab938525921e7c3dc8275082e455c80091310a5e2b2467a426b847a0ed437982c3107e0c3413f423b91e6239490e83b5103e210455b83d105aa493488683a3048209ac41f879f0f661ee40c3838b1752286c50c8bd316ee187c0dc82db05ba1f543268333051e0a4440880e30e3a1a040a388c10c0106660998687076a17540be80d52576092c007884105d608ec3cf87bb0f72105c3e18caf10de4b2413a827b2002448c898908f06da0664463927f0e1e0012657c81f12fa08f41da86f3058609fc0d092e507b63fc4888890111162f4c564c7d519711f0e343800f0f862b2211dc133076a08ea564c133076a17540be884110de4b2413a827b22460c5416f94128f8704cc34383b50baa05f406a92bb017a1bcc964883f0f3e1eec3dc8417195e0b7c18a81a104de1f0c56483da8f87240c4568ac9269e44445ff84930f8532e64098cb38a5e3052657c68702660ed42ea817d103e003c1e1884107a232bc16a8c3925ca2adc47e83da956f2f4c3ea88f3156e0cba657d4010745326679f80f51f5930e6379936695a30a2c4234ab7975206e45bb46e18dc20b324c0c1cb056d1f5e799831a8b2b04e418d452381ea3be221ac3a7286d08ee2ea937f02fa09ec41f41d58d9a3572090c6f50501003e0078121076604cc0ea82df06e241b418a8647031208ec1e5897d0746090c21a85d502fa013c0d8923902a2053450d802c886b0b7c1d9812107960e8c4be813306e20c5483686471b022b44291834f038e0ab421a423b83aa0b7c1b8813307660c540078121184e17540be80bd14ce08ec96486b904f64bac1d183cd198a32bc279d37d074e23749b2423b801e0754613812118520b7c1b88133076617540be83cd10ca0e8ca0092ed059e03c43b08fa71752505c61241d598521a1c0ea93850f721ecc9648133076617540be800f0b2a13cc09083cf04761f5c381860d0e6a4dac42e85e70fe91f5e4ab84b7097a2f4c6128c0b06c613b43eb9449231d08ee1e7938525920ecc2ea817d257648c413a850d0602260411d91149303352ca22891d89c235ba0eac687001e1654279812103aa21ba3abc3db07b20d8c1d38c988d8701e4038816e83ab26040998781076617540be80bd17a630945c88c0b06c60e9c20a84ed11fe240c46e88ad111a1d5c41f81d50f762ffc36686c28eaf1ae43ab909f06ea2dda0eac133076617540be80d301ae02f46128c0b09da0414043810101ba2e4450d83cf249a20fc3d987b9156e48dc566873706ea0b4c15c891d03aa19a47fa84b520c52ade1ce8ab7284a1cdc9d34acd862a0e8c0c8823304ad2ade1e7839d05c2509415f802d03aa4e9a4c0c3cf246204cc1d985d502fa035495d8980951713e484f49818a1a02f45e98c2506c6352c1ed8903120222b4446888b020203744c0883f0d7209d43a8870b0f0926063cf87bb0f720c0420b8c15200644548b982c10a5e4d545bb44f382660ecc2798c270baa255c03392c902fa1ae437980bd0d871e045e98b9117fe30546058363082a171447f8923255513ce2798c268b2b1a1c2ca86c28faf305480091310e1f14bc8ab46c38d860b3ca098133076617540be80bd07b623f447f88dd0e1d1d5e09983b30baa05f405e86b91062506a387c8e51eda2f4c5d48b91074e08d412b81910e1e0dd45bb81b90ec20a3a387ce231c423f4418a46c3a8260f6c48188ad02660ecc95d85d502fa02f46128bff09f21f0a343c00f184d165609983b3001e309c2ea817d0b2a13cc96494130d7202f47b68ba9172210549ea937c8b2b309c37992c909e7219461444a7a47a3d920d2c1a5062908ee1d88dc325ca08ec1609442852b1eeca0a423b86c633ea0fdc23b0e1e0a52090c821103e3602033c6f11079003e17588270752019c1ac8375001e21041e1886b07ae23f447f921d243e048409981fb05a6508c80d4121801e019c1ac83a907860f5c47f921f11fa4874413884110d60dc40998121094e2e444cb86c317a626a41d48fab128e305460e85970a3250d2253c13306b20ea41e183d711fa487417582c303f740040b1816d208a3bac084805f00660474459808d03f6443495641fb811a26a40a34121801e019c1ac837107520f0c1eb88fd243a0f0c0908cb319e6067e2f18ed8824348744a380fd8bc6302a007c82705d6003c033837506b203f443883db11fe487c09082d328461d02090c6a322be05b4775915708be35043428c5e81fb019c1ac8375104e0bac00780fd02660ecc1b883a91f462602081d291020903f6a1183b306e20dd41ac80fd047a040c6a28cff1916357c047868909e617242ca41038586040a07ec13307660bac1ed890311b223fc90f88fd1eda092c1d4876117a62ddca2b8bff01fa513c417882d0d9e1afc0dc878d0ff61f5c0fc81fb030200d4047819f1516129a081c7330eae1e1207ecf6d187232cc65c81031981019e1d480fd00ce0ecc099812105be) (ReplayFast.packedGroup 6 0xc841e1881b001e337c6be83a507ae23f447f921d108e0a240df88cf243e23bc56581831c9e448c1608cab1f4e1e967d887ad0f4a096411c89769f4f1b4436082d92689211e32d865f108d25de0c18977037d0b6616c87a528ea0cf2661c275059d2b461e18fa71985228e38b922917fd18ce1d283d8819b0ea4417403b80760edc125848d2576033408b88a305fa23243198fc08b43487456885a1128d04562908115073e16ea7f6c6711fd950fe28983f10a69138637a942685db1c8c270425991ba0e341768258a75f50fc36493aea87f50fc6554dc38772370aa54c1b711e9529e3ca943a91eb0b5c1df941711ea0cba975c025003e4baaa52c3b907454ee61ad93b8a94719143e2528b86d20f64480888b07a64a2c40854a18c861bfa075c025003e03aa389c7130cf61d4a4b9c7d90b0a204a46bc8d712e5527e875854a9aef1eac6bb549d8f2a1f02a4dc7eb257d33963cd852105d133266728ccf06c63322672c36906be3392a4cc2e7069d525e16b82faa92b0b040e383cb24b14d961e19364a9273bac79f80fb22995246053869aa91f143c699914ca91b47a440491f099fb186c01582e899eb33f49138cf4a9170e94a414ad185ae2b421e9c2d706b60f4aa44c189031608a2270c48309c2135aa43c6ef19861c5466046ef8e2e1bbaa42c2e506a12b4640d87d515a1520e1e1836907ad22061f08880a903021c0538d33020922be45783da9dc7021c0c88ee2a8ff003c5df537b84524dec117546d999e51b466f547d8d721e7c41f547b8f221fc207ec3cd01f951e6333861ea8ef165c906488180de22042a15475849e0beaa39c141056e0dcc1ce923889cf139c605547185ca48e2a37c3c108294dee024937aa14f18f40d942998532429a14bcf3f0f92423a149c297070a0a4a7dcc7191f714ee69dc894aa8db485c66d546b83e6468201cc05700710f4e1e9923f05f551a631c87c086c3448c1aec35d19920d9c672435d86ba0d846675467850609fca32c04f26450136027804d062945a68b48caaa8c7072c15f54619e823bc407a8fb2a8bf0f0c8a1545d874e096275ecf371d7a3e62a1dc7352875516e1d3825ca6d30efc3ea85e326d20f6aa2cd05700fa01c423c54579f963d3407a8f0c9e5f3cd41918f2e9ab705c40a4491d9a9624746ad54538036004406d544f876a1eec2e6883ea703011425c4d6f8b96131c2da854e9a674e046b784ff1a654e062769380a8934b9c0248314a88b01fc15f4edf83d63b7aa1fc6d51ab550d6212847ca837090c0699250a82f0efc1e95413849e20aaa03c757280318f431c831a994f327c6558ca70752485a9f5c51927ab0ffc94a53b790da448a9c0c4e71a814d9e33987f4a6cb241c4255355a236420412a8f36a5df0ecc124813f02914bb615d82b700f6415a975c0ed276d4b9e18a923103614b9692a81b08e03190c38052d783960ae24c4c8e3131125fe38a84ed12fd4ab628c85cb07fe151a955cf3900fe0ad2936c167045d0bfe41182fe9f1f0134027831a9e730aec15a866f25ed2ade2e58f8e8a0749b4281499393262adc07a80f91e714a2e0c8938091db1e8443a46ed8ba60ecc37646a58f221a943df41a591da157a09dc3b302760692551c3a707b12a7e54f8aa3005949761168a44829348c40a48314a4630c543238318a417050438e45a3924622d424f85a30a6948261d78ea8a3e71744378883ea2d70f0c1ec4ad1878a48744798ad1067945a68a18ca69f03124c7c050778d061d52838c0f71e8d400e33887f09feb19cc3f84edd85be4d5a43cc879012d3b5e0f890c69d8f3b5c76381f11db91b8639586e09fc3169c2a44fd18b6e16b42a44fa7833e35ba463c663118d3e8e2708f6d81ce0402794c23d058209fa771c679045935fe6bf908922d23b9a6bfcd7f03da07cc8384ec38bc63b0a76cc07100ea0ad2764c15125153af607a8ee084f70ec4189827b02f9360677590cd03ca423a6bfcec903ce3b52135c3b1035209aa6b4c6110c2e1ce26aec66f0e7535160b0857a99ff179c438936a99e70ec48b54cc5887a3c1265cc2df069932be23d8508959b32647754ac982c2089a55bcebd1e5203ec7cf4a5d9b1638940fa8e2e93273af475d80f71dc5231e3328862847708ec76f48c192de1b6a3e1ce531d4207d46d045238a463d1a3abc69d1fc2199442e471d810e05ba387c3c922191bbe3918d6e8d0f0c0c1d1468182c20d4229fd0df1dbe07bc83f400f801e2f921c5c2bb056a19bc199c07525ed0b6e79d8ee501ea3e82148c07513250a3e377940684d7035413e42498b9e50fa0ebd363215e075c03f857a84773b4c0f38f2083330ea441640fd8fd6218a007c00f03320d641b880fd07b5066612481990d0e003c1e1884104760f641d38a5b14ba0f6c09983b50baa05f440f826b0eae1eec3d987b905be0f2c1b683150a7e30d4027824324720544973423b91fe2374124819902661a1c1da85d502fa02f440f828f05be0f2c11d8b90851f003c07ec8fd243a0f0c5e987d501fa2122135c133076a17540be906d26fe4e1441f8397073a013c43786f10ee61d6483482ba849306640998687076a17540be80bd103e003c1e1884104d60d641ba837105920f6c1e888fd11fe2adc46e8b9107160b541bd825d07461ae4059883f04921ecc30687f103b22ea45e98b770372)))) (q (q (ReplayFast.packedGroup 6 0x175409a817d017a2f945c88bbf06d20f6c47f890311ba22b4a2d948104660e8c103c11102dd019609a87408017003c03282c1043e02bc0058065079e217c2f3885d05460b041448be517222efc1b491ad159652645e98781184a1f646568d7a80cb01943b082cf284603c465540658ec2002c0788fbd1fbe20147e9400b801e0194103800a843f2f945c88bbf06e61e046128cad184d081e057821f0442081c1b981d5051205a41878ce1281244f42d7879726d61cdc3fa430fa21e3c9c902901923fe08e63fb90290991075666e8cfa80cb003c00582c105121f2c0ea8be51722325c5df8369197a2f4c3c083d511fa2404479888b1296050403282390cf2088c4088ce1026a05ba11cc2d706d21f2c64b83d511fa23cc19781b71c9e394419e8239030a078418791a10f16195461281c1195a19f44678acf268932f60578be5177e0da416082890fc6071c565c30f042e51a48d5909d19c20bdc09a9008861f2b2c116905b194e35bc8d5910f1e4e48148e586ef0caa33d20eac0af03aa33247de854119fe0c3c61390ef23561ea45df41d5815e1f8c0e38d250582085c11194691ae2359467081351aea1bbc0ea9415197a143c699854123dd35d67de8541234d35c605782890e164dac2d78d71227a33826b8d1ab221e3c9c85e86ef0cb600d47bc843709fe143c8f84d2585822b2c116905b194e34946b28d6fa50633826b2cfdd0a82483a692c289015e1c2c9b585af0b4e349467081350a9d34968d5910f1e4e48148e586ef0cb633d601b86831ef1329e32387c09597029c2878d3323c6463c18bc80d23d1002e0f08ca706e6081c1098221043e0dd416781692846092c057884119ea33ec005830f184e2b2c1c687a915960c5c209854c99f71e443e086031f0533d666e800b281233865658d7719c12b2e3d48aca8017443c79391ff203242f490280350016132266ec70921d6336e2e793aa994f003c3b080af01e23ef466487e3194e085ca348f851fba0bcc5df4ca7859e03c46538fbd19923f5405787e91f7a1cf430290ef10123f72653c0af1f7a33243f186ef076e20847ed8cbd086e029c7608ca70416085ca348f971f0a3f7432d803505e650a47bc4ca79faa329c3a392c304ca3f62660c173258532f62878cbc83ab075448e850d0e0a47b265ecd331f9d329e1168fd504de09c43a38ca68e830edc2ea8741259132ae48e850d1f9d0d1e2e7854882230d1c0884ca79e4a3d6c07a8fd88a47148c7de4c9583c2433464a912302da36047758a8b03da457a64ac1e103c607ac8478a8b22bd32260b68d7e98ef004c00880ec95a33d849f04a8b8c7a1d5a4bfcfe9200a079c7f149778ec2143448e8fb29147064c840484784525244113482b8bce4daa088c1110bc51bbe3778d228bc71e6417442ed8bc6039c17647d1832631520dcc1b906ca3b347fd425985e2022a0dfc14d28e102be0578c2882070edc95d40af801e2efc12c81bf076e02bc40f8dc30baa4e14964879f0d721f445f283c3074a0f6447f890311de22b44468c2510562f4c16b810290570f0c1d283d91206223445688ff11de08f435c83b707960e8c16a8103874a2ddc5ff836709f21d5417d82fd022e07cc08147d1984a2ddc5f283c3074a0f64481888d11462a2c65e40af84b230943e88be480770e9411e83b701b24aeca11811702ce04d467a82d706b625fc17c8e4f1e8e3be40c8833d015e03d401d8fbd03ca0a8429f47d1874a485c3e88d7107860e9481147d187860e941ec88ff243e485c1db92bb026a211c6b8438d8b9e0edc06a92f285df24748c74259801e25dc12c8c95074e51b212cc1bf12ee0b4c1e1800f074a0f6447e921d04b20bbc90b83bb0fa2423c63b819322d10bbe14b908f114a4e1214bcc87032632aa12cc3a507860f6447f921f11fa4874169881b001e2b448b48e3904b232240c9908f26760a5c452884304a245b480082ef0719096690f8e390d964cec41582f704b2400412681711e7d2b46169800f190e32ac6be819325ea489c8478d75114a4cdc3e4905b108635ba4bbc00f12ee333a565c7a719b925de0df800f18aa0b4c6918c9f03264cec35c86cb259234923e8c8a5266e20e23d2c50d01151d0613a817c837f30a40f08be5001e06fc1b48bbe8ddf0da466f46d1874a52a494542d9874a0bf20dfcc2517ca1e940df40bf846e02fc12e41bf97ca06fc16c83db276e23fc90f94230e82309a16cc3c307b623f490e82d92286003c66d82d907860f6c47e921d228635c41e183db11fa48748a188ff243e0b04660947712910b661ed88fd243a0b0456841bf97ca003c1ed88fd243a06fc16c83c32286329c66d42d99c720f6c47f921f11de23f490e800f192e0f0c40d8cdf159635f46558949206a165c36086d105b2251c923884b19f61f44a4386ef038e25dc86641bf97ca0f6c47e921d001e0f0c0df914319b62f940df83db11fa4874653c3c3228635c46538cad8d9640d20dfc2cf07b623fc90f88fd243a003c66f8d7d1292165c4a38cfb06e606fa3a7c6550cb61d3a4bfc3b701b24aec13e811703220be20ead3af03aa32b2423d2271ac91eb61d283a719291e961e192c90d7225fc60541bf801e06fc89182c1192e2efc1e181c721be0f6c47e921d108e23fc90f91230582393c19082891036309c50c8b910d961e920dfc1c721be) (q (ReplayFast.packedGroup 6 0x2ce29d6c3a922023b3c4a78959243e22440cc87ff07ad3f3616f837120e914d67e68198891f163c3d385c91032144c2ec9307129a253c45a921f0a6a20b4414837f091e23e29d5c751273b22344a9536f8b264c2299dc5930be94cde2c9833912094c761e7885ca61b0da497953098bea1294a414265874a0da413252fd8dca0b3297ac36325e73fec79152eb8dee1edc41f52d58bb216242f852bb87923b3a14ac13905294aa62e7936ea51f0dcc9d6433580c60cd20dfc373037d4a2e1229424833f0f240cf52838c724f0a916c035011548a62ea93fca41f0eac98449378bc224da8ebc3ab263902661ef8098a34f170c94751a387964e72811c5dd204617c28c0c2270d4145ae77f844f1e3145a61d7882ca1ff17745be458d978e26a45f545878b0e163455f4e518252394286bc5dd0bb2308a863c645082d42ce2ee8af0a14319d430f50978a9615243de907b80a2104a6b8c4bd1ae13bbe0af8574848f091c35b4eed9dda10f4777507988ae444283bd177087e4602839d14f1dca07d488b503f9f1a3e5a81ac5dd1ee53e5e77f8f971e3140a6320847ea047468c4a6501b8bba491a804c5dd07863dca802c5f51ff712941ed4fe98046005406d462f85c618ba7f1c5d5107d3f7e6bf83091c5e362c7edc1ed1c113f661e188cc9fab0e7416f8f9a84930ecc1244059835201627e0c45723713ec6379944e9f1b3e348df843f23a53e9e7c68eff1f2f10f47834f8d8896115c8d84d0f8b8216fc6874f85a22e3b940f790869f070ea48b54f798c861c1a7adcf8f20d139462908e50968f17042df8b469e8f1e2c1ed4301876a207c2ea83a3060220fa65cc15519713cfe27e84f70b1e34a279dc5bf274934862e185bf1a413cbe1e188d09e4b42bc1164edb8b12163c6094a9d8b8216fc54e4ed5876a4e9c41f4ecf8bba4282766d087218a07947724ecb8ba212fa30ac6070c293b1e2e984be9d8321ac83285d50b753aae0c4818b045935ee0c48d7a8adb190c2b64e5185c24c32727c5c30b822d3271ccf330a920c4c2a34d7d916a14d26bdc18b044d35de8e691d908963c326bac3b11d5535c6320944a8f171e2c1b6836316d135be1e687e32931359603b8049015134ce857822a9a4b01244c743098612510268ac82105be4b52682c5d90be133fe67f8d151a0a079c0f98ec69a2b33fc0fa81eb1d8d341676581ed20e533fe67f8d0503c607bc7634d05a1ae079477a4cffa12e41ec0f48ed099fb33f467f81e703e63b6a67fcecf03da41e267ed0b31e32079487f4cfb8782234267accf5217e431c0fa8ed499eb33d477381eb1dc133d60f681e9223133760b6831a997b190c18d4cab9e5e3cda64cc5c30b82300a64ac5c30b82345261bc3b3249a3e341d14b3da45a0f6a567c58f0b262cf2565c28d186d2a2e30786030f7d25de93b937e920f1e7c46848f78b1e3062468c3a925fa0662467c689102d20767d583a9248509568a88f3b04aa421a3cbc3bf065d1e2e5b58365178d1d869af8b848eaf4314191903a8e9f0d8c5c147418cb623da377c3c110fe2a8c5ca455f8b26163c68244f1878a3fea1e9c5c30b8216fc6ab43618b1e2fea1aec3190f2248c48eb4339924e17d219bc5d90abd0c3e7da8ef301ea3d0a177c61b0c221fd2157c4f120ed09961e189072219087e30d86090f89043e1e18c28815f4e1495492c8807717347bd883a8017003c00580af00760f3c168903e807700ec1328c25061e00ec157821f06c100ee00582af043e0d7413283b7015e2084168823d0746043c01d942317ca2efc1d283db11fe487c80d8c26821f4e140878740807739445f28bbf074a0f6c3c088fd11fe23bc90f8c270076406a10fc2af04ca3094177821f22460c3ea11944285df0abc6128265043e02bc1db800b05a208f4187882107460bbc19c9423106a24743858be50d0a20741ed430f90420a8c961883485df002c05790df05de4274545868523410bbe1db800b03ca079c77c91a102ce1a8c23992bb05dd0abe0058b7684cb002c5bb826506ee0d7400582d32245099600582d3184a2ddc05782650d0a32548af834122ae45bc3ab8639053b1ff48b6426580160b4c5bb9123043f0dac1b68cce83ab05440e88352832b0d9c451411fa0ae05f2032c3a3066e0ad2017d33d0745002e007800b005e02bc08f83bb270a4b2431f819500ca3eb4a4780a71dd6309464c80f9288606f625b914c80cb208407883cf25d6019442e4195823e4e143cf802f1992002c3e58be50f022f4ca47947f014e1b4208fc02f001602bc81f83cf023e217c8b785e727f62f4a08fc1d522da523c6128ce1285e510a035c0090bc500be190800b03c2523c21b80a706e63bac891903f0512071c9e08227219a1a5c03081bd11aa0d5404b8001005e00cc79f900102661bbca2180d90369019615783a319fa529a005c00f00164e14964863f077602bc410806b00ca0f3c926885d053a0e8c3ca8a1b287501969c292c90c7e0eec0578821059e370c3a0826500ca05a43e2879507460f3466480f112ed01ae0059385259218fc35c879f03c21f2c3c887c50a4e01941678289043e0d641b98be50f022f4c1ed947f05ae23fc48183a511de223461293b911ea0f4c5c882d900d604243a781c1032a234408f421f815e208400583bb270a4b2431f87910f8a019416783cf0d72) (ReplayFast.packedGroup 6 0x117c26480011bca36bc096c26f0259142e45b93cc8383512c3a285fd038239c43a38e730cd6200c73b41c1a89619241f388250b7216cc2d681891fda19b44018eb10e8e001a086c06d043207846c68e0b0bf638f4a2581c11c7e199c336822f1c8a39244b0944b0cda39243338e450102015c1f381890a1625944b4895b06aa4ad46e48e4308be13246f0810d005a02c46fd450ba896199c72292b30e0107060e086551c8907062fd8e3d2896193410c8d8d1c16018403681e10cf2112c11789830a163904380896512d2256c7e18355038246341448dc900f241ac6d5803101f60252380d3cd1c8e17f43b98e528a17112c412881f0a164f3472382710eea1c02285c44b00c220844b2896912b60d540e082890a1639244cf8dc900f241ac6fdc0011b55260e3a285fd1c8e1d1c724866b28e239322fdc5fb1c7e195472282191b1a078419a8e428cab085c71245fb904a208c0c483e90bf6391431e94788bf7382c03682191b1a17ec726865f07d2078433c8457045e19543368e49294e44e44b0c7450e8e17f47234655904a208c0c4861f034e4ffa2fdc823104215cc33887ee80db08640f0839b073e0d3403682170bf636347058e451bf6018432a89611c9a381c9588e3d27a6208c41091390e8a17f44c18e1d1c8d529e03093d392d20d5444d52b18432363410b8e4503c2208c40f93b11c964ac40d08ca6a763201c72152b18b6606241f385ad104a16e43248fed1c7e4ec46f0803327a6390a703c457089638f471f86712895258610c85fb1b1a382c0308dfb00da085c72281e1256223541aa896125661fec72593b11c0e37829ffc823103e1fec6538e4a92c301b410b85fb1c8a078410c8d8d058e09c472389612567117c72149618c46382c6fd92b112b625943e5865512c21a2c65a8e1d8e8e39226fbc49b1f8917ee03685fb1bee38727c3c81f10423a843be88689c3b085c702c8051d1937de40185fa99f3386467bc7671c3d17f6412881f0bf932d6412882127fd32c62238d9494f3209440f87450e8e36642fec2710e0117ee0368217073e0e6c1a6821903c2208c41085fb0bfa400c6cf45fd87d220942dc85b30b5a06242fe8e151bee387402f86711fda512c3238e0d1c36226c7098cb1112917f603085fd0ce23a7c70292cf11aa0d5453c845f1d29226e22b889a8bfb01841f48825104620840c4944b0c3e191c2fe8cf7196a1fe267bc8091d6932d641185b3104216dc3f885788bfb17f472f8e9d006e025c44a8e8d196349e491745fd8bfa397c4ccc4551d1917f622f84571cb917ee0368217073e0e6c1a6821903c22664a25948f0bf6208c41085fd0fe2367a2feccb50bfa32c265ac82310421fc470245fd864632d42fe92cf1cdd32d6411882111a623548a283552566025c2a980370ff2399a658c82310421fc470e4999843217ec036821703c219344cc8e151b1237dc707844b196a32c44494cb58896000404b8da7006609bc6ee93b11012386a658cfc31362384a4ccc2190bf601b410b81e1133219ac74f8d9f1c0a39dc22592cf11aa0d5453cc001012e20246de80331d6a09bc9d88df2933301b410b839f07360d3433b85b30b6e15dc41087f2916f117c736455d9d1a112c6ca406d873e0e6c1a6821903c216cc2db8189045e18f47c38a790c9a1a3c33186670afe01b46cf8e4d1c3a381473b89991d2901b62fd839b073e0d347128e2907420e6c15b882100da37dc70c83270aba32c467c871719ed01b645b88d5123e01b46fc4cb199621f4c65a406d864a20842ae806d19f233dc40287151d21524673c8e69087e368253cc189073e0e6c1a68219045e18f47c388251046512c53c861e92c3382c6fd8e3f12c2393253cc3e9073e0e6c1a681e114f236347058dfb1c8638fca488e3c94f316cc2db83e90afe529c6fb8e0f1c2638742aa832714f1529e1f4948f0b6616dc2bf94a71c0a37fc8258dfca94f0fa4410832314f629e43e98d9f1cee399c74a9491806e4f4aa47d48f1b2a39b421f8e5ca91f523c6c784491ca9523e21d84551b213e1e41288230b6620843328f870ff1521e72184471c7d520e72988031d715206400880d1c9951fea3f843d088e3972a3fce6d08a63952a3ac825104251d2a3bce1100de39aaa3ac66d0e8551c640188011c85086610c8215043a38bca36ce25101a38b2a32c74b1c5219b4719544b904a208c0c483e70c92187aa21c62b0a5a124c1fb54418ca61954707542f9cde397c21f8d969f03189c3128e648a073e042498502840701d40248203015114a627a86c9234d108e2118b610daa2d2a211c6cd0d962d32181c3030a5101b6036855d084550a618587c88d7b195435e53ad8786170c9d654258b1e16fc88053fb8e2e23324c2c3af0d96469a464c0370c5a0ff205cc109007e047445980b912b623244c2819c9e170c34a324f039e064fec78553fda7fa50948ea844523c55096224845b23a14ff678e8f1708823c2a29fc53f03d2078c76953fba36e11548ea4f039e063c7421f91c49e0710ec2248f02946328cc51a835b14614f0e0f190cca7730c844ad90d0a56f09bc799518384de4a5a8bdc47322f540be330902ea2f7088c95b50f3a30610ec8bd4cdfa0ce0c8c8824297852e337a874d0f3087643a29dbd3b7168213bc5a553b789fa13dc69553af8b96151a59cc4fb0a02))) (q (ReplayFast.packedGroup 6 0x4fa4039800d0b7216b425f8777292122de03685b90b5a22dc79984c10eda131a45bc3a10b720e542d686f5098a1dec141455d916e01cc0068d971cde11242ae48b780e6003446a844b116d23566588d9080e70034036804900e6429c01c88d528fe39ba46ac00d00da01cc01c8049214e235421e8eb891ab51fc72f4073801a10dc039899911aa293653c90ac933301cc469c8d31c56110471648d3801a38a2039c00d11a601cc73790a91c5101ce5268073001a37f403a8e0f00da0e6c1cf899906b207ac191834d16d1234e526839b00e601d4036839f11a6111c4cc8359069a384c6ff832303d62da24ccc00d086e16b42db947f290e042c64993d891a72934038807300ea016c03690a12152385470092b1051226643308323038a234c8a281671d1a4b846f552b1a5621da416852b19c2a37449f28e9aa15310dc3bd850ea14329341cd807100ea0e8415a90a11c5e198c7198dc727ca3822850ca4d0042209441181892896187c31e8e5f1d7310ec7464a4d80da012421b80a891ab23545268e6d087239fa526c44d087639aa46ace551cae110472e400d886e01b446a8d65001926660b68e4491ab266410c843711aa397c8568d9f149a29e26cfc2191c5d29e603685b90b5a4fb495b84c4949b235410c89991cbe19240368f33086e0e841ca93f3131a3e1c14148d59332117c72e88d50ff651c44b6c0791d2523562d983e9031216b441285b90c921b6e7f68e948cff200c3fd8e3d00f23992109c6a90e8e1b6a006c2191b2e19fc10c8d9711aa084c4cc8d8f289616cc1f481890b5a20942dc86491fda367c7038d89086e193403682191b2e208453c896d12b61a2400681c30faa2932109c1891332363c3248e071b12060ca25866d1b3616cc1f485ad104a16e47f68d9f0c9a01b421b8f3300ae08646cb83a1072a084c6c993f3131a29e41418d9912de1aa44a1878d1b3a10c44018d8c9bf736649f68d8a94f3512c3368d9b215a12340368f330496192410c8d9707420e549f9898d0506366453c895c9333266422b843708a636540368d64933301b410c89991b2e10dc6b24219831218f46fd42058ed21ce2100c7651cf101b610c8eb900da08040ff82050312381c3238e2f209f38944048e34a007209441087450e8e1ce47194eb980da07fc7144e1d806e3e52703c82510460fa48504ce79c96203474946258e721d946d0421980da07fc10c8d8b00da07fc1028e2f00da1894a25867319ce20344018e949c0b1d2c7194ce780da08040ff8e248c4b339c03681ff1c0a38d403181e11046207c323889b112a49e43df85270c49381603681ff1c4d339e03681ff1c4e07840368201066a338a653c8231042329a671c8091c85329e33987ee933f208c4109002923f10f406248d59b26084e22c8d948383512c10981c090ef39944038e5c8c4b189c22b93268bf339d44038e6c843739d43fd8e768427189471a41c19c561174a32868a821b070471a40799046207c086406d80f201b410982179046207c0e0810d1c6907064038e2c825b224c7e18877205d04361868ca680f301b410d82131c5d01b610b81c1021a01b441288231042062403c812d07d2187c3238e9d0bf215cc3f745f98ffe3a7a096c217038201e4a258e1504320784737942f123e02c641188210fde1fc42a983211c3901e670381c1042e38540308219045e01b40f088210c9a1844301891f0ce219ac7378e9b025a1fcc19081c311aa0d5403c8db50002112474640799d3639bc10c81e100f237444cf8437088a50bc4c68e8080f3013c0c4807901620024016412d8aa63a3422485f9133e00dc01880331ba2397c6da8deb00f204b248fc1c1042e04347028e9e90d3207c41088691d41085e703810d0b660e6c1cf85b70312085c31e8dfb123e1a3c3328691069e413c2ba882114f6338c6758ce70fa63ae2671c82106c6342c3ea8eb89997331c671835f1995413e0c4863d1bf638a42248e4d9d2e29ee40f882110cd247e0c4863d1bf6085c703810d00da086441288232896187c48f8e55006e523c0f08823104239347078e77265a23541aa8886923f247c21f904f1c6e0e7c1cd834f03c2208453d88051c2529ee1928a7b0fa63872827c823104239363f781550fe13876854902e923f078441188211c1a198448f8e670fde1fc42a98321291e434496d93c8923f38340f0932d11aa247c8278e5c9c0f070410c8d97042e362a6fdc82510460fa4a3c4983891a17f6027826f20d10c4e3ba85fc838307040868823103e20344048e930c8e1efc65383131fa1195641285b90b6616b47338e550a8b0fa47f64421a6724c9a0e0c10d03821954210880d10123a4a210c4210a8a260a210c421101a384a210c44b00c6512c32681e1104220344018de91d2a00cc04b889312b63f0c8688421064221da4c1c64912c3208c40f87be8e0300c40198da48cab043410c85fb901a36520e0c64907ce086408688250b7216cc2d68189038236447f688031b3d070610c8679045e07042fd8e710bfa1dcc73c45fb8382043410c8679045e19241f388250b7216cc2d681891fda142c2fe87732905142e4018006838304340e085b30c9206241f385ad104a16e47f6880329023a520e0c1e1021a086433c822f0382512c0368e0f100639dc3358e730a1625944b4895b06aa4ad46e680791cda) (q (ReplayFast.packedGroup 6 0x12fc1f0800d00da2094411881f104206240588041136218b43ed863d12c2124c62b8c71147a28e46398fc50c3e242c32686630cca1a3463787490d763ac43e6887492c31f6c31e89b10162045c0ae84bf001a01b40c48a411fa22582520c117104a208c2d6881f0b6e153c7438c5d0a6631fc6428a410d92187c3468c828fb726c40588041022e057425f800d00da16b440f85b70fb6191c2a78c3f0ca6311c7438533190a31a43649220988f3e549318c46987f3a0474e84930a6631a23edc9b10c5a02c4020815d097e0f84006806d104a208c40f88210312316c61f8e81092631c451e8a3918e63f1463786bb0c3e242c3a4864d12b63a6c43a902b0cd6385474f87db21a130fe62d89b102ba12fc0368c3f09261d346374c3f8ca626c431680b10082057425f83e1001a01b44128823103e20840c48cd30e5230fc6d8874709361fe47428c71147a28e4639890b0d76187c43a866b0f9a3a22669c15d1c55316e4d8862d016201040ae800d0e8a316c329868b2442259c29792791f2a39fa62dc745136218b4058804102ba12fc20c800d00da3a04750849318ae3f1423c890f009225bc0d8824b12ba3a6c3b38e2e987f18b4329868b12ce49e47ca87f91b6126c603980b1022e3f440ae8419001a01b44d8867908ea316c29785331d2526c605881171fa2057425f8419001a01b46698c3f0a66316c5208475136201b44128823103e06249f486431b6a187c34686fe99a7045c1ca85ad252131ae63987d318d507164108e992546001a058c06d0b5a16dc05882a50a8e0712623c6530e9a44e261fc06d1d4a4fa46dd41c580da02c4029815d097e106400681c5187e311c6d88cd308f2315c24d8e83268638aa669c06d054a3a1c40f8cd31d06126c63f4cd38c7a0cd6412881f066a1bfa63fcc710f4e31a2623c06d02ba4fa47418c471c55317662d852d1cfd311e0ae84bf08320034036881f0e5209bc31e847918c6315c36a8c30987f0714058816b02ba01b41528e871c82202c73f47f9807a37da19ac76b1d1507160588335092612543fc81c494871dac6df49b18c7a01b449bc9371b6d1fe6029806d0c7a1fe49f489378e5238c23fcc06d1b6e4d0c6d441c5892a124c03682a5038a1fe46d58dbb101236d23fcc06d054a4fa47238e9910123a922abc15d083211d20e2c06d054a057420c800d103e0fec1858643038a3a9219ac0b102ba12fc036833518d10d0e2658c66866b01b40ae84bf103e31c42e3882118e628f40068c570832209441185b307360e7c2db818908ea18f4208861f0cd219941a78575188e1e9c63583c7126d02c60ae84bf083200340368de7066a315c7e880b118d237a423b852d192637c219ac06d092612546f693e91b4902c66f48de102ba1064006806d072a207c1cf81891fa202c4323863d246237c40e2c475187902c605888051be502c60e28419104a208c2d985b7066a15dc0af8ddd016220346f540b18cca02c219aca4318ba187c3328474838b208c41085530aae376c0af8ddd038a430419087f9101a19946f541c59bce208c41084cb1bde19ac3f7415d80e6057443b8dff0b6e16b42a3815d038a0d0c20c800d00da0cd461f8c7f18b611ec0b588070ca637c4484890b1f8626c40b28e0298ff14b42978d9d02d637c261fd14502b923564038d7882bb07146ff83430832003403685b30b5a16dc72f80730a8e3a742968c5b08f635cc46a815d0aee38042ab8c7e91ab391474e8395073e37ac18c82f5187d07161a18f891cbe37fc20c88d508f600342d6881f0b6e01cc2a38e9d1a7a202c29687fd19a6391474f830b038a37aa7c4c8d51bfe106441185b3104216dc403880100e6367475a81ed1f12386a854c647054a3e061868fd10f8d235646a80738c8e01ca46acdff068616b42db854711aa397c74e8d73101639126b9c52d0c62106400685b3103e16dc0b58deb25a2244493f81650aee38042ab92f10f5235ca46acdff001a194c7c088d51cca42a44d88e0302ca451646a8d791bfd42a6006891924f24b44726cdf102d635e64068e4a91ab201c6ff471f8ed235722a1cfc312b620944118821146e319430f86730cd6383473190390e46150a330c06d0b7216cc2d685b7062623520e2ce5f0c62428470a806f0cc2060c1f085ad103e20842db81170a6603142a7890b12b63f0c726902f207219ac2a98e9b0fe60c840e287230e3e23b46bc50a19046208475cc67306821fc26fac91924f237d2726c82310421fbc3f88553068240bc70a4da19b421a2a61ecc6318b61ebc61e4e1f82d637a26ffce4d1c5a1df474b48d59d1e1ca446a496d8ff625b2626ce150f960e6c1cf8e45069e07a41928c4c9abb209441082a31ab936866d081ed1c3d37d675b8e69123e37d21fdc05307f537f63fd80731d2536ce72381f51b31157674c83131c5d0d0e31e855d068601cc71687fd1c6932c66ef82a51c690d0e31e80730aba01b441288230b6620840c48e370cca1fc43f7861f0d3a4eec3bb83431c5a38d44059122933307a4996455d91a6157246ac49b1b6515763bd850c80e701b4411881f054a3f443df400d886e0034039855d215a523a155c6630555234e25f806d0b7216b41899183098d12fe03685b90b5a13049f484be8abb157421b806d0d4622dc94b826f11aa407c46948d58aba01b421b86a3116e) (ReplayFast.packedGroup 6 0x24c0ae8e8301823a1435483430c5a18f425f800d00da208400c930b04960fe43948db109361fe45578a99121e1c5446043f98126334a060c09302ba03043af8e8a8183209433188210e71024e41288210126030433187390ec61d7c71d40c181260d0c1fc8493092a0304036854327d21d646df45438a860d0c1fc84931c61150e049834307f2124c24a80c10162057425f800d00da209441087070ece24c474c8db71c2e09bc39485fd03d61f243238dd31c8e0c2c6fa85568183057425f806d1042246c74c8db70182495439440c18182150a1fcc0930686057425f83f90d7638bc48d8e9910421d2c154873e8e97357470a862d001a01b44108dd124aa463439489191b6a49e43fc46bb87f2057425f8419001a1f7404983f90e9635740ae84bf123602c420c800d00da1d3470b81ed1b321aec3ed8dd28e97057425f83f91236024c20c800d00da0e841ca88210a86030405e82830e960124972474b9c6211e43a68d2a8a8720941d0839b10421ce439f866f05690fe6049815d097e003403683f90a864fa43838db50e9603046d1454381261f7c3b38e2f01261f7c3b383f90686057425f800d00da207c31380c11b8e13342ab8d4f123249e49fb83f700821e9c65840c180da03046d48e09009e02c40ae841900da07b42a18d8a8fbf0fe404980b102ba12fc20c800d00da2094410878912623a843a587df0bfa369c0f686bb1b051f7e6e081ed03d636140b68dc88e9710643ed43f98e8a024c1a180b102ba1d2c3ef87891d422084412809312620d0c1fc905d24f2259c4534931854619bc3a148a78686189c329815d083200340368dd90d7636823efc74507f2003403688230ece38c47178dc70c5a1fe4060890b1c123f0c0f681eb205e362c71285531926229c4d0474b81261d640ae84bf0e0e38ea1fcc069099a03dc498409382ba12fc1fc80931d461c1c719409381260fe40ae8343016212fc006862d09261d2c6cd80371f8a242c7e187df1c661de475947df9b3610644108e9b08f2194c0fa81ed1a5e4f247248e190fa64284758474b8686124c35c809307f210640ae84bf001a16e42d985ad0b6e1f7c3a5926f0fb713343ed474b8e963a6a3efc745001a01b441283a110460e540c4863d0bca1afc2668dd5262e0a0c1618f2b0d1a3492049c3f902ba0d0c25f87df1d3638cc31e891b1d46124c316800d00da1ca46dc803d0ff2242c48789151f864a1444e89610126366a4b0c06d0c7a1ca46dc85b90b6616b42db85e50496258493780f7015a03224b0c06d0c7a00348588e1900de3a4496c91fd1d611f7e1a183f902ba12fc48d8ea30926106400686790e9a1f7623a8d2a8e9719e40ae841900da1aea1fcc15d068612fc26583f90fba1f7c48d8e990e9635340ae84bf0686132c3ee87df123601b424a8db71c6209bc169491b904a207ca5047dd82ba12fc1a183f90fba0d0c03693e902ba12fc383891b126f12546d4491b8996057425f8419001a1f6a3eec15d097e0d0c1fc881f104221ac3bf47db88ea349a318c6471d4a201c74743f98996209441181890c7a0fe430f8a990926125431887db1d5a1de4718463180da209440f86ff126d0fe631e84cb001a01b44128823103e19a43ee86ff0fbe385c81c89191c6249e43948db7007a12541fc8fc50a4e18c43df8ea48fbf124c3a48d4c8fbb18f4006806d104a208c0c487450d7e124c24a89370fb701b49f48a428687057425f8825103e0d0c72f863d0fb6398437f876b1cd11f6e1a18e5f02ba395c41288210fb61d143a493cb1cc51f6e0ae8e570fba398c26587da8fbb1ae41a18e5f0c7a057472b84bf00da20941d08823072a0624331861f003206c43ee8dad0506125c3b18aa88fbb01b41a18e5f0c7a25823edc3431cbe18f40ae8e57097e00340368825104606244d886bf9a9a349c54c868d0c3d0d0e0ae8e57016212fc006806d06861afc6e58557123624d471387071cc21d3433f8e670a0a36b439486471cca202471e87db2142363c0f68e0c8a0b125c07b85048e0f209440f864304e21c1a3edcc9310ed1afe71386790162057420c86bf1c7a07d40f58d8f1c1a012423a898a8d7f19e4058815d083201b435d8d8f03da383403d89790cfe399a35dc0490a8701c49f3434382ba395c058806d099613347318dcb018238340f581ed1c7a05b46c740b18162150c6f1834302e236b22abc069099a479a1a1c0b10aae397c03685431bc6014c0ae8e57097e389c9a18e61092e1d346378e690ece0d0c73145578162057425f800d00da209440f81890c7a1aec51c8e610fb61bfa2a1c15d016212fc412881f0a863984321870704e2389a2a1c11702ba02c472b84bf001a01b44128823103e20840c486b90d76397c32986230e9a1a2c4b28557146e318c62b8c610daa125c6188dad04de1e0c3ee85432056399c35f8e0c8fbb003403685ad103e16dc32381ab0a9e30f473245578d76155a35fcfc312b60f840c190d1205e1f743ef8875191e1afc63946bb8162057425f800d00da2094411881f031218f451c87db0d76399c332861f149228f43648a469473395c4128823146e187c3318e630996316235dc06d02ba02c431e8e57097e106435d89b1892e36b44b0c7291c4d1f6e72b882510461a34734861f0ebe398c2658a3e8d771f2c2d988210b6e15d463540b182ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3440f8e93041a0fdc54d8d5711da242a106c5331bd205ac67142018162012403c87490e161ae426d84bf00da0e6c41081891c0e06c4100826f1c4e1e0c92c84931ac632fc3918d4c8403024c0c482010cfe1952100c04900da06c412585b307d206242d688250b723fb431180790926084c4b8915520ba36f44008dfc8163012403c87490d5200340368e5f0c5a124c71780b103621ca412585571b6902c63238e9d00f2397c249862d07be1aa426d84bf001a16b42db8e8d0a8e14b4a218a9b121602c443a865b0cae202c70a8e9f041a3912058c52d103e1e846ab4079812602c403c8201055639bc1fc8d96855701b431e82191b2211cc1558217840639ca100c07901620c4c049800d00da080472a8e6f07be18b431e8217082205746f28e75018a242c1a18e790eee1a721a1c64d0cc619943348e731cee383c354878d030621d210bc0931c7e39b410b8665100a39da10bc0931c7e18f418988251046062430f82171c5218f40498e5500da234c3948a3d093636ba10bc06d0312208c412863d0c3e024c72a81e91c52383c46990b10e5237346d7849b01ea271a102c77d14f50806100807904323e1c0584201843238bc03cc0b1012601e41008e551cc632d43b28e68840301e405882010126085c1028e3f101a39b2102c8251042081210bc8251042085c102c3f91b3619b4312420180f219e40588093001a021c1028e730686150c0ae8e750b5a16dc736847b0a8e14b41008d3a8a87024c73980870cf200340368e3f03ea11ec1008c60868700dc049800d104a20843a28e290e3e383ca2082171c7e200c73b866b11321cea10bc09302ba17e2102c07901620c4c311821702ba081419fceaf100e3a4210dc1ed0435081641288210cda1d0c39c820505121d1419f8fdb001a382410dc0610d79085e03c80b1042e086c102c825104219b4102421b9c922034748421787d201e405888251046062410b864d0c3e191c82742178cf2021c52e83130c46003410b927912ce1a2c8018671085d085e1f48825104606247198e2d0cda48bc30f86471c6901e605883130c4619e400687470c9e150c10d8079042e389c6c58e2514ba00dc2fd868b24f225a41aa8e2d100e242444383431c69085e05880790436150c32783130e8e085c2fd92790cea0c4c3118093001a062435d81f50d1625944b4895b06aa198473286471c0e19544cc8e0c8cc3188c00680370ff24fdc3608e930c8e1982360c00d006e4fdc24681f51212221c44d805d068636ec2fe8dd6868701b40c48647054a0d0a35dc06d1c7a390c7258909054a378233ac0b10626086c03c8543042e17ec93c88091c7a48bc72145fb8c9e1d1c311800d0312259c34593cd03ea382c70386470abb4ec472542178bf6363203cc21b0a860c4c3a38623001a01b42ae896712ca49e44ad821702ba0cfc03c8d8f1b3a1fe40628d830cea361a03cc15d24f20c4c311800d00da01e495a8e0d1c361fe40628da71bba19d6137942880f30c4c38592790cea193c3548623001a1aec0c181ed00c2070c19080788d7738346e087f900fa41ac6d346758c4600341d0839b05120afc3fb8e0d0ff200dc6d3898327ed05760368823103e42a203cd2790626188c006815d00f2267c7338eb507be23243d193448ca74f34704455d80f20c4c006815d0aba201c74a90a11c264f346ca455d9b3a3ad49e690a11c35086e2a183130e8e188c049800d1caa38a46c8855d0ca649e44b393cd1c1e428403c821a8ca7003403687f91b5e09bc78587c91cea0c2c0628de48abb193c3a38623001a01b41ca839f1c7e07d489c896724f21fe46d7826f1ab61f222a1c09307f239b42a1880d1c7d150e0498c93100e39d2101c0490e16003403683a10736080c4c78e0f1b9a0afc1468b9e87f301b41fc433f80da16cc2db86750aa2020c19f834127b90d0e7038ddc8627024c1a18e71062638a2234d3cb1ce50d0e10c855d06860c4c747880700e63a921fcc4691ac90d0e1f488250b7216cc2d681891c62190c7f683359c6e51c40aec80112d902c60498e6b04323a0405880931cd6086474083e900da20942dc88230b6616b440f81890c8e0a947f68f811d12200c72040c1904a207c7bc40b19d0e201c73f409380da057425f80b10686024c0608e81066a3a1c2a183f90ca636c402787c903621aec1858de7123e242c7e18e2b001a20842fe8dcf21ee3a1492a87671d151aee036804f03621f241ca839f026648c2329c15d097e02c41a1809301823a0419a8e870a860fe4741865307c2003403686bb10860c2c4048e408d77189c3fc915509363a1c2d6881f0b6e379c2a7853319462a6c6ab86c10f4225122a1c7071c550fe6125834302ba024c0608e810c4e003474183f91d0a1aa43a385431b62126c2abc84f0ff1150e049815d0a850fe6049815d07f2150c6d843f9812605740608e81016220941d08395104202f414189311c2207b40f58d9302da390219ac627001a01b441288210c8e38ac38387291d0636c424d87f9121e25bc1fc824b04263a144988e1103da07ac19a43f98c8e01b40d89301009239040fa8d92866b364c6498e408183057404984bf0c7a0cd431e80930686057420c800d00da209441181891d06030430f86650cd23a24a3b83f91b624a5c2a1c26f1c550fe631687f912163f0c96c8e7e8183) (q (ReplayFast.packedGroup 6 0x32603680491e660e8404384db08fa509c8564093810e1ae426d80492896024c07b8d9f021a057423e80c882bb16cc2db86630cca15d47198e2d1c5238dc26585551ad504363a48e2f0cc638ca07bc08709b60124a258a4d14f209b406080f70e92043423e866d00e5043633186651d623a444028e4881ef012426d8a7904da030403692b7149a024ca25864907ce062407b82190cc601c207bc087104a16e42d985ad08fa381c7f68c4d1d3d024e04386b909b619e43a6809301930124324800d00da16e42d685b7215a042c5268c61098a297478580c587f622fa049c74d0cf2021c26d804900da00e4324818908fa381c04992b700f2321c63c84eb15fd024e02485ad0b72021c26d86790e9a1ae40368f3307420e5440f8821098a0a0c13680c110ce1f0c04940c18092192402b806d0b5a16dc9ed40b187f6152a056c74d1d41024e63784971b7d01e604383a107363f7c52e40738e9a1d2474d40719042207c4338dbf00e2125c6a640719d66132c73c404980e201cc10c8049010e01e426d847f258101ce0498e2700f201cc006804900e208640498e2f0e9a387493c89670ca5024e039807104320124043807909b612fc00681890126397c70a80370c5a124c0c180611f8a242c48a889d015a02540f48e4502ba3a740628e9b0182196c05840c587d2209441188210cda187c92a87671d4103066e88e1507420e6c74d82bf051a133c65d40b19cbe18b41ef84db00fa02c474d86a910ea1e3474f86710bfd02c61549474815b01c410c804900f2136c25f80f901f637442fe8db4812701cc024807909b612fc006806d104a20843a68623012638340f693cd04362594144895b015a125c6d687290bfa180c6e592b50e86398a056c07104320124043807909b612fc006806d0419024e03c80730e9a01240068e1d24f2259c9e6809303ea382c0ae8e1b100e384a049c00d009201cc03c874d1c3a49e44b393cd0926136c25f806d18de44e43278cf880e701c410c83e9009201e426d84bf001a01b44128823031201cc0498e611d3200dc24a8db7009e02b4751866d0c3e191c75280b11c2e07b40308e310bfa09bc6e981ad01f2025444a9279018a20246f6830b1c8d02c60498071015a3a8c03680831f2238c2056c09300e2086474c8189015a385c3188e06815b024c03c80731cc212546db807104323a64024803709b612fc00681ed25be374c2fe8e30812701cc03c84db097e01b49f48707126e01e426d84bf018101ce024808700e2086403c84db08fe01c410c804900f2136c25f800d00da315c03987071d3207b49608e1680e701c410c8049031238bc71881ed0c86381c704407180f2136c25f809300e202c47384071812639540388e6f0c4e01e426d8049010e11e41ef84bf001a01b4412881f1042124c70e8d2d1502315c48581f503da38a471f8e0f02ba24c473a8e730d52193c47640718092024c72a8037010e01e426d84bf001a209441181890c7a01c4738862d09263f14487896f00e6092c0568e730cc6187c23b8a82815b1d244ae40738126395403c80711ce2124c0248037001a18b47e2890b12b618f41ef806d104a208c0c486b52616006430f86650cd20d0c73b8e0f1cea26641868e3e80e3024c10c807909b612fc48d876b1cf101260498049043238a40248093043236442f2824b1caa18f403c84db097e003403688251042062438387291ce236bc31684930ff2243c4b780710e8a1d242344071904a208c4ae8e730cc61d8c554861e809301e426d809300da01cc6c88e6f00920aac0648daf27ce024c0868e71009201c40568dcc81930aac024807909b612fc036826f28a64f9a056c07901263954249800d00da208401e905d01ee02b44879285126a0324109824b1ce606c492a87671cf10aae0498e288403133c6e6410d812601e426d84bf01631c1c7144073816201cc08640c18e0e389a039c3e900f2136c25f8823031201cc100880710023a9475a891b018219c4935420187d220942dc85b30b5a06247478e930c861fec36d410d816201e426d84bf1d321c1c71740b187d201e40068825104606240588201021a397c74d866d0c3e191c74e8e8d2886244493f816102ce05b47008deb1c8a0bd4978410d821a39740b6880d1c79043603b806d03120aac7038647021a3e4419f410d83120aac0868e0685570fa4412882303120aac719866d0c3e0436323810c85570aac748816d101a3922155c07909261d341f484db097e209441181890cda187c32382ab1c3616b42db85471c2614b467b8d5485570624411882507d219b430f864700f2136c25f806d0b5a207c2db82ab03d631c42a38c6918da1e9c2c78e9285570624411882507d219b430f864700f2136c25f85ad0b6e151c15583f71d2614cc1898e9687ef201c2978eb706271d9c6aa42ab8556201c72642ab9c3e390a100c0b107d2209441181891b2e366c33682010c3d083623f8c56816301e4006806d0d521d240588d971b1e188c32784931b1608346c1923320ba242c487896f126a1b5c1098d850556362415093508557363c1ef818303d621d46c687a102ba3672109c7490425083603687290403191c6ce88071b2902c605882010c8e083443b4213899e1412106c2010c8e02c4106816d11a908362db85ad0a8e01e424983df0c9e188c35484db097e) (ReplayFast.packedGroup 6 0x32606483e907ce07020e2c457198907060e08efb08823bf20e0c44d08763c12064c4550191060e1b88cb882bb0b0c989412d89d62a62086c0a70d3903ee2c48abe81ef26f42758a0681930fa41f3845b089246ba062c28d14c5030619d890c8163180c3068702812303d404840958c521a2a049c5191fc2405a03cd0b50efa421a039c7bb1f9901c61d786cb0b8620ba036c9270be1018e0318c870d06317a031c6850d123502024c04307f900363388962800f001c0068e7f0092512c036803900e239041868e87100e1ff40314071900a2034031ce890cca3a02006c06d009200e43248f3307420e54038830d00c6003485693f1131a0a0c1028079116e1a8a006c04900e2018c0368039061a0a94a25800d08de11b42308093009211b40318073101a08147174093904237847228d8d1c7e52043398e0b099207b406440799ca601ce4068ea080c701b40248f3300e601b403882a51bd2012401c830d1c86512c326800d215a11bc23684611b2a3a34736803303ea018c04b835512d214343a2868b0c463a3c3b88e9680e70e841ca84b509660a0c1028e9680e301b40248f3300e219241fd85ad0b6e152c081826c80e30124038810b04da11b428388690aba2024673407180da012401c8395073e41d2003c049000e01cc038806d28da4fb4747880d1c8d001e03c80070092192403685ad0b6e324c05840798092192403c84db04da29e441283e7104640ac71980490c92001c2be84db04da29e407b807300921924003857d09b609b453c944b00f219cc41283e7104640ac2d985b70aea38140368f33021619e4a238d6b1c5238dc2aa8e2c80f3136c024826d14f21924003810b0afa01cc33c944b00da3ccc1d0839b00f2381415b8677288e024c7148e091c6638b40f584cb1c4a359c64983fb1c6a14c46ef4093903e20846468c7918761c8c748927d100e3aba03cc4db009209b453c8e2d00921924003857d289619ac26d826d14f201cc0068079192638a47128e09030638da03cc8071c6901ce0038071009201b403984711d324fb47174073800e080c03884db0092512c03680391e6642b40858a4d00e604e41ca85b3073e16dc18c8e2f0cca1a8c2ba86f5038a391c4028e8e80e7012408590ad000e01b432485b719260312003c071009201b4039800700f208646cf93ed1d3101e6024806d00f1001e036804900e601c400380799ce24fb471440078182136c0248093031201243248e071c120124a25806d007204340c486491c0e19e403c80fb0b660f9c2d688250b723fb4060830d00e601c426d864d001a0184003809506aa25a40e0410d80da01240388dfa81830304039810d1b3e38a2086c0c100e638a4024864907ce20942dc85b30b5a06247f68e25100638da060c07300e2012432483e700da20942dc85b30b5a06249f68e711c8e08647f6850b1d3101ce03884db0092512c036841900e6293495b93ed1b3236dc0608e47021a3a8c9468db303d23a643348e16821b198c23e40c18092136c049ca79018209b2039c41909b60124a25806d007219241f38825104616b42db80730cd240ac049847d0216043452e830d0161043603680491e66136c8569305001a04347028c60821b01c40368e991d364fa49468db48127106426d882500920f9c411864900e640aca25866900e201b4799800d1b32365c6cd8e050996024c37a847d2159024e23e8d3480e701c4024944b00da01cc6c58e311c5e4fa43318da925a638ca039c0731b1619e420c8049289619dc038806d00720034410806300f2024c06480fb012a00c408640fb80e201b407d810d9c624fa46d440c991264ee4096409380e201b470b8e1927d24a346d340738092512c3358334800f19e4024864900da00cc03993e9000e37b440183fb1c8d01ce024864900da00c438083fb021901c603880931b1601c41018e2900da012479986b907420e540388283262e01cc2668dc680e70124a2580730cd619bc038820302c216cc2db857f07360e7c1ab8e2d1c1238dc6fc8555065a33c2039c06d00923ccc35c83a1072a01c414180c909b601cc3c1815d262e02b4606415d84060574739420380da01242328d6482bb01c4024815d08ca38a20aec06d1aca080a064c06d009201c4049944b001a08643318d8b08e234945f68217015b13342658dd480e3024c26d804928961924006806d104a208c0c48a4d256e29e403884710432198c6c88d831b36125c3a484cb0d7d01c602484db14f209b403692b7041a0304064944b103e208443380ad00e219ac0ae420d80da012479982c30192136c53c826d149a512c1cd839f018211f410686730d021c42106c4db00922934064847d14f209b4060820d0b660e6c410839f0b6e05841a682138aee1fca106c04909b629e413680c10192512c33b876702b9060e0f5904a82bb520c75040c98092136c53c826d149a024c32483e7104a16e42d985ad03123fb42328d95018252046cb40938d72136c024944b00da19241f388250b7216cc1cd85ad10420e7c0c480870126032452692b714f21a34136847d0182381c7f6834f021a125c07d8b25168a2d3c57c8b2d06ca4da2086cdb51b7a200c6d540c989b60124a2580c9043219b43c140c98092512c00685b3104216dc06486630cca1a342ba810d1a6234dc3e98e36821b38cc07bc4cb1c51))) (q (ReplayFast.packedGroup 6 0x3b4a07bcfe501ee078c76b44cd91724c1a265ca2d141a177498344c9929216247ac447987d20f9c34c80a708f112fe06e939a89733c5c0f290fc840308044e584f7153108261e4872301ce3b0a100c4dd09d6271a096c3a1041102b609680ad1d0a13446e7412d80560fa473982011cd503de85f81e7223100ae50d83e707da4aa4096802b01ee1c2c54e84b8825b03dc09689c709ba272a096c0f709ee04b221ed18722e610f48be402b8056006451644b389b617ca07bc0f700560fac1f384b31d8e1d643ae914c896700ac07b850700561d943ad92c900321c2c25984bf01262a5225fc5c3097323341e189f68967024c548447388e612cc90387ff234112ce3fd8809235911ce8d592111006481220fc5db0bdd0cee9d585f48413001c13f40fba71a4e2a04bc58f0be900ae30b861100561ce2034c5dd145900ae0158853041a21c2015c6170c221cf450d882104120fa41f383ed0a1e14344d585e710ae0cec95480fb1fa647548e2920100d247dc9e2816d02c2059c053919b20ce4054015841e80d308241f491d500d20f9c8e280930c2e184430484730d3a078478e8037012e224c8ab90470546441207dc58f01f508260868d6901262a3450d8a8709d212cc30488210c2e0f9c91e89ab041a05e454186ff10e208248f644b39436024c2f38853151216248f1410d87d20f9c23b86110c120fa41f3810d08e911a61d4934088970ea47b7416b803205ac2748501139500ae308802b00420c8497b815919bd111e28691e2888b4edc27a8b388887112c77e4441812627ea1fcc5ef042b24944a9401987f2219496486f30776019c2ea8019004e036c0be813304290fe61fc88211356179c4fb8027004203b451380f714263ddc97983c1077e0db44f189ef13b21ccc9c443f994020fe42208a0686730f3c19c4441888227dc51385db09ba17cc4a7921f07ce0fb47d5819912921e7c50689e9027e153a220c5cf13ee289c2ed84dd0be6253c90f8fab141910fe25283d688770f041ec44118bce0fa41f6841088730d8c1ed441989ba17ca208c15527e90ff637892c887f72b241a643f98b86170455543f7a70a1dcc41f439b8f5648ea10fc3b91ecd08569c2821f026a085211fc23f20ee3bd21a3c8ff08290d0e09a8102867f0da41ed43398e660aea19ac6f328090c4e1dd817c855706c418d423f9dda112c22b9170844b21bc005421d875247e210dc3ad2486489a10ac3e707da17342a4420d903e175491e4209a37a126c7a741c18792408a0cec3c31d9d05ae4ea84eb157505964a7921f244d03be1b383da819313dc2f940c5917217b2049c19d018a024c22081c102ca03bc1f38437019208548934165818a024c22381c1033a0f9c0b283390efa44aa0b2c19d0eee0ce2049c3e703820fa41069171018a03240b2816b0412164c2c88092841b0f9c0e083e9041a46cc40680c4841b08340e080c90c2218241f483e722f64492106c1c1018a10dc308860901de1a6c1f381c107d210dc064819d018a03bc1069171004200643af91b501524a9c0f0816102ce4384829900b04121d02106c6110c1208320e0c0c5019210dc01080190876113410d81c10151086e10d819d018a114c21d843707d244dc3bb850e84370314226845308760674064843707d2085446591ce842b18443048912841b0894350419d819210dc0108019015203240b680c5033a083406280c907d20f9c10a91b702c2059c808852f0b26024a10ac1e107d20f9c21d8447238e05840b3821120aa40349e890e8841b0fa41f390f2841303142a983e707da0d1c10d419d818a154c06483e707da086c0b3834681270fa41f38ac301262b1a077c3e907ce03bc8d98459235d03be22384412375031606483e7066a0824062820d04460aaa062c335019203141128211044608240f09117218a03bc461895b21a205843ab40ef87ce0cd406480c5044644a410e9087008608548a8862d044a445c07781e10c12186c998823f033a3fdc8a982eb259204d43e340ef818a10dc30886090eee1a6a062c339018a03bc3be914e81df47dc062c209087a0f9c0648335067203bc7df8437003244a425c8769058a43948e184d1018903be19c802104120cd41f3802701de0b141898335004e008407782c5229d085610a83390eea1db48a7433b8042009c0764339886e143a10ac209086e0f9c21e91290eea143a104c3e901920cd410a90ed041244d210ac3e9019208540b6917e842b0fa410a90a3066a032489a822323a605840b39059201e4b3c9128f92842b0fa419a80c9042a44d219ac019004210dc05480c8862710f489442aba28210e4894420d841a46e421e91d8841b110c21c91be81930f9c1f4820d042e032415583e707d2083410b86090c2210dc34d430b86722692155c7771e05085e7c6844908be11548d9420d8192085c1858777041a0aaa185c3e707d23c0a17ac5e70b7508361f483e7041a080e21d84471e010326064820285570fa41f38f96842f0f9c1f484370c22182410b8fa70d363c6210bc6090c2210dc1f482170876114c34d8f088437161c5638583158508660ad8576842f10dc1f38eff0a1e0322106cefb040b114c784420387d20f9c1018eff1e0e10e4786420387d20f9c101844508a246c2101c3e907ce46e421f91cc838303241f483e7235e114c8e782232265) (q (ReplayFast.packedGroup 6 0x15662c7839e883f170c2f8428d851a430a1fdc3a5074e2942192c5dd109508de2808f76809308dc1ba8048853b097c262417b8b862342024c9db046e0d644f981e1064a058c0b4816d03160624115804907b6240444583a70cf2285c14e817b07f61ff42ac908d083e3ffa2acc6130c3a1fd43f8885128121afc383441f85ee27921fdc18b03121cfc81d8ff7210e431419682f714d505ee86490411ffa454c7748811065a15642c9817a853b419433c83590c16005c30e80250f3e1f043e28833102e0eec2c4817d01b60ca4507404980924e1414e94090e0e45b214ec6130c3a1fd48ab829d22dd0126309860b002e187401287c10f8a1afc1dd85d52592149c1de817d0d72105405e80db11fe019c25e88dd0d36096c21b8eeb208a012489843298c26187466d851907fe12ec35d85e70fe10c961b98236849b13ac20f423783c2184c305818b031e0624a448d7b108e058405389f3046e0fec1a987cb13b60f341de8aa311fa4874514901b142d08de0b08679031608dc4e089bf13860efc1b183a713a2164c86a9049065a0c9211bc23714aa294c1b18a5b0b2613f48c28777233508de0b0816713d60e9c309818b002e05fc30e8189004a0efc1b183231fe240cc20a8e211c46420485f8e250fea042401f832911fa0cf411a8237049a093c4408f372236444c0bc80db095e10b23a0c5d506250c9619283d68e7f20544ca8891286e27aa192d16310290c8e39f8323064a40ca191c32d064642fa39fd1210646410a39dc18b0312423c9e191228e53141c490471f8316062479a8ebb03ca3cc2383c70714e61eac562471183123e12383c7a90f4e29c2381c9a3134e237c448945b070a0f52380c19f2426267237fc3f123751b6e1ad83da8daf0f0c51446c183160624644433585860cd235fc81f0776493235ec613031618740c7834d06a60f343f746bb8c26007c952857a8d1721bc93d46818dbe1a0443085a70b6249ec1c986b68d030e3c1cc927b0b561ada33fc5ad106919de3f3827889bf137c7eb46758e66218a335c7bb261d198e27d8b4109d22cea27dc4fd09f6138c5a84661838e409232dcb5f0faa2ca2211c423160e2c2c3648b0c8aab080460842b58576155415a4655820605f42ea86fe8ca714042758c0c8c9b2b9426e8ae28c87080c77d409187d6024433184748c7b0b7c1b883188c6b1bf4a134631848a4bf2314c5d5024e05f229dc59107e2171429d46278bb20e7a312c4f70be9187e3f387e107d5186e1d493a0827b0eec2ea813d2725185e2ee85bf1112489a29cc5810a2617bc49c853884f3179c42d4061806a079403093df038509a6134827907450c9e332879907d50c8e193832321950c9682183252039184600589d08c1b029404f802c86f719ac93d86ad07d9012631a837b204e0122048c6ad0cda0faa018c05d006202421cfc5bf0be107661cf881f072a001c18a87c6818319bc15180c103b1126e313864f0e8e126c999460980a235c420b8645107d17fe35780b50915006600c8ed48bfb006461b403b803200ea2fcc0192875077600c81dc8247006409145b9803248da2d9c019280516b600c8f9c88130064204455580324f1a2a5c01924d5134600c9228899700649eb449780324ea224ac019277911e600c93a688830064828441180323dea1f6c0191ec90fae00c861e805b006401643e98d361a843bd822687cf017c084921906f50f7603b909286f700d4963437986b6505a109c5b3104216dc4cf82128663208c2d6881f0b6e1f0438486450a910bbe38490eb0a9102e60f180b8841b170c797420189d60f720b5c17d0a92152c0288645095a104a086c5011ee502b61ce83930629024e0c9825a80d335c4a51883e805734446af8cd904ca3562010c02100563d342498f488057125c24d91b88043476c7a88495238100664fb806912b2224401583bf13de0f044f18379070a253c46e8021104200642d383db06b20da44f482df02660ecc18a897d02fa06449a389dc80d301a450d802102d617d2015c9f7154627741db83d907b60e941ac836306da27a44f789d905be4d4a00cc0931436008400c802b041a21c417740938042179c2088069143600644fb83e907da024c2ba85770f9605044fd89ef021a0efc1b184db0bea25344ac88f311220cc41bd83d680d3286c1f385890b1e284c66d8a0c804f0e949844021888215542dc8479099617a45168a1b00d227dc0108ab30bfa484c2c14021804e00840768a1b07d60fb405689ab1d8208042688fce899715542dc8479143627dc516806907d20f9c1f684770bf2491c4d989b5124e22442fe92a90bfe13ac26545ff945a286ca1289ce8bfb27dc51f85fb86da0f6a2fcc3e90f9635122dcc555143627dc516806907d2136c28385fb0be6253490e901b0f9617e44fb8a1b0b7228b22aac555143616fc1f383ed255228322fdca1b07ce0fb49548a9c8bf315ec0aa8a2d0faa27ba2aaca1b13ee28b4034810d09b617cc4a6921d0aa916e680d8a2d0fa6284a2c3c3a51edd160e3e992468aff1404802457d8f96417a225c5c3089515764ab8fb110dd155e28085f489a300ac1f491d109a247ba056c02b015915561e18a0722862882177c86110b60f3417745478bba48322a1c5010a5b0f249fd40c98bba0322062c0c5127d142e11d81e503e6442a282c1f503e2) (ReplayFast.packedGroup 6 0x1fea00bc18d0316202400b8733079e0afc00f802501d9005e00b80298052288a00bc9f30c2220241448017031a007c012817f10420f3c2fe8825143a170c4f289db0d960da439d417f8dae28a41d483d9120a249c47e921d0b86186c468862b02fe1774804884b20361aa43a486570f1a274c4db89430ff21c9a308c611005221c2412c3b72499202601489b913e6288c4f0887f120a249c3fd8a0290071ea446847fb942e1fe62e182008fef14044c247f589fa4cea3f7c3b11a2900a601489b88fbf068c79447dd9e66014c2a647db8aa23bba3e4c5d1107d1f1e1729358850f020c14347c38bce146425d8cda8f430b0c925475b87763f8a210c30d264500de01b842084a7115412947578d12023c2c88f188e770ebc59e882e8e530da419146818bce1a02360c4a51545160e1d286c0889f172c39441d990460762134c00704d111262ee85828407112410141c5889e0712340c15529350a1e0038286864f2194340418f831e0c9a33ac3cf0ce901ce1da80728bff174497544af8c7243ba1d0c39907410e5625785fe825b0e5409647398dd250c2368c3630da1129e40f84a680cb0f2c03241b9878a06e2360c35b11e91afe1d98d5a89e70f0427946bd872e3f52330c36326d1106e2ef841a8cab0ebca0645b3800e3faa145c3c505150c26003830887430e842d9461d8bce220c318861e8c33179c30f885e8c27164c013460b826a1d022cbc3bb21561bf406c8103054a5042270c86500cd135e2e18b7a887f08f427043358782165c2cc84d711d624bc1be9420864710fc2f842d9903e52920c4c3cf074503ae1ad82d705b102a61dc8334805300a435f40498bba3dc2014c3bd01d6285c4f98049015206241dc83350f8600a450e8a2913fa17742e08f7326220e944ac89e502661d6c448941c81d7012405483bd00520ee40c6818907a2182c379828502e203ac50b89f3145227f44f285dd0b8213dc191460b942e012405480290f86278450e8a2913fa17049fd43fb8b820ca61d2810c81d70dc43ad402980920ee440f80a901d64e1496486f300521842191c3a51ee500a60c6818f07460f3c1e683bd0c32182c30e83290f8a04d432a80bd064600a2194c6190c26182c09986550eb6330c1ba869d0d82275a075c049077202a40c6881f031e0e8c1e783cd077a062443280eb017a05c4194875b063a0dd441882d124350ca60148a1706471f1c50e89f313fa279419185c1074a23fc482810d1246249c2cf849f0bea0fbc2c78cdb141100a650e80290f4227ca014c017003e00a4012832881d70124054818d0772062413e82850e820b4435c816702d204cc755867901d50ca63e184f9153d0c8e33083da81d727cc33083db120622340758755143903ae30c86130c1618743e18d4b27f102a61dc818d03121bf406c82848093184c305818b031202a402480eb13ae1f6c19188650d390c8e0c581891b0205b439d40eb864602a40248017004a03ac06d81770c32184c0c5801f031203b44eb82b90fb61ce43af806686470c8c52d8ab514ca23a4569432393e61afc1de8323115222b490e890306522a8c52f432381d61afc1de80bd06460ca44da88911546295c1898a4e8653280c0cf89e086472b4c55e8a69062713ac7b640a9802e009407580db02ee1afc05482cf00ce1de443286f105920ef40b881790c26062c00f83d106e60c4c755832302c2029c35e8353254a405c4ed87cb0bae0ca447e8aa313e50ca690e8849145102a600b802501d61afc1de80db02e205dc05e83cb079e02a416989f306520d641ed822511fa487451487c90fbd0ca64f9818b03120c4c19483fb010e0f6411688fd120619e43ab8225243a223435c8a290f922ae43e38754865327cc1fd83d911fa240c90e88ad14521f2408287c7156902a600b802501d61afc1e783cb01b605c40bc8177103e184c0c5801f0312019c378877d0ef20b143ee832306ee275c67f816101520ca41ff89408fbb003c189944f06b227cc1ed88fd120a48744938a290fbe1f7410047df927e29d23abc86f10791c7e0b485488647182c30e87c5077620fa075c0eb0c1618741dd8741026a04cc19187c523e50c8e50b871f0e8204cc09a815b02d21afc0c5875706461f7c4f94323879e214416783228fbf0fec3ee87df0bba28a23efc3bd07b224144938201021a2ae23eec5bf14111d5e35f89eb079a21ba38fc741026604d41dd80eb0ba220ec305861d0f8903ae38f871101d61d040b4813502661d5c75543f7877617541fb471f81d60b243ee87110316062435f8741077a0f3c0998169026a1d5c67f8a3b09ee1c7a3eec71101d6062c0c4800f0e8205a409a875719fe49723abc3bb0baa1864305861d27c61f1441f40eb81d61c460b387408627063c0c492cc81d7175418980eb0e211c7e5228a35145e28ec52583a70b8240d2388c049031605a40ad8711146628bc51d80c319551c460c4871f0e2204cc09a87dd018629f4536875711451f7652d858f14b103ae35f83cb079a03ac4c98133026a0eec305861d0f8a4e1441f877110dd1f6e64480f68f93517c50e47c78a0213ac55c47c389ee140455247a1942e27ac97a8a0e8ebb170c30d475b831e06241d883148eaf0d9c518466186d20d8c535436f86de19823a6c35b0e970ea4a16882c8e7f49c496a470791223e0a35dc5c30331)))) (q (q (ReplayFast.packedGroup 6 0xc72181c8230ad106ce1e78821047a509c160810301b20edc18182850c0e0bfc02981b286070edc06c810307460c0c142490f8786308a486c6b909e521e64b7890c834b069443c4873834a21ca486c1a5128523e60d293448c03069430046558d06205211ac2350ca923d637a80d9192110fe161843e91bf080446f412181b20482476c3ef093d0c2638c830885db0bb4496819e91d713ac27b8d4891bf17cc2ee8d6c841313ac10448d5877e2f42469c7d517a11fee2a587fa8e1b08f4a4a870d0e16037426f48cd87860e9c90a819e91973aa493885589193132c15d48c389d21c547ec48c189d22612214c8c7085211ea45bc8fd129a266c1eb841f10161aea3eec1ad114a1f72454c3a9128e484ca1b4635847a165c1608634825f04bc9ea46b390ca087a00bc5e7071e21843598016906f17342088836914f0b9c2fc48a38a3e5152253c82110c20e3c25385bb0d5e49ea44cc72b064d22563f586748ffb1ff441641a5834a2862449c0b500592226438800a910f0f8c3e24881817a045c3a042738c8a11ea051c0a3037e0274016420da47e03aa0d2c1a5041a09ca43bc66507c61a7243ac3bb0e8218a4098802c90d316ec1c0c52101ad01561dd8055081e0e043a0485b82a6035c388c15b0e8119ae3a081330f8a1bdc322888e8ac3027c38880d781a6035c016444f909a0dea1f1c6390c6e1d6a1efc21512a908361068a25034a083422783e30bba173c2c981350e8202f44fc89bb28160f7c4ff43e58b8226cc493841887c70f9422743df87be0f8c2e084f7093e08542f943e587ca173c09a940b026a173c1ef83e313fe28944fa8a2b0b8219ac3a086811376279c05e89ed09ee0e94a1b92c5093d0f962c98cdb2812191409a8a8f15261d0429b907a841b08340d282730b8628ac4fa83e5089f162450843e5a8121a043cf89ed06c61d2a1f0c507089d08360d285891422069410682738b1e282a106d4090f3e08344fa41a584e628640d293ad13e90e262e7922280ab01547d792030eb506964fa8a1904e606941c48a11144a282c1fc89bb13ce0e9442d9308871317741ef83e50b7e0e7c1c4819c870335c43ad427394320e042df8a0b07c20e042de85c1034a09cc512856114fe2ab43388aa70cd62714537886786d215fa338c86525924e1436f84110c171cbc33b456187c206941398a25145614de40f87c30c150e061c089f487f31754335438187c20fe4515838106b20d8c76e89ec87f30fe41c0c3810bb628121fcc36913cd0f860d28a1084e709cc5084337877e0c8a139ca2b137627d450c833707c20d641b189ed0fd60f340aa827313cd0f8633888670bb60f8447f8905243e249c35d85f50f3e13dc27e8a9715624ab454243e18752179c413943710fe0f5c1de83e10fd629da1f0c85f10e219d453043378b860da459e8948834b28640d289ff034a0f842ec833709ee17041fc8135108e0f7c1f283e30bde396c72c893287f317041ef83e307f10f862ec833707be0f8c4e285c107c214dc1fcc3f90e8114de2e083df07ca045c09a853713990f8626e89c8866f289450c833713ea176440c83e507c60f8219bc5c30b922a820d2c1a5144a28642ec89f50752170c40c83e507c60cda1f0c3a9066f48d41c38f6e834b28644fa81a5066e0eec51584e1143d0cde2ec83bb0ba60f941f08337026a05f405e89bb0a0215fc2fa8359129a254c49e88ad0ac2482c0824337941617641ef83e50b7e156419b83898702253c3ff8d7c87030f941f185f1071225341c0837f11f1219e2e183a907111cfe2e1873f12910e261f283e306460e1c1c4923490b713ac5024857842a127a427c7332929211e1dd85d50c121d0402a8725082e19043ad43f9817a0fe424f433787ca0f8419b92730c4d20f63d483690b9208722f0c407276506961e183e507c217843e981a5221920d616f837126ad20ce3f5857a8ce30f7c1f287a70b8e24ec7d5437d9756039c60643358ce20f72184c0e7078213ac2ed83351ee608041be93191299099e1338308827f092409f83b325de099c18a482f84ce036a412cb4d09ba2d4a404d44f0f764a4a402d1a11e4207a488547fb847a0e44172827f0f42013c01642098dae1664104478d8de6219496443c5878a4cd23b7c3cb26d9113e1ff85cb026a4aa422792a10a3a146c24a80d30c1a1a3423f47498b8626b449f473b87860ea49d685c307ae20144058c5120351c9e2fa85f30bba163c60d46d7879213ac39188cc8d970f047b946a98b82032233fc3a7201118ae77581e92199187e1cb924e8c3b199434d46198c7e1abc1f54017802e186230dc0170c39184600b867e8c1b005c30645fd802e187a048c01701210dee00b837a801b005c0064019802e006201dc0170075151600b85448bf3005c2fc45ad802e16b2253c017094d152e00b854a89a3005c26844cb802e132a24bc017092d125600b849488f3005c23c434b802e0d2a29fc01712c5104600b841087db005c1f643eb802e0faa016c01700591086981883a80af015c210450b8906106a227c44f0b6a4f5211dc193241d06362e185930bb6138c7ac894883171de43b792c881f74e2c07d91e908ae3c5a0bfc53f21be42740f28ef88053078c8854025a342437c0f3909c803f142c11d907f03da42e200bc9b913e6280c01483a9002e1b5c1ec8905124e) (q (ReplayFast.packedGroup 6 0x43628f879c8047008c290889e8193043467980c907e6195c66d824907de161a32bcc0509ee0fcc5f587270cae25645be889106ea23541ed82df06c62f6232bc72706da3fea064c10d19e603241f9c5c10b8624dc1fc8c0281930434728813319e6032428c8cdb0b9e0e34a0483f90492425c3da886b01a21834016890f277e32a40b787cb06e2015c3f88ff50cca007c4968b6a819304341f98cf317ba03244a6921d02660edc49f8bc705be0dc431e923103b225f44c743f387e6043215ec23d05790fce67988df129a256490e889107e63e0c49f83db17ae0d641b682df11aa2dea15ec2c124820af4135896e87e733cc46f8e510266209c40f8741017a034406a802d127617741e188df129a4874425901b12b222444a789230496267c32b88c30dae0fcc5d04657927e2f341ed82df06e20db446a8b7087e7195c36b8955273e1c6c4ef83f30db21f3443c493b92fa0af438348df8d520d8488042bd86ea0b040d0809d05791c1e4ac855591223d1a086c10d0aaa1704383834318091c1e2df8c1a8c2f10fc31a4555821a0edc2aa8cdb0b9e0d0c09a83ef02fa161e05e896318091556086855517d62f141d28c1b129e256490f88911f5618cca1b8c2f07822f644c58bae821b0edc30b810d0b7a17042c38343026a05f42ee8bb717f20e941b4948b04124d9447e8ba10e161c5490e823d180224fc161893b1795161e08685bf0b860edc49b8c1901b2370c37e886f0f42267a086c617076e043466d85cf068604d41f7817d017a0f0c2c3894f12b2248c4488633176e25545dc45878d5208045fc410d8c2e1c1c1e185dd021a267c4d08587177104361e185dd087e18d4329810d0e4e230c4a78c2b1d8a2f02383c70712e208044a68959243a22444d0896713160f0c31988de92cf259c60c49a19342267a4b8c3c30bba25c45dc8959112218ca4d0c4eb0dae2e642c7802692cf163c4b347078e0e17743fc8970921f054c487410d981a303c1d4810c933f2e944cdc209180d26660be840981a2102230bc3b70c2e336c2e78343026a0fbc5ee817d0b82032405e894f124625545ef461797662f844a285bf0c2e4e945f48bc71316263e5ce820917bd262e1db823d07960c0c4c5886f270a4b2437c87c493171bcc054875b0c8e1f124c1c6f30f4125e605d88748b0f163c2c349718d5217c42c78d4692df0344016496d834202a24b3d3ad18062f0c27b802692cb4e143ad86f310dd258e60883df04011c1e383895892c30ea4804495d847a0b0c13e495b89d613dc6864947874a2f0a4a2c58f17c124de2df85c117f51ebe3d78bfa925b406c4d9892701920804633435b86b61ebc3a544f186ca13c2494c2c3047a179c1e787330cea1f843f3892c921f053c016490d89b61114306842708ed23ae49487f08e932d645ab8b1b0e922c9a471c93f0faa0d7c4d748df927e2ec2266c4dd099a067a46ac3b726a5234e05690370635204607889928d8f16b44bd4569838e0dcca4c45458b221eac40b44158d7220c42b4427584ea3072193c369082909d62a2832717c609d44978ae90d8e0f0c5c78aa3120a249ca128810908313ac2fa48118de22e3c60983a707c2513c5f88bbd09fa4dba363c3bb09c2308a2a2c275125e0c9c57483b909c210fc1a18c130b7e24da193cbe3064e15145748bfd0b8213dc33f8b8e8a8b2f8c1938ae911d6235449783b910822ba446f9009129a25641d2921d1122406c1ed8359177a234c099836d05be0c540d08b74864f2f8c13a8545125e2ba43638c2311d617541dd886526ea1ccc41d92c90bae0c9c31f8611102223562e08bfc902323547b983a7171d1fce1d38f6e8d8f2ff46118b8f174e2194061890d25911516497878d1845102606a802c84eb307460f8ae904ea24bc2048be310de4b2435c890f0a02308c5c78aa311fa240c482921d111a249c80d87551002155a1fdc6c7032e096a13acc1f125e238c31a8ae908122f8c43792c9121e435c40f83fb026625f43a087f311a609d48b743fb977a0fec5fe451d8d0a427ca3e881088132f8c4978ae90a3a238c60f85d507762e3c12e8bfd081215fc76d8593026a17fc5f8812f282a0ffc9ea85610f6216bc2da85f9110618c42a283eb1253199423d4409879e0d641b4836306da2ef45e88b7502660dbc16f92310811147649788e30c6a2f8c5748c1f0776207c6048bfd0bb6170420c851d12b22354448897d07b60da45de48e397c6307c5748ba70612302228ec5c1021a4c441d28959177a224409983db06b20d8c1b68bd116ea34540d080ac825f1474097425d874e14042e080c30d9a2514988859f094624a444888e304b925161d3894f12b22374448825d84ba0e14551425d81861b3412e49438e3243e2362c6f90dce0faa33ec67d0d8a1d524a0c5db01ce137e38c84de92770f2c976493798122e9c36b8c228f334b0c3cc9366926b49c410049338d060692497c92f184124c61b5823a925f30745f183a90b862ba449788d51812176c10088cb129e304c90f81350d7625243cf8bbd076618f2497c3a907b2241449387f9181124b62a592ed0f412496275900892431a5416280a32781057639983cf058608f4976815c923f176c68b491b8b8617cc938895e92331a141b58816922b176c60444c78072131a489c1f51dbd234e4698c2292231b342794569a81e) (ReplayFast.packedGroup 6 0x684163945111aa02b490d863f24ed0e2627584f706c633b21adc39706b90b6e1e9831d129e487c16d8bb312922fa216dc359076e04cc41a8be917c21e2c3d3882903420b1c35c80ad04fd09ce01783490192179c06c8103056209cc0b382db058e1d9c07e878a869300bc43882731186111a139c5e701b2040c0b38f551e3a03d47e991570a824dac0784121a8a2235405392770c7209ca064c35b076e00bc0648121125203c41a480d90206059c187435b8192508c1a4c3d31ff60c72133cba51f562eb2090c8710242508c8cd40c984ce1c24064835b0692256c8ff91530efa477a1add423232d0d264388121284646aa1a2c1a1058e486a133ccf307a600bc18e895911220f6c41a8266863b17d410084f717f1099e0178cf30242256c2fa89511116099c18e919b230a1df43bb842e863b394409983b70f961f843f3835d102620542a5839d0f3e19e49bf8fb7035609b42fe872b0d6e12242d5937302fa09bc3c18509013e109c23d426799e6256c1db802f1252099c18e837502660edc0b1816d03ae01f40be811f1952142483090f523c24504196877904de33f4621431d82c601f48f1811f19521422133c37519e6256c2fa895111160edc017892901e204cc3e587e10fce4d8c40988150a961e7c33c831d10a221341ba816d04ce16cc3be8cfd1f96477456590f484cf35d413382da863b05b478e910503da2daa090c8c30a1a21c48f1410d8f3e1d2a064d10919a21e9c66640578a0213dc689402f805e0324578402f819200bc02b8121021a25943d883f9071a0f0c2ee8135050e1d04068890f15c60c7480d884b0f961c2c12f857b084a1044362941e863b17744da83e511220d22152c5c115c5043606480d5019200bc5a3812100ae44044ac8891063a0d14152898b021a2d1c88089591122253490e819f0693522c58c43458faa067218ec121019200bc5a3819d00ae175408f815302661f2c3ea831d06e20d4c03a816e863b032456e42a5a9162c4a090c0c900ae04840178b2d0b82177466d8135165e0fbc3a0841909ba120c05e8856824303241528b31005e2cb42e080570b1e4e94590898b02410a960648b31005e2cb42e08057103e163c9d28b2112fa048214fc409050508be5738add06b62b6a02bc02f00ae0a7c1174287850e336a02bc057076e08bc2e7838d19b604d4a04864502fa034448782a521d65274654935908110a961c683b70b9e04d40be80d1121e5024728811f0f6a18342138ca9010a3ae40b7411f876e04cc728899880fb16a498f4057876e015c03e822f0b9e04d408f422f819200bc72780d5045d09a69d990eb0711015e064802f1c9e015c134829f99b60e34143d1eb281109a6567822fa16608662f8818f929e487c03dcae715be3eac5774057876e015c03d8cdb0b9e04d41c6940902fa43ac068890f0af501ee064807b01ab163c573407b8e1221ac0c7405790d600bc06483b70432034406a81711ca2243c306802d0af605bc03d837506e208bc66d940900ae51ec332801f15a908be85987cb01aa0edc5a386a5045e1fc430382e3082e0c7423b826709b60ef42f98963129908be3018665082e11ea10cc249026605f42d485a70aee15d40aa816102c61a941ae831b05c609b447541218bba2cc45968b2f099a2c4201cc19d15bd00be017803921561bf46e1810301b20edc437821925824e5c3be877702420a94a11926c843300e46e1886f21561bf406c85d3084e109428384c50986121c24284030a7e00b40a7825e8073370c43790ab0dfa040c06c80391f5e4d2444785b1043100e637e810301b2174c28388f5098a16d410c402f805e040c06c80c919e60d0c0988127042600e4213822e839f1bec37483ea807303241a18cf310d61c2401c8acf031d00e667983430e12040c0ad857b005e059c06c8131024e084c0428673039e1f9401c42138cae00b201cc0d9076e02140e68345069200e47b083eb0df6100432586932821073e081815b0af6049c0b3813119e600bc06c83b7267a084c0e7823d28360e8c016808503920a7c01c827c839f032467983430e92040c0ad857b04264cf4017843710d6049c0b3813101b20edc1e883a31ec2110404281d7039e1d0c2c78f1d23f647547aa934b1fa50436a458b0e816f170c2df8b56805f00bc158863501e100be017807d020633cc06c85d301920edc43582b1016e508c1a1813102ce049c384822f005a109424380f104d2001c21684c7058221b492b810d072e0adc1438472898f42ec263486d83460b041f586e9284d09a6078827d12760a84489402f82060324017834302ce0ac4436826902163c0c57042b1887e03c2134c92d01e108be4358acf0e12063e58f91fe805f040c0ad8cf301920edca1183430262059c2bd80f1047a10fc436892d000e00e416094270dd2063c66082b1005d063e16081a30f9642cc117818f04d243741de874912c625342ac492d847a040c0b380d9076e24ec496827c8073429c01c847a92c748744248af0925b0a84496493b847a0b0413e492d8192508c489c17f15a9237e48988048983143c2608dc50989230e28084eb0d0f13dc6a64443800e1a1a0e2d38f038a110c8d7489f89d613dc6a848798a3e15e23cec5f51162041236ccf171f9e03d47a746d788164eba32bc44124a1161e27e84eb09ee349a1f9c0470e81))) (q (ReplayFast.packedGroup 6 0x6c8dc822f03010166017806119e61434438807700b202ec08f8011084e027c23e84770c76105a05dc0c10fce39442f383b70b5216ac2bb8427081202ec11e936b03ba06ac14292cb0c8218dc9bf816d08fd02ee20483b701e2073c168810710c20e6405d826b0059041e9f0932504820a0a060cca900fa047a02cce5102660edc0a9811f081216a42d5816302c2030402c857310b211f4090940680b3179c42f857507320f3c02c4077820e0186017801d00c21e3403b4061805e179c410827d055209bc06482730fc21f9c2fe86c507c61d6c29f864704da143406c8103284618d4180828102ce01842bb426d8baa0edc136847f0046029c04f8409282109ce13785d50bce0edc654857904be147c2908409042609cc4bc42a9803a01da13ec02f003a2b3c33180770bea25444458add04fa1f2c3f087e70d8a1d6c3cf880f1026332c1b18683166909f600e8acf00ee143c3318add04de08ba0c4c821047a0622136c0d90dfa130a117d0610af6478419692c121e901de05b8076838b0edc01684090389084e1db840908820716098817c820f33cc00e8acf020d01de56f822f15dd0166078807701760164487407784da118c03b4181964a2c9c1f88b2282231a641638789109a1e0a083c8710a2211148f1407784fa0186857822d05a1007601785e710420edc2a9801d0baa1e341378061257e14641c683f90686336c09a94090d021f843f3844f0b7615dc14384650cb211843a08619094e109c0b780d110a2230c01680ed06ee041c94e80770862044203bc1e1086e1184232808b00ee0df40c0808301be03845d141819e1e3c4c3a38f108107022c0c0805d245a069203bcf751ec60f9c75f4061803a0aa4064826f005e17542f3882100c2020c06c8023081207142bd8ca900ee157c109817102dd084e1ac83db120a249c49b8212838b20842f385d50192034406c848b0b76147c011878d118614341db87eb0fce113c2fe85e30d8a0fb41f1885104c60b6411e80f10223418c1be8f9e81070324137878d0bce0edc3a08629026205a40b381c50af2097c2bd851f04e6020c220897881070edc21580830d8a0fac3ad83e30c8e0442139c97501e2218c39b85410d8a492a0e2c74102ce05a409883b70c520324137878d0baa179c3f587e10fce17f42f186c507da0f8c3ad88510c8e14fc16c82732822110404181e10aee11ec18085870abe14240e28cc701163bc47a0819b231109be0a9814f08121c42030c01d05520324017878d0baa179c410824b0562034406c850d1186008c24584090b76147c83091e305b615ec8f080770856020c78683eb21ea4504310865f065a018413742db9042179c2ea85bb0a3e1fac42882e904c64502158c78d0bce1d040b382b105b615e428f83010a1a230ca2b43018cd642aa16dc74102d2059c158830f019217542f383b70fd61f843f385fd267a1b141f683e30eb62144323853f05b209cc11e90af0aee11ec33585870a1235dc66542b18e821e342f3897501e208f431a82d90a1a230c8a0854101fa4cf443142a9803a175408f8153026600bc2f3801b0af2097c2bd851f085601dc362801902de4b24120830110aa1ada00dc5d5023e054c00d8e510266179c1db87e10fce113c36280192592090442886b7060216d40b785770c1a239a137c26f011509ce3c683b70fc21f9c2fe86c507c60446116941081931b9c074875a803b00bc2f383b7003a173c1c6834319b604d4a048287080a05f4068890f257e405c8778427023d007601783b701920074088892904e60f4c4a283e5042509ce00e802f106a09cc1ac83d10f1509ce08883d3019225141ed8905124e084e10081b38b1e301a088c01d019200bc2e980d902061bd4a11815b026604c409381670562084c08881b30b26179c1398993098a1d9c2da80fd0aee109c66542738bce141c3b280fd199506ce37a80d90ba6179c0d984db09fa13ac26285b50aee109c5f641b381b2518406c877d1d79044600e802f0562040c09880d9024e084c0b3813302b6508c37a85d30bce3e2c139811109b613f42628ccb0b6a4fba088c0d902221b643b48acc82233e2c06c85e710c23e943c540c18bce09e41ad8860803b00bc4388f8b0192179c41083b7128a06cc1e9850d055208f41e7936b0e6a1cdc1d1885f0bfa0b6c38481110bc64cf400a801d0a4200242bb92a5062e0ddc79c816f01823da41c4948c8183143443880c1231e3ef41379070862f1f7c34b80a720510b6e01785e710e203247c581b305520f3c42f936b0e6a17f411e850d07a6251441083b70266394415e81ab01820d641c49401062d03061ed8905124e080406085010d0d030628688710116463c8a6816d018212e45b842a98a1a21c4461914d05a2073c38491f110161c248f8918f0442201c8f441cf86ea514446a9277072e181442f93e110c106ce7c585e7076e174c06c810319e604c4093815b039e0f3c9b587350366217c37d85fc839f3e2c2f3882101e2084c1548399039e2164654825f0981073e39c82790cee17f43f081cf050a0a0c0d182d08553217c430933d15a109ce291897501e2448c1548860819300bc1db80c9069224a4139831d05b50f964a78959243e224413383c110fe251c1ec431d87a60c744a78959243e224413383c110fe0f641d28363178620d45eb43d18266) (q (ReplayFast.packedGroup 6 0x66a3e1c90f04bd1cbe1ad88350d024e8c074873c8cbb169c33982b88c231bc4432889909c220dc1c7872f10ba19943bf412b85ca04ac8cc45a187561684a37455f90ca2264308855e8c5f1f545e945658b16159228dc65d0c5e17e2083c5190a36179c30d818f0fc21ec408347a5a2321ad4840475d83262dda375c3b50d1519562c586548daf1ae4a2e454f8f3e16da083d2ad020d146e3db86d6895717fc2e8881f0e6a1cdc2fc803b0822146c42987c90956153a305c5d1089e18c42d6418786d2061a0e7c3cf0bce182c0e78862855b0e8c1568356839f1cdc39a81cf08f21bdc451818e8c170eec2ea87e10fce113c0c786310dee073a272c68309ca1d52029c3bb0baa4ba402945a7913225ec9ba85a707d9157e44c8865106e1044375875d092d1506432860b0abd122644c88650a8244ec3f48488893321bc24c413799c24dc2094c129026e00b224cd2c909324e123aec5ad25f1061e1b68c40830b06140c3833c835306a401647498bbe4de23a3c66908550d1e049836711ba0d1a2d0c5a111f91d0e84f898901251cee8dd91d908aa3c3a39cc3b90df21f7a321d03f042e190a395cee7225611548a74717a5820ae223bc47f0cce11da38ac3b7031103362e180cc8a83219444c85410c23180c30844898fc616b424b84888c231cbc30846c79132219436386eb24f51c462d386748e1b090c3314703873a0e4c18c46fb85821c322adc0c30d9a1d5412d8ee30209134e40d84830e2a21148a184d30ab60e1c43e46f58fa64aea374c3a9078617749d6873b116e23fc90e921f0ffa406a373d28104551b462ed8bf88d9716fc19146b79f16047c43845a98b5250da356c4eb1a9d17de7fd85f6848b091424546a58eb2006234dc3a90a511a1e0c987a48cef13dc48d466d858a1cc496b466b838e08b2331c3cb20590ace00382b28cbf21941354659911a427a32bc4f50d9a427a26ec5c1124e23ec99440c589ba0312253c4f70bb6129a325c4ef09ba13dc59d463b89ee2092185c501061601c231bc3af119518d62748bf889ab170426a462b8be615d62ed85dd18210a368a3828d1f3d077e0ef85748bc317342f044198bb61062123c95b048d18a61da88088c4f20843e144198b82106224dc5d9093505ae2da816a888701dc331407d918601f2188c311088515a61e585688c430dd446a46198b02189a303c5db118118160a7885a827f0e7409f40b985e202e22f7c3b91305178e00d827486df0f2c1b745b7877e1b422d5c3a70e0514e61dd8628893716fc29c40918d5a02420b5c5ab02d500f601e849a8b670ee4379883e8b630f041e18bae8b53484c49f455f90ca22641da854108f216a441c86eb092e17f4a2a4541876a11e441d45338a66344c26e8d1a8a6713a427a8d0c89830f04260452d92b2148644884b889f7176c5ef44d59236257c36a859f10f5130636a875c894f17bc45884a689730f0455144a781863e8a1f9c3f3165d12261da87b9107103162ee80c4890b170445588ad1246254c99444738b862582229c8dd25921ae49be43f39a3a34349af8c9c848f2cb426e8b2e836b12241234053836a014c0278740808b01141f942e7918e10aa159c23d05cd03f62f380fd0fd60aca152c2a505e9111e3159122888b07cc84742818b820a02220c717038110c63f2949888570f8c34d44039f4203e4772438987121a721f2c5051e410f4693d88390b9a4e8a173c1d105ce0e8a025c1d300950ace159835285cf0b9c0e987fa83af4d440eb815510650bd641082f487131094332857a86fb169c881435b8bce03f21a4c4eb09fa3162025c7ed06a5011e02580470a910c761048c2e83bf077c2bb43178342234a180c42701090b6e96088e706a50b6623b847d00a21a5c20b415782ae1f1a168c94918310b1e1d182a50bc615e2014c47508fa012c8634025804a00a40f581f120fd0ac640288df1df207b486f4029805242e214fc29f17550aa623d823126a10a962db8ce507450a7e606820918590a0e22f84531df90a0627a852c84fb13ac27e8d0284e713ac2808d1a84db2f7c0738b9c84d7179c9ba424182724faa117c3c3077e2f6210ccc071f56303a109c6670af50126280804883bb20d443741cf8ba200620e2c7a711a106ae2ed848309ba13520c7c5f90c35060629f825e82432b842718ae4823f179c44a41118b262fb2083c5790aea054c7bf40c18b6a3b2a05dcff70a6644a203bc4eb09f6140469a402fa29a3eb407c8eea803b0f04319401b876e00bc41085e7003a006c28c85cf071a0d0c66d81350d0216ec143817d01a2243c95f8577066a109c230922b072a05bc08f81c520ae0ddc9ac8111072e4a74152805900ed01f603e84e909ba2d2a03ecb5109ea2d1203bcaed15be2b6456d8ae309ea0e94365401b805e00742f383b7003603f43f58f8b02aa016403b878d0ece1d6405b818f0be22b3c03e857919521484109829e80ef00bc00d883502aa0f347c587eb0bce03f400e83b710e203241398acf0cc617d44ac889100ee1cf411e830307d61b141f187df0eb6191ca3382a306a60d641ed816d19fa2bd203bc15500c319b42bd401b805e00740308cf3168e006c3c680d5043201662ed8ae480370184017805900ee006c1394077805e01846798e5100b2175408f81330e820344423890d0a1a0074567884704de) (ReplayFast.packedGroup 6 0x3ba40f6915a88171ccc2e585e711061f843f38495251617f43de840b25111e8e2df88328f37176c321811f179915f60a0857c8f1f16fc11a84e118351d8628088088e4708bc55146598cb2254a321c5d912290c76339857a842f0f3c42687e10e45081618e8aee838307046074203a07e190c10b82030409100e20191408e470e847cd4445a2be111477541e9a20a07a478e46358c6a31d22e8c3b50de247cc2e887b90f66132c31887830d1e0062050c2b1261605fa042c1c90142021234bc6910d2e0faa271c4e316a50d261a4926115ed18d66428c830c0e30ca272d39d09c901c65ea80711705189637a8c2e833f01c41d7819e8a631704419452197c22fac2df86f487e72f9c5f083f317d513a62e0872709ee42cc06a85f089c7138c5a144cd85620094a1e9448863b2b5c57380590c6d09f62c78c1683833034572830b171506ce6158aef0a8630ba0cfc8cb182d00fe01f827480f7163c2c98d28807f0c5401f81b3038209f40cf8c99078201ec483940880f709f40cf8c990782006c43f88ff120a487c493807b063a130427b85150be90c760e28bfa84fb067c6018c99026609f428c85cf0492006c5779097172a13dc120867f185d09f647b8c1900362bbc13e8624833f0fe42a0801b126e0f042ba819f01aa145455183a7120a3dcc49384f7113e50945fd419f8aea0f042f88f6f129a0e9c90e819f172d07060d98bdd007e0c540e08be900361d8456f41c197ba15041fc8beb27222f842668bde83670c540d9803e833f067c5c541b384ea13a40e081b30a3204e445f879f07820924313817b181e0c7457745158b1e2e32274c1c103660ecc2e98133003605f405e86ef120622b447f921f088203541898218888323fc482921f124e01ec420821884fb253c4ac921f11223eac25c8b94838306cc5f483b30ba604cc00d8adf02fa2e140e08cdb07c2189c25a8bdb10d609f42c991e283830ebc5f084fb119506ce0e086f1289e15040d985bf03bb2b9c4cd8c1a8367006c1e0844103ba035410481b283bb17741e090231ede1c8c0ee444198362e5c2c783a70aea3dba0e0c6f1289e15045f08beb128a16fc0e0854117d61c8c5ef43f38b7e110216ec5f3262218d211ac5c30b7e30620eec3a7171506f627d87f682171e8c28a87cf05ba1e3a02dc4b90e9e0f6a020cbe709d22f7a01fc315026609d400d82cf007e01043828871193245943f990010846016c124940928721e7c7d680e707e633ec607405b993223dc4a2887f0782234447f853111ba2e3411a8bfa808304cc1fc8741017a01f400d804110362f9a020c01b10721e6c020858f0fe607742904041971a24445fd403f862a04cc1d982751ca2006c16785d30dda05f406980d7121e016c0de8871200241140848147117a4a1c002811d0a4e0104019803f22623bac847809f021506f60de86538ca62bb42748ae4837b0fe41d981330ba605f405e801b059e06f441c879b106a206e5c98c170b1e206a41ccadf01aa206c56b483587f20ecc09985d302fa02f43cd88350612301a0dec86f037a1baa41ac3f9076604cc2e9817d017a20d43cd858f0a4317d42bf89590a421d3a3cdc94504da4e6a18acb9904cf0c545ce82670b861ba45d783b30266173c124879b25aa2e9c417c5190c4e090484b479b8752253c4ac921f11221aeca1b879f1f9a2e6a133c5c30dd22ebc1d48827174a099c46589a70bb222445d39437106a2e6a37ec2df0c410c5637e83148483179c4108519048239442e782492552006ca2985bb080e224a37ecbad0b12163c5d383f917490c5618a879b0df9201614588388dfb2e745d68ba70bb2201441785f1106625645d78891100a1e3437e482f876a17042df8ba1174a138441c4805877e16c42448b9a8f370c545ce8bad07f215045d28baf0b6250944ac889100361bf65518b7e862b1bf43cd404d86e20b7c1da81330e82345418a804d016620ba3cdcb9d175a2e9c2c483b517562b643cd857f0aae0d641b1836d129e25645cd8b6511ba224416f8073174a20145bf83a715460e140998741269a4bea3f9c01b059e455a365c3a70d951bf62a98b9d17562eb41fc8ba50b1e1bf45d084f50bea25644488845173620d42d88aa30bc62dfa37ec3f9174a163c2df8bab173a212c2d88baf0dfa17743f98b7e90970fe45d2858f106a2e6c422c3630afe2b623cdcad90a022eaa1e2c3b500cd0d963cd82e8862f180c94f40f781ee221467a427192ae04e41d8837504e20c5a145c86512ad06e647988e506ca06e414583c49067162441942718f76513c13885948deb162437a4839876a20e2296c52d1e451bf62e886fd0dd520e63dd895723e621ba0cec5890fa6067241bc5c30dd120ce3e98ece9053164c2c78d3e903714b42fa480b89ee19fa404c4e916a520160d083b1062a40c408b879f09351ff608b81028e430b5c1d588ff0e4223bca4b4721903223f447f833d243e504a38dc71b0e4223e2226c14d290907c614187fc83d70e4495e4015802a00440ac41e3889a07ac0f881e3220d07ae85b81eb20f911368ce909903ce4362141c44d05061cea226c44d08b2116c78047fda2d63c323aec75d17211fee5c8875d177d1c7e0b4949f0e3d1fc667091aa8fdb1be43db875a869b0e641ce837306991f8e1d287d5292e496c92347df8b9a1ec42d947c783e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3403d8957289e18a44378773072e0e74352407b80f62f1c5f58be1078e1e8a03dc3db11fa241490e89270c32112460d400d8e820dc41ac800d079e0a2ca2787bb0c520b4c2a6839d05c6014425e864120d20ad2006c2750bb23b6c006807b12a22564445889107b62f1c5f087d912e620543cf8685270a21945f3407b8c3217d457384eb180d00365b58b7316c62da41df86ca800b004403d807f000a0dc42c4892f28121e7c0068bc717d22fac5c28bdf0b863a9c9299168801b08bc0bd8bd7185e1984607400585d6004403f8249017a149c03d886b001a05a40b18f1d202a419c02f8109000a22cc046886b20ce02bc0a3407f802201fc1ac812480ff0044175800d00f601fc2a9886b02d2058c78e901520ce017c0848033023a22ec459407b802205a4058807b0492173c417407b802202c4006835900f6049611a894501aa0f6c47f8905243e249c100821880f7179c1ac807b0bb60704076c5db046a19d460384fb181e1f2c29a40b1801a24bc058807f049202f42c480af8bb202bc3e740b1925e01fc12480bd0b1221c42ec80af815e17c42fa85c3181e13ac57740af929e254c4ac921f115a22442fd8be9170a2f7c56f895f09d62f749cc83e117b501fe49785890bb201ee11a85f1129e256490f88910bf62fa45f0920917090036008837106b2135c057800d00f607642c4892f28121e7c5b58b690e962dea03dd0ff09ae01ea006c163079e01fc05885e704d620ac42f86350e6a405c66d800d281102be008816910d621c403f80af049202c42058cdb2812090402891ea8163162449740af802221ac0ec807f876605a41ac807f015e173c120851902d60bd2057cb6b010311041ed407f89ae190c03dc5f112b222441ed8b6a802b154497b866908f90046099807f0266004405787410d7e0b8c00a938525920c1424b808102fd005600887410d7e0e741cb816f002a0fe4302884702e6175405780ed0d4a4d743bc877d0ece049415f92c1040611d42c38acf10521aa403d40af8266056403fc0ed002205bc0d8807f0e821754302886f05a61afc37580af072e0e740588f9a83b3163c5b9407f87660b4c03f41b187660b7c0a4874082b304cc008816f02e600541fc815302b20f144238741270a4b2435f87b90f66125c1cb839d099606c482b82be836315443348f0308f62db20acc16f002a0fe40b983b30e82175430286bf0c124d741cb839d25561de43be876708fe0afc1a4815f096100560b983b300fe0054973839705c60b841fb81590f72132a0b9c81f07660b7c764870d029221d20acc01502b24b9c1ce872c8143154418e92f6802305cc1d980ed10d604cc0b7801105a601fc0a981d9088e4bdc3018669088a06c4027842280ff0054973839705c20ce2008c1d9026605bc03f815301da21ac0b9801104924bbc2e7813f0a324d741cb8e3925560a6497b80818cd202041f28ef881030204a35909c810307bc28290b8802305cc076886b026605bc03f815303b207a41d9808100220e5c1ce80a10532154497b81f5151619a45678fa906350a6638282b083eb04cc2a892f70c062a2c334871106363e3c3768f33195e0a62050c2a118ee0282008c13310d60ecc83686bf24624b9c008879f02fa1bb463b84cd0b7a1dec14c858f03e907a60f4919a8533148c36c836d12b502062238011072e02020ecc17301da135c87f81d9053231246298c7d115231ea14cc20112b215545b541d995e62bd458188a91601020600892f7073a1cc4155407f826605bc076886b02e60ecc00a92e7072e0e74170833902b201fc040872d01421d8c3b4944d27fa1af20b9c2df07960ecc076886b026641b435f92ef246207643df835d0cc6526414c8173159a0812094c2df1d921c3409440ed8c9603b41e781330e8217540b786bf073a0b8c170831905760b4c396854102b10ce600a815925ce1b0c03f90e681db03b432583cf10e20b4c099816f280e0ce420782b102be01fc97b866f2639103e43886350f9d0ce6124813f26ba4aaa076c733079e192c1d98133067205bc31e839d05c60b8439681590bce09ac33a87790efa1dcc3f3857302be513440d80ed20ae06d40be824907d6174c207843d19fe191c2618acf1e7e420a21ec3490f1610f45b6472d8d865112325c3b310420b7c764870d025205243a082df1d920ecc410870d0252192c0a492e710e2108e37684228c970b7c244863da5de18f218cd2ed05771cdc39a85f908f232f400c4011a5ce0c64545801125ed0aae7cd82bb0c062a2c63b82aa8b0f17d43258587168d11d64a68959243a224423a893f179111d64048cea824b11d4a2c81248d4b4bb4398872d0d491c4697381b112ed1af687f8c4518c6313c4548c64881f103c3eb463d87661afc1ae856b8e2205f2261c17d098616f4325894f12b2248c448878b047e0f6c6808d091656326c2b58d028a6b1e9c29a43398e660f3c1d983390c7a1afc91892ef02fa49f4388463d873a1af4976824915150ce639983cf0c7a0c6c38183391f3631dc98a46358b1e18d240dd2ab057e1ccc169464b8be217d42ed85870c962d12382c763057d108e382807d0a1a0b4c8f69493084520268788d0a83eb2d5c5ac8f2f166107a678e81e903ea4bdc33491f68fe70b1446447cf85a6455a2e5c5bf0c32144c4b5449590761dc441f41eda192) (q (ReplayFast.packedGroup 6 0x2e2a006c07b17d100267fd92d4800b002409c8005011a01b4006801904ea1764056800506ea002409c858900ce0b1412480710b8632645778bd707c20d8c5fa84fd25e501c62c483a70bb217c44a7895900e2487c44883cf0e6650dc9768bd728661c0a033c067083e2bbc2ab8c2a80db003400c82750bb202b4002800902722e542e183a9011a16243a783371705006600280ed058a002400680ad00da006428c83750272173c1249409024a425c3de87b519321a6412084cb10d601c43c38575096503b6004800d015a0014036801900ce002428c83750272173c1248125212e326412086530c5500665ca874f1706170c0869408801b002409c800506ea00645c2810b125e176400682c517d2092404685890b860ebc5e385f1274a253c5f5921f079e1ccc41680ed25d9042e0028375001204e43dd8957289e4b8c381839705c6042c16284970eb22602085c0050012513c35c801904ea194c085829517ce2f7c5ed84e51e45042e1ba87bb0b2a194c0c8944f0d722e1456f8bdd0b12030c26e88e104b500660028375024a00245c283f915be2fa427d801881db1e7c38140b1894a4b52046c3b306ea023400392fa815b002412487bb027200141ba814925c61c0c1cb82e3015a20147ad87f2815b0024002837525c61eec09c8703029209242ca8397289e255c437851b25da07fc30f86c320ad01c611786c080cf253c4ac921f11222a8c1df807117ad006633b8bdc801b2e145f48adf037a2f9a004c009046a006409983b3000a0dd40ac800d01620efc05680670d823b6c6828274816308d45c18bd7179e0e9c46586e90f362f62056c0190012001405883b302660dd40ac800d077e02b403340b186ea049400840ad877e1b0411a85f1220202b460d81c5185d02b62eb836301d9019e5ca8b8d0e9e2072006c009046a019c76d82750bb217c44a7921f003200a4006819f17ad019e0028009003201b40338029001a2f5c5ea830b15b9019e0028375001205cc008400d8012006401484410869002600c8133103e17543a08005001a3b6c04680670b7e24dc5738bcf00120d8c2bf8c1680cf207c002808d001a09d42ec8edb02661d042ea8019076617c44a68959243a224403382c500120474056822f10662f62056c9a90e462e5a046c37507660b7c0df870d1d9204ec016406792b222444a788dd001a3b6c002837502661d0405e85d5003200a41d3843517aa2b7412e8723154614045e583cf070a4e6ca2d825701ba1ae40c8875b251602b43d984790576518a014cad70e9e15fc5c9400d800a0064036808d00ce197c014800d17062b745e5880b17b100a61ba8124801b003428a83610e461294274400d80521c8c482892700190236002806d003216fc49b8b8d179e073c1d385a91835019e002806d06ea006409280670ca617d44ac8891011a2e0c5ea8add04ba2f2a046c3bf154600a2033c51504fa035412e836080532b5c3a793a5016100660468133076617543a080bd000a2b7c5c2894517c20dd42df801917c64b544a6893d00522f1c9d28beb00ce2f9c16280090239019e5f08be30b7e4b544a6893d128a17641ba8029178e1f642b18141017a04cc2808146803316fc0f089f100da2f1c9d28beb0cbe073c5f3805717ba17d436684dd27361e744a7833b130e042c02e89230cfa1d5425084a30cf6226c355889d0c01002616283b309c21bc403391f30ba21ecc3b284a90bd218c476080190a4a0024336411d8e820474a29905682e7394409983b30dda174c09292e702fa0b4c1cb839d01a6035c4878ed902dd0496728813307661bb42e9817d01a6035c487812482b30b7c1ae836e82930dd40d3937e828f1c743ce4125813a05ba08ec73310ca197498e406d879601b2084c5e70cea09ac399942b0f061a4c10b40af966a181c5974075845e0f62036c1c7030500a616f836f0afa48e2002c00500da00a409c944f0f7615b466e4029800a01b440f83b5015e04cc3a0816d02924c5c1cb839d05c60b841c582d303160fdc3dc84cb057e154403a938101ae00a43ba877d259102c65c28b970afe15045c940af85be0dc4058406d815e01b456f40af80da0014057813902da3dac3cf8b8517d2170c8b489a5124e08045ef40bb84022e2a058c129289102be036808d97d213ec03dcbe10c6e2e12036c07b00da2bbc06a85c30b12164c374892f15c20904578406d80f62bbc2e1806c80f7023409983b3000a021c03d83db11fe240c90f88ad015e09240b680bd1ed604143cf85eb09ee13f4280819917ea30ac1f08c02815f00141d9813300f60492046c1330766001403d857f07b6241449385f509fa01fc2eb85d9125e020466d851902c215dc19a92be80ff17c420f8c99046a30ac1f08bf480f70d643c582df289101b656a836d07b6241402c806c80230d8447b89450a2a265c06a400d89d244046024005800a00341fc801106e20d6403d80af128a0f6c47e8905243a249c03f858f011902be1fc80af178e2fac79d8be0815f0fe41ed88fd120a4874493807f011a15d41cf408d927e306a03fcbd9284a2f3a03dc011000a00341fc81690e82058c1b88359039e1504423945305a6028403e807b16d625145f08ecd01760c348a9407b926e0f6c48289270bea17cc28a80d506c2176c12e8c0c801b004400285d502d21d041b8835904ea) (ReplayFast.packedGroup 6 0x12c218834d0bfe104426592fc81172dac0a6819317b6141c045416587960b141b981c70862221c9bd414d96d605260c9836b03f904464a6921d127e2f1c4a8888b000a2ecc3cf85890fa61c3c409880f173a0d641b5867916d60b140e3937a821b09cc791410786e619aa05dc0ad004e4e440028bb317d62f9c28087f717d2014c43792c9270a1ae43cf8f71173a02ec2ac8f2317c2069c13a40bb929a253c4a9921d11ba23bc446893f23ae1d545e38b6b0cf21a0c1b981bf038e08b42b08bda815b2b7c013c0ad017604d4013800517020da4085810d17260f84083410d8a02155c979859304ea4fac5c3410b800a01b45c040c18182022a083cb8b170e13ac99d40bb804e02b408380bb0ba62564448894f243e00145c08b8d074a1b6c913843b17062e545bf83bb0d8e14544338b92820f009c08380ad01772e342df80ba820f009c4ac8891000a04345c040ad804e2b5a014c5890bea136c09a8029077618442ff8443025e0ffca0a8561015a11fc3d884770dca1a5c34e402980520f8427140eb87761382062c1650c310206075861880b32bbc41b8af0804f0e9c0028059004e0314040810702160f8408884eb09fa2fb2088c059004e031400283a70102041c08583e10222170c0a48bf4822300141d38059004e0314083836907b623fc482921f124e25241008c0e821708d4603893505a1041e0408bb917862eec2ed84eb0b861fe41f08f73021625344a78959176a0ef41e083bf127a487c4488315176220b41ed85fb0e661a043ff8b6704ea15940e382c528e5020629385bf01d608045dc83690b1e0202075c94f12b2487c44883db06d23aa45e140c5800a2b6c5728aef040a06341f08ae0804f016400283bb09c203ac08380c5000a01641dd84e101d6041c2ba8053074e042c090859b0b3a009c09a83e10e8202f40a683c307b223f44818905243a0614456892720360c9408081050bea0174088930d04ea336c25a808b245a065c0c987cd0b261c6c995414d97ee05261b485932009009e1d3878f03ba16a40138ba5179e164c5f78507251e022c0c98b72824301b42f9410b97762f141f083c3176a4cdc1ec41078aea0e9c2df80fd09d62ee460883690b1e0f0c19140fd8b7e149c393867f12b205fc5e240eb8aea2b6c578948b120a249c2ac8ae707c20482062c4eb09fa301c1f08bec80b300143298059029a03141b4930d07b609d447f8905243e249c9b085f51832164c09a93eb17e9031600281830299016600280590ca60e9c0a4817b04ea03140d88537182e14dc6038309174a179c302881f0ba6041c1b485f70afe0f6c2cd859d0b2623f447f890317de2374477888d01d602f445780dd01fa2f3c3f58ca904be21a207ec3bf021503ae30285390e82158408b816901d62f3c3f5835b01fa07549bb83531f223af2075c3a7077e0b5c075833d05f2201c1278754836321bc96481a7180e306c90b8c16834f04d466d84bd0e8103165e08bb9018a2eec1848107062905ee986817a833f035c20885af085105ee0028bc1177203145dd8309026a4bcc79183150e820d641b6836312a60f3c5b38bb1115a05620a4c00500b2194c2df81490c0a05ec0c1c06d012d05fe448833e82f700145e08bb9018a17dc184836d06c60c545b38077176105262df83bb000a014c02c8653074e174c32181490be63dcc5e08bb9018a254c1de83c1077e17dc456831517620d641b68b67038e05643a0816702b608b41a9817387c6182a0acc1bf038e0eec2e980bd01ae04040a881d501ba0d3422782be829b2f045dc8607178505261dd85bf074e190c13a85f31ee6253c4ac838511ba22441ed81490936045c178927482931e7c17986d70eb5016632983a70ba62bb402c8adb15ca485c4c28af115de0eec1b492f30bee09d42df8ae7026a189c0be412b829a04aa0a3cbc1178a151c18a413b89d63dda09ccb9715ae24945c541218242184c570412588322e2a08ecba117f22e244668c04821b522c5cb400986d20022085c369074a0b5c19e823302161c2c3a8875304a2093c403920e82170f3c44182bf0f9606dc2c140ed879a0d5a062cbc117722e047f38bc48183404c17b91de815f2cf441640ad81824a52046cb05015e2cda03fc35f0fb2195203dc939073501de3f5806680e31eac16b835f05fa205c08c893280db0da47fd405b8f56016a033c37326ed016e1af8972807f2fac5e380c517bd00a63b08b6080331b3427a86590bd900161758029000a00fc2ec858900324b5479185c315de155c27e807e8033006412480bd000a00a4133895312b222b444886ef00ce2b7a014c2eb003204e4002803f04ce1eec4ab944f00e61ae403685c1049202f402d802909e62f7456f8f23052a201403b402980e62e145c48589100a00a2036c019289e0bac03989570f7604e4002803f04ce092405e92d500b71ae41da894d129e256447988dd1122016c5c28bc7082a096c3ec82d5032213c49bf837516d500661758005007e17642a9826700323b6c11a85f112b22244377800c80330ed41758005007e099c00c806d0b7e24dc5738be1078214b4551850111fa305c90e870f0f1d01b600c82eb000a00fc2a98edb0bb2099c2f8895312b222b444884b915be04cc3a080bd00cf0c4c5ef401985d6001401f8267171a2b5c09987410c3202f44a988ad0626))) (q (ReplayFast.packedGroup 6 0x149c0778029000a2ecc00c8be7018613dc26a8be90776014c2fa81350b9e2fac08884950181006627b85f512a622344a7892311ba030c366865709424e6c3ce83fb055e0062014c01115bd003600889450019006602e8036801b0044077800d15be030c27b84d517d100360088be101de001400880271a1e0034029801909f6010c56f85f112a622b44a784f7018610dc45a88ef11ba2ecc3d580290b460fd403881e1014e1a6404b81070cbe00fa04bc9f1173a041408080df01c60692038c93116d5010e2f8894f00862f8427b80c317662f6c3d583f10b45010e45a8b1516622cac3d584ef07e214ec44085a28033001400680ef0022009c00c849880531eac28b811925b900665d989f115be2f9c5f083ab018613dc04b86cd129e25443a18485020a040419d88dd11de248c445805d0e16096c05f84a106b6010c0388bc6801b0044036800d0022009c68780ef000a17541dd80fd003201b42f88951111609d45d98adf17c2016c5e380290d8e2e742538bde80532f8402d8bc70f5614845f58b9d0fa64a3c409836b16d500660028027002203bc07e84371a1e01b42f88953115a253c46e8bb313e22b7c5f38be101620eac06184f70d9a006408d8119017e00a408240fd9a1e01b42f8894f116a09d45d98bdb01022f82077c011004e2f7206ad1cb20b642f2058c5c100da2ecc5f18be717c213d403d930681031eaca1f406d8bb2247a02cc1690e8100a6080805d034900460088027000a2e245c08029172a4d844d28927024900a6008802717122b5c27b800517020e942e085d5005209d402c85150b2604d428c8b870e82178406d80b505ea04e202cc10b0be900a60858f22802300a42e0806d004e0014058808101aa016406184f706d20f6c47f89051246249c2fa85f301de004202cc5c115de01641b484c10f522b643a5811f029902c601485c100da00142ea83bb024202c40f080d502b2030c27b833f11fe240c4828923115a249c08081050bea17cc02e859f0946127c35c86d308aa49ec01b886501f9056606a81590972522c56c865f15e103562e080d50186097427b836907b623fc4828923124e17d42f9827d01df167c4768cda81ab170457683690d9a13d41ed88ff120a248c49385f50be603542cf849d19b502c6002806d005204841dd85d50b8203bc06184f701620cfc47f89051246249c2f9859f093e128c1f786b919b649ec43284e8816300a407784f7000a01b40908053004e1a1c05840ef800a01b4014812115aa03bc0acc905124e10645724121877617542e08adb0186097427b867f17822f14090865f10ca23fc2298314829b2f5c4cb8adc823b106457286a9182102c656a825d16f100a6002802700da047464c8bb718062b8c014940901621e7c340874d179500a601489a5124e1fe45fc411d8baa207c03683a7004e00145db836907b623f447f8905243a23744778927029a04d4a04851919b61d043cf8051017a036c834920f016a064c17a853d16de30142eb811d17f216a49b2945f17961c2c9c48c00829b2fec368855881632b8c602810d0cfd0236106837880db01b413a408b8bb2022a036c06d029a0014040873f15de13dc98640819786265c56d406d810209d41dd814d0b9e023400280b100da02b2058c5c1016204820a6c02704ea00145db8ae3261a04362758bf8810309d40028027011a043476d8937074e17642f8894f12b2487c4488029029a020460c414d800a17541dd833f024312e41d38adb062a0974a1b8bc10d8e2ec2086cbb717fa2fec1b48ffb0c3102ee6158c17018a2f02046c027000a435c046827501760f0c55188fd243a443205dcc05178a170427b8120811b023413a40ad8b824b52046c02715c62bc42e0819c81171624394402992be1aec3d78bb6804f009c5c2808b004e02ec01480eb02ca02b2014c027005205340464029804e02ec014808b0a6e2b7c04bc273012e2f82014c027017609d4014810d011900a605d82750116009c08688270c3200a459840bb8116009c002894f243e02ec075817b02b105fe2f380eb1042502466d8ab7081a43ac24387c282f72ecc5f483ab244e170c416941917c1056613a808b017603ac013800517661cfc5f440bb804e02b405d814d89f6053205dc0ad0176022c013800504e6181429b83bb0bce254c4468bb317ce2f844a283ab0f5605645e3835b0fd61c2c3a987510d0a1ae45b587c900ce1cba0acc60512a2222c4a788ef05ae0d7c409881705fa1f2c341811717b61d0465483810af102ee01382750bb202b405d814d97ce1fdc5f440bb800a02b413a8953115a022c0138bb317ce140405d81350e8202f42c4879d0202021c13681350e820eec1e784ab0c6205345ed83ff282a4f54097819e829b0f3c4a8888b12a62364456814d00fe2f1c1b98158817702b4013827517c216042df8be70a0227c40028bb300a625444458953111a22b44a788b5091a2f7c3d5839b0b96045c08d8119017649943a08fc5017a242c3ce810100ba038443940bb886e1a0c28782590a89022e0138b85004e001456f808b017605965f487f917bd02ee4a7921f17664d845f4408b8176009c56f939117d6022c2ac8be107c21fd45ed408b804e2f7c01383bb23e6044413a8605129a487449f8bc712a623640028bb300a613ac4748b9d0796022c1b981c702ca) (q (ReplayFast.packedGroup 6 0x224403682670a860106001804117d610e45ec406d8006051c49b807b00da48345ce407b800616c4194406d80062ebc00e8bea809b059400190b315da2b64578920d1366249c30c8ae70502060c571404185be0dc400283b1000604cc2ea906d25f609ec3754003809a00141d880411042000c1e7873302ba0a3c11e82c302361b8c976812312ba19cc188856a800701340028cf300060c5403683c1009a00142f185d90b12112c02680050bc601b4020807b00ae4bcc1b1878b17ae020661c862080f701b402680050bc6010424482df01824bcc310836d16f501b6026800519e601ec2e1806d00060c5402680050bc6162496a894d129e254c4958923115a2b7c5ee8bc709ee123c3ec8be1049202f41368bdf035606e407f850b024a255420e86cf006d01ee026800500821e345f4406d809a00142f1804109120dc416f824717ba2fa431087ef091e04fc5f0404d80f601b40068041009a178c2ec8003087e0edc04587a125321ae41e985890be2253c0888bc280fb0edc204924a80db003402685e300060c5403d807d00060f04036407d80062b6a036cbc302762ee2026c78d008301040408821009a01b400283cf1f76038c2f185d917aa03b4679807d0be617042e18d6081db0af4086404180da00140408821009a0f3c7dd80e30bc603b45ea810d19e60102086c95911222f9c8788b78810301b40028081104201341e78fbb01c60432076c23d07620f3c17f80ec821b00142f18cf3057a01f43838f2281db0ec40d0931b0d8a3ca2071c3b106e21c3407182df25f63b240d4408180da00142f185d9076233cc040817b0a6617cc4a6894f12462fa440c8bdd17be1b242948483273e0dfc3a480bd253502060368005009a20844be83cf1f760af467985e30762175404080b18b822f72040c53325aa254c4a8888d11162dac5e3878b0fb21472036c00317820034036807b009a08f41db80030bc61764040810301b2174c1a1813115b62f0c11a8bbb0a0220641d485f317723ddc8d3894d070e1ae43a49427050a120416084c681032edc34d8bc280db013403680031782003402683bb003609d403d800301621fb456d85010b124bcc0408363176102c6026801b04ea176403d800302b2162496a894d12b224ac4488adb176e15fc2fd8bb906c62d9c37d8bb080f7000c5d9406d8c2e0032026c003062a01b41e0800d0bc6013403d80b101da33cc46140ed801a178c7bb92f306da0d8c5bd86fd17ad02c62ec83c115de1624225407b862a0f0456d8bc3046e2f02026c00d00f633cc03d8003001a178c03683150162230c791895911220f6c0768363009a2f52076c309009a256444883db06c62f32058c07b001a178c0368ae315da13d49798363009a2b7203dc003062a01b456d8bc106122ee2036c06d00062ecc679800480db000c18a800d003601b42f185331e4625344958adf04da2f9c5ef84df17b9015e32684f7021900fe1e788210fd60ab41ad40318c16074492488a701d900262df807b0ab1000e004803f06d2015c075800d091a092c30b85e301b2040c2cb858900b2059c0f080f11e863bcc7da830f0006225c0184057801a006c13a803f06d200242ea86b300ae230c979405780121754359801b04ea00fc1b48ae315da13d4979404180fa3c8a01fc00d007e00240208adf003609d42c485d507760bac35987ed00ae3c8c4a7892317ba4a6405e80b1173a06245ef808112aa025c1f792a8816317543598be71e462534495894117bd020694c80bd031208f41e7812b060610242fc81d1097e187a01fc00d0082006c13a8d0f25aa2544445894f116a162400485d507760bac41086b301922f845ee8be701621eac040805b022e24645ed8bc70e822dac05383cd030a0dcc2d683e3034608c4116803f04c506161b9844d081205449c34041801203ac0c1800d0bc6040c85581170f3e01020c1c3430019006e00d800c8013003400d82750e7e0022045c23d079e1ccc16192ec801300345f4801b04ea0da42c4808b0012326421f942310e2466a004c01b001209d2045c08b046a0d0c64c408b874a022c5d6417b992a0d0c69040fd8b8603f20b2c5e3001905662e085bf19ad0536286847e827302f402c4129a5921b7c1dd82c5253200ec33681cb0d1e1b9a092c5c1273e0854126412186e6071c91c834f26f60554951411f82de0cd42a4411b85864962060c82501821ab208cc6f70dca17f2089c90f26b600b2020cbe10082126a088d21f0199022e1e0808a821721342bc410187721bcc43283d1017d03f62ec84c881ef16c431940ef850641ca071c3710251033e0f080f681970da42d040c1891a18ea01fcca7007d02fe43285a6812f044c1b240718b9e09a2021c5c7038900fe1ce8798804f208c2104003819e000c065401986d6233a008c2e90b7100360088b850032003409a85cf0022009c5ee8adf018613dc2c4859309aa09d45ed8be90a32336c2f0874107de036c05a82f517be0f7c08e402983c2064c1699086803303bc01484f70bea253c47788dd0186135400681350a4e0044013800517662fa43a0801917ce00fc13a940919b619c43cf87b700a2104c5f588e300e2029c5e38373279d00fe008800d0a4e03bc0148005176600645f380c309ee13545f485f512a2222c01f855f10ca2f1c9c2835f0fb22b0201fc011001a) (ReplayFast.packedGroup 6 0xdc61480030052309c0018cc900120eec02980050f022e44605800d01d6219405f8bff270a4b24307860301861f1435c8129068e2dda006c00317a61f643c083bb0baa309419384ed11fa23fc481890111e6237449188ad111a222c4a5851d00b601fc0a0814502862ddc60a8bf3026a4a6405e8105001a22bc5ff80dd01c2020c09e84ab01a64f5409784a9005a16bc2b380848053000c6138003001217541dd80530d8e00146128b9106d2302c2768029182a4a6409580bd07b622bc47f890301ba039446e8923115a22340068bff0bfe035c0a880308053000c5c88009077617543638585007200a45bb403980060dcc0e38369077617543638c2507b623fc48188dd115a22342ad8bff07760dcc01c874102ce056c335817300cd00e61b981bf0776034c06b80a303aa05cc3354037800600746148003006e309c00180090e2a025c66482d5079e0edc2a985d50202185c28680050f022f4c61287d91a961b6c47e8903120223cc446888b065e147402d81b716ee305416092a924b2452c1a5913c806f000c613800300121c5417283b7079e08f418181010c2e1434002803725321fb405e84090bf2074415f836901ba247445740378006040460a8c2517fe302c1b485130b0a17146a584830bbe0f6c73d8e7d0b4900260048037001f000c0078aea806f000c5df4033a44e2d5200dc793092d0026001800500120eb4533801b17522bac1b48803133a086c2cc85c911fa30545ff892b07c22fcc60580e70835006e001882710e2002c5ad8369195a200c10d8b090b922d541a18b488013006c0018c270012001400e826500060f04614878d01d621945c88bff2592030c35c937d11ba23fc193401d80062baa004c0090006309a004c0090037000c5d4400d87f61b3427c82af0126128401b81048013000c1dd8005074a28545758c2506d2007447e88ff1206240447988ef115a222c0048bd305ae1f6403f805b0f2e13c44a58bf3182a06ec5bb8143014e04d494c80bd001a2ffc06c9415059e153a006c4f91efa041406f81a5006600d417c4009800600146128aeb003a240c44688fd125623941e083211816177c38c80e709da250c26f8751052649143a981fb09b21c4c31186dd00de235c0e140078006002c599400597ca000e01c8005001a01040038003030633cc21f8617046a006c280804908e62f0a001c007078605940018c991065000e00480070786003400180570b8224dc2ae8bb680af20cc0b24009800e09940b24007801a05940398007030633cc0048be8800f0014006816500ae01d411e83b7176604cc1b892fb000e198a02bc07300ad01d60018bdd0b1a22e4354405782ca2fa402b80fc80e700340028617000a003405885d5076e01cc05485b30bde2f7432380d109ee01b403a4073918601ca03ac1650bb2000c2f9894d243a1632039c1650bb2000c5f38bdd17be04742e0894d129e487449584d280830014006816500060104602818319e6185c60d8bc5018a30ba020c1650bb20014006823d076e00e400185c109ee17cc4a78959243e22445f58041185e03340cc84690d721e7c61687a105860344096827f00e62f144be834517b243c45be4073800a00341db816500061b6c0628bd9183601b409a86490a9901060018005001a05942e085d9007213dc2f98beb12b222441db85d5008202a42d985ef0c8e03442fd806d16fa2f644b686db178901060018005001a05942e085d9007213dc2f98beb12b222444a6892b185a01041ed8bc506ce0e945be80750df63042036c23d07960c0c265804d858608f41e583030236074c159854b04fd00e6026816500e601b40c18e4f0b121f4c01c406d82ca17642c480b700da17c2026c07b000a000c00681650c2e01cc026894d010215740568b16810316245a3910080f70594039826515bd01ce0018af080db2534026d21d08922b7a024c5dd07860ca2002c00d000a000c5d783150bc609945ce4009976603145f0400580da0f240248005001a178c026800d0bc6000c004818300e6326431240738bc60f247d880730a622eda039c6f50b8209945ee4009801a178c10485dd00e6040c6798117180e00245dc4073801a0f242f18937106501b60248003001a178c2ec80731836060c6028beb0b8213dc2d885f31eee2564448806c80e700342f180030c32256444880e300db00340028003185e2fac2fd80f716fa02045e2404980062bc41e48049001901362e188328093178c0018af115be09944198adb0b8233cc571400580060134002829e803700342f18cf3017500160028183003500160b2801b009a0124002826700e601b411a854280e7099c0018c1b0c322564448807301c630ba039c003183618644ac889100810126026804900e608d42a18315175a03145d24073809a006c024800d00db1404855879f00da2e943fe849a80db150c10485bf180d01262ec8003175e306c5e285bf0b0201ec1f9401b80da000c00d90d7009a01246028baf018217049888959112203b4006800300e609c45ec8b7d21e22faa024c0ff0a86012464c40ff862a2e842e0807b173901262e6800300921ae41dd868a8183000c5e28c050b8201ec5f5406d8006006c86b804d126e0b744a68959243a224403682670a860304076c1b301c721fc5f540c18006013449b801b21ae0b744a6921d12b2)))) (q (q (ReplayFast.packedGroup 6 0x23f490e88491851021606d802d07fe4bfc0344067804205840b3804310ca1d14053807b013e10dc3a080bd010e004c029800904ea336c02d87670efa0b243b983f7272a1e7c82b8067010a0ccca3d825f1d9600141ed88ff120601ac4568105010225fc0f18093212245dc0f390ce8127000c29784931aa502160b38741013e415c0048275014e01ec043801302ae0f2c30680b3057e06dc00283db1206236404081f70107000c3fd408180062dda035c00311de237458e8b0904762bf2033c003212a45d48c99195230a3ed4267850280b7002421b8003222e44648888ff1121214bc9334043814e01ec3a0801300a60eec2ea800904ea21bc2f3804308ca15dc80b851f00d1010e001801305a6002413a8cdb222e420488c91111fe20a5c342852f19010086001801300a60eec2ea800904ea008409a85192532336c0b7805102aa18144878cc9050e02d417a8ec110de15bc2b8847d0efa00e611890811dc2446489081f300850086001801300a61754004827500b6332403d8155046208b4083816f039a0b3c0988171024e00b43b9877d122e211c23f806b00720a0c1b4802119b1016e009805307761754004827500ce211c02a8605086e10040b7817100b61bc428391f3286a1314074818080b721bc02d82cf0101016e0c7861b0a3e016a040d1172232201c04240678102020c033877d012600ca033c0810106004c02983bb0baa08c403a8067092a024e0f882832322115c8ba40678006004c0408053046201d41018083001209d49d1883100ce02340b7817101260a0c07782551869024e3b2831f0e2d02360a992a480cf000c118806726a205c406793551869020e00980530776207c004827510de179c04182cf05a60f3c083822d05462284431933d040d020e001823100c601d48c88ef508aa45da040c01300a60eec2ea800904ea10dc23f847b084e109404088650a0e12543b2877d0f3e08c4041808d02aa056c97b874126ba0ae2046c01300a605bc0b880848117000c3d64085a69e420477091190f8e3cda041c00304620aa4067801915f90206004827510de14342f3860502de04c40b88127005a121c934883109a101fe770911108a2445203ec07b00f9019e03d82c900ce3b8483c807480fb0b2488f407b8006061c667836b18a901d60018d07194233540ca8c5e80e7338488f406f963a2ccc594865b0b0501b60018b1d06d22cca035c0031a0e0da466a4067800644648448ff9030e0bc46674061844e1d1c118405b8bce042a027c5911901010e0018c8b0faa312a01cc0031a22341c14180208067000c5f94029800603ec00f8c5e8047000c58e803316b9004e00482750026008c014886b003a003421f82c300720edc384838d2532336c14380d121d61914654949d022500e6a0480488053008c00983b7001209d40c485e70d6e00e4006802880730b0c399867500d61e12014c00300722d72011c0030026185c004827504de08f41db8005003a008c112896505861bcc05485ef0f3e519c0c8804f0c8e03440368cc900861f7c66d828709961a643c18afb0052405a021c79f0baa03243e2848b0f2600a62eb800318522efc3f18bd2804700740098617001209d4137878d0bce143402180c900461d6c37c85fd110621e42fc40238006207c2f385d50192008c42383b703121e34014823d10621e543e283e30e72191c16582850fd6102465480630006309460a8bff17e6352c37f4043801209d42f383cf04de175440f823d076e04d428c92990d024afc80b9383023e4bb4160837680831e540894013802601041a18003000a299c61380431829015e002802b800600aa024c003026d01060018013000a00ae5338bbf184e20f45ff40138006007400482750026508c1a18103215603249d1811701e200ac0028bbf175230a460583a506d21c02015c0030f3e1e34397873d199200ac5df8bd3074a0232015c003196e348c68c826d1f7100a600180288027007400c800301e2004c664801d0f1a14340028ba9184a302c6a580e71f6604e44574013803a004c00cc00317522ffc61482ed1815004e004827504de1a043c6835b0fd60324030873c801b000c4444009801e000c5df8003000a003400480410026332400c843f0f02012401587a9009b0eb41ea8057043900ae0018bd2803300343d48003001a00140098cc9003200ac00183ad0f020124026821d07aa33bc02bc59d0e4100ae001801319920104002800d075a00242a9878100ae00ac7f983d680af0edc1d6871505aa022c4ae87a103221ae417d88f11f9100660018b4916521ea42e4874c802700343d480090082004c21f8005001a209c00e803106d210fc0248003075a2ddc3ae801917e60f8460a821b244e0e0c997404980062e42009c00d0f520074002800d002601241b4804d00062ffa026c6d5018616ac4af403187960b140e38373006221ac8b6937b02421e5434a87c08093000c1d68ca506d21724057401380060104002800d075a004c087836923f217241328d5e8083003401cc003104e21c401bc00b15d500662c581490032236c4ca40318e660f3c16281c706e61dbc6b782b70fd2090c49083a08027002439983b7047a1c5442782c3009a022c17291c900fa004c85d895c8053087c005400d801a0994002401b8baa4e1496493a3072a006a006c003003a) (q (ReplayFast.packedGroup 6 0x1a840a9815500720b1489140399df200cc94f845b07d2463a01ac00904ea004c0088001002a009434c86b50106427200bc5e710421c242e781350a32336c29e8645002e05aa012c00323360094016c7090fe100968d0813500e220048d64021a8121fc200cc5e710421c242e781350a32336c038840507c214f400b827904c205f200ac003006d00060018011001209d4832887110d6000400a875f0ef20064a0480728033179c38484af026a336c29e8863071e05aa00ac0030002002413a801110d6179c438874520ca004c00a816f02aa008438480190b9e146466d817f0fba0bbc3ed8645050e19d467f87c100a20b2461a861526a90086001816f02aa502467091971dee467c803845f1a0e335469c8d4319d214ac3a6401982de05542f387090b9e146466d853d05de416c87d86751e4900560018171026a1c246708f45232e3bdc8cf845f00310006008886b10e2004c0048275086e00840a98155000219e43b587770ebe1de434c868d002a04243d290bf1dc2445488e80f1006a079496f8f988003000c0048013002221c4435802102b609d42f38001004a502467091971dee467c03e9007051219d411c815f21b50096001800904ea053c0ad815502a6004443585e710e241940098709114a0b2c28c8cdb00e2101c29e81130fb6429433a80f1016a33fc23082c913262bf2000c003029e05540a984370e8a0784012870919c23bdc8cf80011e8a035c016905b00a208c41168417058a0c5a016d19f232e11ec2b98801235100962f38cdb00e2416c8528675045a109494f4021800610dc3a2816f02e204d43848ce11e8a3bdc00c919f00371de488f4019800207840f9884321350006000835512d20c1c42691a50c9e025489c909b20b645e2008c003001209d40089385259218fc00c8cc900da01ec0aa800b07fa006c0b78045014e0a1c02f401b80060044964801900da002c36f800904ea33240aa807b270a18fc1dd85d502e204d49d187c507da1e542b4825f06a60d440e6839901e225e200cc011270a4b2431f800904ea00640b081670e82006c02f80f319b5006e00c81670e8205840089385259218fc00980530776002413a80a7013e006c013802d00420b2401c8497009602840124039903e1e5445080248053000c6144025804a0202010c00904ea004c0298011270a4b2431f8019003605840b38741004e00b41dd85d500b61194237857b06f61e1a00dc003014e002c02182d3163a2c245ad925f15f900660088019003600e40ad8021270a002413a92c90e8203cc66d93a30072053c0aa82cb02a6004c02983bb103e00ec3ba802911424a7a01dc01300a6002413a823100ea023411f4039a5921b7c1fe93850c7e004c02983bb0baa002413a816f026a3ebc9d183ed0af64b04284802903164602014c22d0051006e0088019003600860c591228037004496480190dbe0ff41dd800904ea006c3ba943508fe00ec423401b801209d400880190042056c3a0802702aa004c02985d5103e006c28c85e1121e02d42dd85710071006e004827500220064010815b0e820ff4423847b0ade006a013c5e70ce2006a010c0112592006436f83fd270a18fc009805307761754004827502de04c409a872527461f1423f847b07da1e543ba809b084e044c13c80210486009c1e58038804308c40ed83530071006600180370023000c004827500320f8c0088cc900da01ec0aa802108660d6c43787770ed61de4347875b00ee017c2088045042201841434077801209d40aa816f02e2468c408402182aa1a64437835b00ee4c84397875a802300641f1800904ea0044432876b0ebe1d6c010804502c200b4953805f19b60a1c353857b0cca51ec29f80ab00c30d34166405fa7461f143c88092805b1a3423584710af6336ca3d87e50f89008600c80110ed61d6c1f183bb001209d4010802d00aa3ebc94c816f00a21814209402d8042006400887790eee01fc01940218026004400c87790d32014c0419080802300641f183bb103e004c004827510de179c00882d304160b3c11183cf05ce231c010812702b601dc163802d05360c02010c3cf0bce0eec2ea881f02de1d040aa805e8023002413a886f0bce00641f1801300a60eec40f8061008600842368463013a1a4411380870392071c1e7802d02de1d04302814f05b200443d89408813b118c1f18877071242943028846810f118c1f18691044e077c2da85190a3e211c3e284d080c30f8c21586a30c3a199c6a2806080bf18140a780110a3e1f8417a826110c500b61dd881f0262049c0ad802d04860b1a010c00904ea00641f1804319b6004c029908100424442021c161014e0e22010d117086e0f8c770802102e2056c79b83892066078402f819b04a64d3a010c003222e32cc7f840198006004c02983bb103e002413a8021008a05840b3874100863324036807b02ae027406b802d0166021c43280a9058a0062054c00300f6332411492c3085d021e43787eb00ee0b3c2174043808600840b38741017a021c04b80328147000c64f87d1199d025e001800507b6240c456801d09ce0412049d0210af5021600c801c80df000c03740679fd2036c05982c68087000c01081670e82058402283bb0baa004c0048275014e027c03d804310ca019c232857b0f9602140698847202e175c002810f07b6) (ReplayFast.packedGroup 6 0x35c4a15802b095a045406b4035a0b610dc2f387710efa1184283857b10a200d479e91611dd2066c845403582ee01440334025800600340048275000205a40b1886b0bce0084009887102da1c246708011000a0ddc0f084370e8a11fc23d87710eca1df4283802b004a00c4019d12d22c2459c01e915a80633d2c7ab8f2d1eba3d4c32792ae804b0f3c0bc92ed0ace02cc1224011801209d419083730d6e075c164915b1ffa410486481ed210900360019065000205b40b183590026002413a805300b202f4006886f0022502428c8cdb0f6e01440188287131a12ec2eb802508661de4014820f0d1e1044019801d0c6203c404b840308b60a345d44029a67e4ae42bd4025800600041ac8013004a0014045810f07ae23f490e80290c5e491a012c003001209d4a04879f000205b41ac801306e600d4045810f07ae23fc46e88ef00d60094040808f012d00d60018b331a0e3154051808f0d123b42018c00100b2002413a801119b60144a0488310f621edc006886f0776419400983e1010a036c83484cb016606d434f84110cda0dda008c00d10de000402c816306b2004c004827500220f8c3b587770ebe1de43ad93a30f8a147c3c885790af600c402a92a506fa514a018c0030cf2118c34c8ca906fa415c00280850572022c08781b707ae240c46c8081010607e2008c003001a21bc0008059077617540b680110eb612546b8803108fe2fca008c003001a21bc0008059017a004c029816d06b21e7c0088055006a0dcc002808b0f020f5c48188ad006600c426d877d045606dc016806e806b000c437801b0116043c1eb88ff1206237447788ad004a01ac01884db0efa00b6395810508be115c89440258006328466a823b18bd006e0018b331a3e341c3ab8c54802303a49d1800d10de000402c83bb0baa41940b6800904ea0044a3d90e30a7e02cc23d847f085a141c2454011800201641dd85d5001209d46548011108e01a402880d300810046001800904ea32a4000805902c6415c21b8831001a21bc05e801300a605b40b4835908fe136c3b2877d0a0e021400882b906ee06dc0f0806f000a022c3c083d7115e240c4568029020a0174012801b225e45740638ffe803720043ea8035003500963a29129229e01e444d865102960252008c003002600041ac800d00b221bc3be84db0012058c418879f017a014c0b6816906420dcc002808b021e0f5c47f8903115a00b40358011010204140128035a25618b48ac402d8006043c04583d7120622b447f84db00d6004404081050112006c012c1f31002423200dd12b207a02647fc4011a29e3b9403c81f3010100360008059077641940b18013001209d42f3800d19b614dc34092bf00a22144033400d90ca00040b1800904ea009400683e308561874109400d800600940008059001a1d6c6b88865001209d42f3801300a605b40b1801106ee018c1ad87eb00361cdc2bd825f00590046012800100b200343ad8d7110ca002413a801300a605b40b18373002204642888033006307c414180310e7611448df403188ba3f02008c5e70af6097c00888830e6e00b695284d128a500960008059001a1d6c6b88865077617540b68163001209d400c83e307120dcc01288510bfa1ac435782a4804b000c000800904ea05b402c875b00320f8c0b186b90bce02f4009857b0af2119c28f8091110600145c884f31751006689f847e801b000c432800100b2004c02983bb20ca05b40b18169001209d49d1800d00aa10ac00c837705a6018c1ad87eb0af6124400d803f073a019200dc00305a6075c6bf872b18bd00669d18865000205a40b1816d20ca0164006842b00aa20c43cf800904ea004c2ea835906e600643e5884d003610b4019802509521442012c00305060094045878107ae2644480402580062ccc69184ff21a5006e001820317e500662bd825f0a1e4a94765945280230b3c699400d81d2002413a85e70baa00341f183890d2e17f412f8792801b03a49d1800904ea179c2ea800d0a7e11ec23f842d09521432006c3bb0baa002413a825f19521e4c08a806901ae0532000c0030026002413a8011000205840b3800d0032332403d80a7004a502466d90eb00350096001870919c240648ff906f101a48142f28211217a02e48874019801a00040b08011001209d4012940919b6191487587c10af6183c1ee40178032005a012c00300590036001800102c20044004827510d60034664807b0fd6029c00dc2db0af50036008886b10e200040048275001a006c2e78519008e05fc143401b80060044438870919c2006c001800102c200443848ce1209a465c0b39007001a002413a886b10e2004c8cf83070fce1fac0128333110a436c84d81e7009e317a012d19f03c20094162911e804b000c148911f21b61df4842918b065611646838ca119aa01346a1400d801209d4008886b0bce00040b381610026029c05281ad001a008603892be801b000c3848ce10106426a000c0030022004c004827500023324036807b02aa00340b78171026a1c2467080211ebe3c9c07a803101e23f72010c003001209d40008cc902aa05bc0b88175002201b4006807b10d6468c1ad87eb000a00ac3b28759053900060018011001209d40008021000200440098015001209d4012803523361c24a348639026a336c307816f20b6))) (q (ReplayFast.packedGroup 5 0x6c66a8d391a86043c10d401f8032004400b8013001a000400a816d02c6002413a85cf0a32336c38f905b0af64b0400f802306e60202011c00306ee001411582c5172230a45df8bd301962ea200cc00300220034000816d02c605a4009800904ea10dc00c940919c24064902906f1e4e008c23f83ef01aa07cc1f340238006004400b8019001a002413a940919c247fc000816d1e4e48140b49019002a141c04282890472443c0118377058a0122011c3411002484200cc011002e004c0068001002a058c0b4800904ea1c241988cdb080a01c41f08407293a1f042bd8ca9010a044c30a846104861e243bf82c505460a9c1bb81eb0745005e0018013001a00041ac8011002a05b400482751f16005ca048ce1003200869028f2723fe117c0154019801209d400680110002005400b940902da0064001826b01e233847938fdd23e203e400e4019801a004400a8507001209d4006801504d6015a008c003001a00040b681630026002413a805300b24e14964801919b61ec40d380f3002250d424b8036802314344628fc7092e15ec008867304550066001800d270a4b240008059077617540b681630026002413a93a301d235c41f6857b00324a94a2983fd096e002c07d8b3e80331754006938527460eec07483ed00024b2402c8d7102da006423f877522ae45bc400915e80231114040400d800600040b6816302d20d64009800904ea0034438886b0bce0094010870919c200443bb875f0ef20d6c0158ee922a6116c8a4401180060094006886b000205b40b1816906b2004c3848ce100220ddc0f08023005600b40188f1f08b23c52018c45f08b64792016cf1b23ea11748ef402b8006341c6508cd51a8633a43c0804c8047000c670870910e21dc43b2877d0046416c016802b0006327c68f8d070b220952015c7810056456c774845f22a500b625a82768047000c67087090e8a008c018803322a61cac22f8ee88047000c26d8ce1017a001464b878107ae23fc481921f115a008c016802b8006328466a8d43009a33a2012c00d10d621c4000800904ea00943af869906b60dda012c003001a002413a800102d2058c43585e700423384384887120ca05b4009801106ee07840128035286a11f421380390056174c9da840102fa0e441c981130dc2121c1f5851f1fdd00ae0018039001209d4009800102c605b4832800d10e221ac0b485e700421c24670801106ee078400283590f02325c1eb88ff243e008c012803500560b14a1589930c8231dc20b40398006002413a800102da004c0b19065001a21c443581690bce00843848ce100220ddc0f08005004a00d423e842702f2) (q (ReplayFast.packedGroup 3 0x51a4257863919b6183c2bd802904420c7c00e802f203e2b32005c0030d261a640d7800b2812338400bc0832179002e38484af19b6118c2bd400784420122002c011001a00040b18059000a4b249c283bb0baa004c004827501e6336c9d180e908560fb41fe857b28a64a92002c003001209d4009800102c605b4006801100b2001c9c2879f017a4b241ac800b07fa062c3b6869928a6001482b808b021e00bc1eb806b11fd002e001800d006d001e00193850f3e3e2c0138377000e002c9418221163a2ca48669045065a16da008c003001a00040b683590026004400b8019003e1c246708021240a3c9c8ff837308be) (ReplayFast.packedGroup 1 0x3c0018013001209d4000800d00220014005940919c200540038376802b0dcc35a80168017002413a80130002058c0b6800d0022001400a800b0e12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42120 : (runProg 6 (evenMask 217) (s42120,get4 s42120 0) p42120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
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
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h60 h64 h76 h78 h80 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s42120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3060 60),(R (R Z7237 u24 24) u64 64),(R u1 Z3 1)⟩,⟨Z1017,(R (R Z4220 u15 15) u79 79),(R (R Z7832 u64 64) u108 108),Z1017⟩,⟨Z1750,(R (R Z5281 u15 15) u79 79),Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z6272,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3325,(R Z7501 u24 24),(R u65 Z129 65)⟩,⟨Z1144,Z4553,Z1144,Z1144⟩,⟨Z1871,(R Z5398 u112 112),Z1871,Z1871⟩,⟨(R u60 Z2643 60),Z6608,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3616,(R Z7613 u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨Z1337,(R Z4797 u72 72),Z1337,Z1337⟩,⟨Z2050,(R Z5708 u96 96),Z2050,Z2050⟩,⟨Z2782,Z6842,Z2782,Z2782⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3827,Z7699,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1472 29),(R (R Z5209 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2243,(R Z5868 u112 112),Z2243,Z2243⟩,⟨Z2888,(R Z7088 u108 108),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 (R u93 Z3147 93) 109),Z7322,(R u65 Z27 65)⟩,⟨Z1033,(R (R Z4240 u15 15) u79 79),Z1033,Z1033⟩,⟨Z1789,(R (R Z5301 u15 15) u79 79),Z1789,Z1789⟩,⟨Z2522,(R Z6449 u24 24),Z2522,Z2522⟩⟩,⟨⟨Z177,Z3375,Z7531,Z177⟩,⟨Z1180,(R Z4603 u112 112),Z1180,Z1180⟩,⟨Z1947,(R Z5468 u112 112),Z1947,Z1947⟩,⟨(R Z2678 u124 124),(R Z6672 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3651,(R Z7641 u24 24),(R (R Z482 u12 12) u14 14)⟩,⟨Z1360,(R (R Z4838 u72 72) u96 96),Z1360,Z1360⟩,⟨(R u109 Z2122 109),(R Z5736 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2804,(R Z6873 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z920,Z3876,(R Z7722 u64 64),Z920⟩,⟨(R u93 Z1497 93),(R (R Z5226 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2305 45),(R Z6028 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z2947 60),(R (R Z7111 u24 24) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3211,(R Z7340 u24 24),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z4288,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,(R Z5347 u112 112),Z1823,Z1823⟩,⟨(R u113 Z2554 113),Z6504,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z257,Z3430,(R Z7569 u24 24),Z257⟩,⟨Z1228,(R Z4654 u112 112),Z1228,Z1228⟩,⟨Z1972,(R (R Z5561 u103 103) u112 112),Z1972,Z1972⟩,⟨Z2743,(R Z6747 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z512,Z3726,(R (R Z7660 u24 24) u108 108),Z512⟩,⟨Z1395,(R Z4864 u72 72),Z1395,Z1395⟩,⟨Z2179,(R Z5779 u112 112),Z2179,Z2179⟩,⟨(R Z2838 u103 103),Z6984,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z959,(R Z4002 u72 72),(R Z7749 u108 108),Z959⟩,⟨(R u29 Z1555 29),(R (R Z5243 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6120,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z2994 u124 124),Z7131,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3261,(R Z7370 u108 108),(R u1 Z91 1)⟩,⟨Z1122,(R Z4391 u103 103),Z1122,Z1122⟩,⟨Z1845,Z5378,Z1845,Z1845⟩,⟨(R u49 Z2591 49),Z6552,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z304,Z3533,Z7588,Z304⟩,⟨(R u93 Z1286 93),(R (R (R Z4774 u15 15) u72 72) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2034,(R Z5645 u112 112),Z2034,Z2034⟩,⟨Z2763,(R Z6818 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z3773,(R Z7679 u24 24),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1418,(R Z4899 u72 72),Z1418,Z1418⟩,⟨Z2211,Z5812,Z2211,Z2211⟩,⟨Z2872,(R Z7041 u24 24),Z2872,Z2872⟩⟩,⟨⟨Z989,(R (R Z4198 u15 15) u79 79),(R Z7801 u108 108),Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5261 u15 15) u79 79) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2394 45),Z6192,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3037,(R Z7176 u24 24),Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u60 Z3067 60),(R Z7247 u64 64),(R u1 Z9 1)⟩,⟨Z1021,(R (R Z4226 u15 15) u79 79),Z7844,Z1021⟩,⟨Z1754,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R Z6404 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z147,Z3331,(R Z7506 u24 24),Z147⟩,⟨Z1148,Z4568,Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R Z5410 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2648 60),Z6624,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3620,Z7621,(R u1 Z408 1)⟩,⟨Z1344,(R (R Z4808 u72 72) u112 112),Z1344,Z1344⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5715 u96 96),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2786,Z6850,Z2786,Z2786⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3832,Z7707,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1476 29),(R (R Z5213 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2248 60),Z5980,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2892,Z7096,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3179 u64 64),Z7326,(R u65 Z31 65)⟩,⟨Z1037,(R (R Z4250 u15 15) u79 79),Z1037,Z1037⟩,⟨Z1801,(R (R (R Z5306 u15 15) u79 79) u112 112),Z1801,Z1801⟩,⟨(R u49 Z2526 49),(R Z6460 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3392,Z7541,(R Z190 u72 72)⟩,⟨Z1184,Z4608,Z1184,Z1184⟩,⟨Z1954,(R Z5489 u112 112),Z1954,Z1954⟩,⟨(R u49 Z2682 49),Z6683,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z488 76),Z3679,(R (R Z7645 u24 24) u108 108),(R u76 Z488 76)⟩,⟨Z1374,(R (R Z4844 u72 72) u112 112),Z1374,Z1374⟩,⟨Z2138,Z5754,Z2138,Z2138⟩,⟨Z2810,(R Z6889 u24 24),Z2810,Z2810⟩⟩,⟨⟨Z926,Z3880,Z7730,Z926⟩,⟨(R u29 Z1504 29),(R (R (R Z5230 u15 15) u79 79) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),(R Z6056 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z2959 60),(R Z7115 u24 24),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3234 u64 64),(R Z7346 u108 108),(R u65 Z64 65)⟩,⟨Z1091,Z4308,Z1091,Z1091⟩,⟨Z1827,(R Z5355 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2558 113),Z6520,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3495,(R Z7575 u24 24),Z270⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z4694 u112 112),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z1976,(R Z5593 u112 112),Z1976,Z1976⟩,⟨Z2748,(R Z6794 u24 24),Z2748,Z2748⟩⟩,⟨⟨(R Z536 u12 12),Z3750,(R Z7664 u24 24),(R Z536 u12 12)⟩,⟨Z1404,(R (R Z4871 u72 72) u112 112),Z1404,Z1404⟩,⟨(R Z2184 u108 108),(R Z5790 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2843,(R Z6994 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z968,(R (R Z4019 u72 72) u103 103),Z7761,Z968⟩,⟨(R u29 Z1568 29),(R (R Z5248 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z6128,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z2998 u124 124),Z7143,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3312 u96 96) u124 124),Z7386,(R u1 Z101 1)⟩,⟨Z1128,Z4418,Z1128,Z1128⟩,⟨Z1851,Z5383,Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R Z6568 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z323,Z3540,(R Z7596 u64 64),Z323⟩,⟨Z1304,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1304,Z1304⟩,⟨Z2038,(R Z5667 u112 112),Z2038,Z2038⟩,⟨Z2770,(R Z6826 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z3799,(R Z7683 u24 24),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u60 Z1426 60),(R (R Z5196 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2230,(R (R Z5823 u103 103) u112 112),Z2230,Z2230⟩,⟨Z2876,Z7054,Z2876,Z2876⟩⟩,⟨⟨Z997,(R (R Z4204 u15 15) u79 79),(R Z7807 u64 64),Z997⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5266 u15 15) u79 79) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z6208 u108 108),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3043,Z7216,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u60 Z3074 60) u64 64),(R Z7264 u64 64),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z4231 u15 15) u79 79),(R Z7852 u64 64),Z1025⟩,⟨Z1760,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z6420,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3339,Z7512,(R Z162 u12 12)⟩,⟨(R Z1170 u24 24),Z4584,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1931,(R Z5426 u112 112),Z1931,Z1931⟩,⟨Z2664,(R Z6640 u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z446 65),Z3637,(R Z7633 u24 24),(R u65 Z446 65)⟩,⟨Z1350,(R (R Z4815 u72 72) u96 96),Z1350,Z1350⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z5720 u96 96) u112 112),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2793,Z6858,Z2793,Z2793⟩⟩,⟨⟨Z883,Z3860,(R Z7712 u108 108),Z883⟩,⟨(R u93 Z1485 93),(R (R (R Z5217 u15 15) u79 79) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2256 60),Z5996,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u113 Z2921 113),(R Z7100 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3195,(R Z7331 u64 64),(R u1 Z36 1)⟩,⟨Z1041,Z4262,Z1041,Z1041⟩,⟨(R Z1814 u103 103),Z5317,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),(R Z6476 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3399,(R Z7545 u64 64),(R u65 Z221 65)⟩,⟨Z1191,(R Z4623 u103 103),Z1191,Z1191⟩,⟨Z1961,Z5526,Z1961,Z1961⟩,⟨(R u113 Z2714 113),Z6696,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z3689,(R (R Z7651 u24 24) u64 64),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1383,(R (R Z4852 u72 72) u96 96),Z1383,Z1383⟩,⟨Z2152,(R Z5762 u103 103),Z2152,Z2152⟩,⟨Z2820,(R Z6947 u24 24),Z2820,Z2820⟩⟩,⟨⟨Z932,Z3884,(R Z7734 u108 108),Z932⟩,⟨(R u93 Z1531 93),(R (R Z5235 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z6072,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2978,Z7119,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3244,(R Z7352 u64 64),(R u65 Z68 65)⟩,⟨Z1105,Z4318,Z1105,Z1105⟩,⟨Z1831,(R Z5364 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2577 49),(R Z6531 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3501,Z7579,(R u78 Z281 78)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z4704 u112 112),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z1996,(R Z5606 u96 96),Z1996,Z1996⟩,⟨Z2752,Z6800,Z2752,Z2752⟩⟩,⟨⟨(R u76 Z546 76),Z3760,(R (R Z7668 u24 24) u108 108),(R u76 Z546 76)⟩,⟨Z1409,(R (R Z4879 u72 72) u103 103),Z1409,Z1409⟩,⟨(R Z2188 u108 108),(R Z5795 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7017 u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z979,(R (R Z4030 u72 72) u112 112),(R Z7775 u64 64),Z979⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5252 u15 15) u79 79),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u109 Z2363 109),Z6148,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u60 Z3004 60),(R Z7152 u108 108),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7489 u24 24),(R u65 Z115 65)⟩,⟨Z1134,Z4442,Z1134,Z1134⟩,⟨Z1860,Z5388,Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z6584,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3566,Z7603,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1321,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1321,Z1321⟩,⟨Z2042,(R Z5681 u103 103),Z2042,Z2042⟩,⟨Z2774,Z6831,Z2774,Z2774⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3816,Z7688,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u76 Z1442 76),(R (R (R Z5200 u15 15) u79 79) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2234,(R (R Z5830 u103 103) u112 112),Z2234,Z2234⟩,⟨Z2880,Z7058,Z2880,Z2880⟩⟩,⟨⟨Z1004,(R (R (R Z4209 u15 15) u79 79) u96 96),(R Z7816 u64 64),Z1004⟩,⟨Z1723,(R (R Z5271 u15 15) u79 79),Z1723,Z1723⟩,⟨(R (R Z2458 u16 16) u64 64),Z6224,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3047 u124 124),(R Z7227 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 (R u29 Z3115 29) 45),(R Z7291 u64 64),(R u65 Z23 65)⟩,⟨Z1029,(R (R (R Z4235 u15 15) u79 79) u112 112),Z1029,Z1029⟩,⟨Z1765,(R (R Z5296 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z6436,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3355,Z7517,(R Z166 u12 12)⟩,⟨Z1175,(R Z4592 u103 103),Z1175,Z1175⟩,⟨Z1942,(R Z5449 u112 112),Z1942,Z1942⟩,⟨Z2673,Z6656,Z2673,Z2673⟩⟩,⟨⟨Z469,Z3644,(R Z7637 u24 24),Z469⟩,⟨Z1356,(R (R Z4830 u72 72) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2110 109),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,(R Z6863 u108 108),Z2797,Z2797⟩⟩,⟨⟨Z904,Z3868,(R Z7716 u108 108),Z904⟩,⟨(R u93 Z1490 93),(R (R Z5222 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6012,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2934 113),(R Z7107 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3206,(R Z7335 u24 24),(R u1 Z40 1)⟩,⟨(R u29 Z1051 29),Z4277,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1819,(R Z5335 u112 112),Z1819,Z1819⟩,⟨(R u113 Z2550 113),(R (R Z6489 u24 24) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3418,(R Z7556 u64 64),(R u65 Z233 65)⟩,⟨Z1197,(R Z4634 u103 103),Z1197,Z1197⟩,⟨Z1967,(R Z5546 u112 112),Z1967,Z1967⟩,⟨Z2734,(R Z6712 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z501 76),Z3708,(R Z7655 u24 24),(R u76 Z501 76)⟩,⟨Z1390,(R Z4859 u72 72),Z1390,Z1390⟩,⟨Z2159,(R Z5769 u112 112),Z2159,Z2159⟩,⟨(R Z2834 u103 103),(R Z6974 u24 24),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z941,(R (R (R Z3982 u15 15) u72 72) u79 79),(R Z7741 u108 108),Z941⟩,⟨(R u93 Z1535 93),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z6088,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2990,Z7124,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z87,Z3255,(R Z7363 u108 108),Z87⟩,⟨(R Z1117 u24 24),Z4342,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1835,(R Z5374 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2587 49),(R Z6541 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3512,Z7583,(R u78 Z293 78)⟩,⟨(R u29 Z1261 29),(R (R (R Z4770 u15 15) u72 72) u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2002,(R Z5620 u112 112),Z2002,Z2002⟩,⟨Z2756,Z6809,Z2756,Z2756⟩⟩,⟨⟨(R Z564 u79 79),Z3764,(R Z7673 u24 24),(R Z564 u79 79)⟩,⟨Z1413,(R Z4888 u72 72),Z1413,Z1413⟩,⟨Z2199,(R Z5802 u112 112),Z2199,Z2199⟩,⟨Z2868,Z7029,Z2868,Z2868⟩⟩,⟨⟨Z984,(R (R Z4192 u15 15) u79 79),(R Z7797 u108 108),Z984⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5257 u15 15) u79 79),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2383 45),(R Z6168 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u60 Z3009 60),(R Z7166 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3320,(R Z7494 u108 108),(R u65 Z125 65)⟩,⟨Z1139,Z4492,Z1139,Z1139⟩,⟨Z1867,(R Z5393 u103 103),Z1867,Z1867⟩,⟨Z2628,(R Z6600 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z360,Z3591,Z7609,Z360⟩,⟨Z1328,(R Z4790 u72 72),Z1328,Z1328⟩,⟨Z2046,Z5697,Z2046,Z2046⟩,⟨Z2778,(R Z6838 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3821,Z7694,(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1468 29),(R (R Z5204 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2238 u108 108),Z5852,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2884,Z7062,Z2884,Z2884⟩⟩,⟨⟨(R Z1011 u24 24),(R (R Z4215 u15 15) u79 79),(R Z7825 u108 108),(R Z1011 u24 24)⟩,⟨Z1734,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1734,Z1734⟩,⟨(R u49 Z2490 49),(R Z6248 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3051,(R Z7232 u24 24),Z3051,Z3051⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3061 60),Z7240,(R u1 Z4 1)⟩,⟨Z1018,(R (R (R Z4222 u15 15) u79 79) u103 103),Z7835,Z1018⟩,⟨Z1751,(R (R Z5283 u15 15) u79 79),Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6284,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3326,(R Z7503 u24 24),(R u65 Z130 65)⟩,⟨Z1145,Z4556,Z1145,Z1145⟩,⟨(R u45 Z1873 45),Z5399,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2645 60),Z6612,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3617,(R Z7616 u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨Z1341,(R Z4798 u72 72),Z1341,Z1341⟩,⟨Z2051,(R (R Z5709 u96 96) u103 103),Z2051,Z2051⟩,⟨Z2783,(R Z6847 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3829,(R Z7704 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1473 29),(R (R Z5210 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,Z5956,Z2244,Z2244⟩,⟨Z2889,Z7089,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 (R u93 Z3150 93) 109),Z7323,(R u65 Z28 65)⟩,⟨Z1034,(R (R Z4246 u15 15) u79 79),Z1034,Z1034⟩,⟨Z1791,(R (R Z5302 u15 15) u79 79),Z1791,Z1791⟩,⟨(R u49 Z2523 49),(R Z6451 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3378,(R Z7532 u108 108),(R u76 Z181 76)⟩,⟨Z1181,(R Z4604 u112 112),Z1181,Z1181⟩,⟨Z1948,Z5474,Z1948,Z1948⟩,⟨(R Z2679 u124 124),Z6676,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z3672,(R (R Z7642 u24 24) u64 64),(R Z483 u12 12)⟩,⟨Z1368,(R Z4839 u72 72),Z1368,Z1368⟩,⟨(R u109 Z2128 109),(R (R Z5743 u96 96) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2807,Z6876,Z2807,Z2807⟩⟩,⟨⟨Z922,Z3877,Z7725,Z922⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2306 45),Z6032,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z2949 60),(R Z7112 u24 24),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3231,(R Z7341 u24 24),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z4292,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,(R Z5352 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2555 113),(R Z6508 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z3488,(R Z7570 u24 24),Z263⟩,⟨Z1231,(R Z4656 u112 112),Z1231,Z1231⟩,⟨Z1973,(R Z5577 u112 112),Z1973,Z1973⟩,⟨Z2745,Z6766,Z2745,Z2745⟩⟩,⟨⟨Z528,Z3733,(R Z7661 u24 24),Z528⟩,⟨Z1396,(R Z4866 u72 72),Z1396,Z1396⟩,⟨Z2180,(R Z5781 u112 112),Z2180,Z2180⟩,⟨(R Z2839 u103 103),(R Z6985 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z960,(R Z4010 u72 72),(R Z7750 u108 108),Z960⟩,⟨(R u29 Z1557 29),(R (R Z5245 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2332 45),(R Z6121 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z2995 u124 124),Z7137,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3263,(R Z7377 u108 108),(R u1 Z92 1)⟩,⟨Z1124,(R Z4392 u103 103),Z1124,Z1124⟩,⟨Z1847,Z5380,Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6556,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z306,Z3534,Z7589,Z306⟩,⟨(R u93 Z1287 93),(R (R (R Z4775 u15 15) u72 72) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2035,(R Z5653 u96 96),Z2035,Z2035⟩,⟨Z2764,(R Z6821 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z3774,(R Z7680 u24 24),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u60 Z1420 60),(R (R Z5193 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2212,Z5813,Z2212,Z2212⟩,⟨Z2873,Z7045,Z2873,Z2873⟩⟩,⟨⟨Z991,(R (R Z4200 u15 15) u79 79),(R (R Z7802 u64 64) u108 108),Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5262 u15 15) u79 79) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2396 45),Z6196,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3038,Z7204,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u60 Z3068 60),Z7248,(R u1 Z10 1)⟩,⟨Z1022,(R (R Z4227 u15 15) u79 79),Z7846,Z1022⟩,⟨Z1755,(R (R (R (R Z5287 u15 15) u79 79) u103 103) u112 112),Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z6408,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z148,Z3333,(R Z7509 u24 24),Z148⟩,⟨Z1161,(R Z4571 u112 112),Z1161,Z1161⟩,⟨(R Z1920 u103 103),(R Z5411 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2651,(R Z6628 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z420 1),Z3632,(R Z7622 u64 64),(R u1 Z420 1)⟩,⟨Z1347,(R Z4809 u72 72),Z1347,Z1347⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5716 u96 96),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2787,(R Z6855 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3833,Z7709,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1477 29),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2250 60),(R Z5984 u24 24),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2893,Z7097,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3180 u64 64),Z7327,(R u65 Z32 65)⟩,⟨Z1038,(R (R Z4251 u15 15) u79 79),Z1038,Z1038⟩,⟨Z1811,(R (R Z5308 u15 15) u79 79),Z1811,Z1811⟩,⟨(R u49 Z2527 49),(R Z6464 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3393,Z7542,Z194⟩,⟨Z1186,Z4616,Z1186,Z1186⟩,⟨Z1956,(R Z5499 u112 112),Z1956,Z1956⟩,⟨(R u49 Z2693 49),Z6684,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z489 76),Z3680,(R Z7646 u24 24),(R u76 Z489 76)⟩,⟨Z1377,(R (R Z4849 u72 72) u96 96),Z1377,Z1377⟩,⟨Z2149,Z5757,Z2149,Z2149⟩,⟨Z2815,(R Z6900 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z927,Z3881,(R Z7731 u64 64),Z927⟩,⟨(R u29 Z1505 29),(R (R Z5231 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z6060,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z2962 60),(R Z7116 u24 24),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3235 u64 64),Z7347,(R u65 Z65 65)⟩,⟨Z1095,Z4310,Z1095,Z1095⟩,⟨Z1828,(R Z5358 u112 112),Z1828,Z1828⟩,⟨Z2574,Z6524,Z2574,Z2574⟩⟩,⟨⟨(R Z271 u14 14),Z3496,(R Z7576 u24 24),(R Z271 u14 14)⟩,⟨(R Z1249 u96 96),(R Z4695 u112 112),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨Z1983,(R Z5598 u96 96),Z1983,Z1983⟩,⟨Z2749,Z6795,Z2749,Z2749⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z3756,(R Z7665 u24 24),(R (R Z537 u12 12) u15 15)⟩,⟨Z1406,(R Z4872 u72 72),Z1406,Z1406⟩,⟨(R Z2185 u108 108),(R (R Z5791 u103 103) u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2846,Z6998,Z2846,Z2846⟩⟩,⟨⟨Z969,(R (R Z4020 u72 72) u103 103),(R Z7767 u64 64),Z969⟩,⟨(R u93 Z1590 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z6132,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2999,(R Z7145 u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7387 u64 64),(R u1 Z102 1)⟩,⟨Z1131,Z4422,Z1131,Z1131⟩,⟨Z1854,Z5384,Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6572,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3543,Z7597,(R (R Z347 u72 72) u79 79)⟩,⟨Z1307,(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112),Z1307,Z1307⟩,⟨Z2039,Z5671,Z2039,Z2039⟩,⟨Z2771,(R (R Z6828 u24 24) u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u76 Z605 76),Z3800,(R (R Z7684 u24 24) u64 64),(R u76 Z605 76)⟩,⟨(R u60 Z1428 60),(R (R (R Z5197 u15 15) u79 79) u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2231,(R Z5824 u103 103),Z2231,Z2231⟩,⟨Z2877,Z7055,Z2877,Z2877⟩⟩,⟨⟨Z998,(R (R Z4206 u15 15) u79 79),Z7810,Z998⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5267 u15 15) u79 79) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2446,Z6212,Z2446,Z2446⟩,⟨Z3044,Z7218,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u60 Z3075 60) u64 64),(R Z7265 u108 108),(R u65 Z20 65)⟩,⟨Z1026,(R (R Z4232 u15 15) u79 79),Z1026,Z1026⟩,⟨Z1761,(R (R Z5292 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R Z6424 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3351,Z7514,(R Z163 u12 12)⟩,⟨(R Z1171 u24 24),Z4587,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1936,Z5433,Z1936,Z1936⟩,⟨Z2666,(R Z6644 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z452 65),Z3639,(R Z7634 u24 24),(R u65 Z452 65)⟩,⟨Z1353,(R Z4826 u72 72),Z1353,Z1353⟩,⟨(R u45 Z2084 45),(R Z5721 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2794,Z6859,Z2794,Z2794⟩⟩,⟨⟨Z894,Z3861,(R Z7713 u108 108),Z894⟩,⟨(R u93 Z1486 93),(R (R Z5218 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2259 60),Z6000,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u113 Z2927 113),Z7101,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3196,(R Z7332 u24 24),(R u1 Z37 1)⟩,⟨Z1042,Z4266,Z1042,Z1042⟩,⟨Z1815,Z5320,Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R Z6480 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3412,(R Z7546 u108 108),(R u65 Z226 65)⟩,⟨Z1193,(R Z4628 u103 103),Z1193,Z1193⟩,⟨Z1962,(R Z5527 u112 112),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z6700 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z3690,(R Z7652 u24 24),(R u78 (R u76 Z497 76) 78)⟩,⟨Z1384,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1384,Z1384⟩,⟨Z2156,(R (R Z5763 u103 103) u112 112),Z2156,Z2156⟩,⟨Z2822,Z6951,Z2822,Z2822⟩⟩,⟨⟨Z933,Z3885,Z7735,Z933⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R (R Z5236 u15 15) u79 79) u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2320 109),(R Z6076 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2979,Z7120,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3245,Z7353,(R u65 Z69 65)⟩,⟨Z1112,Z4322,Z1112,Z1112⟩,⟨Z1832,(R (R Z5365 u96 96) u103 103),Z1832,Z1832⟩,⟨(R u49 Z2578 49),(R Z6532 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3503,Z7580,(R u78 Z282 78)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z4706 u112 112),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z1998,Z5610,Z1998,Z1998⟩,⟨Z2753,(R Z6805 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u76 Z547 76),Z3761,(R (R Z7670 u24 24) u108 108),(R u76 Z547 76)⟩,⟨Z1410,(R (R Z4881 u72 72) u103 103),Z1410,Z1410⟩,⟨Z2189,(R Z5797 u112 112),Z2189,Z2189⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7019 u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z980,(R Z4034 u72 72),(R Z7776 u108 108),Z980⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5253 u15 15) u79 79) u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6152,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u60 Z3005 60),(R (R Z7157 u64 64) u108 108),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3317,Z7490,(R u65 Z116 65)⟩,⟨Z1135,Z4462,Z1135,Z1135⟩,⟨Z1863,Z5389,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z6588,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3572,(R Z7604 u64 64),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1322,(R Z4787 u72 72),Z1322,Z1322⟩,⟨Z2043,(R (R Z5682 u103 103) u112 112),Z2043,Z2043⟩,⟨Z2775,(R Z6832 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z3817,Z7689,(R u80 (R u78 Z709 78) 80)⟩,⟨(R u76 Z1447 76),(R (R Z5201 u15 15) u79 79),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2235,Z5841,Z2235,Z2235⟩,⟨Z2881,Z7059,Z2881,Z2881⟩⟩,⟨⟨Z1005,(R (R (R Z4210 u15 15) u79 79) u96 96),(R Z7817 u64 64),Z1005⟩,⟨Z1729,(R (R (R Z5272 u15 15) u79 79) u112 112),Z1729,Z1729⟩,⟨(R (R Z2459 u16 16) u64 64),Z6228,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3048 u124 124),(R Z7229 u24 24),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u29 Z3121 29) 45),Z7312,(R u65 Z24 65)⟩,⟨Z1030,(R (R (R Z4236 u15 15) u79 79) u112 112),Z1030,Z1030⟩,⟨Z1770,(R (R Z5297 u15 15) u79 79),Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z6440,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3357,Z7519,(R Z167 u12 12)⟩,⟨Z1177,Z4593,Z1177,Z1177⟩,⟨Z1943,(R Z5454 u96 96),Z1943,Z1943⟩,⟨(R Z2675 u124 124),Z6660,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z479,Z3645,(R Z7638 u24 24),Z479⟩,⟨Z1357,(R Z4831 u72 72),Z1357,Z1357⟩,⟨(R u109 Z2115 109),(R (R Z5728 u96 96) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2801,(R Z6866 u108 108),Z2801,Z2801⟩⟩,⟨⟨Z906,Z3873,(R (R Z7717 u64 64) u108 108),Z906⟩,⟨(R u93 Z1492 93),(R (R Z5223 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2300 45),Z6016,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u113 Z2939 113),(R Z7108 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3207,(R (R Z7336 u24 24) u108 108),(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),Z4278,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1820,Z5336,Z1820,Z1820⟩,⟨(R u113 Z2551 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3422,Z7559,(R Z244 u77 77)⟩,⟨Z1198,(R Z4636 u103 103),Z1198,Z1198⟩,⟨Z1968,(R Z5551 u103 103),Z1968,Z1968⟩,⟨Z2736,(R Z6719 u24 24),Z2736,Z2736⟩⟩,⟨⟨(R u78 Z502 78),Z3710,(R Z7657 u24 24),(R u78 Z502 78)⟩,⟨Z1391,(R (R Z4860 u72 72) u103 103),Z1391,Z1391⟩,⟨Z2162,Z5770,Z2162,Z2162⟩,⟨Z2835,(R (R Z6975 u24 24) u108 108),Z2835,Z2835⟩⟩,⟨⟨Z953,(R (R (R Z3983 u15 15) u72 72) u79 79),Z7742,Z953⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5240 u15 15) u79 79),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6092,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2991,Z7126,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z88,Z3258,Z7364,Z88⟩,⟨(R Z1118 u24 24),(R Z4350 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1836,Z5375,Z1836,Z1836⟩,⟨(R u49 Z2588 49),(R Z6543 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3515,Z7585,(R Z296 u72 72)⟩,⟨(R u29 Z1266 29),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2030,(R (R Z5627 u103 103) u112 112),Z2030,Z2030⟩,⟨Z2757,(R Z6811 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z3765,(R Z7675 u24 24),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1414,(R (R Z4894 u72 72) u112 112),Z1414,Z1414⟩,⟨Z2203,(R Z5807 u112 112),Z2203,Z2203⟩,⟨Z2869,(R Z7030 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z985,(R (R Z4194 u15 15) u79 79),(R Z7798 u108 108),Z985⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5258 u15 15) u79 79) u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2384 45),Z6172,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3012,(R Z7169 u64 64),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3322,Z7495,(R u65 Z126 65)⟩,⟨Z1140,Z4512,Z1140,Z1140⟩,⟨(R Z1868 u108 108),(R Z5395 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u60 Z2633 60),(R Z6601 u108 108),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z366,Z3613,Z7610,Z366⟩,⟨Z1329,(R (R Z4791 u72 72) u103 103),Z1329,Z1329⟩,⟨Z2047,(R Z5698 u112 112),Z2047,Z2047⟩,⟨Z2779,Z6839,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z3823,(R Z7696 u64 64),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u29 Z1469 29),(R (R Z5206 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2239 u108 108),(R Z5855 u112 112),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2885,Z7066,Z2885,Z2885⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z4216 u15 15) u79 79),(R (R Z7829 u64 64) u108 108),(R Z1014 u24 24)⟩,⟨Z1735,(R (R Z5278 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u49 Z2493 49),Z6252,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u60 Z3054 60),(R Z7233 u24 24),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3062 60),Z7242,(R u1 Z5 1)⟩,⟨Z1019,(R (R (R Z4223 u15 15) u79 79) u103 103),(R Z7841 u64 64),Z1019⟩,⟨Z1752,(R (R Z5284 u15 15) u79 79),Z1752,Z1752⟩,⟨(R u113 Z2507 113),Z6288,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z139,Z3327,(R Z7504 u24 24),Z139⟩,⟨Z1146,(R Z4559 u103 103),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z5401,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 Z2646 60),Z6616,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3618,(R (R Z7617 u64 64) u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨Z1342,(R (R Z4802 u72 72) u96 96),Z1342,Z1342⟩,⟨Z2053,(R Z5710 u96 96),Z2053,Z2053⟩,⟨Z2784,Z6848,Z2784,Z2784⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3830,(R Z7705 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1474 29),(R (R (R Z5211 u15 15) u79 79) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2245 60),Z5960,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2890,(R Z7094 u64 64),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3151 93) 109),Z7324,(R u65 Z29 65)⟩,⟨Z1035,(R (R Z4247 u15 15) u79 79),Z1035,Z1035⟩,⟨Z1799,(R (R (R Z5303 u15 15) u79 79) u112 112),Z1799,Z1799⟩,⟨(R u49 Z2524 49),(R Z6452 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3382,(R Z7539 u108 108),(R u76 Z182 76)⟩,⟨Z1182,Z4606,Z1182,Z1182⟩,⟨Z1950,(R Z5476 u112 112),Z1950,Z1950⟩,⟨(R Z2680 u124 124),Z6680,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3675,(R Z7643 u24 24),(R (R Z485 u12 12) u14 14)⟩,⟨Z1369,(R Z4840 u72 72),Z1369,Z1369⟩,⟨Z2133,(R (R Z5745 u96 96) u112 112),Z2133,Z2133⟩,⟨Z2808,(R Z6877 u64 64),Z2808,Z2808⟩⟩,⟨⟨Z923,Z3878,Z7727,Z923⟩,⟨(R u29 Z1501 29),(R (R Z5228 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z6036,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2953,(R Z7113 u24 24),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3232 u64 64),(R (R Z7342 u24 24) u64 64),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R Z4294 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5353,Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6512,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3489,(R (R Z7571 u24 24) u108 108),(R Z268 u14 14)⟩,⟨Z1234,Z4666,Z1234,Z1234⟩,⟨Z1974,(R Z5580 u112 112),Z1974,Z1974⟩,⟨Z2746,Z6770,Z2746,Z2746⟩⟩,⟨⟨Z532,Z3735,(R Z7662 u24 24),Z532⟩,⟨Z1401,(R (R Z4868 u72 72) u103 103),Z1401,Z1401⟩,⟨Z2182,(R Z5782 u112 112),Z2182,Z2182⟩,⟨Z2840,Z6989,Z2840,Z2840⟩⟩,⟨⟨Z962,(R Z4015 u72 72),(R (R Z7753 u64 64) u108 108),Z962⟩,⟨(R u29 Z1564 29),(R (R Z5246 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),(R Z6123 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z2996 u124 124),(R Z7138 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3292,(R Z7381 u108 108),(R u1 Z99 1)⟩,⟨Z1125,(R Z4402 u112 112),Z1125,Z1125⟩,⟨Z1848,Z5381,Z1848,Z1848⟩,⟨(R u113 Z2603 113),Z6560,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z307,Z3536,(R Z7590 u108 108),Z307⟩,⟨(R u93 Z1292 93),(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2036,(R (R Z5658 u96 96) u112 112),Z2036,Z2036⟩,⟨Z2768,(R (R Z6822 u24 24) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z599 76),Z3793,(R (R Z7681 u24 24) u64 64),(R u76 Z599 76)⟩,⟨(R u60 Z1422 60),(R (R Z5194 u15 15) u79 79),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2214,(R (R Z5818 u103 103) u112 112),Z2214,Z2214⟩,⟨Z2874,(R Z7046 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z992,(R (R Z4202 u15 15) u79 79),Z7805,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2407 u15 15),Z6200,(R Z2407 u15 15),(R Z2407 u15 15)⟩,⟨Z3041,Z7207,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u60 Z3072 60),(R Z7256 u64 64),(R u1 Z11 1)⟩,⟨Z1023,(R (R Z4228 u15 15) u79 79),(R Z7848 u64 64),Z1023⟩,⟨Z1756,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6412,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z153,Z3335,(R Z7510 u24 24),Z153⟩,⟨Z1167,Z4576,Z1167,Z1167⟩,⟨Z1924,Z5414,Z1924,Z1924⟩,⟨Z2660,(R Z6632 u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z3633,Z7625,(R u65 Z434 65)⟩,⟨Z1348,(R Z4811 u72 72),Z1348,Z1348⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z5717 u96 96) u103 103),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2790,(R Z6856 u108 108),Z2790,Z2790⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3840,Z7710,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1483 29),(R (R Z5215 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2253,Z5988,Z2253,Z2253⟩,⟨(R u49 Z2895 49),Z7098,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3181 u64 64),Z7329,(R u65 Z34 65)⟩,⟨Z1039,(R (R Z4252 u15 15) u79 79),Z1039,Z1039⟩,⟨(R Z1812 u103 103),(R (R Z5309 u15 15) u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z6468 u24 24) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3395,Z7543,(R u1 Z195 1)⟩,⟨Z1187,Z4619,Z1187,Z1187⟩,⟨Z1957,(R Z5501 u112 112),Z1957,Z1957⟩,⟨(R u113 Z2708 113),(R Z6688 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z491 78),Z3684,(R Z7649 u24 24),(R u78 Z491 78)⟩,⟨Z1380,(R (R Z4850 u72 72) u96 96),Z1380,Z1380⟩,⟨Z2150,Z5759,Z2150,Z2150⟩,⟨Z2817,Z6914,Z2817,Z2817⟩⟩,⟨⟨Z930,Z3882,(R Z7732 u64 64),Z930⟩,⟨(R u29 Z1507 29),(R (R Z5233 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),Z6064,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2964,(R (R Z7117 u24 24) u64 64),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3242,Z7350,(R u65 Z66 65)⟩,⟨Z1101,Z4311,Z1101,Z1101⟩,⟨Z1829,Z5359,Z1829,Z1829⟩,⟨Z2575,Z6528,Z2575,Z2575⟩⟩,⟨⟨(R Z272 u14 14),Z3498,(R (R Z7577 u24 24) u64 64),(R Z272 u14 14)⟩,⟨(R Z1250 u72 72),(R Z4696 u112 112),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z1984,(R Z5601 u96 96),Z1984,Z1984⟩,⟨Z2750,Z6798,Z2750,Z2750⟩⟩,⟨⟨(R u76 Z541 76),Z3758,(R (R Z7666 u24 24) u64 64),(R u76 Z541 76)⟩,⟨Z1407,(R Z4874 u72 72),Z1407,Z1407⟩,⟨(R Z2186 u108 108),(R Z5792 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2852,(R Z7009 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z970,(R Z4023 u72 72),(R Z7769 u108 108),Z970⟩,⟨(R u93 Z1592 93),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2361 109),Z6136,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u60 Z3000 60),Z7146,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3314 u96 96) u112 112),Z7390,(R u1 Z103 1)⟩,⟨Z1132,Z4434,Z1132,Z1132⟩,⟨Z1856,(R Z5385 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R Z6576 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3563,(R Z7598 u108 108),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1316,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1316,Z1316⟩,⟨Z2040,(R Z5672 u103 103),Z2040,Z2040⟩,⟨Z2772,Z6829,Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z3810,(R (R Z7686 u24 24) u64 64),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u60 Z1431 60),(R (R Z5198 u15 15) u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2232,(R Z5827 u103 103),Z2232,Z2232⟩,⟨Z2878,(R Z7056 u24 24),Z2878,Z2878⟩⟩,⟨⟨Z999,(R (R Z4207 u15 15) u79 79),(R Z7811 u64 64),Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2456 u64 64),Z6216,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3045,Z7219,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u60 Z3077 60) u64 64),(R (R Z7277 u64 64) u108 108),(R u65 Z21 65)⟩,⟨Z1027,(R (R (R Z4233 u15 15) u79 79) u112 112),Z1027,Z1027⟩,⟨Z1762,(R (R (R Z5293 u15 15) u79 79) u112 112),Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z6428,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z164,Z3352,(R Z7515 u108 108),Z164⟩,⟨(R Z1172 u24 24),Z4588,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1937,(R Z5438 u112 112),Z1937,Z1937⟩,⟨Z2667,(R Z6648 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R Z455 u77 77),Z3641,(R Z7635 u24 24),(R Z455 u77 77)⟩,⟨Z1354,(R (R Z4827 u72 72) u96 96),Z1354,Z1354⟩,⟨(R u45 Z2089 45),(R Z5723 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2795,Z6860,Z2795,Z2795⟩⟩,⟨⟨Z900,Z3864,(R Z7714 u108 108),Z900⟩,⟨(R u93 Z1488 93),(R (R Z5220 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2264 u12 12),(R Z6004 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u113 Z2928 113),Z7105,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3197,(R Z7333 u24 24),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R Z4270 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),(R Z5322 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R Z6484 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3413,(R (R Z7551 u64 64) u108 108),(R u65 Z227 65)⟩,⟨Z1195,(R (R Z4630 u103 103) u112 112),Z1195,Z1195⟩,⟨Z1963,Z5531,Z1963,Z1963⟩,⟨(R u113 Z2720 113),Z6704,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z3691,(R (R Z7653 u24 24) u108 108),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1385,(R (R Z4855 u72 72) u96 96),Z1385,Z1385⟩,⟨Z2157,(R Z5764 u103 103),Z2157,Z2157⟩,⟨Z2828,(R Z6959 u24 24),Z2828,Z2828⟩⟩,⟨⟨Z934,Z3886,Z7737,Z934⟩,⟨(R u93 Z1533 93),(R (R Z5237 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z6080,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2982,(R Z7121 u108 108),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3246,(R Z7361 u64 64),(R u65 Z70 65)⟩,⟨Z1114,Z4330,Z1114,Z1114⟩,⟨Z1833,(R (R Z5368 u96 96) u112 112),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6536,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3505,(R Z7581 u108 108),(R u78 Z290 78)⟩,⟨Z1254,(R (R (R Z4768 u15 15) u72 72) u79 79),Z1254,Z1254⟩,⟨Z1999,(R Z5612 u112 112),Z1999,Z1999⟩,⟨Z2754,(R Z6806 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z548 76),Z3762,(R (R Z7671 u24 24) u108 108),(R u76 Z548 76)⟩,⟨Z1411,(R (R Z4884 u72 72) u112 112),Z1411,Z1411⟩,⟨Z2197,Z5798,Z2197,Z2197⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7021 u64 64) u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z981,(R Z4036 u72 72),(R (R Z7781 u64 64) u108 108),Z981⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5254 u15 15) u79 79),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6156,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u60 Z3006 60),(R Z7162 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3318,Z7492,(R u65 Z117 65)⟩,⟨Z1137,(R Z4482 u103 103),Z1137,Z1137⟩,⟨(R Z1865 u108 108),(R Z5390 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2617 113),Z6592,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3575,(R Z7605 u108 108),Z354⟩,⟨Z1323,(R (R Z4788 u72 72) u96 96),Z1323,Z1323⟩,⟨Z2044,(R Z5688 u112 112),Z2044,Z2044⟩,⟨Z2776,Z6833,Z2776,Z2776⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3818,(R Z7690 u108 108),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u76 Z1453 76),(R (R Z5202 u15 15) u79 79),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R Z2236 u108 108),(R Z5843 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2882,Z7060,Z2882,Z2882⟩⟩,⟨⟨Z1009,(R (R (R Z4211 u15 15) u79 79) u96 96),(R Z7820 u108 108),Z1009⟩,⟨Z1730,(R (R Z5275 u15 15) u79 79),Z1730,Z1730⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6232 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3049 u124 124),(R Z7230 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3124 29) 45),(R Z7320 u24 24),(R u65 Z25 65)⟩,⟨Z1031,(R (R Z4238 u15 15) u79 79),Z1031,Z1031⟩,⟨Z1783,(R (R (R Z5298 u15 15) u79 79) u112 112),Z1783,Z1783⟩,⟨(R u113 Z2519 113),Z6444,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3359,(R Z7521 u64 64),(R u76 Z175 76)⟩,⟨Z1178,Z4596,Z1178,Z1178⟩,⟨Z1945,(R (R Z5456 u96 96) u103 103),Z1945,Z1945⟩,⟨(R Z2676 u124 124),Z6664,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3647,(R Z7639 u24 24),(R (R Z480 u12 12) u14 14)⟩,⟨Z1358,(R (R Z4833 u72 72) u112 112),Z1358,Z1358⟩,⟨(R u109 Z2116 109),(R (R Z5730 u96 96) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2802,(R (R Z6868 u64 64) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z907,Z3874,Z7718,Z907⟩,⟨(R u93 Z1493 93),(R (R (R Z5224 u15 15) u79 79) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),Z6020,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2942,(R Z7109 u24 24),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3208,(R Z7337 u24 24),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4280,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z5342,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6496,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3424,(R Z7565 u64 64),Z247⟩,⟨Z1199,(R Z4646 u103 103),Z1199,Z1199⟩,⟨Z1969,(R Z5554 u112 112),Z1969,Z1969⟩,⟨Z2737,(R Z6736 u24 24),Z2737,Z2737⟩⟩,⟨⟨(R u78 Z503 78),Z3716,(R Z7658 u24 24),(R u78 Z503 78)⟩,⟨Z1393,(R Z4861 u72 72),Z1393,Z1393⟩,⟨Z2170,Z5772,Z2170,Z2170⟩,⟨(R Z2836 u103 103),(R Z6979 u24 24),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z957,(R (R (R Z3984 u15 15) u72 72) u79 79),(R Z7747 u64 64),Z957⟩,⟨Z1553,(R (R Z5241 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2329,Z6096,Z2329,Z2329⟩,⟨Z2992,(R Z7127 u64 64),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3259,Z7368,(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),(R Z4352 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1837,Z5376,Z1837,Z1837⟩,⟨(R u49 Z2589 49),(R Z6544 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z300,Z3528,Z7586,Z300⟩,⟨(R u29 Z1267 29),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2032,(R Z5633 u112 112),Z2032,Z2032⟩,⟨Z2759,Z6812,Z2759,Z2759⟩⟩,⟨⟨(R u76 Z593 76),Z3767,(R Z7676 u24 24),(R u76 Z593 76)⟩,⟨Z1415,(R (R Z4896 u72 72) u112 112),Z1415,Z1415⟩,⟨Z2209,(R Z5809 u112 112),Z2209,Z2209⟩,⟨Z2870,Z7031,Z2870,Z2870⟩⟩,⟨⟨Z986,(R (R Z4196 u15 15) u79 79),(R Z7799 u108 108),Z986⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5259 u15 15) u79 79) u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2385 45),Z6184,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3015,(R Z7171 u64 64),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3323,Z7496,(R u65 Z127 65)⟩,⟨Z1142,(R Z4518 u96 96),Z1142,Z1142⟩,⟨(R Z1869 u108 108),(R Z5396 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u60 Z2639 60),(R Z6603 u108 108),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3614,(R Z7611 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1330,(R (R Z4794 u72 72) u112 112),Z1330,Z1330⟩,⟨Z2048,(R Z5700 u112 112),Z2048,Z2048⟩,⟨Z2780,Z6840,Z2780,Z2780⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z3824,Z7697,(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1470 29),(R (R Z5207 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2240 u108 108),(R Z5864 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2886,(R Z7083 u24 24),Z2886,Z2886⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4218 u15 15) u79 79),(R Z7830 u108 108),(R Z1015 u24 24)⟩,⟨Z1736,(R (R Z5279 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u49 Z2494 49),Z6260,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u60 Z3055 60),(R Z7235 u24 24),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u60 Z3066 60),Z7245,(R u1 Z8 1)⟩,⟨Z1020,(R (R (R Z4224 u15 15) u79 79) u103 103),(R Z7842 u64 64),Z1020⟩,⟨Z1753,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2508 113),Z6372,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z141,Z3328,(R (R Z7505 u24 24) u108 108),Z141⟩,⟨Z1147,(R Z4560 u103 103),Z1147,Z1147⟩,⟨(R u109 Z1906 109),(R Z5408 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2647,Z6620,Z2647,Z2647⟩⟩,⟨⟨Z406,Z3619,Z7618,Z406⟩,⟨Z1343,(R Z4804 u72 72),Z1343,Z1343⟩,⟨Z2068,(R (R Z5712 u96 96) u112 112),Z2068,Z2068⟩,⟨Z2785,(R Z6849 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3831,Z7706,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1475 29),(R (R Z5212 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,Z5964,Z2247,Z2247⟩,⟨Z2891,(R Z7095 u24 24),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3158,(R Z7325 u108 108),(R u65 Z30 65)⟩,⟨Z1036,(R (R Z4248 u15 15) u79 79),Z1036,Z1036⟩,⟨Z1800,(R (R (R Z5305 u15 15) u79 79) u112 112),Z1800,Z1800⟩,⟨(R u49 Z2525 49),(R Z6456 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3385,Z7540,(R u76 Z187 76)⟩,⟨Z1183,Z4607,Z1183,Z1183⟩,⟨Z1951,(R (R Z5483 u103 103) u112 112),Z1951,Z1951⟩,⟨Z2681,Z6681,Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z3677,(R Z7644 u24 24),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1370,(R Z4842 u72 72),Z1370,Z1370⟩,⟨Z2136,(R Z5753 u103 103),Z2136,Z2136⟩,⟨Z2809,(R Z6882 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z924,Z3879,(R Z7729 u64 64),Z924⟩,⟨(R u29 Z1502 29),(R (R Z5229 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z6052,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z2958 60),(R Z7114 u24 24),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3233 u64 64),Z7344,(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),Z4300,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1826,Z5354,Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6516,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3493,(R Z7572 u24 24),(R Z269 u14 14)⟩,⟨Z1240,(R Z4676 u112 112),Z1240,Z1240⟩,⟨Z1975,Z5588,Z1975,Z1975⟩,⟨Z2747,Z6793,Z2747,Z2747⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z3741,(R Z7663 u24 24),(R (R Z534 u12 12) u15 15)⟩,⟨Z1402,(R Z4869 u72 72),Z1402,Z1402⟩,⟨(R Z2183 u108 108),(R Z5789 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2841,(R Z6991 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z967,(R Z4016 u72 72),(R Z7758 u64 64),Z967⟩,⟨(R u29 Z1566 29),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2335 45),(R Z6124 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2997,Z7139,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3311 u112 112) u124 124),(R (R Z7382 u64 64) u108 108),(R u1 Z100 1)⟩,⟨Z1127,(R Z4404 u112 112),Z1127,Z1127⟩,⟨Z1850,(R Z5382 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6564,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z310,Z3538,Z7591,Z310⟩,⟨(R u93 Z1293 93),(R (R (R Z4777 u15 15) u72 72) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2037,Z5666,Z2037,Z2037⟩,⟨Z2769,(R Z6823 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z3794,(R Z7682 u24 24),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1424,(R (R Z5195 u15 15) u79 79),Z1424,Z1424⟩,⟨Z2229,(R Z5819 u103 103),Z2229,Z2229⟩,⟨Z2875,Z7047,Z2875,Z2875⟩⟩,⟨⟨Z993,(R (R Z4203 u15 15) u79 79),Z7806,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5264 u15 15) u79 79) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2420 109),Z6204,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3042,(R Z7215 u24 24),Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u60 Z3073 60) u64 64),(R Z7258 u108 108),(R u1 Z18 1)⟩,⟨Z1024,(R (R Z4230 u15 15) u79 79),(R Z7850 u64 64),Z1024⟩,⟨Z1759,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6416,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z160,Z3337,(R (R Z7511 u24 24) u64 64),Z160⟩,⟨(R Z1169 u24 24),Z4583,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1930,Z5417,Z1930,Z1930⟩,⟨Z2661,(R Z6636 u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z440 65),Z3635,(R Z7631 u64 64),(R u65 Z440 65)⟩,⟨Z1349,(R Z4813 u72 72),Z1349,Z1349⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5718 u96 96),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2791,Z6857,Z2791,Z2791⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3854,(R Z7711 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1484 93),(R (R Z5216 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2254 60),Z5992,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2916,Z7099,Z2916,Z2916⟩⟩⟩,⟨⟨⟨Z35,(R Z3182 u64 64),Z7330,Z35⟩,⟨Z1040,Z4254,Z1040,Z1040⟩,⟨(R Z1813 u103 103),(R (R Z5312 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R Z6472 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3397,Z7544,(R u1 Z200 1)⟩,⟨Z1190,Z4620,Z1190,Z1190⟩,⟨Z1960,(R Z5502 u112 112),Z1960,Z1960⟩,⟨(R u113 Z2713 113),Z6692,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3688,(R Z7650 u24 24),(R u78 Z492 78)⟩,⟨Z1382,(R (R (R Z4851 u72 72) u96 96) u103 103),Z1382,Z1382⟩,⟨Z2151,Z5760,Z2151,Z2151⟩,⟨Z2818,(R Z6920 u24 24),Z2818,Z2818⟩⟩,⟨⟨Z931,Z3883,Z7733,Z931⟩,⟨(R u29 Z1509 29),(R (R Z5234 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z6068,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2965,Z7118,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3243,Z7351,(R u65 Z67 65)⟩,⟨Z1102,Z4314,Z1102,Z1102⟩,⟨Z1830,(R Z5363 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2576 49),(R Z6529 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3500,Z7578,(R Z273 u14 14)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4703 u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z1987,(R (R Z5603 u96 96) u112 112),Z1987,Z1987⟩,⟨Z2751,(R Z6799 u108 108),Z2751,Z2751⟩⟩,⟨⟨(R u76 Z542 76),Z3759,(R (R Z7667 u24 24) u108 108),(R u76 Z542 76)⟩,⟨Z1408,(R Z4875 u72 72),Z1408,Z1408⟩,⟨Z2187,(R Z5794 u103 103),Z2187,Z2187⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7015 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z972,(R Z4024 u72 72),Z7770,Z972⟩,⟨(R u93 Z1594 93),(R (R Z5251 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6140,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u60 Z3003 60),(R Z7151 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7396 u64 64),(R u1 Z104 1)⟩,⟨Z1133,Z4435,Z1133,Z1133⟩,⟨Z1857,Z5386,Z1857,Z1857⟩,⟨(R u113 Z2614 113),Z6580,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3564,Z7599,(R (R Z349 u72 72) u103 103)⟩,⟨Z1317,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1317,Z1317⟩,⟨Z2041,(R Z5675 u112 112),Z2041,Z2041⟩,⟨Z2773,Z6830,Z2773,Z2773⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3813,(R (R Z7687 u24 24) u64 64),(R (R u76 Z615 76) u108 108)⟩,⟨Z1441,(R (R Z5199 u15 15) u79 79),Z1441,Z1441⟩,⟨Z2233,(R (R Z5828 u103 103) u112 112),Z2233,Z2233⟩,⟨Z2879,Z7057,Z2879,Z2879⟩⟩,⟨⟨Z1003,(R (R Z4208 u15 15) u79 79),(R Z7814 u64 64),Z1003⟩,⟨Z1712,(R (R Z5270 u15 15) u79 79),Z1712,Z1712⟩,⟨(R Z2457 u16 16),Z6220,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3046 u124 124),Z7221,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u60 Z3078 60) u64 64),Z7285,(R u65 Z22 65)⟩,⟨Z1028,(R (R (R Z4234 u15 15) u79 79) u112 112),Z1028,Z1028⟩,⟨Z1763,(R (R Z5294 u15 15) u79 79),Z1763,Z1763⟩,⟨(R u113 Z2516 113),Z6432,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3353,Z7516,(R Z165 u12 12)⟩,⟨(R Z1173 u24 24),(R Z4591 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1940,Z5441,Z1940,Z1940⟩,⟨Z2670,(R (R Z6652 u64 64) u108 108),Z2670,Z2670⟩⟩,⟨⟨Z459,Z3642,(R (R Z7636 u24 24) u108 108),Z459⟩,⟨Z1355,(R Z4829 u72 72),Z1355,Z1355⟩,⟨(R u45 Z2090 45),(R (R Z5726 u96 96) u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2796,(R Z6862 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z901,Z3866,(R Z7715 u108 108),Z901⟩,⟨(R u93 Z1489 93),(R (R Z5221 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6008,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2933 113),(R Z7106 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3205,(R Z7334 u24 24),(R u1 Z39 1)⟩,⟨(R u29 Z1050 29),Z4276,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1818,(R Z5329 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R Z6488 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3417,Z7552,(R u65 Z232 65)⟩,⟨Z1196,(R (R Z4632 u103 103) u112 112),Z1196,Z1196⟩,⟨Z1966,(R (R Z5537 u96 96) u112 112),Z1966,Z1966⟩,⟨Z2731,(R Z6708 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z499 76),Z3707,(R Z7654 u24 24),(R u76 Z499 76)⟩,⟨Z1388,(R (R Z4857 u72 72) u96 96),Z1388,Z1388⟩,⟨Z2158,(R Z5767 u103 103),Z2158,Z2158⟩,⟨Z2831,(R Z6971 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z936,Z3959,(R Z7740 u64 64),Z936⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5238 u15 15) u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2989,Z7122,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3254,Z7362,(R u65 Z71 65)⟩,⟨(R Z1116 u24 24),(R Z4338 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1834,Z5373,Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z6540,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3506,Z7582,(R u78 Z291 78)⟩,⟨(R u29 Z1255 29),(R (R (R Z4769 u15 15) u72 72) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,Z5618,Z2001,Z2001⟩,⟨Z2755,Z6807,Z2755,Z2755⟩⟩,⟨⟨Z554,Z3763,(R (R (R Z7672 u24 24) u64 64) u108 108),Z554⟩,⟨Z1412,(R Z4887 u72 72),Z1412,Z1412⟩,⟨Z2198,Z5800,Z2198,Z2198⟩,⟨Z2867,Z7024,Z2867,Z2867⟩⟩,⟨⟨Z983,(R (R Z4190 u15 15) u79 79),Z7789,Z983⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5256 u15 15) u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2382,Z6160,Z2382,Z2382⟩,⟨(R u60 Z3008 60),Z7165,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3319,Z7493,(R u65 Z118 65)⟩,⟨Z1138,(R Z4483 u103 103),Z1138,Z1138⟩,⟨(R Z1866 u108 108),(R (R Z5392 u103 103) u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2626,Z6596,Z2626,Z2626⟩⟩,⟨⟨Z357,Z3589,Z7606,Z357⟩,⟨Z1327,(R Z4789 u72 72),Z1327,Z1327⟩,⟨Z2045,Z5694,Z2045,Z2045⟩,⟨Z2777,Z6836,Z2777,Z2777⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z3820,Z7691,(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R (R Z5203 u15 15) u79 79) u112 112),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R Z2237 u108 108),(R Z5845 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2883,(R Z7061 u108 108),Z2883,Z2883⟩⟩,⟨⟨(R Z1010 u24 24),(R (R (R Z4212 u15 15) u79 79) u96 96),(R (R Z7822 u64 64) u108 108),(R Z1010 u24 24)⟩,⟨Z1733,(R (R Z5276 u15 15) u79 79),Z1733,Z1733⟩,⟨(R (R Z2461 u16 16) u64 64),Z6244,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3050 u124 124),(R (R Z7231 u24 24) u108 108),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 (R u93 Z3141 93) 109),Z7321,(R u65 Z26 65)⟩,⟨Z1032,(R (R Z4239 u15 15) u79 79),Z1032,Z1032⟩,⟨Z1788,(R (R Z5299 u15 15) u79 79),Z1788,Z1788⟩,⟨(R u113 Z2521 113),(R Z6448 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3373,Z7523,(R u76 Z176 76)⟩,⟨Z1179,(R Z4602 u112 112),Z1179,Z1179⟩,⟨Z1946,(R (R Z5459 u96 96) u112 112),Z1946,Z1946⟩,⟨Z2677,Z6668,Z2677,Z2677⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3649,(R Z7640 u24 24),(R (R Z481 u12 12) u14 14)⟩,⟨Z1359,(R Z4836 u72 72),Z1359,Z1359⟩,⟨(R u109 Z2121 109),(R (R Z5733 u96 96) u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2803,Z6871,Z2803,Z2803⟩⟩,⟨⟨Z908,Z3875,Z7720,Z908⟩,⟨(R u93 Z1495 93),(R (R Z5225 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),Z6024,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2946,(R Z7110 u24 24),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3209,(R Z7339 u24 24),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R Z4284 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5345,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6500,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z250,Z3427,(R Z7567 u24 24),Z250⟩,⟨Z1200,Z4652,Z1200,Z1200⟩,⟨Z1971,Z5555,Z1971,Z1971⟩,⟨Z2742,Z6740,Z2742,Z2742⟩⟩,⟨⟨(R u78 Z504 78),Z3722,(R (R Z7659 u24 24) u64 64),(R u78 Z504 78)⟩,⟨Z1394,(R (R Z4863 u72 72) u112 112),Z1394,Z1394⟩,⟨Z2171,Z5773,Z2171,Z2171⟩,⟨(R Z2837 u103 103),(R (R Z6981 u24 24) u64 64),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z958,(R Z3990 u72 72),(R Z7748 u108 108),Z958⟩,⟨(R u29 Z1554 29),(R (R (R Z5242 u15 15) u79 79) u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),(R Z6100 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z2993 u124 124),(R Z7130 u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3260,(R Z7369 u64 64),(R u1 Z90 1)⟩,⟨(R Z1121 u24 24),Z4366,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1838,(R Z5377 u112 112),Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z6548,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z303,Z3531,(R Z7587 u64 64),Z303⟩,⟨(R u93 Z1281 93),(R (R (R (R Z4773 u15 15) u72 72) u79 79) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2033,(R Z5643 u112 112),Z2033,Z2033⟩,⟨Z2762,(R Z6817 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u76 Z594 76),Z3769,(R (R Z7677 u24 24) u64 64),(R u76 Z594 76)⟩,⟨(R u60 Z1417 60),(R (R Z4897 u72 72) u112 112),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2210,(R Z5810 u112 112),Z2210,Z2210⟩,⟨Z2871,(R Z7035 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z988,(R (R Z4197 u15 15) u79 79),(R Z7800 u108 108),Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5260 u15 15) u79 79) u96 96) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2393 45),(R Z6188 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3018,(R Z7172 u64 64),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3324,(R Z7500 u64 64),(R u65 Z128 65)⟩,⟨Z1143,(R Z4519 u96 96),Z1143,Z1143⟩,⟨(R Z1870 u108 108),Z5397,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u60 Z2642 60),(R Z6604 u108 108),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z375 u16 16),Z3615,(R Z7612 u108 108),(R Z375 u16 16)⟩,⟨Z1335,(R Z4795 u72 72),Z1335,Z1335⟩,⟨Z2049,(R Z5701 u112 112),Z2049,Z2049⟩,⟨Z2781,(R Z6841 u108 108),Z2781,Z2781⟩⟩,⟨⟨Z830,Z3826,(R Z7698 u108 108),Z830⟩,⟨(R u29 Z1471 29),(R (R Z5208 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2241,(R Z5865 u112 112),Z2241,Z2241⟩,⟨Z2887,Z7087,Z2887,Z2887⟩⟩,⟨⟨Z1016,(R (R Z4219 u15 15) u79 79),(R (R Z7831 u64 64) u108 108),Z1016⟩,⟨Z1749,(R (R (R Z5280 u15 15) u79 79) u112 112),Z1749,Z1749⟩,⟨(R u49 Z2497 49),(R Z6268 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u60 Z3056 60),(R Z7236 u24 24),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42120 ok42120)

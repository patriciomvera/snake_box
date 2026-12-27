import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s40513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129722695761) (lf 698139315498287116) (lf 57349)) (node (lf 84122774184073) (lf 3228021) (lf 7969822180245194080270) (lf 84122774184073)) (node (lf 1548443) (lf 900825489529700416) (lf 1548443) (lf 1548443)) (node (lf 9003002017000365523092) (lf 7896071240443822080028) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 11208351879) (lf 16577880279) (lf 13959913552) (lf 11208351879)) (node (lf 125905424130181) (lf 864780748853870616) (lf 891795198181949462) (lf 125905424130181)) (node (lf 97926681079912863791333380) (lf 8855121781696298680336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778315) (lf 1008900885806055468) (lf 778315) (lf 778315))) (node (node (lf 7526974222789667537028) (lf 3211543) (lf 118755846742104) (lf 7526974222789667537028)) (node (lf 1062952877763674252) (lf 864777994370547742) (lf 16375611508) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 7527136352371890192400) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892515) (lf 7527172396562072010796) (lf 1892515) (lf 1892515))) (node (node (lf 46731190509573) (lf 3211591) (lf 8560181037701221892104) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 1080958479508570156) (lf 972885280242204740) (lf 9002839869819446395028)) (node (lf 44535388905489) (lf 8855247886883911794712) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175145129) (lf 8855392017465150701620) (lf 16175145129) (lf 16175145129)))) (node (node (node (lf 1138823) (lf 132507124957392) (lf 698139315632504846) (lf 1138823)) (node (lf 237595) (lf 702640711203520528) (lf 91269397528596) (lf 237595)) (node (lf 12953559213) (lf 1080969471201927232) (lf 12953559213) (lf 12953559213)) (node (lf 135804250415303) (lf 774711505488019486) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 92918464454791) (lf 135256306679992) (lf 972867687720615972) (lf 92918464454791)) (node (lf 127005875314855) (lf 1080947480969371672) (lf 127554355527716) (lf 127005875314855)) (node (lf 12027664485213765386246) (lf 7084261372214724771856) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6241755165) (lf 918834390816620598) (lf 6241755165) (lf 6241755165))) (node (node (lf 10671497359) (lf 3408159) (lf 6789068426640514777096) (lf 10671497359)) (node (lf 1071961176664260750) (lf 1080971123556745246) (lf 8707755005684329529380) (lf 1071961176664260750)) (node (lf 1679437) (lf 5829873772398985314328) (lf 1679437) (lf 1679437)) (node (lf 7852564517) (lf 7527082325669036064814) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670533) (lf 3293521) (lf 9003083039456151584776) (lf 117108525670533)) (node (lf 101717107957911) (lf 918829992434565166) (lf 8560262142076933308496) (lf 101717107957911)) (node (lf 14027399313) (lf 8855401009271242670104) (lf 14027399313) (lf 14027399313)) (node (lf 110016382146554406048989228) (lf 8855401025763917086774) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 2483134469) (lf 13724904574675183108148) (lf 10403086356) (lf 2483134469)) (node (lf 990895282651873420) (lf 878307490117713936) (lf 891794098670321684) (lf 990895282651873420)) (node (lf 12953575607) (lf 963882483530252364) (lf 12953575607) (lf 12953575607)) (node (lf 53332287348809) (lf 7822203200455068467230) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 7379454313395251101828) (lf 16510730430) (lf 891813891691561016) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 864780749122306076) (lf 135252279214136) (lf 128105521160357)) (node (lf 57729796874311) (lf 1080956279210246160) (lf 57729796874311) (lf 57729796874311)) (node (lf 70925010280529) (lf 1080980470076670036) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 5435957263) (lf 3457325) (lf 108860778528776) (lf 5435957263)) (node (lf 3691405331) (lf 116561320149076) (lf 8707836071577133973542) (lf 3691405331)) (node (lf 121510062301381) (lf 7526983234382605828120) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986864231) (lf 8855301942174068244526) (lf 7986864231) (lf 7986864231))) (node (node (lf 84023517546404981246148614) (lf 3440987) (lf 738667313292935180) (lf 84023517546404981246148614)) (node (lf 1405154423445291032) (lf 878307492533633076) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16309199059) (lf 1080956280015552540) (lf 16309199059) (lf 16309199059)) (node (lf 15906676909) (lf 8855446067257749012544) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1105927) (lf 2023543) (lf 738675561106538518) (lf 1105927)) (node (lf 417827) (lf 1080943082922860560) (lf 134150485868566) (lf 417827)) (node (lf 106115624304824) (lf 1008923970718318659) (lf 106115624304824) (lf 106115624304824)) (node (lf 14564384969) (lf 7896071241543333707806) (lf 14564384969) (lf 14564384969))) (node (node (lf 80999653353768227677749252) (lf 3211529) (lf 972886381565771846) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 1008913529384468508) (lf 118761215164496) (lf 8633859947400709554314)) (node (lf 99135164195684672269221896) (lf 7822203192758487072784) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 827459) (lf 7822230229749414133804) (lf 827459) (lf 827459))) (node (node (lf 3422740499) (lf 3391803) (lf 747672313524437000) (lf 3422740499)) (node (lf 64324987297813) (lf 819749693805658147) (lf 8781623057767711047736) (lf 64324987297813)) (node (lf 16040730827) (lf 7084324427007554584600) (lf 16040730827) (lf 16040730827)) (node (lf 1908841) (lf 8855256909476329340980) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551422750854) (lf 3260777) (lf 90169483231246) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 864791194952532022) (lf 12416622745) (lf 12416622745)) (node (lf 119311307530437) (lf 7895990175650529263644) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194287) (lf 698139315229851656) (lf 16175194287) (lf 16175194287))))) (node (node (node (node (lf 90119) (lf 7584194641) (lf 738675560435449868) (lf 90119)) (node (lf 119307280507017) (lf 3252619) (lf 8707836058382994440206) (lf 119307280507017)) (node (lf 1466539) (lf 918839882200670272) (lf 1466539) (lf 1466539)) (node (lf 65426915254343) (lf 7822320292945868685340) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 13356032135) (lf 135805189939383) (lf 15973179502) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 900827138058944536) (lf 936831194455736342) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 6420169578360718196752) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810635) (lf 864786797241565230) (lf 1810635) (lf 1810635))) (node (node (lf 7527046286980976582788) (lf 3375385) (lf 127553751744616) (lf 7527046286980976582788)) (node (lf 3154468903) (lf 900827138461597726) (lf 8560036937906308562980) (lf 3154468903)) (node (lf 128107668906121) (lf 7527172381168909221904) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990851) (lf 7896125292435443646508) (lf 1990851) (lf 1990851))) (node (node (lf 86321931657363) (lf 3342663) (lf 7969930263337716285448) (lf 86321931657363)) (node (lf 31339772796967) (lf 810743601377476654) (lf 1071964472044535876) (lf 31339772796967)) (node (lf 62128917192777) (lf 7527136356769936703512) (lf 62128917192777) (lf 62128917192777)) (node (lf 1925227) (lf 7527136373262611120182) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1204363) (lf 16577896691) (lf 747682759824424974) (lf 1204363)) (node (lf 1302683) (lf 92369916657680) (lf 114359142055956) (lf 1302683)) (node (lf 12685058205) (lf 954873083104755784) (lf 12685058205) (lf 12685058205)) (node (lf 118211661586583) (lf 1080956280149770270) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110512261111943) (lf 134155989614776) (lf 1107975678689460260) (lf 110512261111943)) (node (lf 6715398561535624495238) (lf 92369916755996) (lf 135250937036836) (lf 6715398561535624495238)) (node (lf 14430052551) (lf 7895918111459421437968) (lf 14430052551) (lf 14430052551)) (node (lf 15101304989) (lf 900825489865244736) (lf 15101304989) (lf 15101304989))) (node (node (lf 11745222795) (lf 3195173) (lf 8559955857719852957704) (lf 11745222795)) (node (lf 7583686701) (lf 107214062026798) (lf 8781623046772594769956) (lf 7583686701)) (node (lf 59928820162629) (lf 6715317487938654404632) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241445) (lf 7084369475098456277038) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230218758660702340) (lf 3473749) (lf 639588121490604044) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 963865983540813870) (lf 972891877311971408) (lf 135801968320663)) (node (lf 123709085556937) (lf 6715326497336932417564) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057873101) (lf 7896107289032050409536) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 4630814725) (lf 16443662517) (lf 828747553519894548) (lf 4630814725)) (node (lf 52228882882575) (lf 918813493921341456) (lf 972858891963138068) (lf 52228882882575)) (node (lf 12819292335) (lf 1080976068271767619) (lf 12819292335) (lf 12819292335)) (node (lf 53332287332377) (lf 7084360459103108497438) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1138699) (lf 3195139) (lf 891820488761327684) (lf 1138699)) (node (lf 1044936279962468516) (lf 900805692213452828) (lf 118760409858116) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 7084324422609508073488) (lf 57729259986953) (lf 57729259986953)) (node (lf 12987084341976450695248) (lf 6641611587432091074604) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 5435957257) (lf 3195187) (lf 129751499767816) (lf 5435957257)) (node (lf 16308936883) (lf 123156577935456) (lf 7305793459875714990136) (lf 16308936883)) (node (lf 121510062301325) (lf 774711505085366296) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798631) (lf 7822338317239982850094) (lf 7986798631) (lf 7986798631))) (node (node (lf 87421443301511) (lf 3318163) (lf 7969885229540465754124) (lf 87421443301511)) (node (lf 12416639157) (lf 954862087988478004) (lf 12416639157) (lf 12416639157)) (node (lf 8929188018558074372242) (lf 7084324429206577840156) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1957999) (lf 8265105225299742343240) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4764803079) (lf 1684411689229533238) (lf 936833944711200790) (lf 4764803079)) (node (lf 1466531) (lf 711652308504789016) (lf 6789140491931134230550) (lf 1466531)) (node (lf 1597507) (lf 1080981571400237142) (lf 1597507) (lf 1597507)) (node (lf 123709622493337) (lf 7896125284738862252062) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 95117487743115) (lf 3326217) (lf 1107994370387132486) (lf 95117487743115)) (node (lf 24741897609229) (lf 1080971123422527516) (lf 127557845188696) (lf 24741897609229)) (node (lf 110514274869385) (lf 7084360451406527102992) (lf 110514274869385) (lf 110514274869385)) (node (lf 843843) (lf 7084369473998944649260) (lf 843843) (lf 843843))) (node (node (lf 14161191059) (lf 3408193) (lf 7969822176946659196936) (lf 14161191059)) (node (lf 101716973740197) (lf 864785690951942188) (lf 8560181070686570725444) (lf 101716973740197)) (node (lf 16040730767) (lf 6715398552731947221016) (lf 16040730767) (lf 16040730767)) (node (lf 1621353597059760200) (lf 7896071253637961613364) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 48929945346069) (lf 3244397) (lf 135249460641806) (lf 48929945346069)) (node (lf 12416524441) (lf 900827140072210486) (lf 12416524441) (lf 12416524441)) (node (lf 121510599237829) (lf 7379508363183486566428) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040911023) (lf 828747552714588168) (lf 16040911023) (lf 16040911023))))) (node (node (node (node (lf 286739) (lf 8657969233) (lf 891797947766325260) (lf 286739)) (node (lf 119309428007061) (lf 3449251) (lf 82473304375316) (lf 119309428007061)) (node (lf 1548349) (lf 954870336271843392) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151174) (lf 7822338307344378200092) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 40133852274697) (lf 16577798361) (lf 16509788278) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 954846689523949592) (lf 972859991474765846) (lf 10846928735012479320070)) (node (lf 8412670172896167502018) (lf 7379400270195359711248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1663131) (lf 1080959579355742254) (lf 1663131) (lf 1663131))) (node (node (lf 9961448974183116652550) (lf 3522841) (lf 134150821511284) (lf 9961448974183116652550)) (node (lf 25841409253391) (lf 954849988058832926) (lf 7305793448880598712356) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 8855337954478412857360) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315726437) (lf 8265096202707324796972) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136283283) (lf 3375437) (lf 936823497874341896) (lf 117110136283283)) (node (lf 65424767508519) (lf 864786796906020910) (lf 8707800060372300988486) (lf 65424767508519)) (node (lf 12396716465226405969936) (lf 8855301930079440338968) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906726059) (lf 8855301946572114755638) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1597587) (lf 16577880243) (lf 936833944174329870) (lf 1597587)) (node (lf 10478164980977407000588) (lf 878296495001272336) (lf 134150351650836) (lf 10478164980977407000588)) (node (lf 1548445) (lf 963880284506996808) (lf 1548445) (lf 1548445)) (node (lf 972895731106496662) (lf 7084324430306089467934) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 92919001325701) (lf 16376365244) (lf 936839992360697894) (lf 92919001325701)) (node (lf 8486322024707295297670) (lf 774704902311346204) (lf 135251071254566) (lf 8486322024707295297670)) (node (lf 15503777927) (lf 810740301567524880) (lf 15503777927) (lf 15503777927)) (node (lf 1810637) (lf 918844286421270600) (lf 1810637) (lf 1810637))) (node (node (lf 11745353871) (lf 3326245) (lf 7231799291609604079624) (lf 11745353871)) (node (lf 4362444817) (lf 100066832965686) (lf 7674728331454972461094) (lf 4362444817)) (node (lf 100344237589254090412032012) (lf 8855139800492854706200) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547845) (lf 7896026214343152943150) (lf 16443547845) (lf 16443547845))) (node (node (lf 17044108140563) (lf 3424599) (lf 666609719254876172) (lf 17044108140563)) (node (lf 9076626847213796245654) (lf 1008913530592428078) (lf 8781713147352444665944) (lf 9076626847213796245654)) (node (lf 132505178579089) (lf 7822131141761518780444) (lf 132505178579089) (lf 132505178579089)) (node (lf 130307900154029) (lf 7896125303430559924288) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 13221568645) (lf 2007253) (lf 972862741596012564) (lf 13221568645)) (node (lf 105014031999119) (lf 954842291477438480) (lf 101165136543766) (lf 105014031999119)) (node (lf 1564847) (lf 963886881576763476) (lf 1564847) (lf 1564847)) (node (lf 12691792317210438467608) (lf 7084369466302363254814) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 13624270987) (lf 3285391) (lf 1044942876092203076) (lf 13624270987)) (node (lf 1044936279962452104) (lf 918841536836894748) (lf 135253084520516) (lf 1044936279962452104)) (node (lf 57730333745221) (lf 7895981161854204739600) (lf 57730333745221) (lf 57730333745221)) (node (lf 123709823844560) (lf 7527055302971760164908) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 114908697043081) (lf 3408183) (lf 9127854088) (lf 114908697043081)) (node (lf 1482805) (lf 131954482937968) (lf 8781532985775163473976) (lf 1482805)) (node (lf 130305886822541) (lf 864783497632940056) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257863) (lf 8265105211006091182126) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879239) (lf 3473761) (lf 8707836057283482812428) (lf 118207768879239)) (node (lf 101717107875993) (lf 963869282075697204) (lf 101717107875993) (lf 101717107875993)) (node (lf 48933972254741) (lf 7895981168451274506268) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194347) (lf 8855401037858544992332) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2617434119) (lf 16577880279) (lf 1098963531296833558) (lf 2617434119)) (node (lf 10773348923200854310916) (lf 774708756306296856) (lf 9076536757075279380502) (lf 10773348923200854310916)) (node (lf 680003) (lf 5756068777307456864272) (lf 680003) (lf 680003)) (node (lf 15101272265) (lf 8855401012569777553438) (lf 15101272265) (lf 15101272265))) (node (node (lf 112709673787525) (lf 3293453) (lf 1044949473161969744) (lf 112709673787525)) (node (lf 7315234829) (lf 783713201077731358) (lf 134155988795496) (lf 7315234829)) (node (lf 128107668906183) (lf 7896017190651223769104) (lf 128107668906183) (lf 128107668906183)) (node (lf 106994141370981130044981282) (lf 7896026213243641315372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1220629) (lf 3547567) (lf 7305793433487435923464) (lf 1220629)) (node (lf 101716973625493) (lf 900827139401121836) (lf 7969930296323065118788) (lf 101716973625493)) (node (lf 130855844004038) (lf 7895990173451506008088) (lf 130855844004038) (lf 130855844004038)) (node (lf 132506789404841) (lf 7822320306140008218676) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 31337759285257) (lf 3162479) (lf 7231862345302922264590) (lf 31337759285257)) (node (lf 516147) (lf 963870381587324982) (lf 516147) (lf 516147)) (node (lf 134704738771093) (lf 7084369465202851627036) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084202605) (lf 972862740790706184) (lf 70926084202605) (lf 70926084202605))))) (node (node (node (node (lf 1138821) (lf 132507057856721) (lf 1071941932861472780) (lf 1138821)) (node (lf 7969822186296669536392) (lf 3383707) (lf 7674521155976508391444) (lf 7969822186296669536392)) (node (lf 4094074925) (lf 1008911880586788928) (lf 4094074925) (lf 4094074925)) (node (lf 103367511432038389123694614) (lf 8265096193911231774748) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 9740205143286557491204) (lf 16443580601) (lf 828752501791981604) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 1008895936929988632) (lf 107763145932836) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 8855139796094808195088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321741) (lf 954862088324022324) (lf 6510321741) (lf 6510321741))) (node (node (lf 9731956875) (lf 3473693) (lf 630578723212591112) (lf 9731956875)) (node (lf 131403384938639) (lf 1008895937332641822) (lf 8781532974780047196196) (lf 131403384938639)) (node (lf 1679563) (lf 8855391997673941401616) (lf 1679563) (lf 1679563)) (node (lf 7852630117) (lf 8855446056262632734764) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516071190661) (lf 3539277) (lf 9002983960264349253640) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 900815593925050414) (lf 9003074066341757288518) (lf 93696104730989123407855638)) (node (lf 16174948557) (lf 8855355973274968883224) (lf 16174948557) (lf 16174948557)) (node (lf 1941613) (lf 7896125297933001785398) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1409359877) (lf 1675403390463279188) (lf 1098963530759962638) (lf 1409359877)) (node (lf 121506572181645) (lf 819744752043212816) (lf 7674674278363839266836) (lf 121506572181645)) (node (lf 4362592287) (lf 1080973869248479299) (lf 4362592287) (lf 4362592287)) (node (lf 1777753) (lf 8264916051025648255006) (lf 1777753) (lf 1777753))) (node (node (lf 110512261177481) (lf 2015470) (lf 1098969578946330662) (lf 110512261177481)) (node (lf 101716168335497) (lf 810737553593761820) (lf 114361557975096) (lf 101716168335497)) (node (lf 48933166964805) (lf 918826692624613392) (lf 48933166964805) (lf 48933166964805)) (node (lf 6510338079) (lf 1080973873006903368) (lf 6510338079) (lf 6510338079))) (node (node (lf 1140973581) (lf 3260711) (lf 90169080578056) (lf 1140973581)) (node (lf 1369155862459154448) (lf 109962438402120) (lf 882796795020214310) (lf 1369155862459154448)) (node (lf 100344827939109294114897932) (lf 6641539518842936737816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449944167) (lf 7527136368864564609070) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238650327059) (lf 3211609) (lf 129751768203276) (lf 30238650327059)) (node (lf 35737953558581) (lf 819754099167117364) (lf 9076870059731589120088) (lf 35737953558581)) (node (lf 8855446076609772716176) (lf 783718704608559132) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177933) (lf 8265096213702441074752) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 11074183301) (lf 16443416757) (lf 85222084313108) (lf 11074183301)) (node (lf 104464276209806) (lf 1008895936393117712) (lf 118757322850326) (lf 104464276209806)) (node (lf 8657575993) (lf 1080980469741125716) (lf 8657575993) (lf 8657575993)) (node (lf 14564384981) (lf 8855256897381701435422) (lf 14564384981) (lf 14564384981))) (node (node (lf 42333143965709) (lf 3514795) (lf 107760730013723) (lf 42333143965709)) (node (lf 11611234443) (lf 963856087936163868) (lf 127556637229126) (lf 11611234443)) (node (lf 48933703852041) (lf 6715398548333900709904) (lf 48933703852041) (lf 48933703852041)) (node (lf 15101264080) (lf 8855220876281263800364) (lf 15101264080) (lf 15101264080))) (node (node (lf 114358941237384) (lf 3178809) (lf 8707601867903835865096) (lf 114358941237384)) (node (lf 31339638464533) (lf 878297596391964716) (lf 891813889879621688) (lf 31339638464533)) (node (lf 8707800064226900869260) (lf 1008898685709058072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911015) (lf 7527091336166825705524) (lf 16040911015) (lf 16040911015))) (node (node (lf 7895918115861830975622) (lf 3195235) (lf 6051198666989325418510) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 1008913530995081268) (lf 106115288703129) (lf 106115288703129)) (node (lf 102762089264516544363790356) (lf 6715398554930970476572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194343) (lf 8855446079352376918102) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 10134560903) (lf 2023607) (lf 12349300792) (lf 10134560903)) (node (lf 95119098552453) (lf 878300893584719896) (lf 7674728322658879438870) (lf 95119098552453)) (node (lf 1728707) (lf 6641512492847125954576) (lf 1728707) (lf 1728707)) (node (lf 778333) (lf 864785697729937452) (lf 778333) (lf 778333))) (node (node (lf 95118293049477) (lf 3490067) (lf 114359612211280) (lf 95118293049477)) (node (lf 130303739076749) (lf 819744752982736926) (lf 15838740588) (lf 130303739076749)) (node (lf 128107132035269) (lf 7527091316375616405520) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876131) (lf 7822284272944942678060) (lf 1876131) (lf 1876131))) (node (node (lf 29139004497941) (lf 3260741) (lf 8707745983091911983112) (lf 29139004497941)) (node (lf 134702322458773) (lf 963864884029186092) (lf 8560262135479863541828) (lf 134702322458773)) (node (lf 130855441318030) (lf 7379508360984463310872) (lf 130855441318030) (lf 130855441318030)) (node (lf 132506789388457) (lf 7896125296833490157620) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10330573011789929414664) (lf 3342703) (lf 8781388847497343172622) (lf 10330573011789929414664)) (node (lf 94905178124558540946620442) (lf 1008913531129298998) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9003002018649834406084) (lf 8855256896282189807644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084202577) (lf 74775380844552) (lf 70926084202577) (lf 70926084202577)))))) (node (node (node (node (node (lf 90117) (lf 7584194665) (lf 698140415009931276) (lf 90117)) (node (lf 101715094462613) (lf 3277173) (lf 882783600880680974) (lf 101715094462613)) (node (lf 1564851) (lf 900825483422752832) (lf 1564851) (lf 1564851)) (node (lf 9003002018649834291348) (lf 8265006121918684200988) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 13355835527) (lf 16577880247) (lf 14496784472) (lf 13355835527)) (node (lf 99517413499013) (lf 864774695835664408) (lf 7969930271034297679894) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 5829873768000938803216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 680011) (lf 1080958479844114476) (lf 680011) (lf 680011))) (node (node (lf 7527046280383705464964) (lf 3277079) (lf 1071984265065775208) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 878307491057238046) (lf 16509829238) (lf 8707709974640019669132)) (node (lf 128107668971721) (lf 7822284257551779889168) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990891) (lf 7822320301741961707564) (lf 1990891) (lf 1990891))) (node (node (lf 46732801187861) (lf 3227975) (lf 9002902895471056437256) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 1080958476085649452) (lf 9003074065242245660740) (lf 9002857884217955877012)) (node (lf 62128917192781) (lf 7084369463003828371480) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789159081) (lf 8855401024664405458996) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 1204359) (lf 132506990739664) (lf 698140415144149006) (lf 1204359)) (node (lf 253979) (lf 878287698908119056) (lf 101165002326036) (lf 253979)) (node (lf 12953559197) (lf 1080971125838446656) (lf 12953559197) (lf 12953559197)) (node (lf 119311441649815) (lf 900812295054622750) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 110510650499207) (lf 135256306548920) (lf 1044925283906158628) (lf 110510650499207)) (node (lf 127004935774343) (lf 1080971123154092056) (lf 129753378816036) (lf 127004935774343)) (node (lf 12027736542807803314182) (lf 7379409277394614468624) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101305045) (lf 963870387090407478) (lf 15101305045) (lf 15101305045))) (node (node (lf 11745239183) (lf 3440927) (lf 7231790284410349322248) (lf 11745239183)) (node (lf 1071961176664227982) (lf 94569275613228) (lf 891802894763343908) (lf 1071961176664227982)) (node (lf 44535388921925) (lf 756690509505986584) (lf 44535388921925) (lf 44535388921925)) (node (lf 6778560549) (lf 7822230230848925761582) (lf 6778560549) (lf 6778560549))) (node (node (lf 6641530511650192507012) (lf 3375445) (lf 1071931486695702536) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 918829986596020270) (lf 8707836094666878156880) (lf 101717107859607)) (node (lf 16175079633) (lf 8855446045267516456984) (lf 16175079633) (lf 16175079633)) (node (lf 13429734148749316948012) (lf 8855446061760190873654) (lf 13429734148749316948012) (lf 13429734148749316948012)))) (node (node (node (lf 4630618117) (lf 1675403389523623988) (lf 9933119508) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 900809545336029200) (lf 8560226080294565445652) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 1008918477656555596) (lf 12953575599) (lf 12953575599)) (node (lf 53332287348761) (lf 7895990176750040891422) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7379454317793297612932) (lf 70926084087873) (lf 936849887965347896) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 864776894858919964) (lf 12349079608) (lf 128104447385737)) (node (lf 44535120453641) (lf 6420241635954756255760) (lf 44535120453641) (lf 44535120453641)) (node (lf 106390194929471084095537232) (lf 1008923975550238806) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1140957193) (lf 3178801) (lf 114358336749576) (lf 1140957193)) (node (lf 92487031301390908245950482) (lf 117659019796566) (lf 8781623047872106397734) (lf 92487031301390908245950482)) (node (lf 130306155323589) (lf 7822131139562495524888) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927751) (lf 7527172397661583638574) (lf 7449927751) (lf 7449927751))) (node (node (lf 87421443301523) (lf 3473755) (lf 747674512547692556) (lf 87421443301523)) (node (lf 1405158271937331224) (lf 900818892459933748) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14295916691) (lf 6420241642551826022428) (lf 14295916691) (lf 14295916691)) (node (lf 130307497500845) (lf 7822338331533634011208) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1006706695) (lf 65427854778423) (lf 747682760361295894) (lf 1006706695)) (node (lf 1351843) (lf 1080971122617221136) (lf 135249997512726) (lf 1351843)) (node (lf 12953567420) (lf 1008923977362178134) (lf 12953567420) (lf 12953567420)) (node (lf 119311441666201) (lf 8265006123018195828766) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 81000833945388945089052676) (lf 3227913) (lf 1044943975603830854) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1080949679992365084) (lf 127557308317776) (lf 1417261)) (node (lf 114912455614661) (lf 7895990169053459496976) (lf 114912455614661) (lf 114912455614661)) (node (lf 827427) (lf 7896017206044386557996) (lf 827427) (lf 827427))) (node (node (lf 82814444134824463330082835) (lf 3506491) (lf 7231952413996934955016) (lf 82814444134824463330082835)) (node (lf 93089501971846011145191444) (lf 819749701120606252) (lf 972878683172438072) (lf 93089501971846011145191444)) (node (lf 14027415695) (lf 7895981166252251250712) (lf 14027415695) (lf 14027415695)) (node (lf 13282160193960349040712) (lf 7379562419573154644020) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1253401) (lf 3309929) (lf 108861181181966) (lf 1253401)) (node (lf 106115288604825) (lf 864791188510081078) (lf 106115288604825) (lf 106115288604825)) (node (lf 119311307530389) (lf 8264925057125391384604) (lf 119311307530389) (lf 119311307530389)) (node (lf 1958123) (lf 10402988040) (lf 1958123) (lf 1958123))))) (node (node (node (node (lf 155655) (lf 70926084153425) (lf 747682759690207244) (lf 155655)) (node (lf 119309428007063) (lf 3277175) (lf 9076770939857856561166) (lf 119309428007063)) (node (lf 1466523) (lf 918841539252813888) (lf 1466523) (lf 1466523)) (node (lf 48934106488855) (lf 7896107269240841109532) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 7305658333200028598407) (lf 16577896681) (lf 16375570548) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 918817891968114712) (lf 8707836062781040951318) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 6641530507245635469328) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810587) (lf 900815594260594734) (lf 1810587) (lf 1810587))) (node (node (lf 1171471) (lf 3408153) (lf 1099009161364930670) (lf 1171471)) (node (lf 3154436111) (lf 918821190502998046) (lf 7305739405685070168100) (lf 3154436111)) (node (lf 8560262142083443769540) (lf 7822320286348798918672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990819) (lf 8265060173910305767468) (lf 1990819) (lf 1990819))) (node (node (lf 117108257235091) (lf 3408201) (lf 8560226073697495678984) (lf 117108257235091)) (node (lf 31339772796951) (lf 878300895061114926) (lf 1098986069808808004) (lf 31339772796951)) (node (lf 53331750363153) (lf 7822284261949826400280) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449976939) (lf 7822284278442500816950) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1335435) (lf 16443662547) (lf 828747553117241358) (lf 1335435)) (node (lf 1269907) (lf 107213659176976) (lf 118757188632596) (lf 1269907)) (node (lf 1548469) (lf 954873077803057219) (lf 1548469) (lf 1548469)) (node (lf 135804116164759) (lf 6420241643651337650206) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 84122371432581) (lf 16443613405) (lf 90170356400164) (lf 84122371432581)) (node (lf 8486322024707362447522) (lf 92369446264860) (lf 11006902308) (lf 8486322024707362447522)) (node (lf 15503794375) (lf 8855148803294062952464) (lf 15503794375) (lf 15503794375)) (node (lf 14832804045) (lf 918839888374759488) (lf 14832804045) (lf 14832804045))) (node (node (lf 96217938911367) (lf 3227941) (lf 9002677715489687502856) (lf 96217938911367)) (node (lf 4362461201) (lf 98967322124340) (lf 972867688056160292) (lf 4362461201)) (node (lf 44535388872717) (lf 7379400274593406222360) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443613413) (lf 7379517380278345973806) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957683957892) (lf 3539285) (lf 81373255860236) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 963877534318641198) (lf 1071971069114302544) (lf 7010591510958326464662)) (node (lf 114912724066449) (lf 7084261378811794538524) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507057873069) (lf 8265042170506912530496) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 9463472261) (lf 16443662549) (lf 882790749048438804) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 918813493921603600) (lf 1098959681529741332) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 1080976073842098252) (lf 12819292319) (lf 12819292319)) (node (lf 48933972287513) (lf 7527082316872943042590) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 1006739467) (lf 3219847) (lf 936856485035114564) (lf 1006739467)) (node (lf 1044928033423917192) (lf 900827138327379996) (lf 127556503011396) (lf 1044928033423917192)) (node (lf 48933703852101) (lf 7379472327789397770256) (lf 48933703852101) (lf 48933703852101)) (node (lf 12987084341976450662480) (lf 6715398563727063498796) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 79724190736521) (lf 3391797) (lf 130851011411976) (lf 79724190736521)) (node (lf 12282388627) (lf 123158389915744) (lf 7674728341350577111096) (lf 12282388627)) (node (lf 130306155323533) (lf 783718704340123672) (lf 130306155323533) (lf 130306155323533)) (node (lf 6912794663) (lf 8855355985369596788782) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615985504407) (lf 3375457) (lf 891789700623810572) (lf 100615985504407)) (node (lf 106115288719529) (lf 954862082686738484) (lf 106115288719529) (lf 106115288719529)) (node (lf 1744981) (lf 7379472334386467536924) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666995246) (lf 8855401035659521736776) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1543626759) (lf 13798700558169410289718) (lf 972862741730230294) (lf 1543626759)) (node (lf 1351717) (lf 878288798956634136) (lf 7231862349700968775702) (lf 1351717)) (node (lf 565315) (lf 1080987066810892384) (lf 565315) (lf 565315)) (node (lf 14564368585) (lf 8855355976573503766558) (lf 14564368585) (lf 14564368585))) (node (node (lf 112709673787531) (lf 3178765) (lf 108862054072390) (lf 112709673787531)) (node (lf 4094009381) (lf 92369580482590) (lf 135254426697816) (lf 4094009381)) (node (lf 119311039013063) (lf 7379508356586416799760) (lf 119311039013063) (lf 119311039013063)) (node (lf 843811) (lf 7379517379178834346028) (lf 843811) (lf 843811))) (node (node (lf 12013723795) (lf 3440961) (lf 8707691939896383438856) (lf 12013723795)) (node (lf 99517816152213) (lf 878307491996762156) (lf 8707755023276515573828) (lf 99517816152213)) (node (lf 16040681671) (lf 7084333434206809341976) (lf 16040681671) (lf 16040681671)) (node (lf 1621357445551800392) (lf 8265006135112823734324) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 31337759301641) (lf 3260781) (lf 9530507278) (lf 31337759301641)) (node (lf 516157) (lf 918834384642531382) (lf 516157) (lf 516157)) (node (lf 121510599237781) (lf 7527082315773431414812) (lf 121510599237781) (lf 121510599237781)) (node (lf 1958063) (lf 882790748243132424) (lf 1958063) (lf 1958063))))) (node (node (node (node (lf 548883) (lf 132507192107241) (lf 936833944040112140) (lf 548883)) (node (lf 119309428007049) (lf 3187075) (lf 6124994653782087483412) (lf 119309428007049)) (node (lf 4362575925) (lf 963875884313002048) (lf 4362575925) (lf 4362575925)) (node (lf 103366625961301253300994070) (lf 7896125283639350624284) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 9739988966106397196292) (lf 16577798329) (lf 1269888) (lf 9739988966106397196292)) (node (lf 10847144912193109418018) (lf 954870333587488792) (lf 1098960781041369110) (lf 10847144912193109418018)) (node (lf 7822338331541218279556) (lf 7526974222785304559632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 120960373571738) (lf 819754099502661684) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 9961448981879765196806) (lf 3375389) (lf 135250333139062) (lf 9961448981879765196806)) (node (lf 61026049777679) (lf 954870333990141982) (lf 7969876235535350530084) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 7822338300747308433424) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852597349) (lf 8855392013067104190508) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321931657349) (lf 3391821) (lf 8560262102494514708488) (lf 86321931657349)) (node (lf 65424767508503) (lf 864786790463569966) (lf 936857582734803014) (lf 65424767508503)) (node (lf 12396716473473078722576) (lf 7822320290746845429784) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040943819) (lf 7896107283534492270646) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 7158066364012550996100) (lf 16309182643) (lf 972862741193359374) (lf 7158066364012550996100)) (node (lf 10478164998020038606868) (lf 783715955024183312) (lf 135249863294996) (lf 10478164998020038606868)) (node (lf 1564735) (lf 1008916278633300040) (lf 1564735) (lf 1564735)) (node (lf 1108004270019068054) (lf 7527046288075924013086) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 110512261111941) (lf 15839494332) (lf 972868789379727398) (lf 110512261111941)) (node (lf 101716168335525) (lf 783715955829489692) (lf 11141120038) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 819747500822282256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14832738461) (lf 954873083440300104) (lf 14832738461) (lf 14832738461))) (node (node (lf 6420178585566483398790) (lf 3162407) (lf 7674521149379438624776) (lf 6420178585566483398790)) (node (lf 7583834157) (lf 105564391891008) (lf 7969876236634862157862) (lf 7583834157)) (node (lf 100344827885064449117683724) (lf 756691609017630744) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547813) (lf 8264961095818015064110) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238650343447) (lf 3490135) (lf 675616918509633548) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 1080959575597105187) (lf 9003074076237361938520) (lf 9076653869361651826838)) (node (lf 123709085524113) (lf 7895918118056491204636) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175177957) (lf 8265060184905422045248) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 10000375941) (lf 2007221) (lf 1044920335634071572) (lf 10000375941)) (node (lf 855771350710796430) (lf 954870333050617872) (lf 107762206408726) (lf 855771350710796430)) (node (lf 1564831) (lf 1008922875703066708) (lf 1564831) (lf 1564831)) (node (lf 12691792317210304249880) (lf 7379517371482252951582) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 7453250302387237781643) (lf 3326211) (lf 1071964473856475204) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 954852741669879836) (lf 13154385988) (lf 3154485291)) (node (lf 48933166948361) (lf 8264916043329066860560) (lf 48933166948361) (lf 48933166948361)) (node (lf 123709823844560) (lf 7822203208151649861676) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 79724123619464) (lf 3424567) (lf 7231862342004387381256) (lf 79724123619464)) (node (lf 31339638579237) (lf 783720896249823267) (lf 882806690624864312) (lf 31339638579237)) (node (lf 130306960629901) (lf 900812294651969560) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257831) (lf 8855401021365870575662) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782161559) (lf 3490145) (lf 972854493916626956) (lf 118209782161559)) (node (lf 12416639145) (lf 963877534721294388) (lf 12416639145) (lf 12416639145)) (node (lf 64327403610133) (lf 8264916049926136627228) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194347) (lf 8855446073854818779212) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 4764917767) (lf 16577880247) (lf 85222218530838) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 783715955561054232) (lf 738672810851074070) (lf 10773348927598900822020)) (node (lf 1614019) (lf 756688309945827344) (lf 1614019) (lf 1614019)) (node (lf 15101272217) (lf 8855446048566051340318) (lf 15101272217) (lf 15101272217))) (node (node (lf 95118293082253) (lf 3162383) (lf 1071971070926241872) (lf 95118293082253)) (node (lf 59926403915789) (lf 878297595452440606) (lf 135255500439656) (lf 59926403915789)) (node (lf 119310502125705) (lf 8855247882485865283600) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892581) (lf 8264961094718503436332) (lf 1892581) (lf 1892581))) (node (node (lf 46730922074131) (lf 3178821) (lf 7674728314962298044424) (lf 46730922074131)) (node (lf 134702591025317) (lf 918828892922937388) (lf 8560226106682844512324) (lf 134702591025317)) (node (lf 114362766901390) (lf 8264925054926368129048) (lf 114362766901390) (lf 114362766901390)) (node (lf 15638257865) (lf 7896107282434980642868) (lf 15638257865) (lf 15638257865))) (node (node (lf 48929945329673) (lf 3244399) (lf 7305649321597894688782) (lf 48929945329673)) (node (lf 516123) (lf 963877534855512118) (lf 516123) (lf 516123)) (node (lf 134705007206597) (lf 7527091322972686172188) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211053) (lf 1071941932593037320) (lf 7584211053) (lf 7584211053))))) (node (node (node (node (lf 1204357) (lf 1085498367919587536) (lf 1098963530625744908) (lf 1204357)) (node (lf 972878684850667656) (lf 107214463729699) (lf 7969669061156398088212) (lf 972878684850667656)) (node (lf 4094074909) (lf 1008911876090257472) (lf 4094074909) (lf 4094074909)) (node (lf 119311441748167) (lf 8855392004271011168284) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 9740205143287027277830) (lf 16443449529) (lf 882795697320525860) (lf 9740205143287027277830)) (node (lf 100617059377319) (lf 1008889885857701912) (lf 108862657576996) (lf 100617059377319)) (node (lf 1630279) (lf 756691608480759824) (lf 1630279) (lf 1630279)) (node (lf 6510321693) (lf 1008905283852566580) (lf 6510321693) (lf 6510321693))) (node (node (lf 96216999387271) (lf 3490077) (lf 639585922467348488) (lf 96216999387271)) (node (lf 855780147877691534) (lf 1008893184392585246) (lf 882795695508586532) (lf 855780147877691534)) (node (lf 15772262603) (lf 8265105194513416765456) (lf 15772262603) (lf 15772262603)) (node (lf 7315693637) (lf 6715425586424339398702) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235077) (lf 3178833) (lf 972852294893371400) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 900815587818102830) (lf 1062958372301406278) (lf 93696104703966975552176150)) (node (lf 14027432081) (lf 7896161310237346398232) (lf 14027432081) (lf 14027432081)) (node (lf 62129722466349) (lf 8855355989767643299894) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 2483101701) (lf 1675403390463279156) (lf 1107970730014720014) (lf 2483101701)) (node (lf 846763051944411276) (lf 878301992559493136) (lf 7674728321559367811092) (lf 846763051944411276)) (node (lf 4228309039) (lf 1080973874818842696) (lf 4228309039) (lf 4228309039)) (node (lf 53332287348821) (lf 8855211861385427648542) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 110512261243017) (lf 16510730430) (lf 1107976778201088038) (lf 110512261243017)) (node (lf 128105521160359) (lf 810733699330375708) (lf 118759604551736) (lf 128105521160359)) (node (lf 57729259987013) (lf 954855489643642896) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376054815) (lf 1080976072030158924) (lf 6376054815) (lf 6376054815))) (node (node (lf 44531361898509) (lf 3309863) (lf 91268592222216) (lf 44531361898509)) (node (lf 1369155863667130384) (lf 109964250382408) (lf 891803994274971686) (lf 1369155863667130384)) (node (lf 114912724082885) (lf 6715326495137909162008) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986815079) (lf 7822284274044454305838) (lf 7986815079) (lf 7986815079))) (node (node (lf 47830836371475) (lf 3277145) (lf 135249326424076) (lf 47830836371475)) (node (lf 31339772813337) (lf 819754092724666420) (lf 1071975467160813656) (lf 31339772813337)) (node (lf 1728595) (lf 864783497901375516) (lf 1728595) (lf 1728595)) (node (lf 16175177901) (lf 8855392024062220468288) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 13221666949) (lf 16443547861) (lf 81372451397652) (lf 13221666949)) (node (lf 303139) (lf 1008885487811190800) (lf 127553416003606) (lf 303139)) (node (lf 11806492703664705601592) (lf 1080980466318344259) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 119311441764505) (lf 7379562407478526738462) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 42334217707533) (lf 3547567) (lf 107762542444612) (lf 42334217707533)) (node (lf 15772000427) (lf 963877533110681628) (lf 134153707094086) (lf 15772000427)) (node (lf 57729796874249) (lf 7084333429808762830864) (lf 57729796874249) (lf 57729796874249)) (node (lf 843877) (lf 6715425585324827770924) (lf 843877) (lf 843877))) (node (node (lf 114358941221000) (lf 3211577) (lf 8781388844198808289288) (lf 114358941221000)) (node (lf 64325255864357) (lf 810742494416699427) (lf 7969930289725995352120) (lf 64325255864357)) (node (lf 8707854109071898132620) (lf 6420241640352802766872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781959) (lf 7822239241346715402292) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551489900690) (lf 3178857) (lf 82472901722126) (lf 7896026205551489900690)) (node (lf 12953526453) (lf 1080962877555081268) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726248130400632852) (lf 7084333436405832597532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 85221547401228) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 11208302727) (lf 16577781975) (lf 13154607172) (lf 11208302727)) (node (lf 125905692598437) (lf 819744752580083736) (lf 8560172038198548529174) (lf 125905692598437)) (node (lf 1613893) (lf 7084234350616960499728) (lf 1613893) (lf 1613893)) (node (lf 761939) (lf 900814494748966956) (lf 761939) (lf 761939))) (node (node (lf 112710479093893) (lf 3195157) (lf 1044953871208480856) (lf 112710479093893)) (node (lf 846771849111306380) (lf 819741998096760862) (lf 135255903092846) (lf 846771849111306380)) (node (lf 114912455598217) (lf 7896026197850478526480) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925351) (lf 7896071249239915102252) (lf 1925351) (lf 1925351))) (node (node (lf 46731190542357) (lf 3293509) (lf 882780302345797640) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 1008900885470511148) (lf 8707836088069808390212) (lf 6936804533563976614036)) (node (lf 1712209) (lf 7822230218754297856024) (lf 1712209) (lf 1712209)) (node (lf 15638241481) (lf 8855355988668131672116) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330573028832560988180) (lf 3482023) (lf 9002749776382260445198) (lf 10330573028832560988180)) (node (lf 1564861) (lf 1080963977066709046) (lf 1564861) (lf 1564861)) (node (lf 8117540287063797563540) (lf 7379562406379015110684) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8657969263) (lf 85221279006728) (lf 8657969263) (lf 8657969263)))))) (node (node (node (node (node (lf 155653) (lf 70926084186193) (lf 10403020812) (lf 155653)) (node (lf 119307280507029) (lf 3342709) (lf 891790800135438350) (lf 119307280507029)) (node (lf 1564843) (lf 900827140743299136) (lf 1564843) (lf 1564843)) (node (lf 1761367) (lf 8855301932278463594524) (lf 1761367) (lf 1761367))) (node (node (lf 11208417415) (lf 16577781975) (lf 15570526312) (lf 11208417415)) (node (lf 125906229502117) (lf 878307490654584856) (lf 8560226081394077073430) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 756690508969115664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 104576584825608356753915930) (lf 810743601713020974) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7527046286980976582794) (lf 3293463) (lf 1099005862830047336) (lf 7527046286980976582794)) (node (lf 1062952877763625100) (lf 900809546275553310) (lf 7305658340891777351716) (lf 1062952877763625100)) (node (lf 119311039013001) (lf 7896071233846752313360) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925315) (lf 8855337969871575646252) (lf 1925315) (lf 1925315))) (node (node (lf 83417800140907063963435012) (lf 3260743) (lf 9076689871766028861448) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 1080971124496269356) (lf 1062957272789778500) (lf 9002857885867424645268)) (node (lf 53331750395921) (lf 8855256894083166552088) (lf 53331750395921) (lf 53331750395921)) (node (lf 15638012073) (lf 8855446060660679245876) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 1335431) (lf 1990771) (lf 10403037198) (lf 1335431)) (node (lf 221203) (lf 711647910458277904) (lf 107762072190996) (lf 221203)) (node (lf 1581245) (lf 918844280247222339) (lf 1581245) (lf 1581245)) (node (lf 135804250415255) (lf 954855490583167006) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 92919001325703) (lf 1108019664322756792) (lf 1071946881670430756) (lf 92919001325703)) (node (lf 100617059360903) (lf 711654507528044572) (lf 130852890460196) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 7526983229984559317008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305037) (lf 1008906383364194358) (lf 15101305037) (lf 15101305037))) (node (node (lf 96217938911371) (lf 3522847) (lf 7305577260705321746440) (lf 96217938911371)) (node (lf 4362461229) (lf 107213927809068) (lf 8560262117887677497380) (lf 4362461229)) (node (lf 42336231399437) (lf 6346382606463792283672) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906709733) (lf 7896017207143898185774) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822122132367603810436) (lf 3391829) (lf 1098953084459974664) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 918841538044854318) (lf 8781623070961850581072) (lf 135802102669479)) (node (lf 15101206673) (lf 6346391615862070296604) (lf 15101206673) (lf 15101206673)) (node (lf 13429734148748914294828) (lf 7527172407557188288576) (lf 13429734148748914294828) (lf 13429734148748914294828)))) (node (node (node (lf 2483200005) (lf 2007283) (lf 738675560972320788) (lf 2483200005)) (node (lf 1302559) (lf 900799095143686160) (lf 936830094944108564) (lf 1302559)) (node (lf 12953575583) (lf 1008918473160097859) (lf 12953575583) (lf 12953575583)) (node (lf 48934106505241) (lf 8264925058224903012382) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7379454317793767399558) (lf 3162371) (lf 972878684984377400) (lf 7379454317793767399558)) (node (lf 128105521160329) (lf 878307490923020316) (lf 108864805060676) (lf 128105521160329)) (node (lf 57730333745223) (lf 6641602564839673528336) (lf 57730333745223) (lf 57730333745223)) (node (lf 12986944728738600517712) (lf 1080981569588297814) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361882121) (lf 3211569) (lf 118756383326216) (lf 44531361882121)) (node (lf 12282405043) (lf 117659019165763) (lf 9002983976757023670310) (lf 12282405043)) (node (lf 114912724033677) (lf 7895918115857467949080) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927719) (lf 7896107279136445759534) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615582834835) (lf 3490139) (lf 7305793435686459179020) (lf 100615582834835)) (node (lf 1405158271937314840) (lf 900827139937992756) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 16309215443) (lf 6641602571436743295004) (lf 16309215443) (lf 16309215443)) (node (lf 15906480301) (lf 8855355999663247949896) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1543577607) (lf 1684411689229664342) (lf 882790749182656534) (lf 1543577607)) (node (lf 1368227) (lf 734172511369134104) (lf 10067378198) (lf 1368227)) (node (lf 12953567416) (lf 1080981569252753494) (lf 12953567416) (lf 12953567416)) (node (lf 14564384921) (lf 8855301933377975222302) (lf 14564384921) (lf 14564384921))) (node (node (lf 81000834017446539126980612) (lf 3260681) (lf 1071965573368102982) (lf 81000834017446539126980612)) (node (lf 3020251173) (lf 1080953531236483100) (lf 135253889826896) (lf 3020251173)) (node (lf 119310502125765) (lf 8264925050528321617936) (lf 119310502125765) (lf 119310502125765)) (node (lf 876647) (lf 8264952087519248678956) (lf 876647) (lf 876647))) (node (node (lf 10134659219) (lf 3350935) (lf 7305739390291907379208) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 819749694678155308) (lf 7674737355146901635140) (lf 93091568025198314593337364)) (node (lf 16040730823) (lf 8855211858086892765208) (lf 16040730823) (lf 16040730823)) (node (lf 1621357445551800420) (lf 7527136372163099492404) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13745439023113) (lf 3342697) (lf 118756785979406) (lf 13745439023113)) (node (lf 12953526441) (lf 878307492667850806) (lf 12953526441) (lf 12953526441)) (node (lf 134704470319301) (lf 8855220867485170778140) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040943791) (lf 738675560167014408) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 548871) (lf 8657969257) (lf 828747552983023628) (lf 548871)) (node (lf 101715094446217) (lf 3309943) (lf 972855593428254734) (lf 101715094446217)) (node (lf 1400987) (lf 954868685058244672) (lf 1400987) (lf 1400987)) (node (lf 65426915254295) (lf 8265042150715703230492) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 1122313) (lf 16577896665) (lf 16509747227) (lf 1122313)) (node (lf 8412526040113556504708) (lf 918841536568459288) (lf 8781623039076013375510) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 6715317483540607893520) (lf 117111478853765) (lf 117111478853765)) (node (lf 1728715) (lf 963865989043896366) (lf 1728715) (lf 1728715))) (node (node (lf 25840603766799) (lf 3424537) (lf 1108016360619688046) (lf 25840603766799)) (node (lf 7449468967) (lf 918841536971112478) (lf 7969822192339821985828) (lf 7449468967)) (node (lf 7969930299079227113608) (lf 7896107262643771342864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8929278100447367282850) (lf 8855355984270085161004) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339626131) (lf 3457353) (lf 8707800026287440527368) (lf 99516339626131)) (node (lf 34638441930791) (lf 819750800632234030) (lf 7969930297422576746566) (lf 34638441930791)) (node (lf 62127843385361) (lf 7896071238244798824472) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040960235) (lf 7896071254737473241142) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1597579) (lf 16443662515) (lf 882790748645785614) (lf 1597579)) (node (lf 1269899) (lf 774708755769425936) (lf 127553281785876) (lf 1269899)) (node (lf 12684992669) (lf 954873085252239432) (lf 12684992669) (lf 12684992669)) (node (lf 135804116066455) (lf 6641602572536254922782) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 92918464454789) (lf 16376496348) (lf 882796796832153638) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 107213659275292) (lf 107763280150566) (lf 8486285992611741450374)) (node (lf 13490512007) (lf 774711504548495376) (lf 13490512007) (lf 13490512007)) (node (lf 1810645) (lf 963875884648546368) (lf 1810645) (lf 1810645))) (node (node (lf 10671480967) (lf 3260709) (lf 666607520231620616) (lf 10671480967)) (node (lf 7583834159) (lf 100066832859171) (lf 8781695104366632828964) (lf 7583834159)) (node (lf 59928551661581) (lf 7526974227183351070744) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676933) (lf 7527091332868290822190) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957885309060) (lf 3359063) (lf 6789068428839538032652) (lf 7822230220957885309060)) (node (lf 9076653869361651925158) (lf 1008901984982138926) (lf 1098992666878574672) (lf 9076653869361651925158)) (node (lf 132506252353741) (lf 7379409283991684235292) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906726093) (lf 8855337980866691924032) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 10000343173) (lf 16443662517) (lf 891797948303196180) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 918841536031588368) (lf 90170020102166) (lf 10551960982613777399830)) (node (lf 1564855) (lf 963886879429279828) (lf 1564855) (lf 1564855)) (node (lf 53332287234073) (lf 7896017198347805163550) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 9597722763) (lf 3227907) (lf 972885277557686299) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 918823944650850332) (lf 129755526299716) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 7527046280379342618640) (lf 57729796874309) (lf 57729796874309)) (node (lf 12987084341976316444752) (lf 7084333445201925619756) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 114908697059469) (lf 3424565) (lf 134149546344456) (lf 114908697059469)) (node (lf 16308953267) (lf 131952670957680) (lf 7969876246530466807864) (lf 16308953267)) (node (lf 130306960629957) (lf 810740302104395800) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927463) (lf 7896161322331974303790) (lf 16040927463) (lf 16040927463))) (node (node (lf 118208171548823) (lf 3408225) (lf 7969930265536739541004) (lf 118208171548823)) (node (lf 106115288719513) (lf 954870335466537012) (lf 106115288719513) (lf 106115288719513)) (node (lf 48933972369477) (lf 7527046286976412385308) (lf 48933972369477) (lf 48933972369477)) (node (lf 1648379043718709294) (lf 7896161338824648720460) (lf 1648379043718709294) (lf 1648379043718709294)))) (node (node (node (lf 2617368583) (lf 1684411688424226870) (lf 1044920335768289302) (lf 2617368583)) (node (lf 10773132750418740527108) (lf 92369916723224) (lf 8560027923010472411158) (lf 10773132750418740527108)) (node (lf 581699) (lf 1080987063388209219) (lf 581699) (lf 581699)) (node (lf 119311307448473) (lf 8265096195010743402526) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 112710479093899) (lf 3195149) (lf 108860242092102) (lf 112710479093899)) (node (lf 3020201997) (lf 107213659291678) (lf 14496563288) (lf 3020201997)) (node (lf 128107132035271) (lf 7527082309176361648144) (lf 128107132035271) (lf 128107132035271)) (node (lf 942187) (lf 7527091331768779194412) (lf 942187) (lf 942187))) (node (node (lf 14161207443) (lf 3506497) (lf 8781478916191355863048) (lf 14161207443)) (node (lf 134702322573461) (lf 900814494413422636) (lf 9002902928456405270596) (lf 134702322573461)) (node (lf 13624729743) (lf 7527055291976643887128) (lf 13624729743) (lf 13624729743)) (node (lf 1621357445551784008) (lf 8855301945472603127860) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 48929945346057) (lf 3309933) (lf 6125057700878335901710) (lf 48929945346057)) (node (lf 499739) (lf 954863182198366262) (lf 499739) (lf 499739)) (node (lf 134704738771141) (lf 8264952078723155656732) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 891797947497889800) (lf 1974385) (lf 1974385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 132507192107217) (lf 972862741059141644) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 3219847) (lf 7231799298206673846292) (lf 828746454143238280)) (node (lf 4362575917) (lf 963875879145463872) (lf 4362575917) (lf 4362575917)) (node (lf 103367511432038939215151126) (lf 8855355975473992138780) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 79791760533807327459983364) (lf 16577667257) (lf 1048699) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 963853888912908312) (lf 91270471270436) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 7822122127965194256400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810525) (lf 864790095776448564) (lf 1810525) (lf 1810525))) (node (node (lf 87420906365067) (lf 3391773) (lf 76974940848136) (lf 87420906365067)) (node (lf 96218744414351) (lf 963857187447791646) (lf 8560172045895129923620) (lf 96218744414351)) (node (lf 8560262142083443753096) (lf 7896125277042280857616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258181) (lf 8265105209906579554348) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339658901) (lf 3440973) (lf 8707836055084459556872) (lf 99516339658901)) (node (lf 65424633159703) (lf 878307492130979886) (lf 8707836089169320017990) (lf 65424633159703)) (node (lf 14027432137) (lf 7896107267041817853976) (lf 14027432137) (lf 14027432137)) (node (lf 16040943787) (lf 8265042165009354391606) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1089541) (lf 1108019665060905138) (lf 1044920335231418382) (lf 1089541)) (node (lf 10478164998020038606860) (lf 878297594512916496) (lf 9933160468) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 1008916280780783688) (lf 4362592311) (lf 4362592311)) (node (lf 1108004270018969750) (lf 7822194193255813709854) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 92919001391241) (lf 134156258083004) (lf 1044926383417786406) (lf 92919001391241)) (node (lf 92919941079177) (lf 783712101566103580) (lf 107764488110136) (lf 92919941079177)) (node (lf 1646665) (lf 864783497096069136) (lf 1646665) (lf 1646665)) (node (lf 1810589) (lf 963880282695057480) (lf 1810589) (lf 1810589))) (node (node (lf 1187857) (lf 3211559) (lf 8559964864919107715080) (lf 1187857)) (node (lf 7583670289) (lf 105564391104576) (lf 8707745999584586399782) (lf 7583670289)) (node (lf 100344827939109294114947084) (lf 6346391613663047041048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15369543845) (lf 8855256906177794457646) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830836387863) (lf 3539287) (lf 90169349013516) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 1080959579020197934) (lf 1062968267906056280) (lf 9076653868811560468630)) (node (lf 132505178546321) (lf 8855148809891132719132) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057823949) (lf 8855355995265201438784) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 11074117765) (lf 16443547861) (lf 1071941933398343700) (lf 11074117765)) (node (lf 87421510402190) (lf 963849490866397200) (lf 108861718052886) (lf 87421510402190)) (node (lf 1581121) (lf 1008922871206674499) (lf 1581121) (lf 1581121)) (node (lf 123709622509781) (lf 7527091324072197799966) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1155085) (lf 3350935) (lf 1098986071620747332) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 954848888547205148) (lf 114362497499206) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 8855211853688846254096) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101296856) (lf 7895990184446622285868) (lf 15101296856) (lf 15101296856))) (node (node (lf 936828446616682632) (lf 3506487) (lf 7305649318299359805448) (lf 936828446616682632)) (node (lf 31339638579221) (lf 783720904101576748) (lf 7969885253729721565240) (lf 31339638579221)) (node (lf 8707854109071898132676) (lf 954855490180513816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577847527) (lf 8855446057362144362542) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782210711) (lf 3514795) (lf 1062926486464200716) (lf 118209782210711)) (node (lf 12416639129) (lf 1008905283517022260) (lf 12416639129) (lf 12416639129)) (node (lf 64327135043605) (lf 8855211860285916020764) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192090799) (lf 8855401042256591503444) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 4765048839) (lf 2023655) (lf 11007123492) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 878297595049787416) (lf 7674674279463350894614) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 6346364587667236257808) (lf 1630403) (lf 1630403)) (node (lf 14564270233) (lf 783720904437121068) (lf 14564270233) (lf 14564270233))) (node (node (lf 112710479126669) (lf 3211535) (lf 1098992668690514000) (lf 112710479126669)) (node (lf 90673421238057828838834188) (lf 810734798842003486) (lf 15570305128) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 7084369458605781860368) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990885) (lf 8855256905078282829868) (lf 1990885) (lf 1990885))) (node (node (lf 29139004465171) (lf 3195205) (lf 7969876220142187741192) (lf 29139004465171)) (node (lf 134702591025301) (lf 954857684640038947) (lf 9002947964452679057476) (lf 134702591025301)) (node (lf 130855844003982) (lf 8855220865286147522584) (lf 130855844003982) (lf 130855844003982)) (node (lf 15638257833) (lf 8855337974269622157364) (lf 15638257833) (lf 15638257833))) (node (node (lf 48932092846101) (lf 3285391) (lf 7969732108252646506510) (lf 48932092846101)) (node (lf 1007679) (lf 1008906383028650038) (lf 1007679) (lf 1007679)) (node (lf 121510330671253) (lf 7822239228152575868956) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913489) (lf 1098963530357309448) (lf 62129856913489) (lf 62129856913489))))) (node (node (node (node (lf 1335429) (lf 132507124990184) (lf 1107970729880502284) (lf 1335429)) (node (lf 972878684850651272) (lf 684626312694005776) (lf 8559964871516177481748) (lf 972878684850651272)) (node (lf 4094009373) (lf 1008913531800387648) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415315) (lf 8855401011470265925660) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 9740205143287027277828) (lf 15638143161) (lf 891802896575283236) (lf 9740205143287027277828)) (node (lf 96218610196615) (lf 1008913529116033048) (lf 114360215797796) (lf 96218610196615)) (node (lf 47833655336967) (lf 6346391609265000529936) (lf 47833655336967) (lf 47833655336967)) (node (lf 6241820749) (lf 1080962877890625588) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731956871) (lf 3522845) (lf 81372987424776) (lf 9731956871)) (node (lf 1071961176664260774) (lf 1080953531370700830) (lf 7969885242734605287460) (lf 1071961176664260774)) (node (lf 1925323) (lf 8855401004873196158992) (lf 1925323) (lf 1925323)) (node (lf 7315693605) (lf 7084360467899201519662) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136316053) (lf 3211601) (lf 9003074032256896827400) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 900827139535339566) (lf 1071965571556163654) (lf 93696104730989123407757334)) (node (lf 15101206729) (lf 8265096191712208519192) (lf 15101206729) (lf 15101206729)) (node (lf 13429734148749317144652) (lf 7896161326730020814902) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 4630585349) (lf 1675403390463148084) (lf 85221681659918) (lf 4630585349)) (node (lf 990878240020267148) (lf 864780748316999696) (lf 7969876226739257507860) (lf 990878240020267148)) (node (lf 4228309023) (lf 954875276826345539) (lf 4228309023) (lf 4228309023)) (node (lf 48934106603593) (lf 6641611579735509680158) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 6198790635083801870468) (lf 2015422) (lf 91269868027942) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 819740898585133084) (lf 127555697705016) (lf 128104447402121)) (node (lf 40136939708425) (lf 963862688898400272) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843297) (lf 963886879764824148) (lf 1843297) (lf 1843297))) (node (node (lf 1140973577) (lf 3326247) (lf 101164197019656) (lf 1140973577)) (node (lf 1466419) (lf 112161461657676) (lf 7969930279830390702118) (lf 1466419)) (node (lf 112713566560397) (lf 7084261376612771282968) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274567) (lf 7896071250339426730030) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832447049751) (lf 3359067) (lf 9396289548) (lf 47832447049751)) (node (lf 35737953558553) (lf 864790095440904244) (lf 1098997064925085784) (lf 35737953558553)) (node (lf 5839167571) (lf 900812294920405020) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 8265105220901695832128) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 13221798021) (lf 16443547829) (lf 10403102742) (lf 13221798021)) (node (lf 319523) (lf 1008913528579162128) (lf 129752439291926) (lf 319523)) (node (lf 106115624304824) (lf 1080980471888609364) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101272279) (lf 7527136360068471586846) (lf 15101272279) (lf 15101272279))) (node (node (lf 42333143932933) (lf 3383707) (lf 107760730464324) (lf 42333143932933)) (node (lf 11745452171) (lf 1008895937198424092) (lf 135253218738246) (lf 11745452171)) (node (lf 57730333745161) (lf 7379481334988652527632) (lf 57730333745161) (lf 57730333745161)) (node (lf 876645) (lf 7084360466799689891884) (lf 876645) (lf 876645))) (node (node (lf 1204243) (lf 3277113) (lf 738665114269679624) (lf 1204243)) (node (lf 64325255864341) (lf 810742501865848876) (lf 936849886153408568) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 6641602569237720039448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781927) (lf 7896026217641687826484) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026202252887867526) (lf 3211625) (lf 6051207674188580175886) (lf 7896026202252887867526)) (node (lf 101716973658265) (lf 1080962874132160564) (lf 101716973658265) (lf 101716973658265)) (node (lf 102762974726246480931749908) (lf 7527055294175667142684) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974511) (lf 698134917183275016) (lf 1974511) (lf 1974511)))) (node (node (node (lf 13355786375) (lf 16577781943) (lf 13154345028) (lf 13355786375)) (node (lf 99517145063557) (lf 819738699561877528) (lf 8707745990788493377558) (lf 99517145063557)) (node (lf 46734412161093) (lf 7379382255796850196496) (lf 46734412161093) (lf 46734412161093)) (node (lf 761931) (lf 918828893258481708) (lf 761931) (lf 761931))) (node (node (lf 112711552966797) (lf 3277077) (lf 1071975468972752984) (lf 112711552966797)) (node (lf 1062952877763674276) (lf 878301993499017246) (lf 15972958318) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 8855256889685120040976) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990887) (lf 8265006130714777223212) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 3342661) (lf 7674737322161552801800) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 1008900880973979692) (lf 8781623064364780814404) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 7896017195049270280216) (lf 53331750395977) (lf 53331750395977)) (node (lf 15638241449) (lf 7896161325630509187124) (lf 15638241449) (lf 15638241449))) (node (node (lf 10330573028832560988168) (lf 3178869) (lf 9076536752677232869390) (lf 10330573028832560988168)) (node (lf 1548467) (lf 1080963973643788342) (lf 1548467) (lf 1548467)) (node (lf 9003002018649834406036) (lf 7527136358968959959068) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211025) (lf 74775381630984) (lf 7584211025) (lf 7584211025)))))) (node (node (node (node (node (lf 548869) (lf 8657969261) (lf 9396248588) (lf 548869)) (node (lf 101715094462601) (lf 3211639) (lf 936826796409225230) (lf 101715094462601)) (node (lf 1564827) (lf 918839888039215168) (lf 1564827) (lf 1564827)) (node (lf 48934106587207) (lf 7527172387765978988572) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 13355901063) (lf 16577650871) (lf 15838961772) (lf 13355901063)) (node (lf 6641602578041397330052) (lf 900809545872900120) (lf 8707800033984021921814) (lf 6641602578041397330052)) (node (lf 117111747322053) (lf 6346382602065745772560) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810643) (lf 819750800967778350) (lf 1810643) (lf 1810643))) (node (node (lf 7527046286980775231620) (lf 3326231) (lf 1108013062084804712) (lf 7527046286980775231620)) (node (lf 1433647) (lf 900806791725080606) (lf 7969741127546529169444) (lf 1433647)) (node (lf 128107132035209) (lf 8855301925681393827856) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925283) (lf 7822338316140471222316) (lf 1925283) (lf 1925283))) (node (node (lf 83418980840614172431630340) (lf 3293511) (lf 891787501600555016) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 810743593928343587) (lf 9003083072441500418116) (lf 1499191)) (node (lf 62127843418129) (lf 7379562404179991855128) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855486620552901755048) (lf 7379562420672666271798) (lf 8855486620552901755048) (lf 8855486620552901755048)))) (node (node (node (lf 1597575) (lf 7986913395) (lf 738675560569667598) (lf 1597575)) (node (lf 1286299) (lf 878288798419763216) (lf 108861583835156) (lf 1286299)) (node (lf 12685058221) (lf 918844288233209928) (lf 12685058221) (lf 12685058221)) (node (lf 135804116164807) (lf 1008898686111711262) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110511187370119) (lf 135255501242552) (lf 1098968479434702884) (lf 110511187370119)) (node (lf 127005875364007) (lf 878288799225069596) (lf 134151425392676) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 7822131135164449013776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1843421) (lf 1080963977402253366) (lf 1843421) (lf 1843421))) (node (node (lf 10671480971) (lf 3178789) (lf 7674512142180183867400) (lf 10671480971)) (node (lf 3154485265) (lf 95668787241006) (lf 8707836070477622345764) (lf 3154485265)) (node (lf 51132727140421) (lf 6420169582758764707864) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638241477) (lf 8855247898978539700270) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957885309074) (lf 3424597) (lf 78074720927756) (lf 7822230220957885309074)) (node (lf 105015642742935) (lf 954858784151855150) (lf 9002983999846767853648) (lf 105015642742935)) (node (lf 16174948497) (lf 6420178592157042720796) (lf 16174948497) (lf 16174948497)) (node (lf 16175177963) (lf 7822320312737077985344) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 4630683653) (lf 16443662549) (lf 747682760227078164) (lf 4630683653)) (node (lf 34636696838159) (lf 900827137522073616) (lf 9002983966861419020308) (lf 34636696838159)) (node (lf 1581247) (lf 1008918479804039244) (lf 1581247) (lf 1581247)) (node (lf 53332287332425) (lf 8855220868584682405918) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 7379454317793767399556) (lf 3187075) (lf 1071957876786708536) (lf 7379454317793767399556)) (node (lf 828755251310133384) (lf 900809546141335580) (lf 114362363281476) (lf 828755251310133384)) (node (lf 48933166964745) (lf 6715389541134645952528) (lf 48933166964745) (lf 48933166964745)) (node (lf 12987084341976450695256) (lf 1080987067146436704) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 5435957261) (lf 3244337) (lf 127552476479496) (lf 5435957261)) (node (lf 12148170899) (lf 117660831776854) (lf 972868787567788070) (lf 12148170899)) (node (lf 130306960662733) (lf 8855148807692109463576) (lf 130306960662733) (lf 130306960662733)) (node (lf 7986798663) (lf 8855337970971087274030) (lf 7986798663) (lf 7986798663))) (node (node (lf 118207768879251) (lf 3539291) (lf 7969876222341210996748) (lf 118207768879251)) (node (lf 101717107974297) (lf 918833285130903604) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430134419) (lf 6715389547731715719196) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 8855392028460266979400) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 2617319431) (lf 1684411689229664310) (lf 891797948437413910) (lf 2617319431)) (node (lf 1400995) (lf 702645109250031640) (lf 6125057705276382412822) (lf 1400995)) (node (lf 12953551032) (lf 1080981565829988419) (lf 12953551032) (lf 12953551032)) (node (lf 15101272277) (lf 7896107270340352737310) (lf 15101272277) (lf 15101272277))) (node (node (lf 86321394720907) (lf 3293449) (lf 1098987171132375110) (lf 86321394720907)) (node (lf 3020251149) (lf 1080949679992627228) (lf 13959692368) (lf 3020251149)) (node (lf 128106595147973) (lf 8855220860888101011472) (lf 128106595147973) (lf 128106595147973)) (node (lf 942183) (lf 8855247897879028072492) (lf 942183) (lf 942183))) (node (node (lf 12013707411) (lf 3375425) (lf 7674674271766769500168) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 864785697394393132) (lf 7969885260326791331908) (lf 93091568025198314593222676)) (node (lf 14027382927) (lf 6641611576436974796824) (lf 14027382927) (lf 14027382927)) (node (lf 13282160193960349040712) (lf 7822284277342989189172) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 31337759301653) (lf 3195245) (lf 129751902421006) (lf 31337759301653)) (node (lf 12953526425) (lf 900819991971561526) (lf 12953526425) (lf 12953526425)) (node (lf 117112149942421) (lf 7084360458003596869660) (lf 117112149942421) (lf 117112149942421)) (node (lf 1958119) (lf 747682759421771784) (lf 1958119) (lf 1958119))))) (node (node (node (node (lf 155659) (lf 7584161873) (lf 882790748511567884) (lf 155659)) (node (lf 119307280490633) (lf 3342711) (lf 1098956382994857998) (lf 119307280490633)) (node (lf 855787295240175770) (lf 954868679756505152) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 65426780905495) (lf 8855337961075482624028) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 40133315338247) (lf 16577896633) (lf 16510050422) (lf 40133315338247)) (node (lf 1368103) (lf 954852741401444376) (lf 9002983967960930648086) (lf 1368103)) (node (lf 117111747289221) (lf 7084252365015470014480) (lf 117111747289221) (lf 117111747289221)) (node (lf 1728667) (lf 1008901985317683246) (lf 1728667) (lf 1728667))) (node (node (lf 81604190059559036492267526) (lf 3490073) (lf 130852286627950) (lf 81604190059559036492267526)) (node (lf 7449468943) (lf 954852741804097566) (lf 8560118002699601379364) (lf 7449468943)) (node (lf 8560226109437932765320) (lf 8265042144118633463824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1876069) (lf 7896161321232462676012) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670547) (lf 3539273) (lf 9002947931467330224136) (lf 117108525670547)) (node (lf 31339772698647) (lf 878301994572759086) (lf 8560226107782356140102) (lf 31339772698647)) (node (lf 62128917192721) (lf 8265006119719660945432) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726091) (lf 8265006136212335362102) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1335443) (lf 16577880275) (lf 891797947900542990) (lf 1335443)) (node (lf 1286173) (lf 774698305241579536) (lf 129752305074196) (lf 1286173)) (node (lf 1548461) (lf 963880277192015939) (lf 1548461) (lf 1548461)) (node (lf 1108004270019068102) (lf 6715389548831227346974) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 110510650499205) (lf 16376496316) (lf 891803996086911014) (lf 110510650499205)) (node (lf 8486322021408760414342) (lf 774708756574732316) (lf 118758396592166) (lf 8486322021408760414342)) (node (lf 14430036103) (lf 783718703803252752) (lf 14430036103) (lf 14430036103)) (node (lf 14832803997) (lf 1008911880922333248) (lf 14832803997) (lf 14832803997))) (node (node (lf 11745222791) (lf 3309861) (lf 82472499068936) (lf 11745222791)) (node (lf 7583686673) (lf 100066833752118) (lf 7969822193439333613606) (lf 7583686673)) (node (lf 100344827939109294114947140) (lf 8264843990133075312664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676901) (lf 7822239238048180518958) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 3408215) (lf 7231790286609372577804) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1008901980485607470) (lf 8707908156658962727000) (lf 9076653869361651925142)) (node (lf 123709085556881) (lf 7526983236581629083676) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906726061) (lf 7822338327135587500096) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 11074084997) (lf 2007269) (lf 936833944576983060) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 954852740864573456) (lf 91269531746326) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 963886874261880899) (lf 12819226783) (lf 12819226783)) (node (lf 12691760790363645214744) (lf 8855247890182446678046) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 11476787339) (lf 3260675) (lf 972885282054144068) (lf 11476787339)) (node (lf 1044936279962468488) (lf 918820090991370268) (lf 134153572876356) (lf 1044936279962468488)) (node (lf 44535120437257) (lf 7822194185559232315408) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709890961617) (lf 7379481350381815316524) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 114908697059465) (lf 3359031) (lf 135249057988616) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 131952670539843) (lf 8707746009480191049784) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 819747501359153176) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 8855392014166615818286) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834823) (lf 3440993) (lf 936825696897597452) (lf 100615582834823)) (node (lf 12953526455) (lf 963869287243235380) (lf 12953526455) (lf 12953526455)) (node (lf 64327403610181) (lf 7822194192156302082076) (lf 64327403610181) (lf 64327403610181)) (node (lf 1648379043718676526) (lf 8855392030659290234956) (lf 1648379043718676526) (lf 1648379043718676526)))) (node (node (node (lf 4764852231) (lf 2023667) (lf 1071941933532561430) (lf 4764852231)) (node (lf 10773348927599370608674) (lf 107213659242520) (lf 8781388851895389683734) (lf 10773348927599370608674)) (node (lf 614467) (lf 1080987068958376032) (lf 614467) (lf 614467)) (node (lf 14564368537) (lf 8855392005370522796062) (lf 14564368537) (lf 14564368537))) (node (node (lf 95117487743109) (lf 3244301) (lf 972891879123910736) (lf 95117487743109)) (node (lf 7315234853) (lf 878296495940796446) (lf 130857453863016) (lf 7315234853)) (node (lf 114912455614601) (lf 7822230214356251344912) (lf 114912455614601) (lf 114912455614601)) (node (lf 942147) (lf 7822239236948668891180) (lf 942147) (lf 942147))) (node (node (lf 7748434236364146507923) (lf 3522881) (lf 828737106817253384) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 900814488306475052) (lf 891820486949388356) (lf 103916265447589)) (node (lf 16040648847) (lf 7822203197156533583896) (lf 16040648847) (lf 16040648847)) (node (lf 16175145191) (lf 7527172400960118521908) (lf 16175145191) (lf 16175145191))) (node (node (lf 48932092846103) (lf 3342701) (lf 6789140487533087719438) (lf 48932092846103)) (node (lf 1007677) (lf 954870335600754742) (lf 1007677) (lf 1007677)) (node (lf 119311307415701) (lf 8855247889082935050268) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 936833943771676680) (lf 62129856946281) (lf 62129856946281))))) (node (node (node (node (lf 1106053) (lf 132507192074449) (lf 1044920335097200652) (lf 1106053)) (node (lf 972878684850667668) (lf 3416479) (lf 7305586274501646270484) (lf 972878684850667668)) (node (lf 4362575901) (lf 963877535526600768) (lf 4362575901) (lf 4362575901)) (node (lf 103367511432038939215052822) (lf 7896161312436369653788) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 9740205138888510980100) (lf 16443580633) (lf 747687708499165220) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 963877532842246168) (lf 101166076067876) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 7895909104260166680592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510321749) (lf 900818892795478068) (lf 6510321749) (lf 6510321749))) (node (node (lf 96216999387275) (lf 3440925) (lf 9076428662987640897544) (lf 96216999387275)) (node (lf 131403384971407) (lf 963877533244899358) (lf 8707745998485074772004) (lf 131403384971407)) (node (lf 5167996939) (lf 7896161305839299887120) (lf 5167996939) (lf 5167996939)) (node (lf 7047258149) (lf 8855401020266358947884) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108525703317) (lf 3457357) (lf 8781623031379431981064) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 900815587817930787) (lf 972886379753832518) (lf 93696104730989123407855654)) (node (lf 15101206733) (lf 8855337958876459368472) (lf 15101206733) (lf 15101206733)) (node (lf 1071986469458493610) (lf 8855337975369133785142) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 872488965) (lf 2007157) (lf 1071941932995690510) (lf 872488965)) (node (lf 103914386137229) (lf 810737552788455440) (lf 7231952420594004721684) (lf 103914386137229)) (node (lf 4362592303) (lf 1080973872671359048) (lf 4362592303) (lf 4362592303)) (node (lf 1108003719927611542) (lf 7895981169550786134046) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 110511187435657) (lf 16577847487) (lf 1071947981182058534) (lf 110511187435657)) (node (lf 128104447402149) (lf 878297595318222876) (lf 108863999754296) (lf 128104447402149)) (node (lf 44535120453701) (lf 900812294115098640) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510338135) (lf 1008916278968844360) (lf 6510338135) (lf 6510338135))) (node (node (lf 9346855575561) (lf 3227943) (lf 675614719486377992) (lf 9346855575561)) (node (lf 7583834129) (lf 107215269986368) (lf 8781532975879558823974) (lf 7583834129)) (node (lf 100344827939107644646129676) (lf 6420178589958019465240) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1892455) (lf 7379562416274619760686) (lf 1892455) (lf 1892455))) (node (node (lf 47832447000599) (lf 3178841) (lf 91268860657676) (lf 47832447000599)) (node (lf 1515577) (lf 1080959575597277230) (lf 9003083083436616695896) (lf 1515577)) (node (lf 132506252353681) (lf 774711505353801756) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057823917) (lf 7896161332227578953792) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 13221601413) (lf 16443547829) (lf 81372450611220) (lf 13221601413)) (node (lf 104464276209814) (lf 963877532305375248) (lf 114359276273686) (lf 104464276209814)) (node (lf 4362575929) (lf 1008922877850550356) (lf 4362575929) (lf 4362575929)) (node (lf 119311441764553) (lf 7822239229252087496734) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 24740957921293) (lf 3449251) (lf 1107993270875504708) (lf 24740957921293)) (node (lf 11745468587) (lf 954870333855924252) (lf 118760544075846) (lf 11745468587)) (node (lf 57730333810761) (lf 6641611572038928285712) (lf 57730333810761) (lf 57730333810761)) (node (lf 15101296848) (lf 8264925065921484406828) (lf 15101296848) (lf 15101296848))) (node (node (lf 114358941237388) (lf 3522871) (lf 7969732104954111623176) (lf 114358941237388)) (node (lf 64324987412517) (lf 783720897659125804) (lf 8707755016679445807160) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 963862689435271192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911047) (lf 7084369478396991160372) (lf 16040911047) (lf 16040911047))) (node (node (lf 6715326495144419672198) (lf 3539297) (lf 1098955283483230220) (lf 6715326495144419672198)) (node (lf 106115288703145) (lf 1008905279020490804) (lf 106115288703145) (lf 106115288703145)) (node (lf 102762974726248130400632900) (lf 6641611578635998052380) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194343) (lf 8855446078252865290324) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 9597689991) (lf 2023639) (lf 11141341222) (lf 9597689991)) (node (lf 99517413531813) (lf 810737553325326360) (lf 828744803398647830) (lf 99517413531813)) (node (lf 1663171) (lf 6420151563962208682000) (lf 1663171) (lf 1663171)) (node (lf 8265118743802991411352) (lf 810742502201393196) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 112711552868493) (lf 3244303) (lf 1107999867945271376) (lf 112711552868493)) (node (lf 130303739125925) (lf 878300893987373086) (lf 135255768875116) (lf 130303739125925)) (node (lf 119311039013061) (lf 7379517363785671557136) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876163) (lf 7527136367765052981292) (lf 1876163) (lf 1876163))) (node (node (lf 46731190509587) (lf 3227973) (lf 8560172030501967134728) (lf 46731190509587)) (node (lf 103915996881045) (lf 954857684640227372) (lf 936856483223175236) (lf 103915996881045)) (node (lf 130855843971214) (lf 6715425574329711493144) (lf 130855843971214) (lf 130855843971214)) (node (lf 16175145189) (lf 7822338320538517733428) (lf 16175145189) (lf 16175145189))) (node (node (lf 48932092846089) (lf 3309935) (lf 8560027918612425900046) (lf 48932092846089)) (node (lf 417835) (lf 1008906378532118582) (lf 417835) (lf 417835)) (node (lf 134704470204565) (lf 7896026204447548293148) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211049) (lf 1107970729612066824) (lf 7584211049) (lf 7584211049))))) (node (node (node (node (lf 1597573) (lf 132507124990160) (lf 85221547442188) (lf 1597573)) (node (lf 1269787) (lf 878285499884830736) (lf 90169885884436) (lf 1269787)) (node (lf 12953559221) (lf 1080969474624847936) (lf 12953559221) (lf 12953559221)) (node (lf 119311441748119) (lf 8855446047466539712540) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 84122371432583) (lf 135256306680024) (lf 972867689868099620) (lf 84122371432583)) (node (lf 100616656707719) (lf 1080953530968047640) (lf 118758262374436) (lf 100616656707719)) (node (lf 12027736550504451858498) (lf 6420178585559972954128) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6241820701) (lf 900819992307105846) (lf 6241820701) (lf 6241820701))) (node (node (lf 96217938927759) (lf 3359007) (lf 6051198663690790535176) (lf 96217938927759)) (node (lf 1071952929991475342) (lf 1080950779504255006) (lf 8560181053094384680996) (lf 1071952929991475342)) (node (lf 1663115) (lf 8855446040869469945872) (lf 1663115) (lf 1663115)) (node (lf 7852564549) (lf 7379508373079091216430) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626117) (lf 3244369) (lf 1062924287440945160) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 918829986595848227) (lf 1098987169320435782) (lf 93696104730988573316399126)) (node (lf 16174948553) (lf 8855392002071987912728) (lf 16174948553) (lf 16174948553)) (node (lf 13429734148749317144620) (lf 8855392018564662329398) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 1409392645) (lf 13724904574675183108148) (lf 698140415546802196) (lf 1409392645)) (node (lf 990895282651873428) (lf 864770297789153296) (lf 882786899415564308) (lf 990895282651873428)) (node (lf 4228243487) (lf 963882476215304259) (lf 4228243487) (lf 4228243487)) (node (lf 48934106603545) (lf 7084333437505344225310) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 7379382255801213173892) (lf 1949886) (lf 882806692436803640) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 878301993364799516) (lf 134152767569976) (lf 101716168319113)) (node (lf 48933703852103) (lf 1008898685172187152) (lf 48933703852103) (lf 48933703852103)) (node (lf 70925010329681) (lf 1008922876038611028) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 44531361898505) (lf 3162411) (lf 107761266884616) (lf 44531361898505)) (node (lf 3691421747) (lf 112163273637964) (lf 936839990548758566) (lf 3691421747)) (node (lf 130305886871693) (lf 7379409281792660979736) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047274535) (lf 8265006131814288850990) (lf 7047274535) (lf 7047274535))) (node (node (lf 84022336846697872777953286) (lf 3391835) (lf 7674584201973245181964) (lf 84022336846697872777953286)) (node (lf 35737953542169) (lf 864790088998453300) (lf 1099008060041363564) (lf 35737953542169)) (node (lf 14430150867) (lf 954855490448949276) (lf 14430150867) (lf 14430150867)) (node (lf 15906676941) (lf 8855401031261475225664) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 7231862348606289805445) (lf 16443416757) (lf 10067337238) (lf 7231862348606289805445)) (node (lf 352291) (lf 1080953530431176720) (lf 130851950936086) (lf 352291)) (node (lf 106115624304824) (lf 1008923975214694486) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709622509721) (lf 7822284265248361283614) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 42334217805837) (lf 3178761) (lf 936857584546742342) (lf 42334217805837)) (node (lf 15772016811) (lf 1008892084880957468) (lf 13288603718) (lf 15772016811)) (node (lf 99135754527527676485877828) (lf 7527055287578597376016) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 942181) (lf 7527082324569524437036) (lf 942181) (lf 942181))) (node (node (lf 1543675923) (lf 3359035) (lf 7305658325498614562824) (lf 1543675923)) (node (lf 64325524299813) (lf 810742495423397932) (lf 8707836081472738623544) (lf 64325524299813)) (node (lf 14027415751) (lf 6715389545532692463640) (lf 14027415751) (lf 14027415751)) (node (lf 15503777959) (lf 8264961099116549947444) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026205551489900678) (lf 3228009) (lf 675618018021261326) (lf 7896026205551489900678)) (node (lf 12416622761) (lf 1080971125033140276) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400518164) (lf 7822203199355556839452) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194287) (lf 698136016694919176) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 10134610055) (lf 16577650871) (lf 13288824902) (lf 10134610055)) (node (lf 125906229469349) (lf 878301993096364056) (lf 882787998927192086) (lf 125906229469349)) (node (lf 97926681115943860034904130) (lf 7822104113566684741648) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778323) (lf 954857690277511212) (lf 778323) (lf 778323))) (node (node (lf 6346382602072256233604) (lf 3162391) (lf 118757658722392) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 864780749256523806) (lf 135256305746036) (lf 1062944631225090188)) (node (lf 119310502109321) (lf 7379562399781945344016) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892547) (lf 8855301941074556616748) (lf 1892547) (lf 1892547))) (node (node (lf 29139004465157) (lf 3162439) (lf 7969885227341442498568) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 1008913530458210348) (lf 9002983993249698086980) (lf 9002857885867424759956)) (node (lf 62127843418185) (lf 8264952076524132401176) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175145161) (lf 8265096207105371308084) (lf 16175145161) (lf 16175145161))) (node (node (lf 10330573028832560971784) (lf 3195253) (lf 738668412804562958) (lf 10330573028832560971784)) (node (lf 1548459) (lf 1080971125167358006) (lf 1548459) (lf 1548459)) (node (lf 9002984002601856041108) (lf 7822284264148849655836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926084186217) (lf 698136016963354636) (lf 70926084186217) (lf 70926084186217)))))))
set_option maxRecDepth 524288 in
private def p40513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd441e0553988a6095aa9bc9e30ed127964f2893caa6b0e3c1ae947729fd54ce00b80270e6217b424b55318bde0692a97c9c9127554b63b4952ba91a276aa94c30d0529549e235871f0b9e120aa4ac47509d25252a92c65b2a4716fc319552190521cc4386551f8ba2120aa8ec7310bda525a9eac47327a9546e1ca94fe93cb25944f28764a37f00ec01b91beaa331d1c30784a4aa2f53ac03489e32a2b0264473c9c911cd544e104807901850ece3ad807d09650ec61d8840307655446025814b29a551ee12d947aa9ff0974a7f550f83ba076c00d8121017d543612e8391052e52943b5550b926e23de50488f6aa131c2437e95078c4612caa82c01b002e075aa81c01703b1540612e829529660262a7fc73f00e20a5a481c1c1127227d448154fd858a142406243858b4a1b4a1c0c38507fa0e02a7dc4a90c5d500e0449402a9f3065c35785fca9ef168c36b54f58fba22e2a07c451281d53ce22688bca577077c91181f32575077e0f881f72455076e0ef802303b5513e43c944ea9e344748a68361227153be28c8572a9db05940d140ed805203b49ec494193f62502a75c73d0ed153a639a828ca9cf179c34954e5819a03fa12cc40107f60962093c12700650ac6225844f0561538e22483aaa9c31c2c01954df82ca0762a6ed3a527421fbc9d154db92ca2792a6cc73f00ea1da4463c8c713b509c612d804105e609c2a6bc165035153560668132a9a7033408153e784524f9c34954d184ca533e3ae82b0a99b0f9406349539422254aa08c44f2821532e2e98d7a8483089c12054c987ca1172a63c22d044e04022e0c5c1106927fe50a89fe85b3099c16c8032a94301a4a5054c587220a5aa61c8df118f231c4bf84a2a983009438654bf8e96128e23684a2a97b11b403a84a490832104a5dc92d140727d450154638412518aa5cc401081a0beaa5bc2650eb21c32a5ac29729674f4446f461f82da187c2e454b185721d6403d82aca22f051c0a49116a95f1784a4b54ad812e24a649494ab942a23824efc9df128f28244a354a98ece529e14a94a5a7a2276a4d0c9c91341250e5098942a94752344cd54a188da128ca4fc097293b25fc50988dea93701dc2b949a79422269aa4cc1330ae5525e23984ff292b014424b54938e1a20bc3495491882e116a240c46b0901127e236849ea91f249ca46ca1312fd522e34586910aad522600480e4a90f096c138548580f202faa41c07700fa15caa40c46b0e2a1334240547f91de24aaa3ec5190aad20ae4158692a8f70d6438b804504e551e638a84d10ed151de1e0893314262562a3ac85f116151ce0b281a48213114c45f4105820a006408441cb8896072aa38c887117951be111843d03660932a36c44728bd19f642d884b0e1914e64e989d512d9095e11482568a6714cc33e85388d871a5c32386c2a8d7111c45f54698c2a519e46b8922a8cb1ac445944678a3a1f8c45f84050f2d06b645888b310521cac38641a7834e006c0d6446584c6013c3998373057e0a2a063c46707f61192062c0c7002e0312a31c0790189518602d849291972384464c01511962322a2fc86f11792436508890ca8bb1144460545b8e4e1242a2cc729056e1e1aa2bc26507460aec15754558fee1ce43b554538e2e09c2a14c475285151461ea88a6a89f113445d544d8c4212caa25c34d081d5126355855aa88f2164452544588ea13b43a884b2a88750ac4ad49bb9426276a468c8d11376193aa20c16503b925764fa895ca87711cca1d543f88e6098c02e8032a87b16fc349543b8932165424b54398b96193a2a6c72d0a9a1242a1bc6ab0d2550d6a17876891f7285447d49f1942627c2a19c55f0c521a4aa18d0370d2550bea1589dca85b1cd402e849492f727244bd542b942a24a2a14c62309d612caa13c5d11b2524c602c83790351235646a893081a708b4069542593ea26eaa0cc5670aca0c8246dc9250d92236c4eb491fa832247aa11c2b10eb21d7446054218eba0abaa0fc265056150760b281d6a8370b5c19054199432272aa0bc1a1031e00ca0cdc18b033600ca11fc6af047d505635585faa82715a42b792d4a82308a40988258a7fb089c9fe540f8fd622faa06c2650ebe0ac2a05c97711df282447754098cea1b329fdc22727f5501e0c3897911fb27d447e49e9941227a2a02ca1512e9500e3af82aea803272c4d6ca1913594ffe48a89cc936727544d948d791ae26c220fc227083d4ff635993fb884609029fcc97b139224ba9fbc975142a26e248dc6b312354fd64a68a11122d107e35a841ea7e725d450a89dca7e30cdc1968cdc883f10c412043d987b2107a9f7c26704d2103a9f6c2d706014fae21787c511694f5e21a93d6927f25a448aca1712290b56463893f05a94fa613b842705f54f9e0b682569297285c4a553e588ee11e434953e3948e290c01953e18b7a18529efc34527bb0b5c213840ea7b705c40fd4195885206549e248dd91ba26b430a53d9848208f421481a8a7af0cfc1cc41cb8452072c12b53d58e62125a9e9c92727a3284c499496f91b625ba9e7c16500654f361148258a79716fc2fe53c992ce4f1e50c891e87af0f5c20fc41f08b9246e11380fd085a090246cc8d9123508fe1138197047d4f16113823ea787088434d841704654f0611186b908720932366c0bb04391b2e36686790d95) (ReplayFast.packedGroup 6 0x574250cc2292b99285e27e95a6942b019ca3b490380ea240a509c0752a5d28461329422941711ccaf74a09898a56b24fdc0632b6527d63f9956c93ab019caa246e380e21b8a4e9c4732a41272603a9566938f11b4a8c49c580ea562a4e1c25b28a508ce1108232849f088c127426f84b609ba13ac25b04e909b612d826c84e7096c1394235844208d2118c221046111fe235847e890b11ac24249c187724f5a126c2230499092e111824a8533097414c429184ba0a42252c46d09490a5612e82948527097414944a788da129a4b8c4d12bd1255e4b88956924b25c4492491d92e22472488c971122125264ea894882c727540b1496593aa274a487c9d5121d234e4b288d291d3259447449879392261a482c9c9120923c64e488f0932f27ec4cb498d93f626324a6ca11129923e650b88f8919f285c4674993942e264a4b0ca1912c1253e50c894e937f27d4505499f9412267a1a1ca15068523b650a88ec918b284c4624685938e1a124dec9c10d09258e4e1868492c326f43424949938a1a1247cc9bf0d090fe64b183f8919f25841fc434392920d0a0b1c8f902c500564678014919b233400a48c5918a0052469c8d30029558e0379562abe71aa43695509810e5422a7ec21329f9552e03a954a876711d41d942b184ca0ac2a74c26329d152c613294b084e31c74138461f88f2187aa5fc075297d518623994608a9b11cc2a6545b88e6516aa14c087285151663a9945882df08ac0b742e184ce0b82156c26505590aae13282aa8477089c11d423d844e08f2121c22704850a36131828c8517098c145428984c60a22154c2650551124e2398492893311cc24c44b388ea12ca1a7c269069d172623c85c8850f098c143425584520952129c22904a512562398494892311cc2485421810a50823a0c75b0e81515e0429456a8e31134a38540d81125032a16c47328594fae35893eaabe301bc03a91ecabdf151424a55d3881210141d64115822a00ca182c4d12ba50a5e39f825d2b9e0a5a17fc2ff07fe0c12af6c6890ae917ce02884750e62525424a85f30bca56a29fbd52727ee194aaf1c68507f2578c4e2551f89a2547aaf5c7cb0dba1d92af4c0472a3d579e27984750c420eca4ddc6890ae524ce39e8933137653aa2a7c72d0a9d4f7e22493deabcb05ac0ee55e393aa258aaf0c3510351577e4e686c492ff01ec15c9554927b259449e493384ba11b4499897f052e12941c3860503b9529e12e9455061a529aaeec5190ab552a612e830d0fee52a2aedd4a50ecd576602884ff2a25575e1ae8d4cabab1d543c6870caba7011ca3c93f32a3d5746a6295cfa94a1da2a10c26507525082ae6c2650562094aae5d52b0ecd03b635980ecaaab0994aaa55c9939a269650b89a4ab8f0d440c3551f88d61c54a8f55b988da56e2ae2c82b0d2605b42e454e78bea539a241c46b0905570e12e8296aae3097439f9570ab8304dc04b54cf810a09941d494ceab7f1cf4251540384ca500aadec03903e60262addc129006556e630584a4ab6f20343b5552984ba54a2adac61113631a144d88a111381500e1d19402ab671cfcaa255b18e2a1ce43fb8766ab5f050c04b55ad8e2653aaaaac75d2aa9536e47494db0ecd56aea6d88e8ab3f1faca2e550790061d9a507d4ab01312766106959e920f52cc049486b810e541a2f1c5e30d251d0623a80870c5a12ca378c6ab0bf9125e02d8497092a17d4ad440118e821e2c4358a07141e28544b289d9120e1bc400881c093cf28544f355a98a321a4aad3c0510e4e525c33780c2ab4b1c7c2ea883ea8ef0e44a3b94c491e7284c47949f3941227caab6c2f10e3614b4ab655a392860ce2481c3950c1e240caa5559d8e9601d412e830d2b395686107959f809a030aacec78b052a1f2c4fcc93d12ca27e2aa3c7272a8d566e0648110ab33048c06255478bde551a4afca1912be0fe2acbc44708c5551612e9544ab2b55d4ab1552f8c1654baac9c7250f1a204c3e355918db6128aac7c8e912ca2624250c46d094154be236952eab1b10ac1bd552f8e9654bcac5c38f2a955626107804d017d561e3c280beaa8301d4aa0954aab0b0994a0155838cca085aac0c87f0761180e10080c28bff17fc3438602aaff0d7463c557d90e61c32aa0d541127955ee43f8634aaf311cc24b552faa5e1292abbc4a32aeb044447b8982aab71a34317497592ea285403a955a9287250c4995573808e17440af8483038225cc47fca1311fd1b8e37186db2ae30e3c14b454f88e6015c2a75543aa860262ab7c5190ae9531612e94c4aadb1e2c3d0556b86ea069aa83c75108ea13c4a8355698dfe1c04019556788da0e54a8c954b2a5f54bc4c3556588ea1c9402b84e70a9f154424a453d8a9e14f4349544d88ea1d3c278944caac71d0c25155618d4e0e12aafc06909455576437870c855f0994157554faa9e1c32aadc981297d556600281c0aaaf00a408354c58e92531204ec78d0f8d026e04d8001013955561d282aea883080ca20554788e6551aaa9c74b2941554648a8920aa9f14743cb54aba95625d2436c237035521a643686e710d1553601e9526aa8f016caa3554b84ba1d2c14b54578ea6515aaa4c80708b20ceaaa3c4fd092d52d612e81eb071e52d404d554586160a52aa1c8e92a8325944c494beaa7f014ca39553d88da1d1c30484a4aa77)) (q (ReplayFast.packedGroup 6 0x4a5c90f92a703ce55fa985d29d2c0a4a9603e952f09661bcc7e5929d261633ac028951d292e02fc2f481570a9e22b2936c30b2ad93f2e94e8fcb2c0149ae9e882909f9701f4a97950a99d733ac8f04f45912247f2675cf450426083c936926b19d602ac7e5929b112e0e04926921f254e4a941ae9296a54b3dcc307889125513f2e025929b00de4a74950873d0282203c2518983291a267c4ed85912c5a1d9c2908fcb253149c621193c49e8b3d148f04fcb8e1e12527a2c0ab24d649b47a280b5249a4a6cb18929e9f932614a1286509e8b4a742bb952104aa58a4938810d2c4a3d147e487e10b1e3f2a938d6251ccd49be1c79540a4db49ac055929d00fa0ecca9795672c5649b4109926f23ba47bc8fe91f723da47e4038950ca4df562c94b526d815649ac938807d2c56559ca979267a4ce01ac950929528a64a92933d26d24ce587c9375271ac6647d2935d29d2ba24f5caa4929ca4d30af403d80c099d746d494e8ceb24e2528c05582132c1249a494c852b253a528c4dd947d1a1202d4758526980fa0ecca979567076249a48ee91ef24d647b2934c3b124d24a5c9359294ac134f5caa4d29b096e4a629ebc07d2a5e4c2e94c84cd2541233647b88cca4e3478494e927119d64c2cb084d0b8ba2342a938d29d294649c4675930b2c5d25de4cf8976a4e34a74675930b015601f41d995672c565522935c38f1d3e02d467b5269a4da49a4935927124ce1c5403693d6aa934a74aa4820d2c124a5ab1ac71527ad5526926929f00d64a8490f9299236a4a544b8815f007e11ac065825d2a914c2eaf4807d2a5e4c2c98984cd264958ce8ee807d0766559c8fe91ed072a18347c983d50761584694e94a32c0658ba675d5d12c22083c109951d253a528c0ab838119d64a5c90f835d254d1db64ed876b8eda1b6c3b556318c163ad2b08d29d29465844ae8962f82ae02acb14cd0d2c4b4a6c94f860b2499588e2fb93d4ac2301f4b1584b30de60144ab78494ac1b21442fe560380fa54baae8c0512ba21c9cabc866f2c0601f4b00929cac07574402887272af219bcae896032539574694e95d100fa5812ae8d29d2ba25812af8d09d0d25574602880ab253a12cc1d986f32af25744109950aaba319bc10b85f7114956462958480a63f564424040ab81564c7aadbc01b26094c7639288130f0d4c1603c9572815756dc03c931d2a5e4c14026804b00a202ac94e55b780f24c74a97930500a2006c94e95e9041255ca8f8d1f3096e47c2aa4c8c512e54c7e03c9305003655ca055c20901564c7ca51d1e1027646d298fcd0d1376582ca9085fb1a1e342c31d929ea63b4c1400d80792ae601e498e82070412584494b531d80f24c1400d80b12ae54c569f9962ca61f5294b16530b89ae132c98a5309ac5a1c5402389dd280a120a982d54900f2588c9829549058a4a5a982d54900f24a7498e82092a2602fcab98135005205940b6962902ae583498282b923de4c3cae8930aa60b4a7416496250d7a4c148fb91f323da203ca5194bea60b56dc2c9899b27a25234982931f297e4c22982d5b3260a57c4adf55b380da56caae6c73f052956deae6880f26121d2c08995b72a8126864d089e2ac5b1c543b3562b8eae12cab14c079263a0824ab9816d02ca00a405f95132a924a740ab960d2c520ae498784c1261558a64dd82c90dae5892b13d1f7098247cab12c9bb0cee0f4c44d81db0c024f342a794ef07f6101417e93c5020d5836ab9816d02ca12ccab386f30eae0b24b0685750d121b5ab10d1f7099a47c2b06c677113615d434485192c194c76aa480792c424c74b1154a3a946164a98ed29d263a4a5c15c961aac47030c1039296ac4301e494e84b32ace1d5ca8591e125424a54952961f80da514aa85d2a109ae4a7a089c06d06160a54a858112a65b203c3fe932cac3b14aca405613915220a44535549876e01e494e95492a264a7cb08952f2c02548495580c70d8211647d55611a53e4a7495096112a42135cb0a8eb6ac234a8426b9610aa9301e4aa49613057a54bcb0dd1e125364a54afbc06f2bed57d6afa94beac27552494e96132c2d58663968494ac2f4784950929b2ba301bc7cbc73d101e57426cbcf971b2e0eec7ba56158d824aaab09c0792c2312cc3a095670eae58268f0958ba5424a54954958b254957fe0b29572aa9301e4b0482bd2bfe0824aa480beac1f1df44488897106a1c32b06c4950c01582e3468572aa9354bc09a929d23c24a540ab929b00de1d2c18584b7052a4a6449b854f128e4aacaa492a2ac134a7403c83b70592581eab39605a542130494d55ff876e01e494e95ff2c0754bcb00d29f097e4a6aaffc2c92ace4c723cec9e70f3957f60738032abf71aa411e55f98d4a1b5aab6c1112a160a5298ed56d263a130499255f7a97e1d2c18595f5931224f414a55ef8eb20ab2af4d5e9263a12dc98955e9899612fc98855d1894652344ed876aab9b203c98f55c590120d746c055b7848a0e1c0ed55ad88a64f32ad3c8fd0029562e036950d8fea5432ab9c1d903ba112c9e6556d89ae12fc98f55678ebe12caa97c751096554864dd86d2aa3307a4ab95517a7ca571224bc473092d17ce27485f2aa1f01fca87550d8e7e5432a80c0672a01541e2649516a7b3089c9ec54a98e7e52a2a3bc7112a0d514e39f94a6a8471cfcadb53d78e7e) (q (ReplayFast.packedGroup 6 0xe8c157437780b20ddc143842d29d95a264738092ad0f01643998379051556d635b85bd2b695a1602b84929e8b13947a25683827a5282b40c7172c3d59fe39a805d093159f604b967b91ce5782b3cc947067159de39e84c9007659d638b94da8f2b00dca5042e18f2a0b82b39c03d013159c634981690b9159be38b87390fee57bcb0f55c1806e018cae0566d82ca0dc40d4566b8566500ab34c62309ca559ab33c05d2af1536ea6d8096accb186c34954a3a94609caa9bc8e72a6d598e0fb809aacc3138c505565f8bde51827c9c7391f25597639195b8acb71c8c24094870a420b8ca6956598e4e13e4505565780ba54f2b11c05b2c45282e02b8a0aacab00f4a50565385da0ce2a9ec2b72a79594639396388adb15b434955298e8a54a2b27c2ed01c9593616087292c970dc414556458e8a27523e7c35b2c891f363e686e50f9d592629096478e461202b22c72104e5590e1ac8e96ab231c8cac856418e8600dc0a294a0ac7f146c3cb5443a8860f02a51d4a3030d55062e89540ac7b1d1414a4e9f87620e3c74f563b810a54f2b1cc4e7092958de3af82acac67018cab1949d012958c603d80c2ac5f203c2608766ac53267c2c8548584125212b13c52b1d61572eae584a2ac4b47f4240562180da5842b0fc04105da521ab0ec0472c370d6413956178a12013c1619512ac2b01c41c795c2ac23032c09c926ca9ff53fc4ee5609868a11241d749df8672277c3b5455981ee1562b03c30b1d15581603c820701855806161804f00f654f2affc729051157bea1589dd0ecd575eaeb9578abc3278c3b555d78d565772ae8c0490e4656e41ac95c592fa235413955b98ba2120aac5cceb124d55fe69f8766aafb1344aa0557192ba0f12aa4c60b097e1292aa0c723290e4fe4241553d8ea61ca4686c2af055a0a2c9ef8288836306c44624ca39a1a31f40da8ca2aa5b1cd4144552183d22346950860b11a22612a86c079040e02f2a85c04f050d50d6a3d8717286953fea158272a9e701f427a80c0a94723f4496547d80a214040604ea3876e0ec41c78ea2a8a717c40d4542180921c5c3b389dd280a50ac24094870a420b8ca88540b8092120c13985cb2bc13f2e39f8fcaa54b0e8ca0692a52b09157603395bc8ab31564344855ca7af1d2c03a830d2be94c7e3af812305594c5618c930f8eb2507a08ac165022a537a985c3192bdd4a9614d813103b517ae98a82988bc717ac2f141bf82be079c0df52a180e656e28f0c8450e190f361e6845c815702ac8f0499b808614ac4cd52978d8e23e44e6499b8b2226744cd9405291a4c7a94ac06f2ac60c3caba47898f121f2a8f8c75d05593f2616f870c9f2f1a342ba497fa7e61daa1d9c6910ae5044e18787ca8157044c1d9806f015612d494f850909fe4a844e9929890d317dc24c41138766126c8f8807b015612d431c8f97252a4a9423d850b0ea60abc1c38fc9022625fc43492a89f93050494e4113815647c41d9849b253a3e5c94a807b0c724a9423d850b0ea60abc156806f04ca12d494b961502264aa4a10930f249a02dc0f7930a82274a5c31c8fc903c607bc08995ff249921a6037953d0c1226144df8868a61715dca9087e5153a4c2a987c5772a421f9452e930b8ef655f2952cf9701564a6428092a0a52b0af49505267893615da7cbd29d076601bc05584b51f2d0ece1d9929525350ece1d9926725350ece94e80ab101e050425a961507654a5605584f3253d25de14c852b12ed499e05584f5254147f69f98762a3f734fcb1651f1a3c24a5405584b52bee47c28fcc71b0196010c17880e5281612028f8d295015647c4055929d096a1db495051f78a5252028f9d48112ef25dc2c851f189ea4a6a7e4d53d0c123f228f7c6a7115947b648a93c2a3bb1c4c3b143a1874207728ecc0712ae13f2ead9880f261d1db6ad9880f27a21db27c9c4a30fea572a69fc9db19d75234a5f49d38e7a128c38a952c93431e344e943b38b2626843b54113a43e4a5c0fa929e815702ac03d8ceb2616044c055807b2ace0eca0c8c19102dd24f638987688767585c94e429980865872055d1e1252a0ecc67580ab02264934a5f8989127a1d2c0378d3f04aa394c1c382989b2b1c7c2414d3f9b2a34fc0de829986160a621d9c3b32c064a6a733c87929e5394e7298e6703663e4a729c1b7036a394a1d9c3b323c13d162f7957887670ecc089961a9a7f095469f4e239aa63ad40da8e2292071c54a5443b38156044c03e962b24cd044e675929d02260ecc8f6807b2ace47c4b138051057a030a1d9c0ab022647747e5929d076622744818113253a33ac7e580ab23ba0eccb0191f12a8e4764a8e91fb23de0e040f395d6920702ac08991dd253a3f2c1d9960323e2551c8ec815f23e60b148f781e712063d121d9d62723ee588403e83b32c561cfca8e91fd23f247ec1ca87f50e262794a7f411399d6044c952807b26170af4061804b02ae0312952c11300f6581c94e48cd919a0442089d30b1f96227408952a380a21c9c24a4113a52e4a8c98592a51f9633ac055929b252a4a7492680c5026a1d2c03589c5127655244c3951d2a8e044c25392a70702487c0da95d6a5474c2c1629297253a02ac952930b058a33ac7e5814127ae055c92695492a3a551c2a78781254e0e0490f92a303ce57129ebd24d058a5524a8e95470702) (ReplayFast.packedGroup 6 0x10cb6a84832a4e3f942e58ff500b20de40d5510b8e721cf4b5b88e113ba442c887876b21eb3fb440790f4ad6f1cfc39e822b045a5014a15897121d61dac4f188e7221e3f747f68fe71fc25b541328fe500b2444e23a8032a21f00f40fb809b2d6a0524bd59012a2173fccb5b9018a1d71cfc39e873b0e72203c406980b21d63fcc7f690f58aca3fba875d54d21d6443c885856521e9443e889872b1052443c85e980d8f1a52dac05c47521d560263969800b00f08ac114862303b1601639d8768a9c308ac116870929c1600e39684f73003150c24a57ff80d25ff60fb8098aad308ac1169568ac1f007400f872508161a3c409878d2c1e1e1abfdc4010d16225c45857f98456101c205822903b2078410583acafef1fbc3b257f59252024abefd7df04e15fce0a3852b19993c066658dcb01b23c02bf8c06503ca024abf7c0cb02720392bf6d07f09764212bf5ce7d2fd302b4666814721015f9e0a4856920255f9603488030e22132439e94daafc70e8c86057e189b615bc87157df925e239cb5a57ddafba437c26c90e0afbb130c26390eeafb71204becd4ab012d47e629691f8afaf27b44bd8480afab013c83a57d3a8562512be8c3a32a095f3e2b390f2af9b08ac11481e303e2079484c90612f970e8c0eb57c9ab56025abd9c22d04525ecabe3c30f02720ce2be2c75305595f0e203840b096a132426d84dd2192432c867940d2ace1d7ca1497c18c420ebabdfc4010d1622cabded7bd061e0c2c85b57bd8d221a2c3479029061a50c2bddd0ad061640b2bdbc22b045a5eda3c1c0b90f06143abdcd4b3012d5ede14482630dee00cabdac43908b55ece0a78132af631cf4a5057afabde270abd6d42b13ba1d925acc22b045a2d645aa8032af570264b6680691ffe159c808424b836a092aa3ac6ad085651d2b46c75f01125a32bd4c0df04691ed63d487b50e195e9e396872b0bf15e0e21886b52f0622cc422885c92d7254c4b547938f261a4abd2c26704ca0c6abd1c69b2ded5e8620f80532ee15e7e1bc9780af3b0b74190485d8f661e9c386484d909a217438641cd839a095abcdc69b26e55e6634d937327fe1b1abcbc69b26e64ffc36457958e62588cabc80fb04855e4e3468632af23093cbc7c91f0d8d5e362cc956ea6e7107406b8234a3174dcc8c584bd271d027640a809caf171abc42897828c3b187434957898cba1b4abc3c5bd0c7e176aba1c0b52e855dc635a9770af0b1ad4bc1c43111615d2e35a974aaf031ccc14641958d6a0652bbfc7eb063d0c8e43b88bc863f0c8c202831eaefb21dca7a577b90ee567abbcc7b90aa95dd63ef9774aeef0a6cae9831caeeb114445f577381ea107abb8c431278953de35394f6aedf1e64bb55721884a1a9cb9088b0aedb0f9c230575187ce5d42bb5c42511655da6ac28576aecf111c23040d38a3e034abb2c72f05115d8e0b49761905e1722bafc2e506c55d761d1808528395d6e429837caeb31aa4b89575787b61182baac5ad2bf15b9635196e4aea7166c0ab575188461182ba7c7330e5e22d29fec0f527f95d3642888b0ae9710c445957498a32155211fc431047d5d1e06a841eae8b1f7ca27574387d21e04168574190a622c2b99c72b01391ede28f97328f571edc3d5870cae7f1aa436a573d8b461b62b9dc12306355ce61e5845c81d303bc074573785ae048c3f5845106415cd6339956081d303a401957338232034ab98c8512e595cbe3969578ae5b10bcb95c6a711615ca64a98922ae4f1d540d657258fc20c720b7c5c302dd26ae48e89aaae4716dc36c5721888e118444788bcae3f111cb8ec42108c55c6e13b837caddf1084b7757198b7e18c2b8bc0f3083d5c561f380c6ae27169436b57118ce65c3e35386d4ae1b1a9cb7843858c720e12b85c19d06fd5c260408032ae0f19cc36a57058b4a5c0e35386d6ae031aa4a7b56ff8f7622cab70c2bf2dc15bf63de80f706015bee44d88b0adf311041e78460add3113cb7456f782f208cab7ac40905f95bce22e840505f91a063408534ade3197436a56ef8886118ab76c6a924e15b8eb718530add7199cb7356e9823e4f32b73c6a30da90f8e1f180c6adcb195436a56e3932e2462b70c04f01855b7e07982409217245448556dd80b65862b6dc29b06355b663548240879b11041e656d780ce131c3a58099293a1292b6ac7232c3d537e10094deada71ca40278288ada3580c27a81d30185580e27a9602ad9f1f3c1ad9442ad9b018c09e8092ad9707c4b0e89290135514e0b2820500a6514ab64c0490f9e4fe4a9356c780a606ac11382390d25125e3938496a79f01fc9e756c58292026ab61c74b05295b06b0f814329595afe36d8294ad7b239c04d40fd851a03f40d356bb81024c52b5cc03b028652b4b4056b783ee5ad60a1809aad671cfc38b880f0ecd5ac622c80c71d515abe3a687292d5b205c3c34a0f941e549a6cac5d51b295aae39a84f714154c2e040930aad53239c4f196a78e7e1da2b52c73f28f157f6029886d03564fbcafe56a381960a4408796a183722322b4fc8df27a227eab4ec03909a656e2b4dc4db0ed55a661ac826caccf1cd4b3356978e420d840499695925209cab26c0592c99502e391940aad270adc145482d82b204121a7c82d069d5a4622c83c4ad1f23944ae83c090db014c436568d8e6a0174686568b810a)))) (q (q (ReplayFast.packedGroup 6 0xf2c1d281432ced0e96116822b287e405480783a51ede40627f0d49f06e90e96116822b287e403c01e87150fee1ce4ad883a513b64044a46955e9edf00f47f043cb843e3f8c1e587f71ede402480c803b1fc315948088fe12f6143a68078ff78e5a3fda7f0d7e722193dbe1e587f7043e3f8c01b81433036159484443cb843e443c7f1805f2f7e3dbc01b81431fc24c541e59813213d0f2e200840d05f6089c2b284eb0796383c78280df0b363f127f0c73d00d2555404b909f11ce278c3b3962d0e1e1c4c84d90a71fb713dc2a185ed09213dbe80a90090e2e00ec1d290110e7a01a4ae543a58aca40641e58739026a1d9cad583a4843f443c7f1805f2f7e087ca768f6f1fb64054809880f2ad65eac24d90090e2e00ec1d288e111c6239ca02899f13c61d9c39c873b20323f84310962b09ca15bc80785930b22055424186970a4656d468e4f6f9fc65f2c874980f1edd43a6348868b045a08acbe5943f0aae5efc39782631fc653b48878475006660143c687c704f243a4c07c80f101a43e2874d0e919816016348868b045a08acbe5943f0aae3f8ca76910f00be1d84c02880f301e433c28a852b1f89603e02f8fe329da5f2cc02880f301d602ec039064b00b08b4115943f21de43cc86587f730215f2e7f194ed00be59dc98a90753016604a887cfe300be5efc3f6910f29da5f2c01b98051ede606ebd89314b0330c6484b53158ec21a44345868f2be25ae4b37806700c6019487290af205e419c9859315302f0e8c1685815a192555484d4f6f806e53b43b0869104561a2c116943f0aae143c7b797b121913dbe01b8f6f21be1cf403496b69edf098c1158227045a0a6429585eb12fa309c7588e070e7a23a4019827d2d6a01647b78179209960167f197bf00be443cbe587610d2208ac113868b0d1e08b423a980521de604c84f8263287e00cc86785570a2a016414c852b0bf641444be8e071f8605ec47496b4b0275ae4b37806321fa15bc8195805af7e017c7f1910f2f96602c83a910f2f7e3f8c02f97cb300a1fb4a76980fb01611d4115822d04c650fc01980593022434c8259455006e27744f1940511ce5ad4bf881e3300e603ac08c475006e604c4ee89e3280a239cc0882992d6a5fc40f1980720d1604ead8897721e560163f694ed2cf66012c08c22b045a098ca1f803300b2413c14c904ab01f08ac116906120d250fc14c9064b00b00dcb5a95c1012e078c03298073009602eb4096b92cde24bc031806511ce5ad40f1980720de60162b79022af9753b43f690152ad65eac804803b074a239c4f187ed0ed50e961d2809703c60194be457abaad611d4115822d04c61cbca1f8033201e00d402c90012f560e94bf881e32f93601c80157ab91c2239ca0289e31b2a56c4b16901b20321cec39f878d203a402c41494b6aad708ac11690112ad61cf4034943f201e00f4b5bd7c92c5953b60a481432025443e7f1910f29da050c80254edaf7e20543f686910d161a3ca76956b2cee57c4b3790e4acef00dcbd8556ba0124044aaac0692ced53b6bdf8815045608b4a1f94ed201e4064808803d2b6201a4be454ed845a08aca1f87ed2aaa434c872873d29d9555601b822d045650fc3f6873929da528486454ed806e58b44f188e72227025c034907ea21f3f8c02f90832f7e20542d383cb8ace13ac2068401080e102c190910d196e3374bde875f283e559ca148621075e0acc1e582fb19fe0c94665510d827a050c7ff510b8d2215c287ac075295143ae0658139252943a62b781549fd301bcabb405f845608b402f8fe91fba3faca1f8fe52d0259bca158ff313ba08b4115943f1fca1c5c3b594eb21e93fa67f4907a9feb15948644fe9af7e10341158401044e08b4a1f82fb1fd2402438b803b1fea27744f1942b11ce09cc1d2835103c607b40f99003200241c602d94ec9feb08b4115943f20121c5c3b5945529d6203c80c90110aca404a7f4c72d1fd2050c116822b287e1cb47fa88e713c61daca2a880f214a4a747fbc54301393fd601b822b04525ad404b81e303ee07b4033909920c25f2c84b43a5af560e927f4c143006e0bb4b4096b92cde24ac497942b001201a447788e713ba03943b585210fda203c3e38fe90f1a43927f0d01d21525ae4b37806900c64434874856f20750e9604d96b50292404a02fc05f2f7d0dd603484a480bf017c47088e7280a278c3b590eb28f1017e7f0910b0e2a017ca0289dd0ed656c4a3c980529d6203c39f83751fd2404487290e9215e57041d296bb205d3fa67f4901321e657042b790309fd315942b390192b8240da1bad0c721821594861405f807a1c5423d89710906549c2e5907906ea050cb5a809703c6017c0338227217255ac823405f86ea050c04b80692d6a07b40f1822b045a09947f482b31fea413402f91129feb089c1148ff486eb089c800901b06ea069c0f18203013201948014fe9844e08a40a196b5012e078c0f680691fd23fd6bae81a706ea41c27f4d04d280640fa7f3c22b044e01640d24fe1a2163f747f48fe10e6e1ce439d873f1fe63fdc7f383a52aaa507cb5d82b3060e3f7c7f2813905da5a044ef892f12f643aa7f0c0430e2a08ac1138769060a27747f094052856120ca9396d50b963fd47f2837500b206aa885c7150456089c8858769060a27744f194052856239c8878fdd1fc2) (q (ReplayFast.packedGroup 6 0x8ac1168b6d006560c60a3822b045a0144019983116db2db483a82ed303e02e45164b6d96da60ce1769074b063100420584b5098212fcb9790a321f617b42f782ed220a414c1c1836116b960b6bdf8401081a60ac17d805f0d16564ca4580510a025d34b9758299a7e5aca8fdc401081a60ac17d90812f7e1a4434584730dee1c142ab87c70fda60a4807900b096e1d2c9eb90192b2647ec80b5829b05a1c14200840d30560becbdf86f70d221a2c23985570f8e420402f84072e4a60a2c17c2ed213560a6239822d045204cc83d852b096e60a2c16c691093615cac15d081045a08aca1f86910d16155c131805f009e00ccc139005045a08ac131804f006650fc83d81470a5612dc5269829984e02e459f582788ea41fac12c263009e00cac11c40d080e08b411481330ade0c72c10c3d9166d607e115822d16462c94019581d85f61f1abfac7ed06720cec87c82e305da116494e90c3009e0afcbdb499d8936442a4cdd7f52d31002625b80430b22266c4ce800911da03925dbc4010d161e1c5db82c6b037434c816930b2159604e3fe8590b0234294863964d20a9443e267910f2da9603e39284750f1a52dc205868f2b0a21cc4228834b00b0994ae557e7880e22fabf1d7e3219e133c87757e389a6136486557cb88b21b0475757c9a17e07dc86757c390fe0eba824d05103ee4122bd5c3591af15b760918cb6acef1a3c15d9403112618cab29c4070816513443583aeab971c94205868f0f1a1c3444c8893106956d604b94b32a5155de865909b0ffa594aab5d0b1099e42b2483c067120e54a2a76d0f3099e434aa3fc70d237f2114458510fa7f25642886c153195d0846115822700b20dc410881a29fe7402c85b90af21d640a27f7c037007a403a7f5cfeb1fda33241948d069fdb0c941968cd49fd7330c673833319b53f967678f4706663cda7efc74329413f7634885789edf51fc0724bb7913222c25d9d7fb17472e8c26384bd219d2e8e86484d321c12e7e01d8037201105de02c979e80bf017c0bb908486eb18141ba4b53911a22c2517c4071179286e065957682ef101c0bb88bc8363295c31d8a5282ef1004345888b1161017ebdf840d04561004116805f02ee06c410f943f05f63fda10fc565043e13542648ff4843f3fb425d8fea83635efc0bb878d00be12d4206822b0802102c347822d128a11cc396943f05f606c47ee8fe51fde0bb402096810982135c0a3892b1fda3fc447787570ade58ac7ef81550c425fbc51685210e1a1244425883483631004206822d0456017c4a2943f05f605dc25a822909ba136c26494ed21de404c8df929d21be096c17696810ade58ac493892f02aa40c431188e7145e3274065806320d206c4b66417780be08ac1168177043e50fc4a2c94509aa136c86549459fde13347f5421f82ee017c1168229043e3f747f98fe51fde1fdc1769681028e24ac4a397c706723f7c183815b0265087e115822d09ba135426d84c929da432c8779013237e43cc94e90df08e61fdc1769681125624bc4a388e706720c3485882652cd200cc834805b2fe2413a0bbc05f096a5efc2068401043e0bec50d84dd09aa13240bb90152012403c808803b0e5a150cb6e84910ace40042f6910d1ffe406c031969703c60794be44177879642242b387f716a605dc84f894520652d4e3fb909b128a40b20bbc7f70ace1004205872d3006150c02d84910bda0e0c0bb90452042251617696812fa65f1a0bbc7f7081a101c2b38321028600dc113894505da409c0658063061e2d5c06f8f2116a605e40bb4b579912169c6f24b5381be05d45cf8ba3119125163fb8143006e2514476942b2d02409c0658063061e03845a98b571d9205d44644945828600dc47089452fe25f1c19c90232cd25ef21e5c6910d161a3caf883cb21c9286e10f8fdd1fe63f941e5c7f70e721c5cbd69680843f017c206822b080e08b4a1f821f1fba3fcc7f587f709763fb42b38fdf064204e4187822d0456098c23a8033044e0f2c7488ce71bca09e476c80df0b363d2a1e5c22d0456098c23a8033044e169c2cc8caf1912337c13c83a581be330a10fc22d045650fc131840d080e1354264900f21a643240a187f70e7211d40198567064240b410f80cb00c60c3c2d3926d195e42b415997c2843f01648258143006e434c2068227080e0c8481680cb00c60c3c5db8e911bca2ecc13e8f2702ea05e4464817791c2024a02fc05f1fc6087c1e583a5006e050c0bb8f6f2f62286a7b7c1771fc6017c10f83cb074a08b4115943f04c6443c23a803300b2050c20684070ace50647b788df11ce4f4447f89e3293e13acab5903700c627ec85b875f2ace50a4302955eaad71fdcad88f47061e40b2aafd03720aa41bc4fd815f03ca42dc0e08387283d527e87e95b1219d4c560318065206650a48114f6f806e5ad4ae0809703c640cc03298072045286e0a18037045a08aca1f822921ca4324ad8871513ba278ca0288e709065ad404b85cb03c6019c0328fe7215e419c82681d703e25f8a0bbcfe300be087c1e583a5028600dc116822b287e5efc3978263221e089c3c68f6f1fea11ac38a85690aca40bc06580632b82238446f940511da4f444798483090227ec08885cb0a4242bc18387c70eb20ab4171827904ee038401981ab209a05dc0c18a1b11913dbe7f1805f043e) (ReplayFast.packedGroup 6 0x401483d904105da5a04495892f128e25eca8f90830a0a39ecbf685650ace422481287f72f8d2ab6115822d00661bdc23a899d12ee02b4556828b16da28ac63a8b3b1fcf5fb483d4c758b6a2d44406909296db02b402f8407026a030405e859f16a20cdcc104aad844e2ab423a899d015a103420082fb303e4424bdd84bb1676401406f80d7167e16ac5154aed897243ea4ced08512ef02b402f97bf0d22103420387251032141c3c3874d0ea61d44057c31d2f6615e2056c05f2f7e2db44ce8977015a43c415e91f2815b017c5b682652c4e25dc8659013133a08ac1168761015a4c2c8188139015e013c019847521be12ec23a822b044e08a45568aed14562cec05b850b14de31d45a0865703b22d1c0da906898eb172c0bd8fe7209d02be4bb901316da2674056930b206204e43ac82ad060e017c132962721965efc3c686910d16155c2068401044e1a3c17d97c3253a5a04c0f8e7d1256013405789471cf65fd423e87c71cfe1cac30040ad80be2db4132962712ee432c38a90132f7e26743c686910d16155c206822b080208b415c82b505f65f0c94e961f28562774056803308ea1bdc86f87c709761cf43f6962c815b4a748618401044e102c02680ad209e0decbf483591b8a036466249778d221a2c02f8b6d04ca589c2ab840d04561004113840b045a40140a38977057a0ae415a82fb2aee11d4019804d015a02cc058837b192259e426691092096321c63a8179198959e686890a305da5fcaabbd57721a2428c871852b00860bb43919487096e57be9fc8480aaef1a44345868f101e286cabb82990bd625f439e88d52d0257c2abbd0c921361cf4526d6810e2e57ba4bbc05f16da0994b1395772cf225dc50dc4c1099a43224bbd6792aee2db44ce8759055a0c1c80281470f92017c1329627051e25dc864981b0e7a01bc50d4977845a08ac5b6826512ee00cc4ce930b200a051c348868b00be589c2ab852b02ae29324bbd577101e2db4348868b00be0994b138557200a051c2068401009e0bec4bb97b6acf355dc5b686910d16017c13296270aae26743ac82ad200a051c206822b080208b423a8033009e0becb3c97b7053225f446a968120e95ede0278227221202bc73d5679901e13343f091091d0555debdf8b6d0d221a2c02f82652c4e155c4ce91f326164014206822b080208b4868852b076611d4019804f05f6428c17697eaa3e74c2c348980f0ae5403e0198cb988ea15ca4cec05f16da0994b13822b044e32e44ce82b9056a59e48f99009202e4064807900d00921c5c26695b113ba5014a15848304e651ec2e58351200201340d551f380be2db413296271972267415a96790802103417d86910d16155c2b88147056a0994b1386910456089c116822908ea00cc05680b3192215d409983072aee5fcc26691f2acf3404c86590f321e24a74b6a87390fee1c54bd6499d99721a44345805f16da0994b138557081a08ac2008227045a2674bdb901321e643c43fb910b08ea58dc0198307009e0bec94e96811b6e39f449580d92cf15ede02f8b6d04ca1a44115822d3056013cbdb582b80be2db465c899d0d221a2c13296270aae1034200840705f660bc01a804d221658dc18383213056051cabb81232fe555de868909b21a655dcbe99680b057405c80784cd305560be348822b045a5ede01984750ae1267617197b7133a5f0abdbc04f2f6d2676132962722122674266932da02e47ce17690a2933b0994b139109045608b44ce97bb08ea00cc01a804d3056051c176852b21464cb48f9582b844e402480b901920021c8c4078739261256c42e889dd202a50ac2798273030636f265cc69100be2db42068407057a1d4c15682af064232e42b857c3a0260bb494e5109b05e403a65cc4070816580c27a959907aa074cbe140098a5600225d0d09308b241e25b6c05f081a1004203822d045260ac17d8ba122122db418e8133026a32e4c18d833200932e66618b5896db2e845b68cb8af771a44345868f20220bb4af8510997422db465c8d09a0ee0c348444cb98ade41fa5d0c401081a60ac17d908100be5efc65c8ba12f7a3424c1382ed305a5a04497897b22120a64bdd5109828e1cb40289627145a607c05c84952c4e1ee4884582da06a0c2c85a51099702203c4089108b04f425c18590269a131a44200868b0e4a564ca4598270ae52e8665c8407081a0c6c5b6840130560bec02f82270d16342437c8b5515660bb406f909d1742522cc13d74d292947ee84b95b3214534268408cb9028e101c206831b16da1004c1582fb00be5efc348822b0d1608b4b1385571a12609c01991fb19860bb484d84cd2145330e66180ad1ce947ee34891faac4f08ac116847300a200ca684d0811972051c203840d06362db4200982b05f6017c348822b044e1a2c1168557304e342401951fbab2615d2684c0af192202b47454cb9881a2db4200982b05f6420402f97bf0d2208ac345822d2022402c7ff84750aea342401980510aae403c65c95931f96405a684d081080e103418d900b1ffe05041858157146532e6348868b0aae403cac984cd202d2db68fd849b08021034c1582fb2102017cbdf86910d164014885982d3062155c5b684c1096e43425b6c147044e2db40578c91015a589c83d4c919a12324406f8cca815f02cc0578c851972037c6564b6d828e))) (q (ReplayFast.packedGroup 6 0x159482982112c8a40dc81a9029120640b2b22d81b11be239c9e889e3303a27ecb229102b03b42d485b95b12159414e271980e8423421c25a980f1fde5adc82984d516da42b4832821113f6412c49d88e72fe1414eb5b8fef202e41b485a982d21a2032c2699052ad6f40d426a902ca073023402f80892fea0b3c041808700c2005c04e90392d6e40d426d9030ad6f12d404690872d6e136c4a284dd20d2404c858972f21de00dc065830b0bde06e482788df2fe15ade80b906d216a60b4878803701961364829c1b921f6237c10897f120a540e604180870112018481c901720da40d485a982d2d6d40e60308089010e020cb3c8691207215d2b3cd03120d2404c858981b006e032c1859678a0730094843878d0e5e009c3ab870d0106021c0448061101e607481490231ffe1cfc01b809711be239c9e889e32a361d9c81d8713105240e2c0ec0893036237c9e895b320ed606eae09004b01f150ca1657f580be020c044809d011a5fd4c1697bd301e020c256856502aa32dac07d7bd09b61594c00d0b1061640c2bfac40700be020c206808906360274046910cafd30154bf457f38ba60d746bd54398e5a11cc84f84dd04ca1a44115868b0d1e08b402d956d006657c4042873d20c207b430592a1130a5094a1c972f0932150c2894b3d80b62cf2bf6c1d3042d5fae10080bcafd31cbc17c8288afc32f640c18ae0afab152ca6357d38296017abe1c7c501fd5efe4298382a8ff1004345947eaf6f01dc1d954838d22520aaf1c6912906017a124d4ab2b79091e12382492bc55ece0f99506a9471c841b094a2ad6f00dcae080cb2cf306e446f5637861607ac1c796cd29660a42b13c0570a8a531ab08c40d0802089c1168101020a015417e55ef897a128aad3c227045a03fc2cd8106ab470544abbc04b018155b6115822d04ca0224019553180a6041aa8fc723009252b6a569486a9c307ac04d54778cd6144a2f5c4cd0bd54f8e115822d304949b618987452ad906e612e88f327a20a54148810f0dd206e446251f38616337a7f2c4c32fc1330e388876698eb2514b5b90ca974b43cca9490b096e34f2422d4b6d89aa13748674b6b811258da5acc645036a41aa59ec22b044e54c2576c09d0802101c3458aed197e420484984630d8232d484196fb17412bb634586d6956f1a442ba4aadad022a26be98338946356aca3b4a13898659024bbc459203d1ec618695a32a511496ad3818688bb14944b043d78a5a5fba13dc9cb0d8909e63928786816721dc31740af898e284a056c1ed0c165b5a04ec05f200a04e40a1902500ee3f8a02fd7bf00be02b44ce8977013a12d428384ef015e02cc15a900520f6421483f907702721c5487a90250ad24222059c0af00be02b404e8507096a401455681390ad24092057d7bf00be02b44ce8977013a02e4059840d0456100411680af0066098c17d9831145902be056805f013a13bcbdf899d12ee02ec05c8507096a10342008227143e288c802907b210a41fc38a80af05f62adc06f8a30815f100420382b5057e41dc22e907900ea29041de8296813b5efc02f80ad133a25dc2068401080e027405782fb04f609e413b87b104c60b0c15f956929c21c3423a83d708ba3f9c115822d27c62f146029079016a0efc54443d7af7e017c056899d12ee100420680af05f609e4ab4827b04c6538404e87b10e1a11d415f82c30f7a101c22e8fe718760cdc60240af813a5efc02f80ad133a25dc1158407045a02bc131872f009e0ad4161828d006611d457683d71fce30141988b7095db11d44ce822b045a2bb47f393e295db1034203814f0b62409418d83d71fce41dc1858fe4815f5efc02f80ad133a41ec02f80ad2f7e26744bb809d200a2bb4290840d080e010c83a82ed2daa24ac47797ef015d2bb62908ab7a0ea41ec514c0490e4657bcb6a40afa04a5ecc2b48567063a0af4bf6409d815a5efc200840d00be02bc02782fb145202744ce8977080e40148448ab706420c742b382bd1fce2ab255bc04f20ea0bb4bd9902502720c3c6614aada10a401483a966f211128a6bdf872b08021a2c45849439452250c25d84d121c128a686490d1098a433a4a1caed21c502be115822d015e1bdc37c8032815f5efc02f80ad133a25dc206822b080208b451480330e0a02bc40c82c3303902be802822d045628a401984752f7e017c056899d12ee100420380af013a250c15c82b508be2ab488497bb05da428c84c90ab097611646024aad97422daa4a1c40d044e101c18e97b32f7a2adc5ac80df174902be802822d045628a401984752f7e017c056899d12ee1a442068401080e0b8c17d82b5057e2ab44a190c9215a1cf403a80af133a42b42b4961120592ab623a90b521c61d2c03a8aad0ad2584481a4aad88ea1a442068407015d250e23a840d080e2ab418e97b32f7a2e7425d90af205e4394ad987f712865f1a556c475081a101c40a856906362ab425d90af205e1cfcb104b3b80da49b2556c401080e30ec5ce832d08ba3012514d7bf015a1034200840704c60bec04e88be933b1cb402884fb300125de056805f081a1004203897704c6099417d8b23133a0bb451497b30ad20c72514c2652016101cbd28fff06162c9a4cec2271552098c80480df01ae2cf42cd8a2892ef1004206805f155a013c17d804d006a26744bb80ad2faa) (q (ReplayFast.packedGroup 6 0x531c171813506e6270c49788e7111f025c3cac06720ed0dcea638135210e08b4113810705f20b8c23a956d212e203c033873f0f62025c85288df11ce4f444f189fb2c5a0dca3b6c0ef08ea022c0469087044e08b40008035007a00ec01c956d0292203c0878551020e0b8c17c90970f621e543b683738ade0f2a087d09b20961cbcbf482f9051a0dc416740ef81160234843810f01de00d401e803b00720dcc447857b118e27262a8907a918f089c116810705f2426c822872d0a9e12642f78512911f02348438227045a26844e4810705f24a7484d90450e5a1264c0185f7213e50e485391fb294a2822077d087044e08b407788c7165a04d408097d501fe0a8c17182f912fa223c94e4b2d918e03bcbd88b2c8547148415189a0965b421c113822d21be152cbea814d020e40bc17182f900c6427404b89291385231e0778149118e238488948c78292421c34882270d161a3c11694052856231c83d94810a42041c17182f913865ec4af848c7829215ec04690870d22089c345868f045a1cb42a8854f0932041c28985ed05c60be44e195f1214e01a439e8713012e56acb1740efa10e1e3400b805700aa03bc463852101e22cb4a0282a32192268484d8e218292203caaa40ef80aa005c17180ef165a50ac4e19074965b2cb44c095bf20fd2cb6116822900d2019c03190af205e0c6409948c780aa014c02b82270452041409a88c711c2025c04d806900ce01940f190c9209a427485790670e2a5b2cbe890c0918f421ca1588c72096605484d87ed0e2e09cc3e383610e564352463d4050e2a5ec4826909d2d9636544b890c121ce226c870488f91aa270a087c08b021e04d484382270292223c034873d118e43cc2a597d5020a00d402a82e3214a270ca4784a2918f1cf484382270fee231c4d094c7020a00d402b805505c6426c38b97ae918f1cf403488c72b61223e843822721ca437c2a597d52c4e041401a805521920b8c84e95b1285e270a087c08b0456089c114810f04ca223cbd890e50e721fdc59695b10e2a27744f1940511ce120c04b809b0b96018403281e320ce075c1d190c103e254fc8264b2da10e08ac11690c908e6015c019837300c259d2517c2e3020d27264d08227045a0f2c0808107029a271e17c929c9343152c2a890ca911f0994843822b044e08b40008035000600f401d80390f2a1fdc1b99295079602040198473302a412c17c979f020e43542a587131f26432a1b9c691044e1a2c347822d2be20dcc8644795844e08b4869837321490f2e113822d205a409c1b9c55104230be4083410f821e422439f8067294d043e045808d210e089c11690af216e01a43fb9555212e1cbcbf482f900aa0b3c146810706e6152c85c90b10e263e4a045d08700be027400b80610422022c040807f021e0f2c3ca888f201642bc83190b7006e1cf4b2080972162237c473948d13c64a84c0e98032165223e02f808b0102043c843821107961e5403f8061013a1cfc4e380372022400c4d0901921ea52d4389900d111e406a4e3c05f00c2027404b88df27a25734186873f013a5284872479580be018404e9017216a440c01b95b48797017c00b83cb0f2a3fdc871479589921e52087c08b0ad2017c0458081042202744e3810f21c6405c85a80372aa5043e108808b138e421c3c6805f00fe02040128027013a1004345810f0e7a528401b97271341043e108805f00c2027486f880f021d271e7f290f10992437a4d0d0172006402c80e84c91391043e871901121be00dc26d967c8117084402f8061013a421c087808b21c640bc80880cb0f2a570446f93d111e656cc8578111061e43943ac878d004a009c200868b120706b4517479589b6437c25a84d5301e4322045c05f00c2027404584c90e7a1e5439e84c91ffe530cc0d42a38e2a1202045c05f00c2005c04e9087202e40d401b8ff7012e237c9e8808b20da021485a829d8e962752045d087206a405c02f80171fee43ac881878d013a018401b809711be52341088025004e0234200868b035e271c04591070eb206b2087c21100be018404e9087081a101c11494b9173e0f2c04b88e111be50aca46890308da0a8c183831b054a0c84042829d021e428c80b903520da096cb6082ed0196232436d8e2103761292087c46d013a017c0308b9f012e237c479948d29721cf425289a1204e402483080cb021e06ec0de8b2d1189268604e805f00c2555439e90872d72203cb2a90e92025240e87197bb13864272151c903013a2e7c843821107965ec402f808d05960a8c042809d00c22e7c84382110796025c46f948d11c250ac01290a3202e40d483696d52d8243ac4e390d10e42440c88389a122090f2ea5c805f002e0f2c2648ff7a21a130c87843cba1c6404426d84d521be43247fb83caa21b132426384bd21f6600c86849038422240c7ee5039a04e558c8524903811a08441d99087102a027488694b9013a02340a990388423017c046808901060844165890302aa2bb281cccad06523302481c08d00be022410882cb080e020c206831b00c2005c84385652212240c85a9097201640e4856510989c66022481c05f00c2240c88190a52032434c81cc4d52d71240e5cf94b900be018404e95291276239c04b96b7062639d488484d52659084602f80830112021c030809d011a421cbfa82cf2072) (ReplayFast.packedGroup 6 0xdecb2986330bf6074c1d48373213642fcbe497aa86e70dcc4a2813d20650dce0f99426843f41dc047808b0ea2005c02f805500a6015c00f9087080e087c1e5814906e6601445f43cba10e022c00b805f00aa023c83b821f00ae00d41d483cb128a07cc04d88e111ca5014a15895d134242fcb2e90989343005c02f805700a601541b9868f0d1617ec4d0909b0ba21004203868b08be1b4485584590d823ee24d0c3590eda5a4486d4945a19e427c862888f8e465b2a3b6c7232c3913ae2758c7902f6322a275c18302fa31c21e5c68f0d16005c02f805700a617ec3a8801f210e1034113840705766014ac28b6b06424c7c65d8c8502f6060c63983c719610ea600b805f00a641021b9d0cb209e4a7486195d121dd087e3a88017080e5134278960f118103be3a8801700be0154115868f04522064276944504f20b1c1f4889307a622740eb8632811f022c3a8801700be01540298057011a421c25a80ef09a6023c10f956b2166206413c82a3913a0b1a10fc4d30116005c25a952f0ea2017c02a805300ae00d4843840d0802101c205821f103215942b3941904f2503415d887f06f6594c1d79033213e414487e90c503a60c3c1ac81f11acd087e26797e3209e4a74435889d0e4641a486197f112525872047c4d3099e12d4a979087026a04f410f808f209d087e40c85670a9616e432e9032811f023c04884cf096a54bc30297e3253a5134435872321ee41a40af889d218658741c9892711fe0702077c01700be014c02b904b215a043c0778149027a0f2c865410f83e60a8c86740ef802e017c02a80572136014c825808b096a54bc01a840d080e03bcbf196770ace506485f902d281a0d64b6683872d1d03be435906500ca5a5c44b90d481170234843840d044e101c04580ef096a153c84284c909b613544a28b6d134243240878017006a014c02a821f2096426c869856706421c5c3fb902d00c604f41878b570546024c48388e111be42b4a1588ff0ebe559ca068273285218141c3817503824192151c1e303ca602a087c475210e089c116956d2faa041c856814d05c60be439f902d2136275401d93d3138503be842808b011a421c113822d01de11d41b982a3006a00f401d80392ada2684087810713f6271a151c37301de022c15183a918ea11d424d956d00ae3fd486543a9811603bc1b982a308ea0ea4ab6805700a6015486590d30fee223c09e83cb8ace40b21d4c08b01de0dcc15183a9210e08ac11683cb287e27ec94e90f321621c5c27543cba15a0f2c033902d027a1db404b49fb8e5a59823b6d7bd0ed90ea684389a1002e01840448083298e27ec09a9109012e42b4b4f902c85470dcc077808b210e089c116847b05460ea400b8061010627ec2a585652faa041c09a82e305f2025ca8f98270ed927ee4fd90b087530a8c1b980ef075231d62b290b100ce15942b789fba06204f4bdc89fa87530a8c38a847b06e603bc04583cb2f7a0ea4031876d118f04f404b476d91be239c9e889e32b9a60721d4d029075213ae03394a8879702340859823075204d40a687390fee42c40338c7485470dcc0778475011655b402984eb027a0a8c827856720410a8e7f2813508ea55b402a875f01121c548438227027a0ea43b687390fee27744f19309280a50ac47385d1118e0a8c04c810507960b8c2b389c325393f962b78565165b04f4818482d827a4082275c08b01de11d4ab6805500a61c541b98b2d09d6413cad8856520a913ae07784752ada022c02980550e2a2cb41b9808d210e089c7f288e111be5014a1593d111fe0a8c4b884eb0ade159494e89c305c620b2275c4752ada0154029808d081a101c7fb832116d6503416883a30ebe0f2c044847b2b62527c879955f09d61814ab34ff782161db27f2c4752ada014c02a8715165a1d7c04b809b00c607cc1e5856f0edb56c41d443cb80c64c5481843a98d221a2c34797cf28610dce077808b0eda0dcc02b805300aa0f2c0a4880f075215bc44787150ed62cb600b822913ba278ca02942b11ce120c04b809b00ca078c463903f2fa2601c82448c7965a5f32447c2292136412c38b90d30e721d9c4ee89e32856239ca3d809b2fe242fc0f197d120c90ea64078057029201540298475210e0ea484d904b205a1c5c031809711c2239ca1589e304e61d9c1b0873b0e72435486b888f21a50ea6407814900aa014c2bd8475011a421c11383a9290214840ac810505c63f9447088e72856278c4e195b12c5a411439d8d95118d3f9604b806320490ea6114897d280a23a44ee8097013658b4031806503c61cec811903b07525412596c17d04e5231e85290a9214e223e3c688290e5652da1e5c14901160dcc02980170eda03bc1e580970136019c03281e3208e418cc0381f321650f2e045837300aa014c02b801d0eda03bc47389e30796223c47389e311c2501423a9087215a6074823880f0f1a1d5c6ca962d21721cec39590bb10521c32447c8e713c65aca1e5d09b212e1c54407873f0ecd0dce3b680ef08ea022c843822b045a55b41b985210aa2052444788c7012e238446f940527a2520484d90ad04c627ec01980830795231e115822d00c2019c0198263212d223e045876d06e6052407784752ada223c84385510a422384473940513c65204b5990ac86e703bc23a956d0eda022c113822d020e))))) (q (q (q (ReplayFast.packedGroup 6 0x101c116810f10320dcc10883ab08ea55b4276856706361594bde8b991e8e00cc03080870ca6152cbea8107026a0b8c17c89c68ca7101c206831b2f7a2e5c5cd809d012e238446f93d111e6194ca9487fb2179194e348868b0d1e406485b94312d4641ba087c10f0757194c83f410f8756023c045908708ea55b4ab289770dd6608c09a879520f611d4ab6822d045600cc131810f007a025c46f93d12a5215bc464410f821e42b2375c475011e55b4375806700c640a2375c40708ea023cab6840d063627ec116822b12ee00cc13183ab0116421cab286eb1026272481690ad06161d245cc49c984c6022c843956508ea023cab6803d012e238446f940527a2043c4e485212c8e1204c1396be9393023c23a956d0116421c1318407081a0c6c3a88725011a089c116810705c62edca8f98270e931e14593410f844e08b484b8749021e547a4bbc3ab0116421cab28475011e55b4113822d00c2021c04189fb043e5ef437597e905f20b04083852112ee00f404b88e111be50149e889f109022e9436d8295217a42dc36e88110f9525de83290ad21a642fc3a294b4843f00943a88475043d1bae4fd88c90dd6432c5d2803d2f712326113822d214a434c01d951f012e0b8c4708107280a5922375c227045a1ff437582e3020e14843a495292c5224da3a4d097215a00ecbec96468dd71ec484b951f21590eae1d5865300be02740308025004e421c0459011006e025c46f93d10766020485795290e9243921d5c08f0ca6017c04e88c90dd60184013908701161c94046840d080e1d44ab68087010658e418d81551fde025c4708ab70756402c8018fff2c6e40321d5c40b080e0eac1148977215a418c814846b0a56032c5248ca52d4233e24bbcb5712ee41944e49022956f017c0128027210e572c55b4b57a17e40ac4e4c52b23e525de203840b076e0e3cb1b83ab205a14ac67c48c980c2009c86f956d010e020cb3c46eb8a42017c0128027013a023c843808b011a103420388c90dd61d44ab680830636055466e821f2f791bae02f8061013a194c0459087202220b401b809711c6267c37548c9a916148402f8061013a194c045908709ce404401b809711c6267c46486ebb0264392329c08f011608ac11386eb006e00e44e4809d1fde2e7c80095472c9a405480681f7013623944ae865303560d444bb83c48ca7022c4e486eb006e00e48008fef2a8e405404e8b9f2c9a40340fb809b11ca5094843808f0422404c2e586530d82407a4e4c6eb007641d4843808f0dd600f4113822d05f227240834211807600f4113822d06e63fbc84d854b04212cb615b97e8945f08b41148319010204ca4fdc1491659271e83d951f20e91bae04786eb210e271c0348135012e238c4cf88e128565014113822d29421b6c51789fb020e14842a884812196164440890da93f727ec8434a2fa10e569c4fdc2e305f2521c83a49c7844e08b4be181009343009ca6046eba10e022c37588c9905a017a375c069013a025c472895d11be52349e888e100be11b4047908701161c94348840d080e1a2c34789a10642271c3a9808529421b6c3758743203250c483796c1019640e446482b72d26057c155835130220e1c0f583c09343027402f80811341271e24d8ff32f7a5b0a4d0d55329421d0c85b482d804a009c3a4c7250f1a1d34a3f43cb89024fe4a43437389f26022087c521145d03be18383a8811f005c02f805500a6015c01a808b081a101c04780ef0ea6043c1b983cb06420ab415d874900d2268441681f1138e026448188df291a40e24e3d0d3205a04f4b19482d802e017c029803520aa20b47ef49a1a18e40ac4a2c7432d05240e3b681f12a2a24ba3a4d0c9209a427481790c10e4604f4b6543cb844e005c02f805700a6023c087908701160dcc1e587490d2215c42a5810505c6015401a9083208241d4aa0907a8e931a440a685708797421c045808f01de043c1b9801700be015402986910ae21d4c200840b045a08a440c854b029a140c13c88970b7204cc44e83830ce60a6c849907921121fec6cb4373802e017c02b8bb2821f421c04580ef0ea60dca077c10f011e421c04583cb002e017c02b90ad215e12f401a90b701de1d0cb419028821f023c00b805f00ae022c843828f00ce043c5d183cb01de5ef43a488df27a254a414a874b21c91d2600b805f00a600d404b8099027a20b40f9903287971d341b943a98e9657d2087d7fb011503be2068407063a017c116822922160534099408f802e017c02b808b011a421c20684070ea2023c14780ef021e513443584f12c1e0c741d49081099e41ea1d4c40b080e0a3c1da8d09211e41741ca8f2a821f019c3a8805500a6015c01a801d002e007c84387252fc6043c1d49045209e052404b951f11c2237c171940527a2591ca9485212b2641521d4c0572fc6019c02a8035210e0ea447088df280a4f44a9483cb02921d24b4e8481213e43f4290951f05c6564a3a4c055210e1c8c1b990a487974a74b2e90ee8753025cade814921dd0dce00e801f043f1004345878d1205043ebf18067210e412c84d90cb219e043c0a495bd120e5a5c46f90d321aa4f443c6870d1052435c3a489d50ade40b2047c08b0ea2005c02f805500a6015c843840d0802101c345840b0d1e023c83b821f103213b4a228567283209e4a0682bb10fe) (q (ReplayFast.packedGroup 6 0x576c14a40a190161daa04fc59529dd02761c78296811f1c5426894a88117022c7f1808f013a01dcbe9409d81de421c04e80a700fa027c23d810f1285027e84380ef013a029c03e8691013e433c4ce8572813f421c077808f013a029c03d80a100f201f409a80a5133a027a052c68f01de18c4203840d063612d484380a50a9e02a486f980120d2182c74640a980c2421c25f84d7205e404485790e3019620b493690e4814f12d44e4869104561a2c116805f0546153c36980a508ea55b40198575210241ec203840d0636133426590fb206642cc409830b175a16245da40a5814a438486f84cb2191029605290cf097e432a052c4b9096e43ba04fd07b210612e483f409d811e272407790870d2208ac116809d00be0a8c04f900f204a101c13297a517320c2c83b409f93921a44115822d0172403c20382652f4a2c9c83b830b2049027620684070d1e08a403e80a300f601e4050809f063618c47458e231435023e4e490870456089c11680a5096a027402f82a3298e03fc4fd85210aa20b8c0478265006611d43f08a2f057a029c515408f939208b4113809d00be03fc1719087298e154429089fb014a12d4114808f29aa608c18388c907960ea2047c09d00be272484389fb014a12d4a638551045a089c07f82e30a420a8c206822b080e0c6c053808f304e28cc51a8032811f029425a90871392027402f82a313f6531c2908551045a089c07f82e3014e023c11587c3079611d427a90d1219600cc4078a5e814f194c1e583aa813b029425a89c901de421c347807d00f602a4053807700f218c43a4809d043e531c4fd85510f8602aa3a4c407081a0c6c1148caf18e6326c65e81b514350296077874900be0274203807b081a01dc18d8977118201f434780790c62421c114982d138e286c65b80a51945286e831830b2045271e4a1899d3002130426b90e092ef01f434780790c6208a466e8caf19c6327c0528b5918ed23063a4805f210e043e416807d021d1d264e480ef210e1a3c15189fb0a9e1d24ab4807d00f601dc03c863101561f0c4a1874d1fb91f0e116822701fe0b8ca6385210796271a3a4d0871392153c4fd82a30e921f0c06080bf0fc211d4ab683e905911f86a639087045a089c07f82e30a4227ec04780ef128625dc85190d107971c8c1e547c39392421c15194828e93272484382a30e921f0c416910a8f8703bc84389c90546023ca63822d044e03fc3e187490f0e0b1411587e100661004203845f20fe420c8408ba1097e30123f0c0ef0802101c22f907f210642045d084bf18011d26203807d064612ca375c72300922302077c6eb01de01f42798475139255b4116822b00664f8c02f90870a9e0a8cab484b30c46579c2058407076a1d2402f89c90ec21e540a5907b210208a43f080b5099a2c145f38a87036641723f0c407081a0c6c59c8b27099a60023cac0bf0182084c16440ef81163f8c3a480ef210e27243ca8a4900be153c55b8a1b00be421c34885710ae6048c3f089fb12ed2ade1148691045a15ccbe981329437286c86f84bb21952926bdb8795939203bcbfd9087081a101c4ce82a3043e017c03d807706361e5403b90248f2b01ec7f390772c0e0c2c0508cdc8e935fec84240efaff61a4425a87950dd613fc28289c90e92438c52480ef216a15cc517c6912fa628bc2b840ef949208b411480752bee40d4be980ef0265292603d8077216a57dc81a49c9802e012c02f474993921d2452449fb844e08b44fd474981461d2402f4a49a10e089c11695e313f70be407f49c9abc612d43488749293625da4e3d0c9215a57dc8164977844e08b4080852101fe0b8c348822b0d161a3c11489770066271c38a83cb2be24a7439e962f101e276c53183ab29aa33acc0c8570938f1a4411490c92196426c39e880f0e2e1d9c53189db0ca633aca6a90ad063215c24bbc22904ca0ecca6a830711921c5c1e583a9a1920ea485648c98d221a2c34795f1212e0ea603a83a8879701241e547498d221d22460cd9506c257123cac08b1fc614143ca805f014602a45764795a10e1a44025808f0e93052c2b946eb81163f8a329d0cb028240b21d5d29d0282409a151c1512fa908460248723290d043e34880770af1023e113822d01fe1ef4080408ba10e022c047810f04225fec5d183732fb9087e09a97d50139084604590870d220a8c02f8083043e15d423a808f2ada0a8c02f90870116101c10f810f06e6084485684d32166224446042118116043c23a808f2ada0a8c04e805f010e020c8438407081a0c6c10f837304221c943a884b510320eac3c397bd00c2023432986eb05822eda375c6eb09a6434cbe489068dd741acb1b90c48ca702740468401080e227422f81531742336a1d5d02d205240dc81184d3120e07ac819889d20550a8e23a808f2ada043c25a90870a9e0eac151806700c655ac2b39028875711d4ab68135029204f4bea90310106608a151c10f096a421c2a78475011e55b4045808d081a08ac203822d0756159c041856f2ad65f8ca768033063a0c3413182a3164d0eae08784b5210e153c04584070756159410f97e3289a22f21d5c6910aea043c25a90870a9e11d4047956d01161d44392808d044e08b440c854b0f0e041c17182f9058e227483d84d3216643f43d890fd0ff643fa087c08f210e022c206822b044e) (ReplayFast.packedGroup 6 0xc9c8248efca1471ea48518f3e8f53066449f87a903323b5c49f83351ea9441e03f81d6a1fb19649e550f1abba1554853c05729c9402e33a877f11512ede2949000927f111c84348cb919602623d4c32f064e3c623bac78110451d763e887a8833342bca3a893f0f5e1f04429819921fa0f7c13b900b070209a41a4834721ee0694386804d0eea0b343ae88a0927f214c0cc90fd084e22d435683df04ee109c805838120c60d1c18180530349242e49f845a909b16f4299c6bb176d12ae3f1884c83330da48538e031832307487e83dd04ee214c3d193eb201606641c08fc11f660d240b8819d0b0e1a8406c8fb921e224644cb8b6d0f321f043d785330e1a126423e87751f5602ec33a84ab0a2107fe48581fea2071a7c88141c983920952882c69f082e440e0bd8232a1fb0da48538eaea1f72e64084875521353a3e7478eae86d30f6c06342f7884e0da417b50f7803e00c40d250f3917e22f43f1887c909b1f9c42650f181b208c2877c12704a94156255857690931714438884920a943a63d5954ea1cf16f45db50e5a5660e4496150e38cca18d286fc4bb22f9436e23e938085ef0bdc20750d784ae01fc9e650d580f2075a3b8c7710e19434e2548570a1a3012c05f50cb8ade4b7a4e3caed138e22fa864c94f1225070e12b81c32799431e0f5919aa18b01e40ee50c380f60aba860c07b261d42fe0b88382a17721e45cc50b98c7e4f8285bc1b3073142d60d78256a167582c31850b1886a0ef422d4a1188a62842857c8532f0942b621597408f4b105c20a8dd28f471eec5b646dd8f4a1b743d147a98f5258fa854c859033a0e02853d40f2145429633a90808387070c09350a3a0922db43dd906490db04243e8886ca13f042422993cd0ad24b9a84ec4a90a19426e9f281aca1332184acf5097880a0c0a844c86129e9421e3ee88bea10b1ee4a325083882e250a840c785115141de2548576a09709a482541318fd604c2096c0770181049e0968126850710fc127412f825e56ea095c22b068e4f72092c12b024906661418199070141be99f9289071e4d72818c10d087e40c2836c6af27c9067e04282ac831b06340cf803290af11341a2877f28be513c43c8857114e51c43e887d717320eb41d78675134252dc01881d8a0d73f742ff506983ba095a508ca1101024f32833c7852bfd1f6e33087daa0cb0cac19b8f54a0c710241ff837c824b0494019506184ae4f9c0ee5055869220d2828c37d06fe0164144504f96f62dfc3864c6b98d631bc386413188a204c4a0d504d90ee5172825c3470065215e42b88a09f934fbc7e4840ea0930cac1988ed6a08f0154aff504581020aba81fc47308ea142a81dc2db0e1940e602b8498a06f00a40ee4e8f86563a3a81ac07b05511fa63f4870c99631abc658503390f253d2818c6bb049d40be225840ea05b06f435d824c84ff09fc16844ad895a15da43ec87310fa1c323e9c7d30fb21c323edc4a90c691f563ea87db0e1903f602980fca0570114b4b47e1808a1f82087c507021d40a6033963699871cfc661502780ce5ff2811c4c72ffd4086024957ca03b01bcaca4f9389823e4a80dc73d2c5d406615b963a9f9713347e549d38976274a076c0672969006600c80ec98eb1cc463a4463888a118a5d0c6b717410a8e7f282a281571c840554fed86563fb280bc03b221d405603495eea0271094bb6424b8d76092a808c0392fe1403e09c91f8a01b106cb7b500b884e5c6a2aec4dd0ab940260229698874301ccaa443438082564216ac0472b7105ae0b583a0844b01b4aa24163844a058a130c2610685097e12f82d4a007079ca9a4cdb883a336a5b6c42b16d92ade3528ab68e9301f43a450018092591a7ffc0752d853fde04398069feb134caa64d95808e36527f9c2032eb93fbe03c94de9fcf10b4b6f4f4580b63d12416c0872cd11f2e3f98743061e1e2c3e5436d8e5e20b21a7c36d069d194e39886529fcb11d4ab64fdd80ba54b27edc2c32da53a2e28092a29c470224ab34d9780ba53a2684c44728d6575445e4cdd8d32160c3644cdb8d425ea265dc6a108b624fcbd4424184825e840814cb1a78a09040669416834306841214ca38536538a642c87310fa1ed263ac4910d665e524a1c6a1128531c643c83ae98031adc34d86c68fbf1f7c0844be78d4a165c3684bb7a8d20932292c0cb007e14925d9c6bb036a09325d2c12127992e8631d93e0973f1124b6d4b9988a622f25cbc5390d912db642988ae96b31094222976c96af1f740844b39863a0c840669708960b109cb7a837c95db1f9c43a88b8956f14642cb855a949321dc4514a3590ee22e2517c08129a128ae35285970dad286e02d94e72e5d285e359824093f71f14a3249c78fc61c324bbc5992bb9250e06c8234919311443ef88ba918321d4aae486d88a6042445e87d72ab921a61978fac905b015417c828c87e3146434985410ae90e76395980c87370e741f8839a901700ec38b95068fc3174c1b08186846f014c11b955710d90d3e0b3834e8f87019cae6474989de568a348d4052856502a329c05b10d1165603d82bd142d0eaeb0184f50e4e525410f92a287530124391848285471c9c2739639011255e4a97821f8d561464a1e410f8ea60af493485b10f0d03be03c816504020772055c36104e502a63968fda814f021c31197f8814b))) (q (ReplayFast.packedGroup 6 0x50436450398aa240e21a4c42705fa2c141bf8285069143a68748eb30c763ad2874c6470c823af216dc70d05b643a28c9d1752d2e464a346c68d0d1217f2b5fc41d04655ade20183fb06f90d261a487d2805300a400d8102ad6705a40d242fd84c60bf2b51c6b511695a8633a85128323170c0c8502f845240ba65dc41d197506360c693c4ad3f0354b4cc41704690bf613382fcad2f12ec8bf56938d321a5c7d7568f8d321a5c7a4554d88ea1d6caa684b2ad0701a44e9567d8f32022ab3cc3271bb559dea16849128c21cc41c055dbabb6340213ec27d00b60e02b3ad6751b16190c7db56758c9218ec6c656698d361a6434b8e10acbb2c8c1988b328aab1ac42aa56558852412c1bf837d04c60632b29c1af2c3927ee131826505990f761ee819d13f558de1319636ac9303646d25647ac8e28cc1928a2cac8f0cc41958b54ac8b40b460956419c62336c6d5434781e200ca0c8c347032158ee2c28fa4ac7326942eb563784ca0b1ab19c91519b558be3968490a0731cb481c488391060d32b16d61100bd445609d813f222958a603e804f0181589e48f824cac3b1ae4bc7824cac1f036c06b8daeab9b1adc363409d80e2027264fcc9f2b99581e25986fd0b91576e66f83251999572e79e902d1e51285e50b95caab9b38c471f83271941572e74495db1cf1285eae695ca81eb03d450b4c9f993e38ac1958c9c993f0c941988c9eabff1ae421c95f58d9257c648f824eabdf050c48355e3a65e0c349b055db864e32d2aeac6b908725e42659c3bd1965572eae58caeab9b0cc41958e748c231adc3085037804240daae5c32519593f9e3578fe6ab7756ec217957d15da230438688bd1d1e211420195c58d0e20d2addc7af08cd527ea0c9469aaa240b2a24c51901ee166ca24511388a6444a752c6ad293d389e5768e270f5a119a5d2c44b17493a6e09095ac9c4f4784a6883fb117932fe110818328d2506240ed4cd1d36533465f8445088e399c45e83232026218440e8e271d4a4f747614cbf8ee232faadcd7852e665d2aadac72b0f8d11162228ba4ab4f073c15283b0903b3a6c6ac83bb1d491dc63b8940f103a565e2119596aa0310f4a8053f9a7f21db2481c03d1205565604c8929290d56062119766973f0f4c14d95d3173d441eac09106ab233a9474d83b91d5d47ce229822708624fbc8f9558788a642ec19181dca31b1ffc8c655818052008c0995493a7ca524a1dac269005e00940ec83b4aafb1f04ab6c84f115d55ae45e83fb1161444e11493ef222555a6058828105994f7619f843d27b951fe35685f883430714a3f40f98d5e10b407c81a09c3305e470c556782f648d2aafc4252df1557619f932caaaf1094a76436588260d92aa6c8712a99553e43885c50c5d553643d87b48393049c0e48032aa8305f4bc355019246254c85bc33f077642da9e4c5052b114c5698a8574a37f0eec1b25065aee25e840d44397867e10d49f1896b072d1dc6a0787709d1f10bc8df4bada7924f8a4fdc66d0d991ea6217840e8ee31dc4aa08e8e8ee31ea4217877090530f4c1d6481da0ca54023bcc20904ad1dc6aa087711c060cac6f14771aa9a2ec45d689fb0f5241943dd88af0fba53d4233881d10521de43b8554d865627eaa40c3e90f020b3a4fdd54103323cfc7b5841b13f63ecc4a18913278e5534731950120625202aa6d5411e7e0cbc5ab8fc0a65b106c9969418aa03540479f55498056009409949fb93f61ea287dc45304524fbc87d88b2a9d321dca745545aaa24032aa0c4472e3a1ea2a92c3bb073143ee3d790faa7eb4fd48064887910e54921a6c34d075954fe27780beaa5b54b40a38149223154d6ac382c6aa5b473c0a19190aa4710bc4fd551588fa177a70cc17d1c31541e1df890b201954161318265059154061978fc0a9db1ab4ba6532d83064cb2a74c6592a451ea6a0787a8a9c71ee445654df90a243f2a6ac66f04315346a5a88c0a98f131c3a59500a96b1ac4a5a544d8592513416753e190a24f82a61c66f042d1ea6a5b87a8a9834214a5cc3fb210d52de2129596a96b1efca32c84f11594786358946511621eb43df91e088831104b9c54a7876e031a878c6b10f721464878431790a20c5aa4fc8511159526e2128462a90719bc2fc4ca399462e7aa40d77d1f79328e2048ca2a21b443448b547f8696328a18bc66f1151033e18b80cea8d3244c48b895f129a5d7aa26c04f2f0150e61a5840e908f1ca414545c1869a211c2e0543190fe074cac08b6b21c5509e0e9952490ab2154454541988361a7c0c18232a81b24544b493e3886a116a816c43d20594f8633788a2a7bb06f435d83992e520932996d3f506c94c7e015801d02010666a078198908705ec88e483d88565d5a36fc8430dbe20f298ac579095216e2987c85320154c2600b81a4a5470dfc02c837ca52b008400b8102a4db414445751fb8856217c35688b4a3f324744da50b38cea14523f4c4a921650b76bb4831e81a70b74069431d84ce099418e47e58fca1fa24bbc6b121590b8635887b912ed033e06782e0a3e71ad4113974b21f61e3408451138d6251943d690faa21f248c886c90d03f5442e6218c470065442639f8764a093021c0ee502f868a40ba3d4d0490f523cfa873c1712ee1428e35d863f21cd41461be872f20a11ea619583271df9066685187a90332) (q (ReplayFast.packedGroup 6 0x12542a88e7b1116321417180f729e649a4a3e80c526764e7c9cd807903c61c641ad928104de0e3ca214c85896a0014b2c83d72af2222c4488c8529e6031409695772c1653e2642c3d7092a39ec44980eb018e4b7c439c3d7092a55e435584731116224403e9603018621fc87e819b20d62cbc59983b916551f5685583ab2645001600287d5097e596497347d591224bb2002c8910e9e0f5c25a8787092a00148e9915522da11cc3f687d5268e01d443988130f7a4eec7ed87b105da4caa439c4b507ae575c24a47d584ca01ec86191f110e632143ea881ea2db1fb44ce810f102e4ed49a393bb05e201d43d85155826a04b409c920c800b12d425f9155000945a635594932c7e101445f515587ae12543a7878700f251f42d892e6800b39ec449874f22aa4a240f7860b000a0e1c861906e800b222c44983d722b24a249d68e7b00e643e41e0895b12b250ac9e888ff138a070499f80052c021f3c94e515986a20a2c9ae515587ae12543a785990f0d3ae601b95ae9d6f00ec04b4eb380ce025a74ac74b297939ee44992c2960b14b402197d713e91c3e9bb84b927250f5e1eb8e7b0e4e1c94394889311161c3c58292cd09724d5c990917927312c1638783d71cf61c9c394889311162c14bb392d309724d648bc939e960b201c75c470f8e1e202643b96028fe34d4c9c5931b24fe4ce40f7838f06b60f023bec83f0dce58521ebc70f1d7245bc3be87270e4a1ca43bd8893111622443f883d71d6e24b44ae8b05101220449da4b05960a45542b288070fe64eea1ebc3d711221c9475c915927290f5e448874f1116224c3bd87290e4a1c9c3be916f1d7239ec38787f122d2249c9e8892b11de24b44ae84b7160a3a548b683d71d6545b640393629d2b201c9de43d7896e0d6c02482ef100e4ea41eb80c503c65b3c1e28387065a430c7ff934687af05440a791d307ae4832582d327276a4d7c9d993a306b6116474a83c5160a078c73c80c505da05448e851699122222c44987290e4a1c9c75c87f11d6f3adc993935f2766456e02487ce9d6f2014759c8072655201617782108e1f3ae4393872511223acc38787f1a702201c9bd470f9122224c3bd87250e4e3ae473d8eb31d6e1df4394870f1116456c3f8919922d2133c402919aa2d3462494e965b06b612f43e7938d124e24b43a093d114064a0c41d81eb0dce5b3cb0a83872b0a4cf28add327232a4ecc01d84bd272a1d0494581eb2d9e0e1c1c7958526811fc64488eb91d661fc4403919a8fe32244449877b0e4a1c9c75c8e7b1d663adc3be8729111612f43f89159900e4e5a3f8c03d097a1d042b296cb22b21fc4bc093bd2d9e0e1c75d5159a51a4edc0f596cf070e0e3cac293429d6f4d7c9a6936322d21fc440284bd26c24d6c2b293549d6739ec75c877d0e4e1c94394877b0e1e224c4458eb31d6e456426584b9231e456c8bc916ca2b74a748ad915ca31f46948c791830fe215948d051798092173c8b5c35b2ed21f3a8acc88b11261c3c3bd87290e4e1df475c8e7b0e4a3acc75b880722f53ade26c84c709a645648b58eb726964d4c3f893490aca4d4275bc1f71d6d45ae9c5936d26ea1fc42b29386a2b34a7498d93110fe2159498c4eb780760d6c13996cf124e24b41c393d1140620ec37392c50e82561475b9615100e49fa75bd33926621fc42b293369d673acc26384d326d64d3c98b93830e8207dc01d927d2d9e0e1c1c7958526693ace8b5919d22b245e42e7835b00921b7c758d4bb04e539ee8b7877d0ef63aa475c877d0e4e1c943bd888b11223a94abe94b5115a3acc73d8eb10d4e1e6c75b88c3277d48f631d8c009d731df439387250eee1dec44588911d713aee9cb87412b0a4a441c793469d735d2c5b68ea52afa22bca5a88ad0d4e3ae46e08e9d1d823a0c75d8ec70c8e060c06f847d247a08dc8e3516f8e4a222cbae516da2de459c8b591630fe215948b6515ba2a61fc42b2915aa2c7458c25c9164ad974c9c99587f12651455640393a8a2a7454c25c9154a77f5db49df5577ad9655dabcac97b09094d7694e93ad06b64d72bc8ce2310fe56129fbc5cf27ed4c260119308ade71084b79578faf1e07dc2699352af1f45ec8b784b903de461c3a09136af0312f40f593970e824a42bb6d3b50b9e4e12bb4d4bb0dbd5d9e99184b926355d7621288aeaeaf06cc21e961ca7971a8c32a93caae9b4034aa88bb28b3b1674369570b868a0f1cb8554d19d4a2e643d694d0ae73109484257338f723a92b94c7ad2c7d1efe3df885b11695c9e04097c4a14b0fa485248578792215a811c03b204500661138018aafb10bcabe41a187a20682055c0450155118e21084628253106cbd140d38252034a206c40d01161e642008300acb700ec94e493380ea24ca123c223048d2ce6024965a863b0c7459c41b980d606e2751c1af1d45045603f8114abd71ce4af5551988d654626c5cd8b1f4e19246c34d8b8c9a191c6c556d390fe18ba9d3c6232da546669d3937f099e4662abdc41d046932e60e9957a8693067442c8cb9069141ae0ce885920d642a265cc47719715c76b7b8c310c7630b2b84c6750cca12ca854c3e121515bde320864718a15bd666d8ee8adbf1cc424c56db88722ecaa48c43929210a0e0868282ada7021c25956cb8042005c07f56c3ac4e1b22b4bc6b9122624549e389cd049e) (ReplayFast.packedGroup 6 0xdce1eb888b0e9e55e424a83730a8214eca7390fd288a00942b29168801f59640028781096a39ec1eb889311162244007868d00a20b0c4ce8e8b2af20bfc29085cb0e1e475c8e591c123aa470c1ad87210e960bbc1378927125624b49e889e914063ffc112883f23521bb40a787a1018e3fb41978cc88fc348340f791de8e1f1a3400282c30e1e0104955470f87ae12d434680512af2222c73d870f2602172c8b5470f800a0b0c955468da2a2224497684c725bd115e906839f8ad24eea12fc6e7107d044e11297ef11de24da007d659096a0af4a2c870f0226003c02d9579092a0dcc2e5852104be45440fb92ec84bf097c01d87cf125624bc47788e7073e131c03491d30286024a1cfc03b2396050c1768341a912024a12fc35b0e4244648cf827105da0104495892d2d9e27a44778a03070e5fbc41f911b0dda5aec3d087f32345003e3de887304be0d048969119007e02acb67892d001e55c21a0c03b0d1a1f3a12fd19b272e49248e980691a91003e21a892d140623f44938721051e21843468ff91ffa44b488c84570ba61f84176883f001e057c1a086ed226e0e7ca678951060e097c467468d925e239c49688fd204649048e587e10286002c8154113a77a4694263939e800b12d41eb888b0e9e22443c38005003e005c00e811300b601445989791055a0abc3ea887d1032205c16f963f0f2e1a34a2d4b31912239ec002811300b601443de888b112601741c08057006a005c1eb874f096a1e1c5988819102e0bfc642870f195e46948cf835b05de39da657ccaf098e01a49de924923a635260a1902a995f4cec8e595ef273932161eb874f0f0e205c4488e7b0f7a224c3a0856704320c7c2d38d491a960c9c6394b318f7a0e0425a87d509361d04259821910fe35346a7935d1d7613648d2835b22b91f563ea8b31272e130c9d44b31898e13649c947d5a336464425f91868f7b1ef48cd81f522591ef60fb81f124911c3e8ae932b098e4c8a089c005096a39ec449888b1122044c404804d009e117cb01979110fe12d422f8741070217fc38787d516621ef498d4b31896a132c9de924926563aec1ad85d51eb51f569ae906f1d25117e387939326de132c9cb4113800a0f5c3a784b50f0e39ec449888b11222064089804d0096013c2ff838105fe117cbc887d488bf0014089804b07ae1d3c25a87871032013c17f888b112601341c088910bfe007400f8e7b08be1f5629287d510e70d641ad924a8fab3a6473b82ef277d1ef62ff9381271648fc1ad85d31d31117e1eb874f0f0e205c40c88932c06159c438831f0b4e157c3868797080a0ffc22f8a1682270f5c3a784b50f0e205c40c87ed1cf622441a48112800b0f5c3a784b50f0e224400287bd101220641eb874f096a1e1c44880050f7a202440b888b1cf61f543f6811390e627ac2b389a12f221d04031811313f3134c01e934720524a42089d38527124ce43c5811293d74dbc269939693434834269920290e70f5c3a78787102e1fb48c3919f23461d042b3878b226e446c03581132f224582089c30f0e8a0a544fc8112901320248bd919b09964642404c80909b2134c9bb4809a702133c9d447bd91221d3c44583d71cf600143ea84b50f0e12543de919b272e0a8c3a09347252207ac43988090af60e3c0f58067103e15bc906830b20520a4401d893926562574a9d884690e7150c2a888132752474c9dd8145006e241a3dec4b507ae1254448874f111639ec00287d50f0e1ef426c81f71012150c2a88813272654b48e793ab054600dc483933e90130f5c24a874f0f0e39ec449888b0b321d3c3c3939322b2207c3a082a30ade4a24837933f0782481c0328959061649aa3ded187054645843a0913700e20f5cabc84950d561d3c3c387ed1012150cab288130f7a4464a9691a32eca1ec4176915c9013458473d8741226e0e3c03883d70e9e1e1c3f6919f101215bc40b911b232257741858141052224dc4a3833905c60bbc823915c9013458440f91a32cc2159c2d8830d2232446c18f8139195d1f5625a87870fda0d242399579092a172c29087d5097e131c8d291912cb20dcc40b9119233e468c17887190f161e844f589ef14062354b0f915d04c6211c1448351084e20fc180882520751f568cd84c30b324ea21a4c349233612f49c043498972131c8bd4005912200141a492ed0f6b12e4969470f8e1e4e0425b93a88e1f126c25f870e8a4b5d9c9954349800a224429292df0e920d22292c00507ae1d3c25a878711162244404936f272e4e7c8e5871f0996173c021870f1032205c9cd939d13ea14b4bca89ec86934bb496984cb25cd00161eb874f096a1e1c73d88932af212543558005069214942d887d50f6a01f4aee954d0056031c43947d58f7a51223dac88b273e0f5c3a78787092a14942d8957908e639ec7ed87d506b61c848e580410d56172c3e7892d140620fc4128b312152030c01289a10f6a146c2ad4b31965639dc3da82f3273514961eb95791cf6222ca79926928fa0314096933b240a4e7c8e5806100f2078c940838f0a4a3f6c59845259cf60e3c12e91cb07ae222c0f1939f0a4a0a2c598c7d500825b3a292c1e30b960d44213819d2e164904598815f0a490d2600284b507ae1254abc874f0f0e224cb2c8551190a1f547ed884701ee207c062812d0691321625a800507ae)))) (q (q (ReplayFast.packedGroup 6 0x4fc26d8096a08f0194823506b80d200eca5650598e2e1d9a823c03b03d60262514c5d51b2a0d74a0347e18a5628a2306c71b0fc1182630492550c1a4b72304c60b0c12498a2e9c5d3244a173c91845d38ba61744967503d8e3a1a3a81dc66f0bfd3f76a1680f71fb9407e428908a9ffb1a8c3694ffb8e2e406a076c74b098605240764ff98092120a368c6a70da13f9602e8fe52d191bc664286f090131cfc0a4880f10113d7e10980c29eb705042c84ebb80f25faa74cc30d0f853a4ea9393f328f139ee03795be8fc3010c3f048d183de23426a6c3870c0a03ba66cc9db291a33626a4d4010d89336639e9014995f01a401c81f1013125d64ba8d94990b0164b254b318e9a5ab24fcc8190f0d27ae4f295b293735614be08e22934301940f587d492b359ec04d49518292164243dd58f013121ce1bc836c90e30164b36483f93ba1daa418c9872b7d20263b395ab1d651fce4018cc28fe300dc0a280968fc314b424047d589aa59ca3ded52b0c051df638897f68e9f1c4c3b2471990f618ba387c4f30c460824a8746e78e32173c294847e8dc71d2c11293d304211b4621288b08d1f0bbca43468d8d1a12ec26291c68d1b471426891c8814b01b418580a48c4f01ec02782b501810f660d283d90355180e38a84bb29d514962e7871f107d029639f80a4892f388c2af943c88bf05ec886910288af10ac353974086e7111c45e4349836651bc1dd910e85231464a1b4275808a1c8413a418583ce057c023818484fb0bbcaca403591a2182c373864f107e27fc4dc400f80f201343014005800a00d400782bd2565003e00784b51cf6224c448827d2f1e4e04bc0919a84fb2244007827d069227ac8c3427d800a222c73d84b50f02003c01a88910692202413e856722a212d401e84d313424ef49a396cd28b22384995942b0f9d09f69c5933922f64dbca2c85672636480c01d96cd00bf24a43e74035801e4b4c448888b1cf600140078893006a017c25a84b904fa1d0496f427d9122222c73d8005001e224c01a805f09a60a4413e82c322a10a46448888b1cf600143c0800f112600d402f84b909a60a3c9cf93ad252646942b3838f00e207bcb01920f0aca21fc185831f05223cd46b48939016a257466c8337078509f6448888b1cf600140078893006a017c25c85cf04fa1494940835b092d09f6448888b1cf600140078893006a017c2e7871f09a609f4024835b0f9e125c493892d25124f445018567107e477c373822484fb22444458e7b000a1e040078893006a017c147927321564a748ae838f03de159cb0191ff0aca21fc313830b0abe0c7c79786931ad2087c35180b52629017e14784b527024ef49d4805f0692466c9cb87410ace27e44d0405f85864cac02487cf124e4f4402f8741272e1d2c03a82252a52115a02fc7cf124e4f4494889c5071e01c49cb96cf0522159c18587e0806b12d42bd880908be0b0c15e96030e82181401a805f27024ef4995929100920e3c03887cf124e4f44a94829127760c2c2b7920c80bf132c9c5931b0fe249fc4ac838f00e207bc47f95592d9d00d699c84cb268d003e0028781096a39ec449888b1122003c01a868f00be4ef49a382bd28b21f548cd932b0e820dcc15181eb0292019402d902b2491017e34784b5097e1364346805f0da21d041b981ef04f91b4616182b722c11a363ea82bd267509f613e82bd217a0eaa13ec4d9096a45848ae8e2305460d6c13e805b0d1a44b410c93cb29951a3e25a93a9275a4cfc15e94590faa4644b2d929d0e820a8c0fb87cf06e6015c49780652a5a5a2201ac00f006a4b9a24bc1ef0a3500d644892ed006a12fc96f4035801e0014445889100be00d424b90f921fe42ac26c82c31ff5125e448888b001e017c01a84b50e820dcc73d83ab0d1e466c99581eb2cce172c28d835d092e4922347c8911116003c02f8035096a1d041b98e7b03de1a3c26c929d2cce172c28d835d092e4912347c3ab1122222c007805f006a12d43a083731cf64574b3385cb0a360d7489684978bce125a28dc38f0782256428d93d10dc5017e9de93ad222213641d591a4806b39ec448800f096a1d041b9838f07ae0d6c390805f08020eac01a95790b96146c1e081ef218d146e4ad895913fe4f443be4373a5124a4483984d9075644da02fc74f1116224c1eb84b5000a09ac73d805f0a360e3c1b9451b88e609f41c0837d2af212542f3840b10621aac386851b0d250dce73d84b507ae22441b99603006a53b4abc468d8f7a08646c085891afd0dce73d835b001e11cc0028781096a0f5c445874f112221c443f86270e1a3d841b983ab006a55e424a86f10a36539a01ac03500b61ef4b6743738d1643e436885891ebd017e135874104d2009400e84b32af2125443f821f08024444839837d06b60e3c5dc400f8d1a003c2b384b50e8259640028e7b1126222c448837320e640f434782a3217a1c3c7fd807d00bd1c3e01b90288d1f43fc83981ef22221a2c347827d00b6014410c90590bfa5fca1b9c4b5001e159c3a78373002e159425986270abe1a4c1f886ad28b51a360078567096a1d04b2c80050f0239ec445889123a6475c80f91b323520eac0f7806b22321a348e194590546470402d813d205646c2346d6591122474c73d84b5001e1d048d981ef203e222c8eb838f06e600d402e96cf2381) (q (ReplayFast.packedGroup 6 0xe7c23a89ef078b134496c439f88e612e426292ca8643001419084750972132c96a432188ea11cc00292c7097e4b12002c47325921a34594868d064214942398443164a0b0c15e82c5000a4d34997935f261a201459b8075124e48049e8952912b500161908525164a0b1416184430d1a0f1400293272656201c22c839f102e5674994439f818e308a002c68d078a01d42218473000a4e049da8805166e249c90693d12a520e7a002c3210a4a2c9416282c30886116400282ef100e1e0461196f31709001622c868d078a01d40028525164a110c25a8027003e11cc9bd888b25ee53141c88935127250ac4ae96d5078647440f18558878b14941908b25057a110c9a09347100e116416280c70f02308a002c3210a4a2c9416282bd0586110c239800526664cbc9839341268a4d1c38d835b13ce201c496868f14061bb441d40058642149459282c5057a110c34680750e960f1449a8225000a2cfa1e2c2c5058611cca1589e726560f143cf49e7a2ba279c39082ef100a09bc1ad934c8f3f4c9c986880708b25d7461143c5a85611cc3f68817078a1e7cace93268f3f50ac8ae879f13cf4dec8ad935e8f3f50ac8ae872113ce0bbc3c5879e878b4df4994880527610016346874b0642089403a95290a4a2c941628781000a0f14900895b8ad24d821e2c68d0e960c8411280752a52149459282c50586110c25a8027003e11cc22c89c516a202fc1e291f50ad24ca21e2c1e322ae0f144ad942b22ba1c843e7826f00920bbc9bd515da6fe20149d9515786b20d6c9238201251d2d460a780c72412201c6114b3faa520a5459f94c52bc615a49004b3fa77215a49054b3785de1b8a2acc151017d151e23e8c108887110c2a3879901164f92221c68d08e62cdc22188190ab12cde25a8b2510322cda221c68d06421494239844325924a7c25d82c325d1110e34684730886149438286f70f8e053c19082e30d1a11cc97492c923ca0af437192ae966f5c3c2dc477d8e721df2190c4b50dfe1bdc00f832105160a2459287a30f0d2c9623992c90d1a12ec974468d88ea4b5a190c47525ae007c0138525096a030437f86f708ee11cc190868d0f0e27e440987bb164a2cdc1768b3f029615d259fd1cd096e471a59bc47508e657a494e468d88e61566974844389764b22190c0270a4a12d423983210886568c17f8b2508ea11cc2ac84bb0d1a0bc49bd4559a64a0bbc9d74321864212d437f86f70f0e2cc42ac8b29896e4b822acc01f004e12d429280c108e64c4c9bd937105de2c942ac8b3f0afa5c8c5a5444388864dc425d93a08887130425b93788643149425a86ff0dee11cc8ab878716a20c848ae87fd29b90c8600f80270186030437f95a3029e0bfc592833306522cdc5948443063e0c8415783ff0799455e8ab881ea2bb4e9425b937ca2af007c0138525096a169c0604ff197ca230c5ff4c41836606dc58b4525a2d61494263916c9527555c54949ef88ea11cc962468f8e361a3a292c5250fda3fc437b801f08e645748ba8c411032205c3c08b6d232a465c145871b0f16455c347c04905de1e7c4f788d50d1d457681f84752e1e11e48bf915f22ba222c317515f88ea11cc8b784b9098a45da8aed70f207e45fc2928ff108ea11cc23c88190f022db4bae862f22ba224c8b195910c8e2d0281fc85119713fc681f8ff0988311d42399192974700c40138b991cce0782292d16b0a4a45e4b878475097213448c0888b10a245f48bf4525ae1e1494302916b197245fa292d1790a4a2e8c65c80b318a211f462091538d624f9265cc47308f251fa292d70f08e611e4292947f22fd149623a91790972460c239847928fe1bdc37f84b508ea45e425c84d123021e1c2e7970f18ba315c3268a9307d232e48b28bef0a4a031c608452588ea12e4268918108e6230c1dc8005230a209c1c8852522be0adc8a9517fadee318c31e8c56a2fb11d423c862ea2f702cc60b517988e644fa8b7d17109a246028b6c47308ea134c962516b88ea11cc96492d7097a45127f8c47508e63fc48ba917f096e46227f8c47508e63fc426184cf26cd3fc623a847326e212f49c64ba388ea11cc5d18ff08a2311d4239877f0cea02dc28851698d7210f4b6151618efe142a8aec47508f25b4a87ed26f2581439622793cc88d302d45a5401188ea4b7c87e84b50dfe1bdc2348027003e12f425c92e725da45440028897113a4c0c98092c30e3e209c8728b3113f20304061951325fa4be40a781e324ca47ac03583930c1e0042872d2c305860af495592b321ca0124aa593d30f9d43e60bd922aa07f40fc23a847321f1437e26a90dea1f343e48b884bf22e543e626584b922f940fe26990f895e72e3c579902d06462eaa2cfc77f0b3e40fa059c47508f202ca8acc0b70a1944662d09118a2ab0364b71513788ea11cc3c280bb0a211e0e23a84730f0544b64cb852ea23311d423b9118a237245c4d385d8a23304842b9511194ba06645ec41b1a222314463486490b1e06c454b51118c76190c62e8a930b1e06c605b81b0a1ff1f742b850fd88e64b4a87cc47508e613642639364a18f1754242427d8e3a09f285ec0470e464fe424250ab853213348fe4eb18de61bec3e345258e42012475885249b7f05f40bc8dbea15342a42c188c31d5542a65a68b512b75422e03d89d8a0e704dc049506f80c6) (ReplayFast.packedGroup 6 0x2f14733949f17d11de62bc8c6918ba2c845748bdf293e399c5ff45718cde2b5c2dc8639016611d423b859b0ae215cc3f5810b0ef21adc36289cb139a4f1c48a8a4716262a9ca0c897715ed291e816824f087e2dfa3bccb1717561ae421f95f10d8916e633a866f0c7202cc2bc86bd148e1de42cf85b90d662b5c5779153162e314456d868b0d721b144e68915283242b45e94aef8d6e18e457786c495af1a6c34b8ad695df272c4e693c7122a2bbc8168bb11cce28ea577caef144d167e23a802708ee00b42cf4aef8d662a9cbcd952315dd2ec64e593c7176240c47338afc97632ec443c940f171d2ec6acf8b7f9cce2e3a3bcc6752b5a04242b48bb10af2291c229877916fe02cc61886b70cde30b419086950c72095c0d78b9910c235245d04a47948e298c2c58c3a948f163c2c48a4696ff11d42398b7f231612ec5ecc4c922e52ec64488b98970b0f544ad4b7f88ea11cc9b290df271d07fe881817b03fd1a3e018801f08e611e435688510d1d02ce33280b293a3265c4e8491f8c86247cb6d4579aeea11d40138477005a15e229cc53908b52d2eb1989cc8e13037c8de45798fba15e43848b5702652cfe32486c527fe440a59bc45306451c262d38708965310fc5c74ae182fa0d22568c6c527fe04a248fc91f0d891ace11386b327c92a7621f974c93cf06dc22f49ab82f207ea384c47508ee43fa2edc69b0d322b42288d4ed20c911a607a9717166d0e7e3dd974a86031ee4ba5420b84162ca401683010d6a10c4ba58365a10a176a180c30104170d944d58ae1003e00c4016802716521444885839f08e611e41b38b7f020e037c5a58469186a082c356868fa8ea068c300420b841600c400f847318ae069423e91ae86cf10bc3dd88ae86cb26ac570868f183a082c20b801f006200b40138b290a22442c3508233122e269c1cf8a9d106e0d9c1b286ad18ae2d2c2348c350c9654521b3c68f183a0e7c54e83b710a62cfc4f343658d1e307459487050dfe1bdc384836517620c94827842f2dfd0d964d58ae104161a3c60e8417003e00c401680271652144488586a1046620dc48b894d10a62f641b3836504d60cfc5a58bf90f020a6c1e982c893575dc4857839f003e10c40188525a9da06a2288c5b10d6214921cfcb290062009c00f802d0a222f6488890af08561e8ca3a8ae1210a2dfc62b868f0d3e442c60e8cdb13560e7a288c511000a30d45a88b4a94bb5d2c2edc7bb048114461a88b290dee007c28884312e9642143dd828d0bb65d0c5a545db88621ad401682408a2314444288c570cca318c2de8639106e0d441058ae1167e2e142aad4191356176a288c51118ae19bc65c4511af0a2b8420d820b06a22cfc5c28233122e269c3478c1d06020e7e594820b08ee11cc2888c35073e18e43328c630b7a176423e8c470f7216c42aa43018d1e307459487050dfe1bdc00f8709005a297419583311762413c16b9523085e1eec080830086130c244af4ba388fa4b1a5c2c47308f21a8434f8c4718ae19bca0a4b518cea44da59fc031003e11cc23c81ab03462144356948296531a3c60e8c6f065a503c5d849e7877a0efc5fc8bd9068a27ba3c1c7bb2ed51a3e06383e51695082e1058a9d02e21a3c5ec817913cd1a3e594820b02e21e0c3474b378f8e5d2a594d0e715c12c9644d9784839b114c0e649ef90a62766215837e92b70d142268c708f0711cc23c885f0d5a1802234c5b50f05082e4f7846912b619d461a8665041605c423a8473042a2764962913f09924b2c4488ba293b3256c33a8c350cde315c0b885d513b25dc442997e08417082c4ad49d988ea11cc8a689d925b5082e594835104161bdc00f84730cca19d4337889b07d2318c61a8c57164a0a2c2ea836125312ca61f08bd8964b11d42399261259e4b6c25d860f25e2224497f49ef92b619bc62b81712222060c4f3d77115c1276625e92ce92b7001461a8171207e315cbb88ae103062f641f09111127302dc10e4893844e1ad49f2488b8efe208a008c47525be004425d92f48f6b0f7c13b83808f3f336c376d3ff0d951a3e62b817b15391a3697692d30ba248d22dbc475004e11dc016857b0b3f503ca4c41b1800a167c23a84730d8e1b242bd850d2e3a11d4239857b22c206c22cfcc312e3a57322acc695088630742ac8c230d621ab46058c110b06167c8bd8e670d6e16f45f286c513964f1c4d6902d1606114c5cc8861216a18522cfc443183a1ab4608863b22f51566002859f1809149623b84732ef1110e002844317ce309cb9f8443000a2b2cab08a47003e00b429080d9020240142ac44438d4e16721e2c2c305150c8623b847904521a4a002c473000a110c25c84c525960c841e285248ab31a9c9f245478c82193454b4525ae1e0e7c292800488870c841cf80050886151c2cb85258a4a30722a3c44313de0e7c605903f0a8d110e2218321078b0f140634443888627ba292c647207e3042221c00509a2110a1e2c525058a16da1cfc00508ea11cc19083c5073e16dc2ac868d0972116495b468d88b24ad22dbc4b50a4a009c4ec801f2c0a030400286ff0dee11d423987871132224c2db85ff0c6a45fa221c47525b10f16002852508ea110c162868d09720f12346c47508e64b2c26292c48887110c2acc00508ea11cc3da92de8887001423a8459256e11cc25c92b4873f))) (q (ReplayFast.packedGroup 6 0x1c5c01d8a1f2b86288c04c83bb29fe5a9a511c7172a6d287e39f87172b9d04b60a7812c9437014403e84e90966525410f849484bf1c4c12f893c93df04fca50495980b254f2128c08504a20e9ca0e474f901e05244ac473b8e761d3a1e2c04f07890926124969c932b0144249495b8076019404c495382ca08040268690927305040884893a85e51ea3f8c2f31ced1c160298b388dff0ee49f146f783ee531a376c07b057a5682359c1e71aee34e40de8d7c86870d0ca5587f08d1f019c75b429780ce0a5a31bc2b91ebd182e39e90588be3130c83545db827a0bbca8f45b982a243422abc1390b3d03ee00285970a321aa411386930aae03ec093855b82d24f9c1fd93c48aaf1aa4113855b0aae286cafd45b78872105c34d9697046908c60bd82308b3f0bb4556434781964072075c00501d60d1a2bcd251227a079491145719b7e487c918835b244515662ac85711d7e190c75e45718c9218fc76145599aaa356431d8d5688f359d423c4547800a1cbcc0640039fd2000ca5045118036540a23ccfb91f7a18fc6c743c7878e582223bc9a7132911d64308ba088e747b44e6444388260efc22d4313a5624bec18991e8869306cc8b44321883a440a0b5c16b081d09ee21294c884171c6c58241338982136c8b8410da15e4192059c6ed025100c617783ca805b05ec8d540278af65c0a008d7850be25dc2002c011000a1a9c523401f82e20354118401188860016105801108a60c8c00890bb0022114c0028031004e41a2008c0050af200c4013801f021a004473381d702660c8435c802d15462ffc5ef8c690c860d240bc889315d100b6190802d150a230c13d402d86421ae423a8477016624849e3891512ce272c0168573024611e42398be5065a2e3a23ccbc1065a2e2a239c129077611cc4498ac488e7230c20993e2864315e45908a6b15fa2bdc5818b170776104c46186b727c625a44b6891512ca04a466e8aa70d662c3213dca7f14f22a5c1dc8413175a40b20d8c69b15a10046002810d0062009c00883b707be0f240eb813314de09ec0d890af28ea2b1487b8c1102f648420d8c027000a00c40eb813304f615e40d888c318d242bca3a864315d2317420b845e8363009c002803103ae4992008c0050022100c857947521ee27ba099c47508f221dc31b401186460014018802703b2256c086801f0af21c1437b847508ee42bca3a90ad16da214c87b8ad70d621f1c1c0801104ee16842b9810b03622a8c5468583026506c60d8827b2152499213dcc4117e606d457e41b1a4ae48a40f392b882672a8c5428a6b118657fa059d46f016610e45f2410d804e1bfc0028031088e0c8c0ec8e67281e507c1b9847508e604345358b1715fa190c620955711262c4c55390f702f6485490d92172426224403a89d3243904361b98861281e399c2238323000a04cc086843d165104ce54b8a7f205a06f449188d717422a4a086c6b906e6218422383230166248c4a988d7107a043432181b50c2a2e8433d81332aae2f32099d74d216e2afc5f7822720d904365f990b717a500b62bd85a10b3600b436285470c8630c2059d46f17662fca016c6950bb6089c9f2401f800a007c35c85b70b3e00b4223946b1cce0dcc191856910c2043421f80b3143e28ec52b946f0366190c29993c70cf609ea086c02d06e62184a0784470646399c2db801f0d7200142ac8a7517562e3c9e38643036a10f44e586c50cf614ca059c5b70d72043421f824f278e272c013803103ae11d481291e323b64f9434a86c50c162a5c6208bf2805b16dc059801f000a00c4013802d14822a14733940f03ae2f940998b95036604348ed40b3800a007c35c8579006202cc55181b115d21a3c34d8417167e3172059c00511860cdc50f80310362288c34790f72ace294a00fc01f160600c400280b3036342bc2188510816715e459088c3000a29ac553868f21ee559c589401f8af22c84513858f000a29ac2238323162e1adc321801f154e1a6c568883d15ed007e00f8b252b01007e211800514d6111c1918b170c8600c401381d9003e06dcb7c8afc803f29ac018801f215e40fc57b81a9162605f490d40058ae200140598579112606c46348c3b15d21adc34d903f18ba18ecb8a8c23082e16e419086b118962b2c36289cd122a50649e1894317be05c453183e112712b2e62585852232298a2dcc579016606c46348571207e317431d889315d21a6c35b8005187611d42398b210b721b142bd91590b6d16e62bc81b12e2a308c2b8903f18ba224c57480b318d2272c4e693c7122a40b49e0941917fe06bc5c28bde83635c540d84559888e399ca078af2836315c481f8005036230b45a88b408363224c2b8903f15ae001405984730ab230c4b8e8c0515961adc46181b12702273448a941927862b6c5e2455981662d445a38571112616e45628559064242b45818bc1293e399c5f245b98c7616e256dc5d510a64ef22dcc57111864bb22b8c5710b723a6c33a866f01665c54008c5790062009c239940f1cce078456d8b090b1200447f888c31606305c6088aef18152c26018802703c211cc6348c5d1642312c5ff8aef837a11f4929401188e600449694adb987630141968b9c948f4f94203840116a622f23bcc4472ea115c633785b92ee63a6c33a80b30ae21ac485687790b1230c45848c2d1596) (q (ReplayFast.packedGroup 6 0xd5e4fd8b2a83bf077c1ab835f079e0fa42b8ccb114ed0f3e0ef835706be1be4132801d04c60b343c087852af231c42e983cf0ae24afc2ea92b48ae30764132835914ee2ae45ea8bdb1786087410a869f0b1219940d78bcf0d6e16f436289cb135a185455f8a15097a4ab21e7d2a70baa4a621afcb2b03062aa21abc1d904c6487c8219231079e29b45a48b2b15520d6c1ab835f2832488c48a83d5189a25a459793e3086a230c5a68cbf06ce2c8a1e7c26304ca488488e921f007648c41e783b72d9e0d6c166839114ee48cc448821c879f48c4131921f03b2488c1f483e507a629dc54c8a651a122a0453d835f28322a7c461940c83bf099442192210e76210c1e7826504c6487c88e92310076019c2b883b703be1f3c166892711224f44a6292328ae3210c91882630e760f3c37c8265003a488c1f283d30ae2174cabc8785059515c6421922304c6487c0ec922b112a48cc91a857106be2f6c5ea88c3177915c665c8d5911862b742b88bf49ab32b942b88bfa99732b045f08571872a117a1e7c84303b209941318b4916562d3455481290c9243e448b8571244224341db889503f648cc91a839511862cbc1e78b328e77210c0ec87ed19723424132826316922aa4324841b0ae2488491890f9076e227444a845f245a48cc39d94a52a35342613282630f020b2a65cc7ed04ca098c90f9221223a48c401d872104e62caca15878113ba44249164cb183062992569c17915a531c6131913f223a53c48a685d5179131be3398be698d30cc419b8b80989b0fa41f38b3298530cb45938b0f87d22c2605a9636958f10d421b8b8c9487099400e802504c654d4a824a3787a61e1445241d9ae0a0762421c17b02fa2ae21e5c6bb036a2e720ecd70f0cce1be400e86712af200bc33981a904c6419463181d9150e2c245218ac7244a46ac90f80d901ae0f2a0ecd70f0ce600bc33390650ce2007401280bf03b21c0432e84b30df255e40d48263108629dc5328183146d210e131884302fa28de51b9227097a489251bd1252246447c25d9129113a225c890835b2255210e51b8ab90122210a0ecd70f0cce00bc32e801d0ce606a433886a7004a098c5478bc918520764587949b181a0efcb8980bf149e0244a78889b227907666268a8f004a00bc3538245036a0764b898c29151e007401280bf149e02448974acd955e036c5664c63803a00ac07f9523263d31763c0950498af59145f04c51958250646064c4b85da29c2623c41b2a0d31061328263059a2aa261dcc3b07760ee45404c3b94ee0ef45de4c35803a00bc134826306fa0dec42c81a48b5316a436c4c3186b251ec0fa9442985b09a413382270862103a613d64706162e42538cb5d14e205e45574c23867e54923cbc87510de2174752468987724f72202c7a7117e0fec20288b30d121e5a442c885117130761dc955c982f305c899927503e2486260bcc17224e07ac91c4c1783ce07948b34c118042005c080409f8952027a5b8cb710499302e15a90c285bf0b7cb944c05886e5ba479a4bff8b3657725d6cbad083d2fe60da86432c392fa60908254975b2fa47c88bad17f20cac67e4bf9975a2fa47c880f317e70c9477a4bef888e0c8a5f4d4cd1d4d2f960d688bc94a74f3486b8a5295971adc5654881910a22043864bdf8c8630025e9d0c5003652125c2d787170a2eca318c4a90c612f3643b884516fe22e22a3c2d728360c6c9f6854705f52f162b48108978310fc5d645f98bfa41c42fc4bb7835e2ec69e393c093a327442974bada81e3cd25d5c6b52e965e143aa95b4973b10e45cad10f04992e3e35388bd035a22fa2aac69f030615525c5c1b521452e164d3892296ff1f9c3f1870c96a7133c1a14b51874640d25a3c03b0292130c7f04a598ee22962359c3590d652d06458868b117a4fbc4604b3fac1653ea43fc87f03a6438a594c04309052c9638a80672d521f52590c03d099e019cbed4b1785e20392589c0cd00a60012586c4d32cc52c265e18179158d2c16215885324d92c0e3538431278a5b64bd093cd04ae03340024755885e3a3cabe88b30f5e1c320d6c75511661e340d64afd8e9a4c7257bc06d2a512bce425839c918f018c4634aef83ca256a574c72312b652ac7fc4adbab6652ccb6649018f1a1d5c386438b80c600dc8394261a5ca47a409f914e82c305841c582611202070256bc87928a12b2e34b86c6958b114c9f340fb8b2e57cc11385190d4a19c432e867301f61a4c9e694ef04aa05b42259048957f16f435b8612955b1a942d786d6839f07140e780ea954f1ae4b1386c4954714743f1857493f31c944fc4a97829a534a549c0572072126439888b4951b130cb624005800a4f3a542c00529a10636002818c94ff0014b2a42db800a0b6a53cc005209529d60028e26839300140e44a6f800a43ba535c00523c11f9600287e48957001425547d3800a1f4a4e3c005138d070e00281c294c70014879412f800a04ba093c005024d0496002812494af00147e4486d800a21b2529c00519610c76002831c91830014460439d800a0e723d5c0050f5521f6002887c948f0014684419b800a066a520c0052f052176002885c94770014a0b4a27800a57f2074c00501d10456002811485b3001416c467d800a19f20d6c00503591c36002870c806700140194a23899e2eda50fc73f00ce) (ReplayFast.packedGroup 6 0xa3c751418d8852063216dc7d305b51c1e02096c08df310bc87d43b3889a298a075c59b043e0ecc116822b095e03ac019848f29151a2e44088bc8ae32f94a3542dfab3e1fac16f887c8a7321841b943d98a721b1a1dac26904ca0ed21cac39504cf0bf42178a7b04cd0bf621782fc84cf099c13481d70f510e562428b2286cb06f493243118992136c96f856525cd0ba60208f6f290d078613482632eb5077e038952925f6546c97741d787f606ac14b81d7161e2ccc5a684511851075ea768469004a0074017826904c6069491a97bf0ae106ae21283d9004b075c07a829704ca09a474d85d303560fec208842f085610c41918b67177a2b0434d802510f20ed2012cc1315fe088c012802f04c62f840f08c57087a0cfc0de892120be493448a88cf05d208d20d5c0f503ae0a5c74d85d303be2bfc35c801d005e09a413194ed08d24fbc2198451089a2e445f08b73158230341118265003a00bc5de81ab0836314419f8183122623648219221278e0fe4188824e83bf2bfc3458407044e100485683231cce2b04a768bbd18262f84a4f8c0c83af03d40ec8c19299a2d2207ac2970e0e1c0437c870b01ea075cb828c6a83af03d414b82651d362c7421c86b91cce2fec0eb8c65064621dc1fd94ed08d2316457281df12264f1c126946f035e2a7c8718665095230dc32392af072a4baa0efd419220a4f0c5ed8a9f02e20f8456641d7852e3a6c58e84391cce2fec0ef8025005e18140f08b4d06ca30b40eb436584ca0a5c74d8b1d037a493c1fd88b729da11a49318c5915ca0e44a4f925107be2f6a0efc8bf11720fec430887729da319462c81bd0c7621320ebcae50d3630b45728417163a099c012802f04d2098c0f08bfb205a06f4490905d249a24542078235085e0bb45c040f5852e230c1b28e9b163203d40eb842f06662dea0ebc32318be1c1c37c8b4110a6399c45e8bd517ea218434440f5963209a413183fb089a53b45fa8c5308d22b7420b869f01ea317c816949f12422f5448a8853217e08ca07ac3fb08d253b4629844d17ea0a5c00e8025005e21dc45c8a1501ea30cc25486610c6a18bc0eb8687016e42b40d581de88d30a5c38386f908d103d6a7686f9003a12d4abc8c531466310c07a86b115ba42b44588bd5147b20dc60e4a338afe2e8a50ad4ed18a62fd414b87070df20074012802f0056166ca1d85650b42442c619847d142a19943178687215a22cc4588bd50f8e20dc19f83b92e2e4cb456e4a1597ea2c64012802f1532075c0d9925286cb5c1414bca15052e28541b243d9888e424c9f7436586ca0074012802f2aae031c2238a4f07ca0f6c1f383d9017a077a50acb4306ca297c51e8c2d08a20cb45194365826a29740ec802b142a107c59f836514b230b4a5b8451165d0d9621886b506c9297652e8a15296e2e34616845116552e3650a8c2d06560cdc5c6845117692e3650a8431296e0bf4242965c85fb1eec17e4a5d942a0c0450a84310d6a04d40158a5c942b04d4a5b8a15052d2dce429837d07060f840d24a15942a2aa61328267155128565ab813518c62dcc5c682e114292e3609a8c6316e65524a5b8265236e309c8d34b7384ce098c21787bb06052d0e2238c2c967f5d2c6314b2f9656230c1958bb496572e441978c1e961324544e68cdc9287106c4a14acd84d2098cac64a7f89522cfa50aca7f15990bee2f0861e852f007401582fb142a0a5c0804af997c210ec5c841d988ae076217dc26704c6174c50a842f05f52b4e1ea94309573105c350823295531144b9243b5876a0f541d64a8f8c82300253fc0d701b22dca53dd67d05f91cee13282670e765cec50a4a4387d23172242c5d3090a0fa458495050f022852242c01d005629ec2428a4301fe0f7c017801d0346098c9559235189646f2242ca7b04ca00740178263005604d453f81a325564acc91a8a710ae2011417682ef0b9646f497c81070a96154429092e725a61c8c59090bd090a45449618973058a052c9e892f52b6647aa543c3612ed202aa53fca7b07be10ac61a4a7b803a00940158a7b07be214c53f4a7b94f65e12516c2f1150d0d7e21a8437145a0d7c5c64a8785de46d2414c26504d211344144a7b805e21448324a7785da4082536c6b928dd242e20b890b2209299635894e2945b10e421a8af886bf0994133844f06bd210e44a8b988ae3210c2b88a8e9087210c5698bc8847b1ad411e4a15942a31a4516833314bd285651e8c1f066a2d9a4fdcc3b17722f841df8a7a8e771cec5aa8b9106662ed239dc73b16ce0cb45c0473b864a0ca460f45df8d720a0a2e9c44704ce09a4212840f0d165dbc045455582f20bbc90f435f823e0c6a1abc4cd2c490a5e3e2842f05f9077e0ef883706ae0a5c1af821d0c72199444b89fb18822d0c1e7c5bd0aa90d7e1ab81d906be299456e8c411086192444b922a86bf0994131869f030650649119221223a245c4d3835f24564aec54c8a6d0c8e0b343c28a8686bf019c41b8639112e22342ef922d24661354b1a429783be0d5c41b889b11320d7c0c183b704ca098c996922d2456487c910911d067e1c5c26e829686bf07640ef883706ae226c1af8a6515ba210c324922a86bf0fa455483d507d20edc996833f165d0d5e0ec8ab917aa0d5c44d835f14ee0fa4595435783b22f541ab8897043a29dc1afc64921f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c147908f05c60bbc97b87251026564c57e8553058a599434992c125d6171431484cb12020ec43e481ab03c22c3c4fd4279a5ca01b418592fb2a521ff449b89f30f99040e0dc914f044a46ec025806d040e4b742b2815125f61d14a948935285640f410892f705c6152c08180c9167508960368723040e4b7417696d50272032c49382e927a214aca9487c28373081c96e803b044a4b4448392f30ea22a1c26984cf25d64b94a14856724c647a413c813d037246ea543c90725e6089496887230076019c10392dd0e0e46ec13c91e90ace4b940a48bb51642547c97d85210a520b8cac992f684f304f413c4907844a4b44391803b00ce081c96e84d5295220243e1c81725f50896033820725ba0894979873f0f8654a4ad992fb0ade47a23e1c03b126a4f44a158bfb2d0240f425a8295a376153c97b42258076019c10392dd09ce08943e191e90616231c47088df28564f4481e829525ee1b6c2a7961f23751f0e10392dd0ace15bc9728bb525f5089610392dd09ce1c9c3a88067044a47a42b3856f25ca4bec0a484d92a524bac49d8f45274e239c919901124c508963e192eb09b2089497247c3840e4b74273875100764e9c93190290d1f227496042798616081c96e8723120e40f410892f705c62a1c3e192f32b2609e497d92e5099e1a3a3e1c0670e7e13543e193d117f509e6046820725ba09ac14787512b26206427692fb04f21a3c16384d3177322749754a878a42152c59092e4920f019c493892f27a2239ca9488c725f6133c40bc56525c906e6024830b2daa032c0dc8926844b081c96e856723d259648dd82250dc7159497d42258e8a5882103c26b17ea081c25a8225229e00ec26184bd098e4b9496892eb2cb21c9caa391bb2466050c44e914f051e4b0416381f11662241c97d4225840e2fd43a58075102e4b4402484b709724b9497586e329fa4b041128935145b50ac3e78973912e4bfa112d529044a4bec2b491e8902f081c25a8bf500a21c9cabc85cb102e1b8c97284bf25d65474aa392ff150e48ca40bcbf50e4e081c25a80512af2172c40b92e5097e4baca4294fd2a3a551c93192c125fe48cc022815f03ce528a40bcbf51d1614843a5807504d62674b2c92f7237628b413880410226249c8f493d12a520bfe2b492fa840f2fd43a5807504d625cc8a78bd525ca1b8c283820725a22674b2c92f705fe46ec51682711996249c9e89529052a4bec19788171e09081e5fa8973229e2f5497285070dc6126c5e18bb925820b1410380c492e700ec60992e512e646ec0a19552982700ec608c1492aa525ce01d8bf52cb24b443918ceb11be249c4b988c7290e40048f482e30a422e8a5fad2f317ea4bcc3a5826b051e12d426484c1097613148a792e525a24bac3718c1100a21e54b408077124e47a49e8822498234bcc135828f23762fd425a84c9097613148a792d125d61b8c02585450f2a304494a96850d5e10b42f793c497f700ec38b88df124e276c04b9487066a1d9a5fac71729b12f96ad991e897ab2f54c1492f297b734fc80d4bd5abee47a403b8bd52376012c675814b124e25cc59c92d10a02153ca3e92f7058a1c7481e82ef25820114137923306b6588c97f4bd5a7ae4bec3f092d10a022044ac58041207a4bdc57e8813058a2caa408c811260529364078a4c8dc71d2c0a8814f237647a41768041044a044c37189350a424b44a158e8b13864bca5dccbb924661bacae892ff112e4baa5dcc74b00ea254c49a89812b86353474a47c98f922f0c03c9485018202fc97582c504022ee49604bc3a5ba2f0c16294fd25d62f3e31a86091d692f0e87e92628f930a3c03e94f3017e0b149608bc324c60ec41c78cf70f924bec2b2856f25ca05048f447c9851e1f241868bc91e564b942b3831e97934f5c96e8bb5229e01f43fe8745026a05040a391e92376012c16492d128424bcc27a94f3017e0b149608bc324c6585449a940528562ce25e1c86b04024bac5dcd5d124650b2603e826b051e423c1d584e925e6030405f871729520b24103807124c52ed60a4868e975b00ec11c91e9019a423c1328081006628ec0b4903925a2133c7ef856d25b91a3e34794b314c52e8e54b814d2f4204125c8c7f70e7209940a484db1fbe536c3b392dd00ca278c93188e71626026c91981e303e64a945c6c62325d52bde15a82f92562544457b91e89703523474a4b738e7a180c18289db2466523452e8b43a542498a59fd23312a627721a1c343120646ec5899232965f07cc0f692331626498a595d2c12606031c22c8fac90ab0f5c42a4b1d88625a8a58cc4952af2150429d815d8bc21a4a005c03d02ba002c34888e101312c0e2f79038941f00f42698a0e95cb006c00b81dc95bb013cb1846f188ca0afc37842a588925e94152454782524ffc5ef42a588920b5c18d82a5085e151c074822b2871151e217844905ae1034a258546959b105c4b38969278e24549e081e904650e5e2098396957f18ec55f42318d3e08c254fc047218d2a6626690de8dcf132c3734a7b80ce3ae2443c1d3110d078621581e0905321e44144a6380ce54a252fc6ad29bd29760268eba94b330b458146ed8a121bb2527c2b9211521c610188709467130473d47bf8d621efa13ac36104e928565d68df8878b1ca41e248d9883a32fa45bd0d720c10e5e1dc83968e17) (ReplayFast.packedGroup 6 0x20c2001c73500ba042c03092f3211e000c8a78113056a01ec7f28d0d25ba1d6403792fb02ae12d4adf90eb130646ec4f997e90f964bda0abc2b5285a189c7ee97528227000c8a7873500c24bcc958830b2b6624d449b893b27a223b44f9898713b603b496e8a3325ca13ec4ce942d14164bdc29091bb0272032c58b40ed80c24bcc39a908f14361d5c97d87f72bd502b603e82bf2c0a0a2414596291d22064416c836f2df9000e39a805d00c24bcc919908f027a024c0f881e503e64b0493192eb00064ac4ad9893b11ce41bc75992e5096a2c62001c3a3056659ac04282a9055e4b7418387370992000a049c093096a02b4070d2dd09c61d3c97240ad812612d4b6688df291a018cadf4093ad9a237ca468adb256204f48479667285a024c96e97e514664bdc2a192e48127087c7114061a466423c03091e901264b7427383ab229e00e409e80ad2562023c954805d0b3e599c04385cb24c607940af902920224b0447082c111f6571c42340ada11e0eac8a7813d0072018c04482a30b3e015c95491bb05da032c0568111060e2dac15d92c103c2402449496cc815b032c01c88f511ee23b4a1588e301c209b40bc838a812701848f487272466024c972965909f246ec01f80ad256203b47458495285a453c00b92a905920d0497540ed815a4ac4b2c91bb019604e427c87270a42150c97b8b1711d623c44f8892f0f964bec59882b704e24aa2056d659237613e43a5808f2552603ca1692f70a420bc4089409380c247a40378727246615ec0a080ad0e9a055c07680511d1655e429085cb01264ac404792a905863f6c1e2878715fa0b8c1a888590fda4bdc97f86df0dba27a450040939d16014404940eda46601848f4806f0282055c2bd914f02b200e426195532562073c44e92c103c232bc0418c7d11c21b6c10a942b211e03b20e7c0610af605648a7923306324baa0abc49b211e12d428084fd229e4bac01c955303e64ac404a88e111be50aca4684a309421b6c30480ed810a515cb2b92c12c364aa2056c0610af6499a049c59524d2055c15e926900f61d4c13290c301860f540e782168107130c4f74061a4660a4403f807701060204931914f25ba4ac401c8061015a4bac27e953325fe1a3c01c835d01da4b940f096592376050c04988e512ba5a449814291858a4aa41ab92eb09fa599ca1685e1211e0a421abd08f058a4aa42cf835725b9167e02e84e72a5e594410f966686af0b149548357229e423cb2b92b1246607cc01c8067098e550a1abc63900ba0b0c28080c3078a599c1f0885911450b16919808f25620b1497296590ace13e48dd92dd05924bac1a0914f057a0144096434185da01140a181f300d240ac04992ff11c250ac804889925810b2617680450b2a453c0a1806906ae0aec96081e113350b16919808f2562011439382c505924bac27e8595229e05241ab82bb258207841ac859f0bda1244abc852100ae46ec176826d125624bc47788e70681167e91992c106b2453c13592ff070240ac63c8069042a21ac96e43578b2a453c3a982af112e22741c392ff25820784b6742c9a466023c95882c505920c648a782bd00a2030218cc639011a052426c81f3196e31f415d821c859318e491982c5008a12d428084e7229e4b740a481f300d22a347ef827d11c24bec97b942b26160c6440982bb0d9a4b0463b8c8106524022162c57b0ea609940228135058a4bac16484b50a02139c8a7815b25ba07cc0348fdf04fa40ac97d92f725fe1e3433e903885930b1497582c9229e0af40919726859304d42bd8045011a13640f9815b0136153c47092f7285640f2162c1350af613f42ca914f02b6015c2a782a325ee4b7438e82ef0be1081e5dc92c083c307dc0f892eb2a8e48ca0dcc2012465040ea57856c811f423c10392dd0372453c04792d107564bcc08192e5101e07848f4856f25f60c3416281350296167c8dd42c5811e4b440dc914f040e4b740f091e90ade4bec08192e5211e0eac979805109d201f4135828f0f2a0b2426b92ea83c306e48a7820725ba423c04792d107564bcc08192e5101e13a418595b30aae050449b91bb128e153c19c81ab85de4bda081c1b9229e081c96e908f011e4b441d592f30e7e1c5c2b292fb0fee040c4f591e8811f023c0d592e4811f023c8f4820725ba089404791e90372453c10392dd0e8a1ff40f087e12376012c0a5942125e613d43e441e18ffa078404791e9040e4b740dc914f211e12d426684cb25e64bac3a89603274e186c931856d00e21ec417182ef05da4bdc8dd85532a21078604791e90e4601240dc914f040e4b74847813503564b940a391bb0096078481e821125ee0b8c19a94d30a42154c29f82c525f61d145e4835709964bcc97596652c050b1604791e9040e09e62b792dc83c3023c8f4820725ba249c9e881e1044b15bc97d41e183564b9404791e90372453c10392dd0e8a0c345e495290526132c038838725d61c3c93141ab811e47a4081c2070ace4b72047c049040e4b740dc914f00fa09ac147830b00da08948dd804b020604d40a092e509de159497d87452a5224d449b942b13e640f410892f705c60cd42a581ab25e61e5404792ea83571c9440c87890f8d040e11291bb0616012408192e51f964bcc13c81ab042224ac4a38811067106ae10392dd0372453c27a856b2c06)) (q (ReplayFast.packedGroup 6 0x16ca308019803251ca055c0a900c2000c84782b9229e137426484db25d64b7497285ef1c46186c2b3856507e25182054c08f256202a48a7800300b602b405585ef28c252d4abc40ab8006016c97580ab24c6500cb45808507461bcca2095790bce1c62056c1e310160f54ac292dc815713740f68d528153000c5278061811e4ac202ec735190900d651991e88007018497980a9015a4b7439e81030c0a000c97584c5006a13ec972880f093e261caf04035815a4b7403092f300064bac26281030c0a02a405592a90e6a01749199667285a00d42e586f1258207d4076864f056a26dc5c092b08007040c30280ad25ba000c8f480a900ee02ac954873500ba0184979923309fe5474a4b865b25fe030c3898157056a4b9495884c1203654ac74a4103815a4b7405480ab2552017400191e900c24bcc919810309fe547497f815725ca203c260811282af04b40a782bf056a521496092b12006498a089c06125e602a4081951d25fe1c4c05692dd0e7a1d9c05592a90e6a02a408194970b9613fc00191e900ee017491989dd13b623ec089828b01860304aec835103c6052c93191bb02be00fc0c34113815202ac95480ad02264b72081c0ad25ba02a405592a90e6a017403092f325d6131408184fb25ca203c0ab967f03c21dac08989da83c34bcc40792dd25d6131439e923303c2498c30483a103d2261c4f191dd25fe119410b8d5683c30a2c0f0950d10a622920f0d2eb016e16a42ac415780c24bcc054810309f64b9440780ad25ba4bac262873d01564aa439a805d02ae0afc232828925fe0b8c389876313b652341d092632a1a04d440789df060e2d440e7d4bf2561055e979880f25d613143b589db01da044e15a8ceb2561040e05592a92cce50b435580352c1903b6a23828a806b02ac95496670b9602b496e806125e64bac262800323d202a403b873500ba179497f8713114a0afcb02828b0186498c1a881e3006902b605480ab25521cd402e8263000647a403092f3211e15bc274949514364beca16875f0fee1aac958830d01da15b42f985c3025e02b445240ed8e6a423ca4a84e9285a1aac08140a981564aa400191e900c24bcc919908f229e00e407680a925ba044c25a84dd2cce4bac2f485e10ad9044e2b3914f2562019c97992e50292025c46f93d11d320892054d14f01da4ac403092f3246600e426480a918224b92054c06125e6132407692b100ce48cc01c80ab255202a408992f71006330cbf289e30286073a089d2330072017403092f330065ecc97540a980c24bcc91980ed25621c4c38892ff25ee02a4975855d11ce4c0c4f1942281db01849799233007202ac954811325ee1c44401815725f61ce407692dd09925f9403487670292050c4f192e5039f46ec47396ab2b7a4baa076c06125e6055c97d873902264bdc401871101564aa400191e92466073c2b3876725ca278c47380ec82af044c97b806125e602ac954800323d248cc98582b3258209e4264873d146232ba089c0ab2552000c8f4806125e648cc08992fb26160acc96081f10ad24b9426d874e8227018497980ab25521fdc08988e713c6055cb4d92e482af603c25a876a8227018497980ab2552017491980ed25ca414cc07980325ba12d497580692b7903b601c84db02923f7c808809b25ba498c0f8966b258102ae00191e900c24bcc9198045011e1c5c95880ed229e078497b811313ba50acb4089c3015651ec8dd82e325fe4b0402b855120722a5c57992e517224bea089d14f25e6044c96e8ffb02ae4b943fb82fe8227453c97981cf0ade044a0f0d14f011e4ac4979804504d6200c81e892f2856239c4ee815725ba073c82c8aef0e72498c97d930b302e5aea0e7c4db0ace4b920abc4c90c1503b697980ed285627740e792f71006055c13692dc82af4bdc979856f02ad073e04792b10e2e423c396899d25ca406c96e875f143503b6b4089c3207a46ec17192f70aa25442001c06125e6000c954871701da073c8a784e909f64b749728a332a56406a0e7c0ed096a000c954808f256201849799233008a018c09e88c72d72073c47088e723764bdca1589e3207202ac97f8af302274bec39c87f720b103b600192a9011e4ac403092f3246601140768307061e4bec08992f7100640f4a1589dd03c2453c09e81ce83c348cc022806125e6423ca5890c125820e1c13692dd03c217cc93192ff03ce5b3a136c7170e7a1d920f0d2c100c24bcc919882d18624baa0e7c06125e6000c9549233008a40f449788e71006023c95888c72022555426e926325ba20b4975411380064aa404792b100c24bcc919804501da0c3c97d8759060e1c5c396854f237604e4065968105da0ba4497852111ce125400b8051055a507c8a782d120220e8c93140ed81da453c031813d02264bdc2a791bb0aae5ae440787f709924b9497d81918aca4b72089c803207a0bbc54440ed80a2044c8dd854f01da4bdc96e8803207a0bbc495942b128e277419c814125ca15940abc77d25f5044e38b81390196155c17682e910061484b0c92f681db1cf438b854f25ee200cbd6903c8007018497992330e6a000c000803f007246ec8a7811325620c2cad9893712764f444f9898713b603b496e8a3325ca13ec50541138e6a0174085908f056a01ec7f297e91a1a4b7497b875925f61f2c0ab89f7096a) (q (ReplayFast.packedGroup 6 0xec954805d24c600dc96e80870b3d00de001801925e600ec954964d2582423c02d805d24c64064958806704ba551c97581f704c605c4846909108da131c04191e9162600148dd80c901a200dcb5a88cb0dee5b5c47088df0c0e23b49e8954b071a0e240b194e72cce59fc27c852125ca051407180e5083a0b4c1fc408380764aa400c92f3211e000c02d805d24c64064958954725d6131cb2692c103ee0a7409e96bd12750176001801925e6551c975803b2552593496081f7011a06bc10d805d25ba18d430480af25620adc6ab405d80060064979954700764aa4b26808d035e086c97592c103ee1c9c02d908f09ce167c15196512c4655e401192b125fe172c28d83511b2e246c0d1403b8006016c00c92f300764b7415180608077000c00c92f32a8e4bac2638069093600ec02e92630c1207b443d405d811e4ac4132800300324bccaa392eb098e01a404985210076023402d816528ae021496080332046017406488e111be238c97f88ed285623cc4cf962309f24b9404e91e904c2020c08885910db60ca4a43409d84ca2c4c8dd91172c9d024e030800300324bccaa392eb00b6594496e865325fe01749608727092a12d4a2b92630c1207b4034958f12b50176390803b20460d6cb4a40198006010425a80932562017496e873d013a194c97f80ad09ee4bac00c92a9101628240fb81ed13b64b04931948d010a0e8c1ba94408033000c04e8041015a13dc97580932562017496e873d096a1cd400c80ed2cfe021496085cb11a2498a056c09d01264ac402e80410ec2023400192e50a2602b42f7967f2551027604992b100ba4b7402084b5011a000c244809d25ca02b4954801901da020404292c123d209849318a33293a5382056c0932562017471092dc813b010425a800309ee15142a192eb23764bdc04e92a92fbe078c0f680ad24c502762a08545008213dc244848701264ac4046800300b600640768023010a086c9ec81a48127010425a80030e7e024c04e88e111be50aca4680e1090e03f427b84e30a8a150c97592dd23764bdc950827124c621c495440fd80820384290809d11c6267c25a92e5101e2542070c09d11ce278c02084b50006194c97f87132d4d027604e80aa815b059402d84870a8a15049ec9472813b024c02084b500061cd41b88a7b23760274243854501fa4b940f196c4813b098c001809306e20db497b8711008212d440180a523d22c4c93187f313b6523439f967f0bde4bac59792a101c1024e02084b525821d840468003013a46ec04992b1059e1cfc50f8a7b2552239cb438102812700dc02084b500ba4b7403496b925520064040808523d2498c0f58092813b010425a8003013a02b402ec08900b902763b0808d25824ac41678a1f2552098cb4397e925fe4bdc3898803013a0294089d263162647a2056d2dd258202b400c8081010a47a4931813d03d6044c09292ea815b4b749608265015a4bec39e80410ec2023495482d100764c2c8f4813d0106044c97284f725d5006602e92dd0e7a099402084b500061cd407692c1003246ec01b81432941006696e873d011a010425a87610032498c0f5812525d6144c2a288d10b9659fa092c73d008212d400184f716064b9497b8a3115190066001805b02ca2c4c01991e9027a044c97585ef040a0064b3f4113a5ba1cf40468041096a1d84001863903ee144c04d854511ce194c081c9e3127a4bfa056c73d008212d400180ad25d607dca2a89db13c6523447392a12ac65ad493180a923d103b61598c84815b01a402080030bde13dc9728f9314261c448dd903925ed02a658991ba80bb010427192e500ba1394975875f096a1d3c132800300b607dc0f692c124c605947f983a300660ac4a0f81252f39017602084e325ca1394975875f096a000c3a781f703da4b049318ff307460ac4b5d93cc8083000c02d962325fe1c4c02e8041229e02a4954803b0f9e50ac4ee80ad2e5e4bdc3be92fb02061daca75880101d9040e26484db01db205c96e40ad81524aa402e80032c464bfc020914f00761f3ca1589dd125a280c1ad85cb0bde097c26e92ea8153000cb11805d076e1d84b3385ef11490106054800300b601ec02092a90e6a599c15a828b033a030a020c0ad25d602a402e80032c464bfc389908f06b603b42e585f5008224b4a158a0313ba282412f92dd09ae125c97240418006588c97f835b0f9e09bc02091bb0a9e06aa076c0032c464bfc02e835b0e26016cb9792f701da0bbc13740ed8006016cb9792f728c2148405692eb2c464bfc495942b133e2774504877d25ba4bec2b7856523d24b9440184d71eb502b6001962325fe0174389805b0bde5184b33972f0a424aa497b880305de0d6c137892b285627a44ee87a10dca1d92054d2b1000602a42f796670157023c95440a980ba0edc3b080032c46229202ec0032c464bfc38992c101524aa4131966700ba172c2f782bf05664bac8a792b109ba019cb5394a913b627844f192fb27a2509447395b314f647a48dd856f16262cbc304864e81534b04001962325fe1c4c02d80a90156023c95882b9229e00ec05685ef28c25cbc29092f7207a200c177892b285627a44ee87a10dca1d9a056c0a90572453c01d80ab0006423c97580ad24c601940f696b904fa0a52056c26500b605941018085006602b428f94e6815b) (ReplayFast.packedGroup 6 0x430c00592e500be006496e960309ea030c1ea95828033498c035800325a2423cb0092a90e461d4c861838700f6002c919849b096e020c97585090c6e006406140838c12546200cd08f2c024aa40059233042e00644b9405f8096000c968908f2c024aa43a990c300f6002c919945725825b4496e84b70106082402f40838096000c96880c30a12017eae892ea8033000c96884b70dd5002e3a982650016181400c914f0dda01ec861804d2c064bacbe284490c12080452e8fef022a4f3200cc05f25ca000c968908f011a00f4267801924c6019404192a92c9a2564b4392c101024bfc0f582610e3e02544709405090214a429592f7165a46ea041c01924c6017c972800b013a020c960409d80064b443918065099e00f4846909103d6411c5748b5311c2237c47185bd23765014a15948d133e288c240948725ee1484293852305c6564c98192fb0ff2014c09f95630b261afc36089b10c21014e00192d1007a1c8ca4382e3099e12042908a2325ee564c97d805323d22ce40668135175a041a00cc05f25ca1d4c132800325a2423c0b29457010a067c9608959060e4aa400c92dd10d64bac0fb809d23d22c4c80b91ba813b000c96884cf007a018c09f8b53013246ec46f805311e6566c0194019a11e02144ac92a928ae4b040b2800325a2017c97284cf007a0234132849b00d22d4c1a191bb23d209840298019012e143447082050d21017e005875300064b44056914f007a017c25a850309da4bac96e860900d2515c04292c1055e07dc1c3809911ca2574049c3c308b24c0a02fc0ad229e002c302875300064b4484789f91c464bdc96e84bd013a4bac44b92ff0152498c02f92a912b2020404991e880bf000c968803d0d1e017c82340a98ea60274975889725fe02b48a7800325a2002c3028e2325ba12f44fc908f28ae0214960895925520d6c5b68e96813b02b48a7800325a2002c3028e2325ba12f43a989f925ee0994847860928ae02140cf92c112b202740fb92a923d25f7c05440ad8016181437685072c064bac00786088017002c05680e3229e141c52740e380064b44a2b926301a225e4a12889d11324bac97f84d303da173c32740e180064b4440c880525ed034600192d1113a22649758ff525fd02b600192d100165934954804928ae498c056914f0dda293c97584b509ea4b7403984a113025014a9380af91324bfa056c00b2c9a4aa4972808380064b44267804928ae498c44e930311324bac36092ff03da4fda00cd2e5027e042c00192d1099e0234057400b80064b4400c914f0016020c05692e504c2133c057c159196d02b604191e9001600648a792c10ea602745b5819f05564b7493181eb00064b4425e8eb515a6354a04ec75313f24bdc960800325a2423c04e92dd0112388cac289590abe112495480ad09a64bac43589b9112e186c2f1960907fa10241a592ff2d8e0d6c8dd83030fe102b64fc92f700c6000c2ed92d0813b1d4c4fc92f70127000c96884bd007a231c47088df28565234402956325525abc97d4083801600648a7875300064b44847808126165c9c4ac92fb255200dc972856713f24b7497b84bd00d21d0c402948f094900de00192d1099e0524b6e400b8032453c960826500064b4484784b5006e4b7427884ed0112561497592e512b20e1c0fb92a901061f840a491bb161a2c4c02988df24c6086c47f806500160702041c00325a2453c0fb92e504c22c34472942526061b0432840378032453c03484b500064b44847803701024c2c4ac92fb25521d0c39184a5168e1c1c4c092e523765014a15814d0e0900de00c84b5006e00648a78069096a4b0400192d10a064bac2508981131250144748ff520464bfcb4392a8806f453c034800325a200f4130958f012d0066132807b009a5f141838019001e059452e84b509ea00cc09a811725ba03248f4806f2aea128200cc07b2f8a0c1c3a990c30892423cb0092a90dda4bac02692c104ca000c96892632c120ebc0f7834b0066032400c84b50a0e13d497292dd00e600dc8f480cd00771f848dd403780064b44250898113062614a0288f7284a400408885850ca10066026826500f61d4c861834b00661024be28449211e1bb4975800325a249a4061801925ba580ca138a270f6d006624d84b90c6a3ad2001d08f0006016c00c914f006e4b7401d92f30e4e551c2808e8b25d6588c97f808325621d4cb00810f149e01ec15e82ad21864aa497292c10186003c1e3887f06b612fc3048f72810700dc001803b25e6551c9758019229e1404041800f0c1218d4931808f2552593438592c0810700ec9798019229e010616180aa807700ec9548019229e010427d92e509fe4bac25a803725ba1cf4001808313b652349508a3324c647a404792b104ca2c4c52691ba810700ec9548717008212d401b805da9d64b7201dc0410032453c001803b25fe17dc329817706f25a1c48d80bb034d00ee02084b5006e4b7439e8019229e13fc975803b24c64a844c389e3141100ee39a8019229e010425a803725ba1cf4001805b211e059403c8201287e032401d92b1056a02f4144828b06ee04d416c836b081e0e9c128903523d20c1c7f4403b8032453c020800302ca080401d92ff0e2601e425a803712664b7201dc5f7126100de00c914f211e0eac274804125e50066847801925e6)))) (q (q (ReplayFast.packedGroup 6 0x1d240a592e51f9647a2020c00325a20024979873f0e2a55fc01dc00910064bca00cc00325a2002497987bd00124bcc03a95be801708245e9400980124ac4055803b25d62274005914f00764bacb0b9263008248cc0af800325a2011c00c92c103ce28a44b940418016453c01d92eb2c2e498c284801900820024958964d1d3e4b0201dc00b229e010401d92dd1fb6098c00c80092562000c968863900a648ccb26968701024bfc30286350e3e173c74a807902ca29744c080e9280a0252029c00325a21744029874d25f60024958800b229e010401d92dd0e96013c00c952124c601e404480830a0e04b402f80c123d20c4c8dd8135068d0226005914f008200ec96e801900124ac400192d108ca0222029c00b229e010401d92dd00320024958800325a2014cb268465011248ca029c09300a5025659491ba8127002c8a78507010502264ba92fe81074b04972863900824c0c06386d92f95020696080092562002c8a7804100764b743a58fdb078a109c00c800325a25a1c97f85cf11a2498c0778fef2ba640ba029c0410e521e1c005914f078a1e8c7ed403b878a3f6c39482632c061d4427a878710920b6a00cc0410016453c00192d1096a00ec97584cb09724b9496e875100324aa439496290b4e1e1a020c00b229e002402092b0807712d4005914f00324aa4027803b25ba01f43a89709018500ee44e8019255212d400192d1096e4b94004800b229e013c096872916620c4c95892c12c2e498c1c783b1063e3a1a005c00b2582000c9688009256200ec029923303e6019c50780ae80a7002c960800925625934055403b840e002e00492b100ce000c968803d00a6002c49d88e7130e409c04c92eb03d6498c435803a80a7000c968803d00124ac425e84d3099e4b7497592e510d6159c029926280c3000c968848105aa14a4295923325ee21cc8dd4053a05247a2005c0092562000c968803d00a647a4005902924c5002e00492b100ce000c968803d00a6023400592dd006e1594130809711be23cc97291e900324aa4435808725d6018491982490db62752030c26300124ac402c816500660324185893880a7002c96e8009256215bc53192fa80170064954826300124ac4033800325a200f44e28fff2a96498c183838700a62624474800b0132025c91981e3026a01640b28061024e441a030c13d23d1014e00481ce807752fc96e4037a5624bec189963c80330184004c00325a2002415e82b70576453c95492c1007a006425e84d3099e4b7497592e510d6159c93191e903d65b3451688e080330064919800325a2002415b92a90e460af48a7803d05764b04132803725ba01a438391bb00a62384a02942b200240f4108803b0a424bdc171809d2b263f7c97d405380064b4401e88c7208e044a01dc00325a2002415b92a90e460af48a7803725ba01a438391bb007a40f410892f705c6152cac98ba325f625148f4403780064b4400482bd229e00f415d92c1056e4aa401b88e111c65014a158947200240f4108852125ee0b8cac9930325f61fec22c803b09da0384595403b80120adc954800325a25b548dd801924660af48a792e5013a014c187833a806f0064919800325a2002415e914f007a0aec96082b725520994463904723d2498c2b38b1300764b9200cc00325a2002415e914f007a0aec96082b7255207c43b6892f11ce5b348f4800b25ba159c972809d099e223a005c4bd195d002604092a9003200dc004914f00064b440059233027a47a42b392dd097a01a448186eb015e4b02040c0190012453c8478143027a46ec8f48055010254f200cc0190012453c00192d1001648cc023808323d202244be88e92d9902260418037003200248a7800b24661d4c00192d101124bdc4fc80d1096a140c960821d111e31cc9548b2d02a50226004914f010647a40318019001648cc00192d1211e1c6cb4e92eb112e4bfc54f8d95205614b425e92a923764b7402a80892a79020e01b80190012453c00192d1001648cc0238753208a159c1c392dd097a01a404a88e111ca50144ae80190012453c0688093258100de00c8009229e000c968800b2466011c84792e5099e027404192c1111e4aa4054808126165c9ca9e92fb006e01547ef815b25ba31cc278821c81534b94004809d0106453c005800325a2133c00c8159196e31cc33a821c813b4b940a4914e810700248a7945724c6019400192d1099e00640059233008e025447094051b2a02ba00cc009229e002c91981f103ca4b04a2b92628013002c9198753211e58049548019237600248f4808323d246ec972813b00064b4429580cb0e460bb4174408380064b44023850713f24bdc29682f32fde020c47892dd13da15944fa92fa81070bcc00192d10a5a011c80797ef097223c4975892f112e09d497f4009803246ec00192d1211e5804954872300f65f143a990c3001648cc98592fb00124b94283856713f24b7497b852d041627d425c89ed25d625ec44b8a9f25fd0026176800325a2011c0a387fd00124b74b0184f52b32509c09181e303a6498c0af808325d6225c97f85d52945020e2658d0a8033000c968908f2c024aa4391807b2f8a1d4c8618449070e002c919804b00be0064985831502960c74a799269017a4b7425a8509038a4bac93180730105017e28395a2803347a4025807b0ea6) (q (ReplayFast.packedGroup 6 0x4b44000914f007a0024979871500ce2024a5492e525f600640c84001801e0024979800325a200c4958800125ca141497596a5001e000497284ef25ba00c469f92b08003000497b80312562023c954804f04c60024979873f00064b4440785eb00823f2c8dd92dd23d2052c066836d05f201f4a8894e50aa60632000c00925e600c4958873f001e000c968871510061d9c05289dd13b647a4a028ceb25ba13bc97291f7000252a41124031801e0024979800325a2423c03d80350e6e1cf496e84ef09e64b94975880f00a6011c97b852900624aa415a8d0d0e664bfc4bf86e6808f0024979800f006a1cf496e84ef25ca203c27992eb0e724bec00192d10ed62774a0282992376011c95480492a4e4bfc422839c808f0ad4bf4403580064b4400492f30e2a00d402f87f7101e4bec9728565008e017202fc035001e000c968800925e61c543b3962513b61484a46804725ca14a42f592f72376017c27992dd146647a4a10951105f24aa202fc00325a2002497980350e2a1d9c02392e50bd646ecb12852925ee148c4ee940509061a742e5942b0a4201ec007908f21224bac2858e930b9a0b543af92ff24660184954821104e6254ca1082e305d60b941a8926323d2286411b814100be02dc05d820d19364b041a9824680bf0844171872b0ebe012ca05802902ce02e4ac28b6b0892211452b404780064b4400492f30e2a2774a0284830b96276ca46800f0a0a13bc97592dd1d260b5495092ff2466498c100895302ca24c49544035801e0024979800325a2010c02491bb25520ad4bf492f7006a14a4972850509de05449758b7325b900d600192d100124bcc38a80432376012495482b52fd24bdc401876713b652344ee9405008e48ccb4392ff001e11fc2e7879d25d61e2c279850525f64b74972930b0069003e00492f3001e00de3b5807300e1003e03a92dd006e000c968800f229e00f400492f30e2a278c47380792376017c972906f23d215bc97d880917224ac202fc00325a2003c8a7803d13c6239c03a805f25b901e600492f300064b44007914f13ba50144f188e700ea4b7414c95c100da4b9203ac00325a2003c8a780092d064bca01bc00f229e0024979800325a200dc03a968325b900de01b92e500124bcc47389e301424c0a03ac03725ca4b0400192d1001e453c01e800925e61c5483789a123d2498c2b792fb0e721fd43b490ab13ba46eca02807525d65a748139233256209945894075801e453c00492f300064b4431193a71c461c049588b13164a018e0f89232806f4b0400192d1001e453c00492f300e6276c4f18cd927a24b7447389a124c615942b391e900c61f5401b81f7171a388a039c00325a20024979871529d61da401d92dc80db159c8f4405f8ace231c8f4403b80124bcc39c86e2801f003c01d92b100f601b4ad0923300be4b7400492f300064b4430189dd280a365497f889b25825ac4981406d80124bcc02f92dd0e7a00ec958800325a20ad415c92a9258201b43019435167d01b6931807300124bcc00189d325a1003e00492f300be4b7439e803b2562000c96892eb001e0ad415c92a925825744301923313ba276c4a9948d1685003e975800925e6017c96e873d00064b445e7800f060a48ca02fc03b2562388c02f862300ea56145b5806d2552013c3138add02460a941e3828680db017c01d92b100f601d4ad0923316d65614711862300da46ec025863725825824b21407580be00ec9588e2300124bcc84782b505724aa4960806d237601d4972880f00f24bec2b59665107e000c968804900124bcc38a940528560ea4a3d82730b9648cc1a8820f0472069a03cc00925e6203c00192d10e7256c4a1089db23d227c418787cc80eb00ec95882b5255201b48dd82b92582017c03d800925e6000c968856502a24becac495b1112648ca036c00925e6000c03a92d080bf00ec958800925e6000c968805f056a4aa403691bb00eb59bc3f087c280db4bac00192d100be00ec95882b525520ae496095d124660024979875f1c4601ec0368953040227742dc876b00e3203c972406d80064b4497582b525520ae496096c925fe5744919804900a6181403d826524c65e4c31981ef0b8e171401980cd00da27744f0940528561a44a129001207a02d4328852125ee1af41ce885d262901b600492f300064b44ad8876b25f6200c1ce92f680bf4bac029803b2562388c302807b04ca000c968800925e61c54847958516d60e1c22480c30182074ca1383c70246498c31991e900d6171ca8c80332466289c069405380124bcc00192d10096013402791bb24664aa42e88a76807700ec96e80532bee47a2029c00925e6000c968871500764b7487a92fb008215a4972404180124bcc00192d10e2a2f6a01dc08f2552013c00492f30e7e000c968804123d215bc01d92fb00a604b43fb91bb0bd64b92020c00325a2002497987151f9601b497294a90dc500ee03e808f255200ec97b804f00124bcc39f800325a21c542b792fb29521fdcad8830d000201c44ee89db2c4a498ca0293d10a422bdc14991bb070e17ac38792e525d6053c16a81b9017d00ee04792a9009e098c00492f30e7e000c968871500761d9c4ee89db280a4f4430691bb00824b7402982bf258256cc8ec91e924c6052c5899485246625c4975405380124bcc00192d12c52) (ReplayFast.packedGroup 6 0x5660b1970f031a18e42bf813f029605443508439188e19745e89475189d054635d811528ce5b6a09fc18d029a058c350970f02a21aec09f846d0322287454a86a702b216949c986212cca15ac45c41918cbe5c1452a4151831a1a84b878151027f058c73386730cba29f409f8a9482a306340a681630d425c3c31c8223006a11ac238846d08de425447c89631316265c199852f065a200c26f8150831b0cdc5108167865a0ccc55a97371561058e0b38162830b114c52c40938312024a0b1c163154a10c40a9817682cf56b45e2970282c705340c2816308a606320b1c14d030a059c0b1970f0ce629a20c6c8bf08da504c9e64185806a15fc5838e9b1489059e0b3845308a205de1968af082cf5c3c31c86a1006a11ac236846f014a399c45f842f0856059c4c789990a62037c5b784e10622137a0b3c41712de247466d8b650dfe2d7a0b1c035160e15fc22b815b15e904fe235846f205a2484403813e82b71a84235846f201a2464403912c82b3101c20080a482af192c0a5415388a202920a8cb9b148a5cdc5b7414f82962c420a6c5870281052e235847102931a7c0bd911b2209051608389af0c25050e35486d6828311ac23790830d42455209fc9930a5d00d63538034827b336c5bc413b922a4412097c87729f5049e2df846b08da12a4b8c90e126ce049c349412d844611c42378685124a2474127813b0469049e0e881c7091a147c01540b988d611b456c81270b7e43849b3862f0d26122c28e80b8824f12a456c41258d7604544da8925086202942198bb2822b11c423681b50c25044e1a289d882234ffc4a1410fa01a4324611410788de11c447c410388925dda080c6a711362254ab540fd8d4e03eca32849081f7150cb1740f5844e156c34940ef8f325d2a076c7dd0b4e1eec40f401d888e1094358801c81d7488c074c0e901d634ac0c18d9281d705e40be8e0881d337a46bc817b1ee103961b0884104e5038e395878f0059007600e857081c3007434540d3803a0b7a068c01d01d5032600e8b128187007448040c1803a2dfa05cc01d110102be00e81ac815b00743aa40ab803a2eaa054c01d1799029600e8b8e814300743cb409d803a294a04dc01d01f5001600e8004813300745424097803a0b6a04ac01d14e9024e00e81c8811f00745374089803a29aa041c01d0fc9020600e84aa80f700743e94079803a271a03ac01d038501ce00e83b280e30074097406d803a049a033c01d10d9019600e909a80c700744604061803a1eaa02ec01d10f9014e00e8a46809300740cd403d803a290201dc01d10b900ce00e8a3a805f007433e402d803a1c32015c01d006500963bf9578803b014c00e803d005e5e2c62e83e9021900762e98053005a00741338aaf004a03d4554832515650076029801d004b099c242401d804a00b4029805d00c6076400e802f04d2098c015842b28ea0694bdf402b84ce007401781a3005629c401d817915520c94539403b95520c945c4402b84ce105c110826504c6410c90f9221005646ac1768b7b16ba4f0c489804915522d8c5aa833f061100ae133801d0056041c07f87b90b621dd2016c063003a00bc131802b15822a041338b6700c2009401681a3177a01940bc921f245e0bb43dc8107235500b61338a8115820074017802b085651d484281a5181a041c01d802c80c3018413381d70e7501965408ac1003a00bc13181a30aaa2ef2031c06300a62c3c14b40639486014a030c267003a098c01592ab072a0bb417791bd25f21ee4083405f8d465c4a02ec05304ce174c414805f00ba10d41af8a39155231a202ec5d300be2f8421e805d15fd017e5638af880bb5ba4554829680a7014c2e98b3280a7014c1ca832500ba2c9c5548b4c80bb0ccc1ca405383b22d24461805316990126226804880a70bf45918aa9064a2c9a027c3e116090126a38887921760ed2023d08700830feca76403d886211a201dcb671582037c60340378fba5e3201ac6710b3900c630f86928033113c3d4400f8d6222d2004c8210f1a208a001c06b01962332000c00925e6000c9688001099a4b9425d92dd0aca4bec01d87150fee279400492f300064b4400084d5229e133497284bb25ba003c954804f0aca01f426892eb096a0064311926303be4ac43af8627056a159c6058b6b01860f1c152950a80330024979800325a2000426692e509764b7425a8e232562159c5f2400f80324b0400084b500064b4400492f3099a4b9425d92dd0076134497584d5229e11ac847825b009200c4104820f24c648cc0af947b06b2249c49693d111fa58540c292b1045e388c2b3855f23d25994007806b2376231402581510a9203240804031800212d400192d100124bcc26692e509764b7426a914f00fa16e48dd800f80124bcc00192d10002133497284bb25ba159497d87150fee003a00cc00925e6000c968800109aa453c26692e509764b742b292fb00fa134497584b50e2a084c2dc91bb0fee5b84954800fac3e0bb449589472f8e01b2000c00325a200048a7803d00124bcc01889db13c6523447388c723d2003c2b4856725f64b7439c9014801f00048a7800325a200f401889e311ce231c8f489dd280a00649588265001e0024979871525ca143c0a482990ade025c04d91bb25f601945c8926325822c4c0314031801200dc97940198006))) (q (ReplayFast.packedGroup 6 0x59c51082832ef62ad204fc08f154a01b456c802715be160c2c48acf1592027c08595d50d2a1a5c56a86570171023e0368ad908da01cea9c8b990c4a18b49cb406d80da023c5618447202601ca047c02700da2b7c35b80ef02b22af4226808f1186421c573408f80da009c56f86b701de056455e808f087201cc238846d0142587436381a5035e272c1db89ad0c2221841d88aab053e0a84880970921d903be0368aa5004e01b456f80ef11860492077c06d011e009c56f86b708e211b436389cb01cf26b430888611731023e03680e7011e2b0a073c06d004e2b7c34b955715a9024e4828a0d10cd023e036802715be1a5c56a8699159e5ccc4288ae727d60ccc558406d80e6009c0e7809302b6296c036823f03bd01b60138c4508d6039cbb88193032e06240cd806d0446433458d8205011d01b60c48193004e076435d8b1b00da56b2073c6b508d611bc4c889a303a6039c07741d3804e11ac2388171032e176462a415b80e6073c0ad97710d6e11ac238846d02e2064c0cb818903be066c61e85d9134626b430981af08d611c4237808f1616088c0e9415b80e6073c04981d70d6e11ac23785850d32056c20f41d79496075cbb88171032e2944ba3803483af160c53081ad95da00f2073c02701aa036c121842d16f9024e039823f00e6073c0eb81df035a5dc420f817101aa11ac238846f0bb226a44cb809301de2c2a049d771083e039cbd0809283bf009c0f08c550d3a31120ecc47108de07644b041d7839e075c0ef81e18d2e1a6461e41df839e077c4c889a308d611c4237841f2ee203540b885d9187a03be077853683bf1aec111847108de25840cd81d988d641f20ebc6bb0446009c235847108de3154622977103361a740b885d91346074e83e896082b311c42368158839f10c4576808883932d6458841c3a10a2c7a0e0c8372c7101ce01380731536299c0e086972f162a420e0c431004e2a6c23684710382218430889af134a11acbc288370bae53b454841c1804e2a6c35b847108da47cc53488bd089a056453e40a188e211bc111929680e702840da8073154a06dc55e844b21690696238846f0d8e06944e583ef07da2582039c0a100e606d40db81af2f162c445f6844b04ad06e6235847108de437486c9296834b11c423783d907e60fd494b40d3888a2942050c1a500e60284069978b035b47cc588414586662dda050c0d315aa1adc23684710c26235c4e7955715862a9405086c70d32026456740a191862e640508ae681a711b423886b70c2626d4488892504460544126902d07ea051434a869901a62b0c00e8ace81a7034c0d5cc0f003a30f2069c24d087e10cc0d58be31726302421887bf01a506ae938842302e207ec1db8460834b01cc0138adf18aa069458d81512b2e306a0d2c453086202720cdc4310d6a2a4c11e805b0ca612643968b1c82270f24089415b81aa14c44c995de81fb009c58d8583127e2c7a039c0fd00e6009c56f86970d6e03f4552846b08e211b45cc88610c2226bc46b89a5139e1764362817d157610ac8898acf0b0604965ab8ae6822b11c4236861128022b2a080c1af2a7101ce08086970d6e11ac238846d2f0a5d2c8f988370e56175c4d189ad0c2606dc0398afa8203009c8f98b1a81fb009c238846f0446054435d81b5022a26d446b8925049a0fd44de86970d3a2b7c60d8c45084642149fe877114b500d6235847108de066a013d721004e00d4b888a82806b009cb868c15024a2b0c0d2869f02f611ac01a8c030c7a11c42ec89a9131a078c2e597032e1e15ec0ad8a3f1cce115c08085af17c62efc0d380fd077648da092c027024a06145804125834a5c340138c15006a300c31e8124834b009cb908c0f0cce5c8401396e7181d068e3549271044e51ac2b085e2833b111452a419b8d3a14c423b85d8831b11ac23780d90d4214c20abc999123a336a0a2c47108da051207ac0f5043d050e28c943d0b7e08b4115814303a212bcb8c4143809200ac24785fa81eb08ac116846b08da438486784af0137123c0154027ae22026c0a18aad0b4a03d40138035184a2b3c0c68157187906363338ffc82c70544627814b031905660de902d28ce184a0a1c09b004e2ab454540f5804e03d4bb98a8a81eb1aa41c286a90b4a5e2401380f52ee630fc0a88b0a81eb1aa42d280f50da5026e013809b028618e40ac86730cce2a2c61e814b2e022b3a0acd7550135050eb9e809b81360cdc0138a2b1495026e0138c4918de009c624803518722a840a18b1f02c6199c04d815882c7009c5f38c488287009c6248be70c7219740a88c66804f050cb9f8027033600d461c8ae702c629840a1956082b3316c0ac864b1541066e0a1973c831b2b640a88a66828753dc0a1414f954a053c5344143828618e401386730cce05620b1c5810281050eb8086a90cba18e40138c671cce19cc5508151163e042422981430ac222da0adc46b08da0244270415982b22b9a07ac6a90cce19ccbc2841f2ee25e8422b94530352050c12a856301e9043620f802902190566550814b18b504fe028807d017d009e013974b2f0a1cac35482272f162bb442280e38152038c34985c902d25dc2013c1632e1e06340ac815b004e04fa0adc639006a052c0a88c2b0caa30ba0acc6a702c60634b8786390afe04fc0a8815902b619740c8d0ad17a1) (q (ReplayFast.packedGroup 6 0x204321864103262a0c6018851214a2cd20a8c14100da020434d846b08de2e644308151182a058c0ec81930d5a3a9404c86f90f3230245b481570a5d058e0408583012a30220a8cb9910c205040b1815083b301b4040869b08e211b46a4861082c701b4040869b08e211b45ac801d2aae074c30888d7139e1b142c78583088a292a0a8c06d01021a6c5ac801d2aae2a540e98c3f189e160c0bd86c52b92056a0a0c0810d6e1ae40a08b15182a114ca36940f00f22ea4abe832916f105065f78b3716010406080814100ce2d5cbbe893f29ea3054580886102c504060a0806700da020434d822108e211b42378c2117de319c35b815110c2058c58f81010c3226bcaab8b59122a23e462d8aa107de440a0b1c0810d6e11c423681d882a3019c1b98c208283399c0a04143805e22843bb85c1005905060338be3127e2ff2033c0670102230c0a888772efa2a84332814117ba027e429809e8283019c04088c302a207dcbbe8aa10cca0c8ca388bfd07f601b41008c1d0c8e20dc61c80e791621a1c097406782c60204461806d08e211b40338c6718b61adc31d820117ba42b45b68e670d622ff46248159163e2e6408488610f1a184403189af2afa245466d8b8280cf058c04088c302a201b434d80e700ce1b041038141189e2de4a0c8367122e20dc4d381428283019c040806d0c762ddca918c3d028203b45284067841202040e086b7040608045af957d00ce399c57a81591775080e04086b716ee55f40338e67162205645f641c1989e08045e840e784120814103820317a2082407394f500da020434d846b08e211b4430886f10ea184401d89af038222b2073c0810d6e01b4238846d0d62399c5e38bbb19b6056448980e715e908268568b6d0856214c34387b30f4e2d040318403106a22e43eb803a8407081c0368c4f04062f2c48990ad19b61ac461e4207810204941038c4f179619041f08853201630aa103c0810c76191c5e88c2f07c24c3a102c06d01021a6c1028c4f152a506410089170c8e269c6178143106e42945a242058102081431c81250c8218ec615877f15ae2fb41038913278e40b40cb83250fbe2e9a103c77f010201b4bcd8cdb14a230f42d580b7210a2994a5a87b92d420ffc422881b0eae1d74016420580da0804101891319b6530461e4203810211c423689ad21121842100c08100da50640c18917134e056a0b1c08111860544a76804707f62a84a2f866f02c64f8442a807882c7011c1f48b4e82a3052c0fb8163010201b4238846d008e51d46338bdd0c8605440948b1f01ce244a0b1c14b03c60204036822f18b604940b18b57029d07de1918a3507f653b43ee8c5a829702040368649029507b62cd956e83d308cc0f0c17114bd020601381e103ee009c0408c6103da2c6c35d81e918aa01b4a4f815917ae18e431f885311460f8454d41f7804e020463081ed16361aec238846d10c221e40ec8bf683db009c5cc886f08a601e45ab940f2afa31b45d7832916f907a6013804718da555c60d94ed085e0ccc5be41e19cce2fda0efc417037a1aec5b8408190ee009c45e88b908060fec223845118362ebc04088b10d0e20d44578027064a2df43e080c08103009c0208c5500da21dc45e8447183651c45fb88b9106e30740408bd6808321dc02088bc80cb22fcbf383fb00ca1a4c3c788b282cf1f44202414380da11ac23881830bb9038e3558142813f0f84451406d813e01b401380e315bd027e013806d2f162b7a036c0ab00da1a6404a8ace80db01b40b380ab03be2b5431d809e83bf02acaab8ac31186011c57341678156077c55281e115ce059c055832f28222ad20efc0ab03c22b9c0b3858f0d721b244e593c70bbe2ad43f581de83b306f481694670c31059e05581d900da18e40b38ac3088e2fbc1f3837328da2b6403c863b10aa2b520b3c0ab144207840b38ae683c302ac036977d15b218ec0238ad483bf02ac036904d15b218ec56a86ad2aae42b4561810928ba513c55d8aa510c21a2455e41d9815601b431c8a670c9a19243218ac915aa2b642df812e839f1ab442890ad0bf104960928649039d04965488643189d02aebc580e2811310c451a8089007a1e3405540d18862049463a80d10479038e35a82272f0a5d2c5768845109e038a0ebc46b08de1a642c189d119b9074e0e986490c862fbc62741d395222fbc0e7c63b1529067653486431629066e52a863b14a1065e58a863b1621064e60a863b181d06262c2819c82b711ac23886970bb1049602d96232e5e2c72068d0391639023e21a83d880db023c03680d081df11c423782230d724a5a068c43101a203bc05c8c3f2a4642145bc833318cd03be21894ed01a2009c0d5815b01de1a5c0ef801d183503bebc2974b0e5602a4bc2883708e211ac21894ed0356175c4d289cd23e6009c630812501dd056e06880b918ce0c0461f40b9af0a02e4ba54125af0a5d2c395858f0152305461f93fd14a903be58a86b90d890346218802708d611c42378521035a5d2cbc294ed0f3220dc0ef80b918c2313c63385d70b0644b44d440b98e5602a2050c7d71469023e047806d013f2b64050802715be230c04f409b843e0344116822b20f6047404d408f80da2b6404780a197de2b0a047c06d15b2023c04fd77d15cd023e0478aa5004e2b7c35c806d15b2027c36589cb278e) (ReplayFast.packedGroup 6 0x24c01a808117a206445b682090d621e6463381d7187d024e003802701021adc60a8b571d36319c19b8a5480f32e640034073a176001a033c06703c6001c114803508d611b475280470d5a42ec04c8109166e1be43c687c70e5a4dbc2b5856f0d2609542e1904880cf001c59b80350102019c54a86b71d4a011c039879903ae2a82033c06700e700340038027006a53b485d809928ea10445f58c090dfe2f1a033c007004e020403680670d6e30545ab8c671d36053452a406780da020434d846f08e20884039866f013500360618969122a01b40408093278605c4033800d12da259401a807914be18e46008a94818725a448a806d0102024c9e1817100ce25b44b280350d362f7c8068a5f0d5a0642049c067001a25b44b28027006a0204036822f15062f7c60a94e90b7e19640e74067801a25b44b28007166e009c01a808100da04946008c4f182a052c54a400d92d224544b389ad000e00d403680810d360884238846d08de00340848b9910c2019c35b861912c206bc876856f04a9019e0038b370212114c013808100da313c60a941927862f440c8817107c2214c5b6842b0d620e043c68b41050a019a006c969122a19bc03c4007800e01b4040869b044211c42378093162a1adc006896700e705644b0400d800e02040068093162a19045838197033a01b40138b01082e00d40398afb27c60ee457a83dd15d501ce0038081001a024c58a8641160e1adc0cb863900da1a6c110847108de21e4039815a8137244c03c4093800e009c580977d2ef605dc58f4073801a18e40368007004e2c0420b803508d611b41fa845b076e43b486e84e7114d0036003800d00e62c52006c06d000e009c580803501021a6c377800d08e21ba423686b7180206944e589cd135a2454309861127860e4c04981be80e7001c040809b0d5a030c039865b01c6049c585857d160d01ce0038081006a026c061846d14d201cc585857d160e12a496f40c38136001c0368027160200d404086cb139a24540f093c28137001c588820115ea10ac0138b0100da08bc0a780350102026c36580c3160e16242be81c31615026e0038027160251c457d843504022bd40368417006a020434d846b08e227344eb8915134a25bc9e185d708b605c441b83b706fe100c191402781a6001c04d802708aa2fbcaab8b15039205041008b1f04122bd2069c007013602045f79557032d030e01a846d0cc612a49cb409b888e4f3401a846d21960422039c00708d611b410f80f50136195c5128b0720fe41ec048813f1fc5009eaab80c3000e00d4040806d004e01cc069801d0d962a2c5348445139a28744c9818c804f030c01a806d01021a6c110802708e211b423792970372440487684e517de19da069c455000e00d4040806d00e61b2c4e68993134a038458881ab031a034a070c081020201b2039c01d000e01cc07e8b0a80e7007404086b7006a11b4070807303110386040844516ae292c2c78c488187555c0a840af8e4e0302003c007020e02bc03680810d3600d407783ef0d721b1c4e6891503d102be00381070b7e1ab431c81632f4e0384458884b015e22e44428064815f02bc061862e82c716fc35688ad1166216c070c3fb080203843c988be82c302d410c4107810200d4036869b020e42540774107806a11b496f803508d64b4c00384a9020d05460e98080820f01b4040869b0d7211bc238822102b21a1448e896f124a25240038605006a1bbc006812d020e107466d823302a255ec21c845b278207d417383f906aa05820a8c08102a2191c0d5415198060074612412d885e548c248962f0e6222ba083c08116ee191c5b74007806a42540e08163000e02040a881250c721ae401a806d0d360884238846f0d0a041c492896f139a1b240c984392782116c09681af076e066c10c80b7016a43a20c9c081000e05440c981248383001c0408151024a07040364163800e02040a8812500da058c0e0c41703275c540c9416382e2020435c803500da1a6c110847108de08cc489909512c10546003863901021ae4036869b044211c4237815102b71a1448e807990a201b4040869b29da3a941fd8411046605c403c85fe82b300d484a4151806a11aca768ea521ba0fec03cc72d0027517c03c400781021ae401a806d0d3603bc36389cd122a001c3568013032204a4880866f1529004e00385cb00da020434d803501de1ae436389cb135a1bbc23886e90dc211b40ac861110ce281c4ff8839203d001e03680810d3600d407783ef0d721b1c4e6891504660fd44d289cb135a1bbc23886e908da05445fc81590c22219c50388fb13fe001ca0c8e6717d9001e03680810d361bbc2358013000e11c437081871076175a0a8c03500da020434d846d038242b45b681b921da4404272854c827b020435b81d8820305ec0ad406780da04f461f403580ce040401a8bef064628d443b840308a22e4c576832916d255f4056805381525714060403581020404033806d02c6111c0fb9557189e05440e090ad16da0f6c429945f0d62014c3978c3f2afa0e042c18b7902e2037c01a415180ce040404081632aae111c0a841f780ce04040408163088e0504aab8151a02604920a0c151028202040fb85831cce0254585815917d507de0b181410a7207620b1c15102823054580816302b2399c5f14163982a))))) (q (q (q (ReplayFast.packedGroup 6 0x391a05ec435180902e634d841707b102be1de8224814312a4330954f10ee04bc3ed955b14fe171c2df90d3015e01fc3f190d50346081c0e98a370056046405e409b82022622037d77d00820c8c1fd809b1f6a15f40378fac81370c8c1fd85890b063e94037c0a90cc2039a020c06f0082230c04d8b3728e20c8c1fd843329da5a3c05c80c10d7208440508209007a04ec3248f2f1bbe0984791413b8d722a9c36281b3139a376409d8f2e84233d3c324825e81730c8c1fd94ed146a51c46ba8d691ade0284104803d1ace069c05c8d268083026c59b8f391ad638fc34c94711e5210f40d98aa70c92010479d409b80de2cdc04d88c3042e086cbbe821084c35514a37421186460feca76887728e210dc130825f0c7219343248fc701520844a7d42618d321a5c7e7425f8d722a9c36281b3139a285409d8f9e84375df4029823e842f5df40298167864a38ea05ccc1d030620dc9148815115d026e0b3843f042e51c419183fb29da5a4c05c8f8901363eba05cc43f01720c8c1fd94ed28e2086c34388b10153213c054421b84361ae455386c50366273448a8053046d059e59b8e5d042e097cbc2974b109e2114044816700a63ac212fc32307f653b472f8649146a51c472886991b5605ec12f8e49048e069c56883bb122e48a487c92230cfe269c2b28661113a17649138e5b097648b212fc2091cca0ca40298e30842f085c19480531ac1097634d86991bb9096e20b93c303ce5ed2060d77d1c8d01be3028877146a000497385690aca47ac96f806f0e8e129c4c289bf10ca209441380c1109e4c02128cd8928de3e22124c8fd0029091e6d5900d1c9108fe1928d648473336c8068edc846f5bd46f8422f9bb2065c6eb4225882e4f8a10fc5b51115086e31c812f1b15085ebbe8d908427084c7a083351d99084e19783271dfd083e19b8fed06623b6202ac28d00b2015411e408b8116083c206409b8c92026a0f4c1a7246906360c681e884231a1c458420d854e0832107c7992c21083644483b0841734c43248e1a840f142c28980512dbd08160f5911c84071bd437e8786840309dc83193e883ef163c2c28f4a83d3198c31841e1867e05e48df41678142059c01641dd8c9a2a9a029c877064628d4201957d00a6019a0eccf410bbe39920ebcf8b1f1211f47c341d38a16014428941d1886a311a070c69b01c1073e72f8e49283236aa0e4c69b0d2e37fa00cc2d70031071e3dd8ea4831316140c441c38d5a147428f802f009217f20e0cc8f283233a20dfc4eb192a31fc0bc8cee815f12a4869909d015e144a0dcc6b92be906b619583371ae906ae0d98b9c8353163c2c28fb4834b462c54c8bd926c9068e3b9877b005906762c5963a83371614aff419788261bfa0c6c1d10319064e03e953e80ef02fca42807704a906462be86c2831b071c01541898d72236c2ef4115aafa041c22380128053041c3bc86b5020e00a4b9c8783021900a61139771020e42bcaab906502d21ad4bb593fb022a00a429f8692822b041c01396ef018e0f9408a41778046005c0d441639b4219247ea415b85360f441a64159a14e5d220a8c90b1e1d053e1948d62829b10bca76414b9cce3e82083c10700771f7484394f515da10141fd886f00c600ecab64147aafa018a04bd57d06ce21145768096821b5e2c0864007820a001c8de414588a201e20a0d40f1e7904fe21890af0a4904f60be81fa827320bc0b685c8820f009ca0781068263272c9e3946f1cce3e32095c69b0d32384a093c7c10f5e00b2092c45300f10456746832f1d89041e0838f3d066e3d4a083c32b065e3efa07ec43701f901d6009807507ae55a2003c00701b603646e840079e12035c7094003800e000a00ac0070029040600388d281fb10d479840f5877a3cc2077c12b27be0772071cf8302523872030c57b00c103862db8139028e57fa069d5510251030e6fb900d1eb9026e0d98aa681335bb4354822728d60dcc36b973f0ac2068cbb18692806b10bc0524027804e01b4668809b0069009e0138d1b0132325c06180d31a0a230c68e8047041240cc1b38d1719e228f467d40d3888e01e4061c099192e346c0138cd1083a026c68288c31a3a011c10490331a2e33c467d81832832307421a83b9067e245c41b894d14ca0d8c08288d905da401a04dc425088e532465e4099804e346cacb8d05118606b468e40938f320df413582f481035404a374079aafa004a013c027195201e46828b571a3a0ccc1968cd10262338a03cc027293632a2039c6b500cd01b6353806795da02b2013c067004e3414036832d1a39009eb8f802680c353d43ee886f15da018404b8777103501b618390870fba53d422692fd061e0c348f58a2f2565019ea078ce2804f334401380359a0a503c1928ce2804f565c01a8d0519a2009c1998d1c804f52e464b8cd1210a009a01acc9719a25c8468d86b9127e3474006801d1a29009e68a81050e1100365a58cdc800f001c59b8067004e00d4040807300f22184036800d181e030c60a406d806a02045f680c317e10036036841700f22184033800d006a02049f183b90132030c5e580930412316a049c067006a020403c886100da105c00693e3077202640618145006a020403c88610132030c04980670136548c61e40c38c76045204dc0350102160c0eb813d0f3218ec5b68bca8133) (q (ReplayFast.packedGroup 6 0x2fe4219940f1d9a0cd484381d880c3051400280290d3204d40038061014639941978e3e81471a640028135000e2fe404ec43300f101861cf940f0f460a8a014c699026a001c32185850d6e1b144e593c700c200a4acb8264805304d48189597281e086a003c0410052001a030c13500a6190c21080ce800b00140208061013a04f405191f30d321adc32186c7139a24544e589ad085607a466d90bb1be206dca768b9908ea37fa0f4c42b0d321adc32186c7139a269448a89cb1b920884a768ef8827b0184857813c83bb40b4774418f935a3eec84c8ba0827b027403080050d32010409e86b70c861b1c4e589cd278e2454b20902d02d7399c11b413d9c02398477d86b9001a08247df4129992a336c667409d86d2018603091f30139028e74d8026813b001403095970d32027435b86430d8e27344d2803b08620104a7697852e9620dc42787c70f1a513c0ed80a30c862fe40da84332522223445d409d800a0184acb8041004e3bec01d809d1f7e3ab408f83291e79047e091811e819f111c1b98461112a4bb2030c0050d3201040308027020a0a1c35b86430d8e272c4e68915134a0a3466d9557034e06fc64a905b2362415c2de845d0bb1018674d806081070a0404140c38f361a02059c45321ae54e4ad68229084a51ac06380cf02d5018600286990082018405980c30d6e190c15186c7139627349e38915048e08e41259757021608dc6dd811f85365dfa061ce011cc23efc35c825b19b902ce34c80b3281e0a8a059cf691c0205e402381e880c3001434c8041127e018435b86430d8e030ca078e67023e0a646da85830165047e12f8da681871a6432186b70d8e27344d289151396336c110900d2aae3b82030c699281e555c733827701861ae471b83291c8500ce34c89cb050a4f1c6d98a6d1bed001601990af048600cc1b484270d320104030810719ea323c35b86432eae2f7c65089cb139a08a422995ad2a72435c48a89a5206e2b9453c8221000a340c42f91fb07060bdc1bf406180c203e622980f3884e214c5b6957d0f5e2d02042c1af17d10186020973703b61a640308085013b1a6410085831f7d01860ed869900c2021609481b724c9018634c8061040100ce121869900825c7c042842d00661adc32186c7139e24340798cf519d206dcbab813d1942340c229809c81e703e4b9b80f30d321adc32186c7139e2434150823d02e2047c094cf290532394208fc1b7052100ce04280271f1a03e4730843d006503e6079842d2a723f9c572823a80673e3434c86bd1cc20804bab81b303ba15ec23c80331f51021634c828701f204a435b864305ae114436389cd122a063cbab82470452047c12a831b010a57943d44287820e323c2a38ce882531a6407c86b70c860a8c36389cb139a253c4d68915031e06dc0a68b9910c242e47b38129184610ec6ed418f9eae04a46f840f98d323e341438913278e29b40928e6081871a640c789cb139a4f1c48a80c328de03e20c7c69919ba063c36342a38d6e190c36389cd122a091c15082990252376a150ce4905323c72121c44d00f1088611085bd220608c40bd8242853f36d48068e4e850f38048068f68803f214c00f427782c63e84bab8e7080671abc079842d0065044e4298112848717641f7845c800f009c0298006840339841a48f8c803f09dc100801f0701063eaab816281f336cc8068e4c807b169c01e876f0fb22082051ce492a82397a019c0f90486063c051803305b21eda051c11d01460552142c9cd050e0a1214ec7b30f4e01720cfc8a7075e0eb43c0876f033d0a6621f8bf8852b162436541e1877e0a520adc4170d361ae421c815b0d8e0f640f0961c852f16247d24295877a3d62149c58f2f2d09be708864904dd04f61dd813c85230eec0fd428d990e4034662427d84fa34ea145cd6519b634c2144c17f02ea000a132c10504c90106bbd804083eb160c36541ef8666371a0adc41703ea056cbda891303de2ec20fad3c3082e056c0fa97b484db37141998dee84b7275c4b789cd122a272c9e386990472096c9e0420b8d7237bc105826d1c3509c635c8270850f272c4e693c7122a51bc8068cdb1db50a1648a827884e706cc21e827284fb048c1524279a01a336c716404197de010213ac6990d721b1412fc9cb139a4f1c48a946f04bd09ce0bd8b9484e31924570426f9bd62b846f941dd8afa0772136cae1142909ae2be8585199509a6aab966884cf192434b975684cb098c8de423ba9ae08ea131c0db2c9109862d087e881671b2c4e68915041e0ca47168da5016634d212fcdd919b63b2a112c40320a1086e0828207840e46f210bc8450059084e50a8cdb1de9084664c8cdb19a9083e71d8cdb1b69081e10380d901b6370a103c3a5191107860f3847283bf38542c48e0683a73f3c1de845e80835df402041a3887a077a0adc69b159904ee1098135041d04be20d81e0822b11240ad410187d25022073c63b1595014e0298114814310e45b8406f8d76247a020c0e700de010405086c111863664029947101520c8c59b8f0d1f365e141fd8e6b082a0ef40d98e1529da117c7e740a181ce01bc020857b00a628d40548323166e0fec05094ed115e58bcac992d325ea13347e28589065a3d0a073c0410b0615f403780e72efa3d1c02983251e09039e020857b166e0282060c4370872) (ReplayFast.packedGroup 6 0x51d407990ad16da564c3c680630e5e02741098085077a06dc70d90b9136a24444ab81fd0736023414782cb1b81027632186b70d32244c48a89ad139a1b142bd85850146027409080cf0c2d02168828cdb1e2501be32186b7173221842298699217601bc6f78a15077e06dc4e0895512ca26cc48786c50c2e42e40fe857b0afa126c70d808d1c1e004c1eb947680df42ec32186b7173221842298699082e02142c2810d281e01e404e80a3017a038c1de810f00dd043685d8b9910c20534a07809d01c610d40878ee7064a3c9a071cbf31e6902760d781b704aa048467e4085882e190c35b81b1027a3d840a683bd036e01be22f8f8080c30014020802f007600e45cc88610212114c4618455020e387485d84171f4202f41de806128ea03cc5b681631faa564c3c681ff0f8e023476283df04fd018670e86991f060214087403980820014017803b1186038c321806f28ea399c01c8db51cb239bc20b809c807300bc01d800511860104071806100de51d434c86b70c86399ca0780c103b6214c2be82232db606d44908923124a417c48a890d11ae04345718a151c360ef42de8b8b157e1a144318038821b2ae48828cdb02e23c4c3da8ec080df190c34c80610afa503c73380c103b601bc7278def1ec23dd40da8417077a117c92c866b1f0101be321806f1b6a0a7c72c8917036e2434059406f8c8606d4ba692591c1e19ac10540618d3201bc03040e39ce2387435c80e328ea399c0b18fd51f4205ec1de81aa81c71ae40a280e281670efc4d5409d877a279a017c03323e602cc0198041021a00bc2c186991732218404e8dc91c0242ec3cd86b70c8637c436281b7139627344e789ad1326243485c86151bfe1a0c2dd94750d5a21442978de708f60eec9ed8600813b160c34c809d0d6e190c36289cb139a24544d2823919b60884a3a8ef8805f0434059803300761a640208e051f7e3bfc35b864319b6244c48a89ad139a1b142bd857d0b0a3eb4683812102122e6455182550fce21840d786150c2e42e42dd849b1f7626eca3a802f0cd617e2086c1250065034e48989ad174102ce02080690065028e68c821119fa244c0db89ad217101a623180b2806700ec01995972f0a20dc2188699008201a47328e610b061adc32186c5215e53b44e68e49021a397a034c03b0066565cba597850e561e6421886b5044e1a6402086b900d21f1c3c8878f0f1a028c2c180d30c8606d43628aa71396273421989ad132622ec20788610c2a1a0c29a80d5047a513c1a740d3886242bca76944f1ed23edc1388f8c81473efc32181b5117e22e4349843310c216ec299406980e600ca01cc517007100ce01d8041006601a40698e65014636aa069c0d30b061ae434c809d0c8606d43628aa7139a10f448a816a813b3bec194814080d300ec0198699008202747328dab1cc2160c35b86430d8a05344e589cd00d2397a04ec03b0d32010406985830262380432181b5013a2a9a098c6b90262190c0da86c503622a9c4e6843307d6245488180f3029a3d9a098c6b9029a59d409886c481a71a647028fbf0c86034ca078f41087e2a745d98f6d124251d448a89a51f7608c42de817b0a561762069c1b50c861ae434c86c503622a9c4e58f6d087e51d40c78f4080671a64020971f0066034c2c180a31b661adc32195571cce1b146d88da9139616f40db89ad0a721852051c5830d3204ec35b86430d8a272c4e68915134a09e466d8221014504ee71b8329281e390a069c425088e39c41078913135a555c45e8e6f10c22e840db8e59088238a2019d71f0d3200cc32181b501a6160c553843f1cce503c13a40d380661ae4b8f95571cce04ec4908915042610f40a580d31c35052eaab8cdb1e26034e29c8b8a80670104b8f84470296160caab8e67107a1ae434c803301a61b143248e1682971ae470e8f1719b6051648993c728de052a030cdb50c861adc34c86c50362272c4e68e4f122a2694a3a80608287503c79340d3828619247ce8f7d01a629b20a1c6b90d8a06c44e58f5d278e29b209ec6990d8a273448a81b119b63b9a09dd46f17822eca086c9a52a81026e0bc910c80d324544d28220807307ec0fe803902e601a404d84a281fb06dc0da8e5080bb0d142268879289e215c1e488c90fa21f5c0a18677033d00263c083d31042208c00487b300ba2284422839d289903d61128b6c819f126c4dd400581560012061c13b1fd5001e72383331c55001600286990082001c061803b281e399c067841501ea1adc32186c713ae25bc19290b11bb103d61998e1c819f37541968dc28187001c00286990082105c01d940f1cce030c5ef89cd13ae24544b78cdb21623bd41968eca818703f462380c3064a03d465d40c39de23b8c1de947502a1028ea3a8e34812f160c061800c80530cb46ea4007800a1a640208097000e1adc32186c7139627349e389152db605340518079281e114c72091051b4d001e22a8097020e5cdc03c8453000e0cb401440a38d32190c35b86c71396275c4b789cd134a245421b8443065a05349e396db00c2114c0798f81220a37ba030cdb5044239ba014ce1d02b639c2003ce4302b63782002c005000e161484f4007800a161409a8699000e1adc32186c5139a2454014806101460434b2040a380c2001409a80290d32001c32185850d6e1b144e593c72062))) (q (ReplayFast.packedGroup 6 0x5bc0b990ad19ad05ce196814682df0cdc0a3c14716ae36046ba845301e608fa0a3d1f3012a010a095c853215a5e143588042824325dc03741038b6a42ca07bc65b2fd903c6551806329e9013e033804e80f703dc3e2810280cb1f7403240258f721ac445688452e6652d42d882e12e9201ec07880251035045e08b979c823f0d2c0c5816e821f14546cb82d0821310644a5975f119d013e01d804e817b06bc0908252811305e40fd80bd011d013e084804f01123f0407a804f011253347e04109809e022440e8fc082071ac45ff40f587b6109441e885301e9013e74d804e817b0424484404f821e02f40f1811f020620f4201804e823f0f8c0f1810392ee040a05ec10f103a078c05e410f8112043c77e844704f63a02087c12b1cce043c0448e6306523cfc08f80931f65047e0448f8f087a363c8578e0319b6244c9e3814717663ef2087c0950112043c40e8efc821f01b404481730302047c40e8e631f663e3c3508329087a06cc08790991e7d047e044811e830320747b5411f903a0ca479f811f1d5d05ce04480ab103a380a044c173011202547e941738666022404a8f0a805b52d4a76866f10a23a941fd945f0f5a018c01688bb0e9a227a0b5c15f0302000a049c123012502f604a810281271fac0f6408988aa1484081816b1e32022470f818f08aa14840818cdb12322504489894f01be105485d817317323e8c05e8fd910c20ef40db839918463e14763885307be024a0c7cf191c3e336c48993c71ce610e45d98fd902e75dec1928f54811305ac04491f31ce502260b584550a42040c21c84310a4242bca76974b2f0a3e147eb8eb1011220dc34e817d170a3f620b5c4550a42040c199818f1ba61a846e987a502d642ec59b8b991de63c544308435077a06dc0878ee528ea3c4431f845e82d7374c0f18e390872399c77983bd036605cc0b587fb101a201c76b977b03b6497492d959324bd063e199843108aa148408190af23e653b4bc295b91dca38e47888837146a05f421c869d170a3c520b9c90b188e3c44a3a8ee480ab10c435a974f00a905ae19683251e31024e19e83f70856024c457416387aa3a9414e93e080cb169ca7a8f972bda15dc3ad8064828b02d4a40410380ce040c7d98fd306663c2a00ac95d002904560b894d482070514033940f1f823cfc1948efc81070f5443c95a7016a2e7c14d81a1058e04540818117010600aa0a2c0670289052e0e18574828b3a6c0a2806d1cce02a40a541539d4a53b418b83fb2b2622fa0a2c0ab028905461e88ca2828f3bf4194977b1e7d02a61918877146a02a433283fb113e564c45740798cc60982033d57d085e2bb403c80670806049c2338217115d049e34387af024e22ac0a388348297052c78a8fd90652503c7a8414b82963c64739813d1f45052ea07832d1e663b5c09e8e44828b387ca07832d1bc504f6a348cda82771aa4b784131826208fc6c84131865a03ba052c42b0149046eb17945b104501b601d806d023604ae1b4881c823701b46c78da3281e0cb46b940e582361fac2d084ac80db5c8403680e51b3236446b28e671b0a04ac145891306620c949e38c811aea5ba4bbd8d47205a3682095cd650862054c1928d7481cb503c072810d9ad603be1948d6081cb503c199832d1ab5033e1dc81a281671a84b4c40998132352a057c0af1ad606b463b40af865a0cbc63d4099865a3542042c37328d6089c35480992e7e1b5c2b0861c80d3076c1b2404380de00140208069007602bc32180b30d36399c02184531732218406788c3082e3e6c0db83bd010a117c7bd94751f9d033e34d86431f1206dc0428f6528ea03cc7d78ef7174247e41904043800a01bc034803b008202cc733869b015e190c0ed809d24b2021402188c3082e3dec7cd947503a5010e002869b008201bc05786431cce027404286b70d7a3d947c48e5d04a251d421e8921124619dc7d78aa7122a269448688d7096a16f40bd8b8b157e176411881a903f2218c02194a0816737f44618e14815f3ec44618fd0810b403448b890d013602cc7c44069888e001402080692aae09a473380af0d6e190c13d8369019e027475080850136392c21e94a7172902be7098e691f9a1ae432494a71cd23e641398fcc81370eec047c09b201901be01790af011e001403780e5015e324c6fe833716ae3852057c0ef005e0104037808f000a039422981070c861adc5ef89d712de02bc680979901e63bda077c06f08a6023c00280e521ae54e402081070c861adc114802f1cce3e246f98cf92f323bb4077832b1e59042633d88dc81cb3a6c037c08f1cce001402081db01ca01bc709408f86d200be7338005008200bc8f980691732218408486430d6e04347ac8deb1eca1a6c20b81e1011d04362a38df31bfa06dc0cb896b138104267cc812b1c263de40e88fb0805f399c002804103b600bc21886b52b2e53b40848643013a4a44b7d927703c239747c496932ead04267cc8f7907763e647348f791f6206cc35c8413014100be733804103b6001401780e5813a4992067c26f1b5d00be7cc8e131cd23de4138802f00dd028e39080e4813b06dc0da8e54811b02146f5817d1c2102160bc817b1eed01be7d8815b1cd101866ee8039864a3732017d5571f9900160558005005e00ec461803908a604245cc886100c21adc321806f2176) (q (ReplayFast.packedGroup 6 0x331419987df19e5044e64581971cce3232080cb59020d03e600a810719d2062c76e4099990e0c9464440638a722e82014c02901f100be4509593117100561a8940f005e005400e83690412014a019c1011995005607a8195002a1a54856401586a2503c031802f01320054019863b0c8218e407a83e110a610aca3a897716da22a4ac988bf08065adc9519067064a3e9a019c43f0d6e587436381bd139a245419280331cce37c2019d6bf19b605c408980951f110056429835101ea0f84a078063028a190431d801528ea402c781401586a2503c03181450c760054a3a8dce802b399c4bb8351281e018c0a2863b0132181407a81e3006651d45ba8f13002a3c1a0a2c20906a2503c031802f087e58740de81451cce371a0a2c97706a2503c03186b70d8e272c9e3802f087e58740de809901ea078c73386051dda2d8477a8015028906061998dc082e7087410a86392ca500ce77f8ee91dee00cc77d41679df218ec77d415b8b061e7a0a2c1dd1df504ae7d8863b1f5d04a6131960f1c6502860de80a0824f04a468941259a8234846a3800d1a6903d61a8940f00e503ce6a08d2119b634d2077c69b0d3234b2071c1e70409037620e869b046501ce1b4803b00e502be69e902d1b0501ce03380630d6e181400f801d215e25dc733804303b601cc21f80af049a49944908915031e230c07740af837a357c1948d8480e734f41928d3480c70da4104801f015e03740398fbf12ee42bc1928f1700c60f840218da081bb230c03980b38652019c77d40af803e01cc0578fbf12ee02cc1f0832500c63c5a059c06f1b4102be039801f12ee0cb403483e10652018c77d407b9c36191c707407392ee01041f08853025501a60378d8c80bb16fc25485a1016e1434246818d0a3e04642b940558b060a5a029c053065a059a029ce65065238c200fc02f003e0154029802f00b9014e00f802f00a60156b8a8f1c80a700bc03d8f2700e602bc6eb813500a601545c3801d1c7a071c0348f2280f700bc03980af1bae014c00e8e3d00aa2e1c00f81e3002a01ec7904015882e1a6c21c86b919ba160c4e589cd13ae57fc9e3891512de4f0481680b308b601ac0dd83c10196037400a4073805e335c017801d1c7a03846eb807300a9014e00f802f1e4a199402a805301c63c9c0e387bb2a4655f4791821f1e423c7c248864721b5038e017805500a602bc6eb8417003e3c94332801d1c7a10e435c807b1e4233744e589cd13ae4f1c48a896f27824f0c22d8e85035e05c41db8160815f5c5c02ac02f015e3c9402a8f1d003a38f400f84252aae3c8c07389cb278e40b41e68f1a815f00bc02a8bef1e39015600e802f1c7a10e4764801f00aa375c0578f2501c63c8466d83331976245479383b71d0a27343c0923d062e3c8a071c02f003a38f40708cd706663c9c3dc85b10eea3a12057c02f003a38f40708cd70d3610e435c801f0cca02547908cdb066632ec48a8f27076e3a144e687810d92584c454857b028901560178ec9003e01541988cd706663a14ba18f268133533407a402f86d2007c04c802e80d3039c34d84390d72272c4e693c7122a01a204cc3e100c501a69e0824f00d24f0a031c853215a03cc5b6957d08061ebc093806311421d3445c402fa8ea007c00e8099005e0492034c16b2d3100be01782090856214c45886b107c201a44618ed91bca3d2c733812b19b6038ca348f5280d310ac42988b10d620f847668ddb1e72336c4898e6702564f1cae5402f841200bc21c885300d20f84733812b02b602bc76983331e9d02be31d961d037a02ba0adcf5306663b52095c665149100be35c8f4112ee00ba092ce3f0412001a090c3331c8d02660ca801e80d31a6c34b8dde8067160c092402f9e72376c0068ecc803f02540178455003e359c00e80331e4100be00f8f1d005e0176461803b1e4d00be00e801f1c7a3c746b3802f02b6375c180801f1ace00bc00e8e3d1e3a10e4793805d1e4a2fe434b8f23066621449f58ec880bb007c78e801f1ace007471e815b1bae007c6b3801d1c7a10c4a7694711e46099c78d401f86d2007c0958d6b118608246ba401f803a048400f8d370d7a01746b4977d00d235c200fc121003a34dc6b584390d7242bc6938d75003e25dc0208d6d02e600346ad842729d9007e34d8d6b01721b1c1db8099066627346ad8915003d0176a38805c815f02bc7944125837a45a207ccdc306663792057cf3506663b2a00ece9b024a02bc00e80f916b23c7207ccb5901f1007609281a11ace00740028f20803b00740c041a186d2060609280af1e3a06046b580051e71067e6c080051ef5049674d81250342067c05781a316b233a20d1c1a1015e067c5ab97151dba0cd47b641a1824a067c05791f3034231e4674801d008506865ab819f065e0c9c773419f9d360da407c418f8516366207cc0f916ae030a0a2c1450eea0e74410418b8c765e62057ce9b015d0606215911282e705cc32186491e9905ce6b7863b1ae105be323829480530c9401441478c1e4b7a057c06708aa02bc3f680c2815f02bc0a38ce70412335a0a3c0af028e2d5c679414784120c9466a40af815e0cac0a38b571e4d051e0ca8147041237920a3c4550d362cdc08386b704123b64bcd8915139a42b4a3a86b11e9e07dc31d86c4815f051c3f68455015e051c461806f0d62) (ReplayFast.packedGroup 6 0x3cd201fc6390c8200fc05b85a1064a10e400a801f019e399c035403f864a3d1a01cd40f00c6000c31c80530b96078c049869b066600b401f8039016a019404c40b58d361ae42c4832d0d923b544e58bb729d100e632080cf013202dc2d080391cce3bb204cc32d1d9d024e35c80150666371404c8cdd005a3732041c69b0d7200547bd815b1f061b242be805d1ee901ae7cd8cbb076e043c7534065816e01742d08f0900731a6c35c8cdd0072273201fc6b9002a3b7c2c18cdd2bfe272c4e693c7122a00fc9e040638096503c0034039922a5a7c0aa400380a601ac00180650072018c34d86991c29018e21c86b901961b1cb0e80b9139a06bc1db89152786020c031403981261a6c34c803904b9024e21c86b901961b1cb0e80b9139a06bc199832d076e245473a93c3016a0452032c04b000d000e0358053002a024c001869b0d3237ac04c86cb0af6077c33687eb01ca3e5c82a814a8007024c21c86b90d8e58744e689d7035e24544b780030196018c0cb80651dea05447414063802a018c77340cb81f20332001c0930d721b1c4eb896f139a245421c961d2baa0c1c2e5813503c60ccc01f80f9032e4f0cb4c817f02ea000c7338b608127012c00a81450126032c71d8e6b19b624544b489cd032e300472c88871ce1032e00a804b028a0ccc71985830d96275c4b781970319024e00a804b01260512041c1710cde086404180b51d0501ae016805280cb19bc041403f80d600541368b5b27865a6401f815f030e032c124405380ca014a050c04b002a397c0e78915139a039c73080950151014e029804b281e025407f86b9014237fc7dd8ef9001a3eba050c04b00a6503c04a80ff0d72005406f863b0202028448a89cd022202a47df411199ba02a4095410181be18ec02980950152380207fce311cca0ca471f40df812a503c02981c90096005408986b90d8e273448a80a11b92048470240979c62399472e80df012d02860b5818080a701940294083882e1a6c21c86b90446005405c961d0d8e0edc0d789cb139a2454119823502e20d541ac82e70432257c05a950b214101ee1dc80a080f300246dc405380a61ae408080952cd201ec07f807901063c347899419122624549e389cd2782039c0c881af1e2e09847824083882e1ae409a80831e0e2dd466e858313962734aff832d278e24540b093c081071ae4a0c8913122a4f1c4b489cd065a4f040cb8cdd1da239f40d781511dd901e60808053012a59a403d80ff08720ccc03c8fcf064a32ec7608f4f0772020c7cf4079acd201ec07f86b92832244c48a93c7139a0c949e086c701ce06bc32381111e8e01e47a9411180f659a407f9419122a25a435c89cd0d92244c9e393c1035e15ec20b97b5076e1fac2288117022202d40aa953104310446acf87eb10f20b7207fc4170d7200540888edf1dce03fc66e41118d7200540ad86c706663e04192863b003e5dec7c1407b8d72033403d8dcd1baa026466e407bacd2033407c86b901321b242bd83331c3601ec31d81111c39058611982890469043e3c2810e82b7105c34d801501ff272c4e689d7278e24544b793c104665ed40d78171076e058473b83331d3902664e589d7278e25bc9e08197035e0262029c0650096040400a8053028a056c07f804b283224544b4819702de06367338e2e82df0ccc7338e5882b7012c6d8863b0c8e36cc6d685a1022321dc53f405380a6012c0b78111012503fe73783331c69024e0258db51b5e03fc0fa4053806e012c049800780a6001a080c06502020254b3486390096005408986b90d8e273448a815b031705ac77c8181a8323b720b5ccdb01ba3ebc0c18f6482b704046e48e05281e04861948dda822736ac7188e5d02b63992080c065012a59a431c81010d7210e4aea86c72c3a27344eb891512de048407c9419032e044c7338eee824318e4b3486c7139a245409a8015019a018c9e196991dc22d6c773832d02d5040604a8639009605bc080811182221b2ca0781211c66160c71d4121864a04820b7c015028b393c1998e2c82270ccc7338f9e822327344eb891512de50640cb8e571c6a0c9471280831c8104060258db11b6a03fc073816f1b66198c6d640ff8096275c4b781971cce36a207cc4390d72104cb0e83d9035e0ee404c40cd802a09b204cc029013205440f78a14813306046db404b80962d5c04c40c9846e3e22009c8511d4a004c396903a81333a6ca0880c280eb0444364404baaae012a031c33319b63dea025d1f31d36012c35b81cd0201012e031941101f2114c0258ef903960f9c1b98a1100ea39fa025ce9b00c603e408984530132035cbcc82930c7205141f38257279a46f406680ff0192012c10e414596ae3eea04cc06301f20262089d7151a0503e6a0880631d3603e4667833716ae3c4a07cc331064a338204ccb591bfd018e0e684531d36044c04c81010d6e039c4e589cd135a2454a0c806301f10266089809916b2372204ccb592822044cb3c80988227026474d8455020e1adc31d80e7139a245408994192f32007400a87df066e3b9a089ce9b08aa041c07389d712de0264a07801d032e0cac85d8dd88133114c74d8015004e039c4e589cd135a245404c81c100c7095c0d7806281333a6c01380e7139a2454089801d28320262089ce9b004e039c4eb896f139a245400a81132832)))) (q (q (ReplayFast.packedGroup 6 0x3ebc7c48675087e16f40de949f0a663d94430809e807300b405586b71d3602540338dab1bfa003434c85830d8a190431d8dfb1bfe21448528dba805b00ec032803b0156381474d8e65205a248448a802d1f6a019c01c402d805a25dc7dd94191ed900fe0699418807b527c6aa4033836e026a006c9cb139a4f1c48a902d019100166a380051cd5002607a819f1b0a34c4a4f8d9e800752dc0198003001a002412280431b121ae401d8d9119ba272c9e38e67015d0036a078003008200cc0068d71007a0cb46d0403d81da0c946b1400d800603d4004803300ce00f40068d8106663572006c6b9082601ec019800d0156012a006c6b9006600341928e671abd00f6033800301ea00cc01e801f064a357201ec0090d72104c03d80670066000c8198d69064a357a004c0092b2e000c01e80330082351435b8d4101ea34e40048d21007e351c66e89cd122a5064aab8d42807f24fc004403d888a00260018e9b00660024a078d368013000c0198e9b1a7a015401e800301ea010401980531a82351469e8d390d6e012469b8009024a351c66e89d712de065c13e4009800600cc0208d450d6e03d469c803f2e6e03cc48a8969139a065c3648d3b1a6615ec0044049800600cc0248055865a351a024c00300660c940248d3480a7503c5ab80330006019c0298d611ad60ca46c8405380ce000c020803300a635c40a78da080a7000c019804b00ce1adc098800d806635b46ba800d1ab5012e693832d1a6101263dd800301ea010401986bd038e069c10f92350cee04b407492ed0d1a19046cd4047806e007469c404580aa3ed42be8fac8007019c0014043808201a201fc02501dd00661148018806f0d44039403383c601ba002c521000900960f18042802b13dc58c4013808a028a001d7150156000c0858033006e004c012803f008e1ae400a818b12264f1c1278433210d00fe0098033008e0282012c013000600fc01280128073336c77f40138006012c0198037012a014c08e8119002a048c07f86b9021600e421f824f124224540c58049002500e679c8ecd001a3d0201bc0330006012c6d580370072323c01f940f1bfa376c34c8188807f16648784039806600dc6478dc9066a381201bc03b006602546fe8e050b06012c6d586990006042c0918ddb087e06e2019c003021600dc01f80610d7210e4070824f124224540198cdb064a00e4a078cde806700dc03086b90006042c21c824f278e259ca4883b7124224549e181711396038401f8015198a50640cb8ccf198e32b407b805d006500e6030803f006e1a6c35c8003021610e412793c712ce52441db8921122a4f0c0b881732d320354070833305c200540618cc119e602c4a0c819700e2346401c8cfc80c3012c01f940f193d01765478106807f00dc001810b007e0254091803b0d7210e41278921278e259c03089150d3657fc02e941900d6245403193c280d73c4c2c18f0680c3245466d8333064a007c7a59419032e3d240b18f2c80bb0054773832d003d00fe01d80030096048c0034039838a047a01bc0030216012c00a8095006e00e435c843900d6093c9e3896700ea321c6e68699033500e6082805d190500de04a80030216005403c86b9087200dc12793c712ce048c03086992bfe15ec2be803f1b9636dc05b877f0072040a03cc03b0096000c6da8123065a369a03ac41506620c94bda8c8b19120ee4ba28c8c80d701ac64383371ba901ae1988333193100fe00a832500f208ba01bc003024600a2001c04b002a000c01b803f0d3602540358e3119923bdc76e86b90b0a01d2035c04b000600dc01f8095020a01ac35c808301ae5e5c8d3819d0b0a445405d8eaa810704143848d0080d7041402e8ca080a700540298e3119923bdc76e8eff0d722c244a1405380a61ae403581a92f2d01ae680800d1a0d014e34d80971942266448e9372807f00dc0018c8f1b9202540828dfd01b646f201bc0370096000c02980e1012a04a408291bc806f014c34d8003002a01ac35c80370106024c6668cc5007e1b242bd826b0fba41dc01380cf289e331a049c003006e0414192940f040e576a01bc0370107000c00a8083198a030cbbf959f195a0a3c430829b072e331a041c0030106030c199977f2b3e3304147886105360e5c67e4083802a0ccc679406b80a6012c0018c9d012a04143848ca480a7012c0018095020a014c02e83311b9a1a640c4940f1b85017609491bc80a7000c64383330076326201fc0e1139627344eb93c7122a25bc9e093c3283252440d78171024e0edca61400380a6000c2d387dd2bda3e5c33780f10eee5e9c40d40399b2e5d0a001c053000600e435c8095007e381477f8fb50d36336c4898915278e273436386c90c7215f47d6805d1f7e40b4032ce671f2100fe04a80390d72000c0298015007e1a6c0328ef71dba337420d89cd122a018c11940658d720034032806b10a24294755406b9f4a19040548fb080cb1ae434d86c7139a245406e806382e2004ea7683fb002500fe001940f0242372201cc00300a6012c6d58e310d3600b472e8157012d000e0298015000618e403186b9281e00e4014869b007e3b9c0168f0d00ca3c5c443805d1dea3c140cb857d172d019600a8ee7019e399c77a403f80a6000c031940f007200a421c8639005a00fc04183251e963d4c65d88870772) (q (ReplayFast.packedGroup 6 0x1a7c3688041906e0224aaf80528053115cb908f62803300e422b949b2e22018407481a700523d8c7d38fa5008201b434e894301b2245c4d380451e6e023ca4d84571ec65cb40128019106e0cf40449541265a014c7d483b703aa0832022c03b293621a4020402988ae5c440d380e900da5c4403086a71cce5c3c37c884300a600a408283bd235901060368cfe806f15e4071805e8007000c02080470306012a001c003008a00da014c0291e0100f61958054807300e435384571bd25bac02e8dad29365c1c36a8dfb1a56069c1df80eb007a36f202ec0390d4e5bacb838d2b00721a9cb788e0b08ae37a4704805d00d637ea02ec03908ae069c69586a72de2557ca4d808080a7014cb82805300ba5c847c3405d99ee0cc40338eea807f00fca07805c807f020c1948067007d023e08291aa80ff54e403f95ac81134fd4097408380760034002805480f301e404e8f988103076c0748e53242101be35295a880530b8c0148c9101ae381a004c00902f201ba014c029192101160bd80448053036406d802880f70fec84b406980d2069454c813280873fdc0214079813a06cc73440759d560ef4750407386c20022038c5a5001901a60d28069099e12dc8c04069a2ee130c9b4400fae5e124c9ea800e806700cc03497211f6901a60398fd100d238540388061006601d473584572f1600240358fce80e700cc034813b1c2901a6019970d1fa201a402a807306623c32039c03308ae00240388061029a5cb47e788370c7e0f3a034c07300e2018401980791cd619743338fd11f9e01ac034407980e618e40388061006601d470a8417174a3e6c1de8be9035e117c3338fce80eb06140194073aac200ca038d711006501be004817d1c35015602a806f195601c4a4d8d0700ea346422988bd014a47cc4308009193242ecb888cfd19020ef431f81b700e501c6038802680eb01d4b87805480eb199c02a4073811219e4047406f80aa01bcb888c8080df015435396f100f633f40d9806f067e01d40398d07077e10e40f18223048a009c0ed96db00f2417c490842f0212335203dc06f00ea01cc68383bf00e2009c03583cb1a3218e43228cc11a2221441e9908080f301cc683806f00d653b468c407582e205e4bb88c9880e75c8402a4071ae1a0152037c00908ae0152036d705001901ae31f806e80d3115c004403d8d4e1b5c32e83d32df60fec12c8563116d00a601e972100d237546e48029066e321a014c0291d363692014c0291a4a5c4401e4029805237240348bef00da3742014c06900d63744bbd802880df0efc0be83ca80db00f403597211b9101ae01e8e671b8e1aec22b8dc501022184acf802880d353dc01e40658b2e1a940ac8ab680c745248dc813723cd017e2bc912f03e24842021d0411fc6079482e402d8abe1a4a004c0091c9e00b4a4d8f6c805b010c01697111b0100b60168f8100861a9c0048e4f030a5bc46f786d51f0618e433885bd1eea052423e8a2b1ef500b6b7580428013010c004970d1f05002635d800919e600b47b680ab1bde010c02f8921122a420c7bd95f9015637bc490891521063dec2cb804280bf00246798283028500260168f6d087202ac6f78043001236040318f831766248448a910500be3e02031cd811bde010cb728f81034e05ec32e80430db248ac2d9864b1ee9000e0018e1880c3000c036405d8006339202ac0031a3d014e0018f94809f000c736404b80063672024c0031f55011e0018d7e808b000c7bf404380063e12020c0031a5d00fe0018cd2807b000c6e940398006383201bc0031bd900ce0018fd2805f000c687402d80065c847c240258d4e02b200fc07d096500760018198801b000c027400980065cd402740078a8a5a12002c771000700ec0028003281e52dc0034003812a000a002d40f296e00ec002800780ce030a002c095000e111c5f780050012565c13d80251aad0026b8a8007800e025403380a90081001e002803b000e230c004940f1ea5002619280671e2d001e01d80051f7e02cc0a04005a81e399c00380370156003400280091aed00160068005000e02acaab8009003e10ec01b80471af606f431d853910990036002844704f602ac00380372aae069c212800d018e00740168d4f0c8600940bc86b12df648aa016c60503b636a46fa8d29036a05f4908401d800a109400380ab2aae00b400e803d1a6500b630281db1a46190c01281b70d625bec92c401d8d3600ba006c4450009001eb8a80058156001c00288c300ce0254012810c801302540124005800e00ec055800d005a399c002814d003a0254004401d8d3635d479a802f003d00260128130800b007404a80250012001200ec01d1732114c4308033017a00fa019c69b1b3e3e7c017c643006500b669880252a4600a2006c007006e00ec0558d911eda38147a086430d362a740198e6521763e42003c00d118600ec0558e9b012a399c033800728ea53b40a983fb07d222f44308e291d3a1a247534007818200a40218007007201145b6885307c200b431d802f10c221340de8bf2808b3dec7b0813d1dcd00e601c8913278e40b45f940439c8e3cd400f949f1e9d00e6a0c802d864a3c4a006ce67005a00ec05580391d36025403380ff001a010c0a983e91cf20ca474440438c0a010c31d816706523cea021c69b0d6e1b142c180451e72) (ReplayFast.packedGroup 6 0x10a4120971b0405000e007806b00c2000c01a801d002200dc82e8029813202a4056855f005a00f40b497610135007601a800f015201f4b1595e71171003e05a807100d601840018035015a00740078093013a079c02993c900d20134011813e801f031c0548071020e01ac030801d112e2244000860f256e079c0079226803b01c400e8003018e00d403580ad24a64954928926500ba018c8978891018a000415e924f0762116402a401d8052000c01a80b5003a024c44b800e805300a403580350006018405a801d0126225c06380a900e2041c01c81f1229a450489f804b00662244000882706ba569450288d513fa4f44035806103e200d43b694c52272516489d4029806a000c05a801d012618e495a92b700ba019a00ec071006a02a40359485003614449828229003a158c04c80a9015a00a200ec0a900d600d403894850a2208a400d93050016112c0628099015a0af444185630061003e03580ad003a5e140d340078f0201d404480488007003c01a80a900d602b40018015000e00fc0508044808f051c932404580c2265401b403f81321444abc84930dea14ec0184007800602640078035015202b4003844b04ae4f3401f80450a7600a2022c563014900fe01a80ad0171001e0018035015a02e40358035000601c4022800f002a02b4003823d01f6599c06380a9007e011c0288ae504ae00dc03d806500c101460018099006a01ac05684930a762b14a9c807f2b0d011e9e690e500f6285a022c05100ed00fe01a80ad2cce0b42001c003006a02b40684003806a02b4001808328b5000e0358035015a00fc028805b012a000a01fc035015a0254249400f801e01ac59e8035015a599c054822903b61004205837b20ba410483a86b320f1003e2008229006a02b4054806b007e1444007403f8802101c20583af111a02da01cd225244e017488e402f9fee00ba001c0612cee000c01c400d80c2003401dc0ab228500a63499517008a2282004ce67015200a400480ad00d62b94249972f007d00a600480ad00ae5a14abc86f50c3e02a429e8229008d002603694630052188c05695090c3e388c3a080a700de00ec0068008808f01ac0ed401181020044047804724f1020e0418026815748a40f892b8802b0264b2f805b0bde151429d80150d261bd405781690156172205cc72701421242052c0990d26029417d86f5092102be02d816927b25aca017c099010e00bc01681e3017100be04c95090abe02843498061015e187a00cc019005d0296052815c80a748b491380532449010e0218060810344cc8988081226900160c985b90036001205cc16d0ace50ccab940138baa004a04fc085013d010601d800c800b0104002403d807a001205bd72b000901be037800480cb019400240b5ae060012012c025000902ce8f7800481635cb400240af8cd20012056c667000902ae32f80048153197400240a58d460012051c5ad000902862cb8004813f1b5400240998d9e0012046c6a900090216353800481071a94002406b8ce6001202ac39103ad00fe55b8004806b19c400240338b460012013c6d7000900360198027001900be2de863f0291009e017803300a90036035803f2e42340401d8055006a329401f80ab1926399c0068cf9004e527c68983332e62333201ac0352936340201ac453007e020c01a8ccc81072d5c199805480d700746764069a6125622033d13d113a4512031d25b00a6494a024ccb3196900ce0428089006500e6914922d008e4472008d285010649ea004c0992285000e0f181a7011a58bc4ca84910de6000c01c801100760022008c02f002246348c840118022079403480490ffe4a249d493a7272501269d19391274e4a1a01cc00328b6023408d8009005e4b8a001c99528b600e48a384910e62078c00180492c5e1b3c456404980722654b42962f03c6000c2d285a3037e002402485650ace018c3f7914a809326548a28067228100e60f18003007216940df401183e60044024806b2476516c921409da56e4ad402992bc813720ac4504099a5c6023c9634093812644fc8a380532281025e96792db00a64bc2048d5e70121024e04992cb00ba4b62049c069011e4b12048ce230761013e0488e5f2e42013a048c091194e0cdc1958e6f2eea3902048d705009d00462698010811f135400840898b020042042c58d0021020e267801081031334008406b89b20042034c4c90021019e262801080bb12f4008405389760042025c49d0021012626e8010808f136c00840458c5604e200ec4570039010635495fb009a4f62006d70d000b0034002803e807b199c367967080730244008402f8afe004200ec00d003900a628780690021007600e803e803311f4008c039008200bc0148049002200f433980191b0d010601780291456012201cc02f00525bac0244029ae4224fc0144005800a1fb40414011808200e401780112e023eb2020c0850073020c008c0110fda00a2008d7590d521b5400897a1083e5dc4bc2974b005e115c339889b112e0db40bb80bf018e0b44754402f805e5c1401c403dae1e00ba01cc039281e4fc201cd40f007200ec7a34039807200ec01e4039805e1694b81802f807600a60068005005d006600c803908ae00a47d38f711f861b443508040805300e4353869f281e00a40228e5b1e6e2a74b788fa8808b))) (q (ReplayFast.packedGroup 4 0x22c3e34005813201c400f81930dfa006c4e485c9005900060388003113a00d40358001000a024c59e8014800b000c01a806b015a03141ef80048003000c44a800100e2226c44e8035015201ac0568007001203141ef83e5057e041c023800b0146265404b8053104e00343078062801b4a6c00992c48017003430792d9244e4b6c005929a801b496c9089261249a002e40680728013000c44d889d006a02b40048092800f01c405680350006227400380931136002607d80b2800f000c01a80a900d603141e9800a80070254001400582ee5622001c085000e000c007806b00c2031c01a80a9015a009c002800900220032002c06100e2041c0db81b500fa0244002856704aa013c03c80fd003236a2006c027000e000c007806b00c200dc0148009a0f207ac7f14007810a00d400780ad2a12187c0358ff70ada1a4c28f8007006a01ac054806d2b6e5212003c03500d6003c017886b001202a40438e2300c201b41668007008200ea003c16500b200aa001c00f00d6018401a80a9015a000cb01952f000e0074113930900bd001e01a80a9001e388c44883b12a5e580c0358061018e02b40468099261201b40068579000e305a00ec003004e00460078035015254bc0109603112e01ac03080ad00e200dc2af8033005a4c240bb803d1066) (q (ReplayFast.packedGroup 2 0xc44d80350152001401184b301623ac40594005806a026400080ad00d602a400280a1000e002401696070962009405680a9006a02640008007014201ac0018005001200b42e487030dea00cc44d87c70165002611682270456010c984802a800f00cc2af80a100e2006c00b960709661a4c37986fb2c5a) (ReplayFast.packedGroup 0 0x13e02d401980a10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40513 : (runProg 6 (evenMask 217) (s40513,get4 s40513 0) p40513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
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
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h63 h80 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u127 (R u126 (R u124 Z3291 124) 126) 127)
  have good : Claims4 f s40513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2852,Z6034,(R u1 Z3 1)⟩,⟨Z593,Z3845,Z7121,Z593⟩,⟨(R u93 Z1487 93),Z4514,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2187,Z5142,Z2187,Z2187⟩⟩,⟨⟨(R u65 Z126 65),(R u127 Z3037 127),(R (R Z6318 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z925,Z4078,(R Z7369 u128 128),Z925⟩,⟨Z1735,Z4747,Z1735,Z1735⟩,⟨(R u45 Z2303 45),(R Z5322 u20 20),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z295,Z3424,(R Z6651 u128 128),Z295⟩,⟨(R Z1145 u88 88),Z4211,(R (R (R Z7487 u16 16) u80 80) u128 128),(R Z1145 u88 88)⟩,⟨Z1860,Z4850,Z1860,Z1860⟩,⟨(R u113 Z2514 113),Z5464,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z477,Z3644,Z6850,Z477⟩,⟨Z1357,Z4354,(R Z7753 u128 128),Z1357⟩,⟨Z2043,Z4987,Z2043,Z2043⟩,⟨(R u124 Z2672 124),Z5634,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z2891 u88 88) u128 128),Z6102,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z3979,(R (R Z7189 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z4539,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2223,(R Z5193 u20 20),Z2223,Z2223⟩⟩,⟨⟨Z173,(R (R u124 Z3100 124) u128 128),Z6375,Z173⟩,⟨Z971,Z4107,(R (R Z7405 u16 16) u80 80),Z971⟩,⟨(R Z1787 u39 39),Z4773,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u45 Z2338 45),(R Z5354 u20 20),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u103 Z335 103),Z3462,Z6753,(R u103 Z335 103)⟩,⟨(R Z1198 u88 88),Z4240,Z7534,(R Z1198 u88 88)⟩,⟨Z1924,Z4904,Z1924,Z1924⟩,⟨(R u49 Z2531 49),Z5512,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z503,Z3694,Z6878,Z503⟩,⟨Z1389,Z4386,Z7797,Z1389⟩,⟨(R u103 Z2063 103),Z5043,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2757,Z5694,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2971 u62 62),(R (R Z6174 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z721 u80 80),Z4008,(R Z7264 u128 128),(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),Z4600,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2247,Z5228,Z2247,Z2247⟩⟩,⟨⟨Z190,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z6498,Z190⟩,⟨Z1030,Z4146,(R (R Z7442 u16 16) u80 80),Z1030⟩,⟨Z1824,(R Z4795 u20 20),Z1824,Z1824⟩,⟨Z2452,(R Z5399 u20 20),Z2452,Z2452⟩⟩,⟨⟨(R u24 Z363 24),Z3531,(R (R Z6784 u16 16) u80 80),(R u24 Z363 24)⟩,⟨(R u29 Z1266 29),(R Z4288 u20 20),Z7613,(R u29 Z1266 29)⟩,⟨Z1961,Z4928,Z1961,Z1961⟩,⟨(R u49 Z2586 49),Z5538,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z536,Z3737,(R Z6958 u128 128),Z536⟩,⟨(R (R Z1437 u20 20) u60 60),Z4428,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2115 109),(R Z5084 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2778 126),Z5743,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨Z88,Z2999,Z6238,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z4035,(R (R Z7304 u16 16) u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1655 u80 80) u128 128),Z4675,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u124 Z2276 124),Z5262,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z268,Z3352,Z6574,Z268⟩,⟨Z1091,Z4172,(R (R Z7461 u16 16) u80 80),Z1091⟩,⟨Z1840,Z4819,Z1840,Z1840⟩,⟨(R u49 Z2493 49),Z5436,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3591,(R Z6817 u128 128),(R u1 Z420 1)⟩,⟨Z1327,Z4321,Z7714,Z1327⟩,⟨(R u103 Z2006 103),Z4955,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2628,Z5594,Z2628,Z2628⟩⟩,⟨⟨Z564,Z3797,(R (R Z7068 u16 16) u80 80),Z564⟩,⟨(R u124 Z1455 124),Z4470,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2164,Z5109,Z2164,Z2164⟩,⟨(R u103 Z2823 103),Z5962,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u24 Z2856 24),Z6046,(R u1 Z8 1)⟩,⟨Z600,Z3854,Z7153,Z600⟩,⟨(R u93 Z1493 93),Z4519,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2197,Z5150,Z2197,Z2197⟩⟩,⟨⟨(R u65 Z130 65),Z3045,(R (R Z6334 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z932,Z4084,(R Z7376 u128 128),Z932⟩,⟨Z1750,Z4754,Z1750,Z1750⟩,⟨(R u109 Z2315 109),(R Z5329 u20 20),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z299,Z3432,(R Z6670 u128 128),Z299⟩,⟨(R u24 Z1149 24),Z4216,Z7495,(R u24 Z1149 24)⟩,⟨Z1864,Z4859,Z1864,Z1864⟩,⟨(R u113 Z2518 113),Z5475,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z486,Z3651,Z6856,Z486⟩,⟨Z1362,Z4370,(R Z7765 u128 128),Z1362⟩,⟨Z2047,Z5003,Z2047,Z2047⟩,⟨Z2681,Z5654,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u113 Z2921 113),Z6118,(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z3986 u20 20),(R (R Z7194 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z4562,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2230,(R Z5204 u20 20),Z2230,Z2230⟩⟩,⟨⟨Z177,(R (R u124 Z3104 124) u128 128),Z6394,Z177⟩,⟨Z983,(R Z4126 u20 20),(R (R Z7409 u16 16) u80 80),Z983⟩,⟨(R u103 Z1796 103),Z4778,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2359 109),(R Z5363 u20 20),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3489,Z6758,(R u103 Z342 103)⟩,⟨(R u24 Z1205 24),(R Z4260 u20 20),Z7548,(R u24 Z1205 24)⟩,⟨Z1936,Z4909,Z1936,Z1936⟩,⟨(R u113 Z2552 113),Z5521,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z509,Z3712,(R Z6900 u128 128),Z509⟩,⟨Z1406,Z4399,(R Z7802 u128 128),Z1406⟩,⟨Z2067,Z5061,Z2067,Z2067⟩,⟨Z2763,Z5711,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z2976 124),Z6190,(R u1 Z45 1)⟩,⟨Z742,Z4013,(R Z7277 u128 128),Z742⟩,⟨(R u93 Z1590 93),Z4607,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2255,Z5236,Z2255,Z2255⟩⟩,⟨⟨Z194,Z3319,Z6534,Z194⟩,⟨(R Z1037 u88 88),Z4151,(R (R Z7446 u16 16) u80 80),(R Z1037 u88 88)⟩,⟨Z1828,Z4802,Z1828,Z1828⟩,⟨(R Z2459 u16 16),Z5418,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u24 Z372 24),Z3555,(R (R Z6788 u16 16) u80 80),(R u24 Z372 24)⟩,⟨(R u93 Z1287 93),(R Z4294 u20 20),Z7688,(R u93 Z1287 93)⟩,⟨Z1965,(R Z4937 u20 20),Z1965,Z1965⟩,⟨(R u49 Z2590 49),Z5552,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z543,Z3756,Z7002,Z543⟩,⟨(R u124 Z1443 124),Z4442,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2133,Z5091,Z2133,Z2133⟩,⟨Z2787,Z5774,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3022 u60 60) u63 63),Z6262,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4055,Z7309,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,Z4680,Z1659,Z1659⟩,⟨Z2281,Z5279,Z2281,Z2281⟩⟩,⟨⟨Z276,Z3359,Z6594,Z276⟩,⟨Z1101,Z4176,(R (R Z7468 u16 16) u80 80),Z1101⟩,⟨Z1848,Z4827,Z1848,Z1848⟩,⟨(R u49 Z2497 49),Z5443,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3615,Z6832,(R u65 Z441 65)⟩,⟨Z1335,Z4327,Z7735,Z1335⟩,⟨(R u103 Z2013 103),Z4967,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2652 u20 20) u60 60),Z5602,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z569,Z3813,(R (R Z7080 u16 16) u80 80),Z569⟩,⟨(R u124 Z1459 124),Z4476,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2173,Z5117,Z2173,Z2173⟩,⟨(R u127 Z2831 127),Z5986,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u24 Z2860 24),Z6066,(R u1 Z15 1)⟩,⟨Z607,Z3861,(R (R Z7173 u16 16) u80 80),Z607⟩,⟨Z1500,Z4528,Z1500,Z1500⟩,⟨Z2210,Z5158,Z2210,Z2210⟩⟩,⟨⟨Z159,(R u124 Z3086 124),(R (R Z6343 u16 16) u80 80),Z159⟩,⟨(R Z957 u20 20),Z4095,(R Z7382 u128 128),(R Z957 u20 20)⟩,⟨Z1759,Z4758,Z1759,Z1759⟩,⟨(R u109 Z2326 109),(R Z5336 u20 20),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3439,(R Z6706 u128 128),(R Z323 u39 39)⟩,⟨Z1160,Z4227,Z7522,Z1160⟩,⟨Z1868,Z4864,Z1868,Z1868⟩,⟨(R u49 Z2523 49),Z5489,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z495,Z3671,(R Z6862 u128 128),Z495⟩,⟨Z1369,Z4378,Z7771,Z1369⟩,⟨(R Z2053 u39 39),Z5008,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2714 113),Z5659,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2934 113),Z6138,(R u65 Z32 65)⟩,⟨(R Z693 u16 16),Z3992,(R (R Z7199 u16 16) u80 80),(R Z693 u16 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4568,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2237 u111 111),Z5211,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z181,(R (R u126 (R Z3207 u125 125) 126) u128 128),Z6418,Z181⟩,⟨Z988,Z4131,(R (R Z7421 u16 16) u80 80),Z988⟩,⟨(R u103 Z1810 103),(R Z4786 u20 20),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z5373 u20 20),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u103 Z346 103),Z3496,Z6769,(R u103 Z346 103)⟩,⟨(R u24 Z1215 24),(R Z4267 u20 20),Z7589,(R u24 Z1215 24)⟩,⟨Z1946,Z4917,Z1946,Z1946⟩,⟨(R u113 Z2556 113),Z5526,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z513,Z3719,(R Z6916 u128 128),Z513⟩,⟨Z1410,Z4404,Z7823,Z1410⟩,⟨Z2072,Z5066,Z2072,Z2072⟩,⟨Z2770,Z5719,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 (R u124 Z2984 124) 126),Z6206,(R u65 Z65 65)⟩,⟨Z767,Z4023,(R (R Z7296 u16 16) u80 80),Z767⟩,⟨(R u127 (R u93 Z1594 93) 127),Z4652,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2267 u60 60),Z5247,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3324,Z6546,(R u65 Z233 65)⟩,⟨(R Z1041 u88 88),Z4156,(R (R Z7451 u16 16) u80 80),(R Z1041 u88 88)⟩,⟨Z1832,Z4807,Z1832,Z1832⟩,⟨(R (R Z2482 u111 111) u128 128),Z5422,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z392,Z3574,(R (R (R Z6792 u16 16) u80 80) u128 128),Z392⟩,⟨Z1307,(R Z4300 u20 20),Z7693,Z1307⟩,⟨Z1969,(R Z4941 u20 20),Z1969,Z1969⟩,⟨(R u113 Z2604 113),Z5572,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z547,Z3761,Z7017,Z547⟩,⟨Z1447,Z4447,Z1447,Z1447⟩,⟨Z2151,Z5096,Z2151,Z2151⟩,⟨(R u127 Z2815 127),Z5803,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3028 124),Z6282,(R u1 Z102 1)⟩,⟨(R Z906 u20 20),Z4062,Z7318,(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4733,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2285 124),Z5299,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z286,Z3378,Z6606,Z286⟩,⟨(R u24 Z1111 24),Z4199,(R (R Z7476 u16 16) u80 80),(R u24 Z1111 24)⟩,⟨Z1852,Z4832,Z1852,Z1852⟩,⟨(R u49 Z2505 49),Z5448,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z459,Z3620,Z6839,Z459⟩,⟨Z1347,Z4332,Z7741,Z1347⟩,⟨(R (R u103 Z2024 103) u111 111),Z4973,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2661,Z5610,Z2661,Z2661⟩⟩,⟨⟨Z579,Z3818,Z7085,Z579⟩,⟨(R u29 Z1473 29),Z4491,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2178,Z5127,Z2178,Z2178⟩,⟨Z2842,Z6002,Z2842,Z2842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2878,Z6086,(R u65 Z20 65)⟩,⟨Z615,Z3881,Z7180,Z615⟩,⟨(R u29 Z1505 29),Z4534,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2215,Z5173,Z2215,Z2215⟩⟩,⟨⟨(R Z165 u20 20),(R u124 Z3093 124),Z6358,(R Z165 u20 20)⟩,⟨Z962,Z4102,(R (R Z7401 u16 16) u80 80),Z962⟩,⟨Z1763,Z4764,Z1763,Z1763⟩,⟨(R u45 Z2331 45),(R Z5345 u20 20),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3455,(R Z6730 u128 128),(R u103 Z330 103)⟩,⟨Z1193,Z4234,Z7527,Z1193⟩,⟨(R u109 (R u103 Z1899 103) 109),Z4885,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2527 49),Z5499,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z499,Z3679,Z6866,Z499⟩,⟨Z1383,Z4382,Z7788,Z1383⟩,⟨(R u103 Z2059 103),Z5025,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2734,Z5674,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z2967 u60 60) u62 62),Z6158,(R u1 Z37 1)⟩,⟨Z715,Z4002,Z7240,Z715⟩,⟨(R u29 Z1556 29),Z4575,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2242,Z5217,Z2242,Z2242⟩⟩,⟨⟨Z186,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z6438,Z186⟩,⟨Z1023,Z4138,(R (R Z7436 u16 16) u80 80),Z1023⟩,⟨Z1820,(R Z4790 u20 20),Z1820,Z1820⟩,⟨(R u45 Z2386 45),(R Z5378 u20 20),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u24 Z356 24),Z3503,(R (R Z6779 u16 16) u80 80),(R u24 Z356 24)⟩,⟨(R u24 (R Z1224 u20 20) 24),(R Z4274 u20 20),(R Z7596 u128 128),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z1950,Z4924,Z1950,Z1950⟩,⟨(R u49 Z2576 49),Z5533,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z524,Z3726,(R (R Z6941 u16 16) u80 80),Z524⟩,⟨Z1414,Z4422,Z7828,Z1414⟩,⟨Z2082,(R Z5074 u20 20),Z2082,Z2082⟩,⟨(R u126 Z2774 126),Z5733,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z2988 124),(R Z6230 u128 128),(R u65 Z69 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4030,(R (R Z7300 u16 16) u80 80),(R (R Z774 u80 80) u111 111)⟩,⟨(R u24 Z1624 24),Z4658,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u124 Z2271 124),Z5254,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z262,Z3337,(R Z6565 u128 128),Z262⟩,⟨(R u93 Z1076 93),Z4167,(R (R Z7455 u16 16) u80 80),(R u93 Z1076 93)⟩,⟨Z1836,Z4814,Z1836,Z1836⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z5427,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3581,Z6801,(R (R Z404 u80 80) u88 88)⟩,⟨Z1321,Z4316,(R Z7704 u128 128),Z1321⟩,⟨Z1973,(R Z4947 u20 20),Z1973,Z1973⟩,⟨(R u113 Z2614 113),Z5589,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z560,Z3767,Z7039,Z560⟩,⟨Z1451,Z4452,Z1451,Z1451⟩,⟨Z2158,Z5103,Z2158,Z2158⟩,⟨(R u103 Z2819 103),Z5853,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 (R u124 Z3032 124) 127),(R (R Z6306 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z921,Z4072,Z7354,Z921⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2297 45),(R Z5316 u20 20),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z290,Z3408,(R Z6626 u128 128),Z290⟩,⟨Z1140,Z4206,(R (R (R Z7482 u16 16) u80 80) u128 128),Z1140⟩,⟨Z1856,Z4840,Z1856,Z1856⟩,⟨(R u113 Z2510 113),Z5457,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z471,Z3637,Z6843,Z471⟩,⟨Z1353,Z4347,Z7748,Z1353⟩,⟨(R (R u103 Z2029 103) u111 111),Z4981,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2667,Z5619,Z2667,Z2667⟩⟩,⟨⟨(R Z587 u16 16),Z3825,Z7091,(R Z587 u16 16)⟩,⟨(R u29 Z1483 29),Z4496,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2183,Z5134,Z2183,Z2183⟩,⟨Z2848,(R Z6025 u128 128),Z2848,Z2848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u24 Z2853 24),Z6038,(R u1 Z4 1)⟩,⟨Z594,Z3847,(R Z7136 u128 128),Z594⟩,⟨(R u93 Z1489 93),Z4515,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2188,Z5143,Z2188,Z2188⟩⟩,⟨⟨(R u65 Z127 65),(R u127 Z3038 127),(R (R Z6322 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z926,Z4079,Z7370,Z926⟩,⟨Z1736,Z4751,Z1736,Z1736⟩,⟨(R u45 Z2306 45),(R Z5323 u20 20),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z296,Z3427,Z6658,Z296⟩,⟨Z1146,Z4212,(R (R (R Z7488 u16 16) u80 80) u128 128),Z1146⟩,⟨Z1861,Z4852,Z1861,Z1861⟩,⟨(R u113 Z2515 113),Z5466,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z478,Z3645,Z6853,Z478⟩,⟨Z1358,Z4355,Z7760,Z1358⟩,⟨Z2044,Z4991,Z2044,Z2044⟩,⟨Z2673,Z5639,Z2673,Z2673⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2892 u88 88) u128 128),Z6106,(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z3980,(R (R Z7191 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z4540,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2224,(R Z5198 u20 20),Z2224,Z2224⟩⟩,⟨⟨Z174,(R (R u124 Z3101 124) u128 128),Z6378,Z174⟩,⟨Z972,Z4108,(R (R Z7406 u16 16) u80 80),Z972⟩,⟨(R Z1788 u39 39),Z4774,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 Z2356 109),(R Z5357 u20 20),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3463,Z6754,(R u103 Z336 103)⟩,⟨(R Z1199 u88 88),(R Z4254 u20 20),(R Z7538 u128 128),(R Z1199 u88 88)⟩,⟨Z1925,(R Z4905 u20 20),Z1925,Z1925⟩,⟨(R u49 Z2532 49),Z5514,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z506,Z3707,(R Z6880 u128 128),Z506⟩,⟨Z1394,Z4387,Z7798,Z1394⟩,⟨(R u103 Z2064 103),Z5047,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2758 u62 62),Z5698,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z2972 u60 60) u62 62),(R (R Z6175 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z722,Z4010,Z7266,Z722⟩,⟨(R u93 Z1581 93),Z4602,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2249,Z5229,Z2249,Z2249⟩⟩,⟨⟨Z191,Z3284,Z6502,Z191⟩,⟨Z1031,Z4147,(R (R (R Z7443 u16 16) u80 80) u128 128),Z1031⟩,⟨Z1825,Z4799,Z1825,Z1825⟩,⟨Z2456,(R Z5403 u20 20),Z2456,Z2456⟩⟩,⟨⟨(R u24 Z365 24),Z3545,(R (R Z6785 u16 16) u80 80),(R u24 Z365 24)⟩,⟨Z1278,(R Z4290 u20 20),Z7614,Z1278⟩,⟨Z1962,Z4930,Z1962,Z1962⟩,⟨(R u49 Z2587 49),Z5542,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z539,Z3738,(R Z6970 u128 128),Z539⟩,⟨(R (R Z1438 u20 20) u60 60),Z4430,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2116 109),Z5088,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2779,Z5754,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3019,Z6242,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4036,(R (R Z7305 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z4676,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2277,Z5263,Z2277,Z2277⟩⟩,⟨⟨Z269,Z3353,Z6578,Z269⟩,⟨Z1095,Z4173,(R (R Z7462 u16 16) u80 80),Z1095⟩,⟨Z1845,Z4820,Z1845,Z1845⟩,⟨(R u49 Z2494 49),Z5437,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z429,Z3595,Z6829,Z429⟩,⟨Z1328,Z4322,(R Z7717 u128 128),Z1328⟩,⟨(R u103 Z2007 103),Z4960,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2649 u60 60),Z5598,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z565,Z3799,(R (R Z7073 u16 16) u80 80),Z565⟩,⟨Z1456,Z4471,Z1456,Z1456⟩,⟨Z2166,Z5110,Z2166,Z2166⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z5970 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2857,Z6050,(R u1 Z9 1)⟩,⟨Z601,Z3855,Z7156,Z601⟩,⟨(R u93 Z1494 93),Z4520,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2198,Z5151,Z2198,Z2198⟩⟩,⟨⟨Z139,(R u124 Z3080 124),(R (R Z6339 u16 16) u80 80),Z139⟩,⟨Z933,Z4087,Z7378,Z933⟩,⟨Z1752,Z4755,Z1752,Z1752⟩,⟨(R u109 Z2317 109),(R Z5330 u20 20),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z300,Z3433,Z6690,Z300⟩,⟨(R u24 Z1154 24),Z4219,Z7513,(R u24 Z1154 24)⟩,⟨Z1865,Z4861,Z1865,Z1865⟩,⟨(R u113 Z2519 113),Z5476,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z489,Z3653,Z6857,Z489⟩,⟨Z1363,Z4372,(R Z7767 u128 128),Z1363⟩,⟨Z2048,Z5005,Z2048,Z2048⟩,⟨(R u49 Z2682 49),Z5656,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u113 Z2927 113),Z6126,(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z3988 u20 20),(R (R Z7195 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4563,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2231,Z5208,Z2231,Z2231⟩⟩,⟨⟨Z178,(R u126 Z3201 126),(R Z6398 u128 128),Z178⟩,⟨Z984,(R Z4127 u20 20),(R (R (R Z7410 u16 16) u80 80) u128 128),Z984⟩,⟨(R u103 Z1797 103),Z4780,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 Z2360 109),(R Z5364 u20 20),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z343,Z3491,Z6761,Z343⟩,⟨(R u24 Z1209 24),(R Z4262 u20 20),(R Z7551 u128 128),(R u24 Z1209 24)⟩,⟨Z1937,Z4911,Z1937,Z1937⟩,⟨(R u113 Z2553 113),Z5522,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z510,Z3715,(R (R Z6902 u16 16) u80 80),Z510⟩,⟨Z1407,Z4400,(R Z7814 u128 128),Z1407⟩,⟨Z2069,Z5062,Z2069,Z2069⟩,⟨Z2764,Z5712,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z2978 126),Z6194,(R u65 Z62 65)⟩,⟨(R Z746 u16 16),Z4015,(R Z7291 u128 128),(R Z746 u16 16)⟩,⟨(R u93 Z1591 93),Z4608,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2257,Z5238,Z2257,Z2257⟩⟩,⟨⟨(R u1 Z195 1),Z3320,Z6538,(R u1 Z195 1)⟩,⟨(R Z1038 u88 88),Z4152,(R (R Z7447 u16 16) u80 80),(R Z1038 u88 88)⟩,⟨Z1829,Z4803,Z1829,Z1829⟩,⟨(R Z2460 u16 16),Z5419,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z380,Z3564,(R (R Z6789 u16 16) u80 80),Z380⟩,⟨(R u93 Z1292 93),(R Z4296 u20 20),Z7689,(R u93 Z1292 93)⟩,⟨Z1966,(R Z4938 u20 20),Z1966,Z1966⟩,⟨(R u49 Z2591 49),Z5555,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z544,Z3758,(R Z7008 u128 128),Z544⟩,⟨Z1444,Z4443,Z1444,Z1444⟩,⟨Z2136,Z5092,Z2136,Z2136⟩,⟨(R Z2810 u39 39),Z5775,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3023 u60 60),Z6266,(R u1 Z99 1)⟩,⟨Z883,Z4056,Z7310,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4694,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2282 124),Z5281,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z277,Z3372,(R Z6598 u128 128),Z277⟩,⟨(R u24 Z1106 24),(R Z4191 u20 20),(R (R Z7472 u16 16) u80 80),(R u24 Z1106 24)⟩,⟨Z1849,Z4828,Z1849,Z1849⟩,⟨(R u49 Z2498 49),Z5444,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3616,Z6834,(R u65 Z446 65)⟩,⟨Z1341,Z4328,Z7736,Z1341⟩,⟨(R u103 Z2015 103),Z4968,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2653 u20 20) u60 60),Z5603,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z573,Z3814,(R (R (R Z7081 u16 16) u80 80) u128 128),Z573⟩,⟨(R u29 Z1468 29),Z4479,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2175,Z5118,Z2175,Z2175⟩,⟨(R u127 (R u103 Z2833 103) 127),Z5990,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2867,Z6070,(R u1 Z16 1)⟩,⟨Z611,Z3866,Z7175,Z611⟩,⟨(R u29 Z1501 29),Z4530,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2211,Z5159,Z2211,Z2211⟩⟩,⟨⟨(R Z162 u20 20),(R u124 Z3087 124),(R (R (R Z6346 u16 16) u80 80) u128 128),(R Z162 u20 20)⟩,⟨(R Z958 u20 20),Z4096,(R Z7396 u128 128),(R Z958 u20 20)⟩,⟨Z1760,Z4759,Z1760,Z1760⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z5340 u20 20),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R Z325 u39 39),Z3451,(R Z6710 u128 128),(R Z325 u39 39)⟩,⟨Z1167,Z4228,Z7524,Z1167⟩,⟨Z1869,Z4869,Z1869,Z1869⟩,⟨(R u49 Z2524 49),Z5490,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z496,Z3672,Z6863,Z496⟩,⟨Z1370,Z4379,(R Z7775 u128 128),Z1370⟩,⟨(R Z2055 u39 39),Z5014,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2719 113),Z5666,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2939 113),Z6142,(R u65 Z34 65)⟩,⟨(R Z694 u16 16),Z3994,(R (R Z7200 u16 16) u80 80),(R Z694 u16 16)⟩,⟨Z1553,Z4570,Z1553,Z1553⟩,⟨(R Z2238 u111 111),Z5213,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z183,(R (R u126 (R Z3208 u125 125) 126) u128 128),Z6422,Z183⟩,⟨Z1017,Z4134,(R (R (R Z7422 u16 16) u80 80) u128 128),Z1017⟩,⟨Z1815,(R Z4787 u20 20),Z1815,Z1815⟩,⟨(R u109 Z2364 109),(R Z5375 u20 20),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z347,Z3498,Z6771,Z347⟩,⟨(R u24 Z1216 24),(R Z4270 u20 20),Z7590,(R u24 Z1216 24)⟩,⟨Z1947,(R Z4921 u20 20),Z1947,Z1947⟩,⟨(R u113 Z2557 113),Z5527,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z518,Z3722,(R Z6931 u128 128),Z518⟩,⟨Z1411,Z4405,Z7824,Z1411⟩,⟨Z2074,Z5067,Z2074,Z2074⟩,⟨(R u126 Z2771 126),Z5720,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 (R u124 Z2985 124) 126),Z6210,(R u65 Z66 65)⟩,⟨(R Z771 u80 80),Z4024,(R (R Z7297 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z4654,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2268 u60 60),Z5248,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z244,Z3327,Z6554,Z244⟩,⟨(R u29 Z1044 29),Z4162,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u29 Z1044 29)⟩,⟨Z1833,Z4808,Z1833,Z1833⟩,⟨(R (R Z2483 u80 80) u111 111),Z5424,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3575,Z6796,(R (R Z400 u80 80) u88 88)⟩,⟨Z1309,Z4313,(R Z7696 u128 128),Z1309⟩,⟨Z1970,(R Z4942 u20 20),Z1970,Z1970⟩,⟨(R u113 Z2605 113),Z5573,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z548,Z3762,(R Z7021 u128 128),Z548⟩,⟨(R u124 Z1448 124),Z4448,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2152,Z5097,Z2152,Z2152⟩,⟨(R u103 Z2816 103),Z5807,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3029 124),(R Z6290 u128 128),(R u1 Z103 1)⟩,⟨(R Z907 u20 20),Z4066,(R Z7319 u128 128),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4735 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2287 124),Z5303,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z287,Z3382,Z6614,Z287⟩,⟨Z1114,Z4200,(R (R Z7477 u16 16) u80 80),Z1114⟩,⟨Z1853,Z4834,Z1853,Z1853⟩,⟨(R u113 Z2506 113),Z5449,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z463,Z3632,Z6840,Z463⟩,⟨Z1348,Z4334,Z7742,Z1348⟩,⟨(R (R u103 Z2025 103) u111 111),Z4974,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u124 Z2662 124),Z5611,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z580,Z3821,Z7086,Z580⟩,⟨(R u29 Z1475 29),Z4492,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2179,Z5129,Z2179,Z2179⟩,⟨(R u24 Z2844 24),Z6014,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2887 u128 128),Z6090,(R u65 Z21 65)⟩,⟨(R Z616 u80 80),Z3922,Z7181,(R Z616 u80 80)⟩,⟨(R u29 Z1506 29),Z4535,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2217,Z5174,Z2217,Z2217⟩⟩,⟨⟨(R Z166 u20 20),(R u124 Z3094 124),Z6362,(R Z166 u20 20)⟩,⟨Z967,Z4103,(R (R Z7402 u16 16) u80 80),Z967⟩,⟨Z1765,(R Z4768 u20 20),Z1765,Z1765⟩,⟨(R u45 Z2333 45),(R Z5347 u20 20),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z332,Z3456,(R Z6747 u128 128),Z332⟩,⟨(R Z1195 u88 88),Z4235,(R Z7530 u128 128),(R Z1195 u88 88)⟩,⟨(R u109 Z1905 109),Z4889,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2528 49),Z5509,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z500,Z3689,(R Z6868 u128 128),Z500⟩,⟨Z1384,Z4383,(R Z7790 u128 128),Z1384⟩,⟨(R u103 Z2060 103),Z5036,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2750,Z5676,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2968 u60 60) u62 62),Z6162,(R u1 Z38 1)⟩,⟨(R Z718 u80 80),Z4004,Z7249,(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),Z4576,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2243,Z5218,Z2243,Z2243⟩⟩,⟨⟨Z187,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6442,Z187⟩,⟨Z1024,Z4139,(R (R Z7437 u16 16) u80 80),Z1024⟩,⟨Z1821,(R Z4792 u20 20),Z1821,Z1821⟩,⟨(R u45 Z2395 45),(R Z5386 u20 20),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z357,Z3505,(R (R Z6780 u16 16) u80 80),Z357⟩,⟨(R u24 (R Z1226 u20 20) 24),(R Z4276 u20 20),(R Z7604 u128 128),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z1951,Z4925,Z1951,Z1951⟩,⟨(R u49 Z2577 49),Z5535,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z525,Z3729,(R (R Z6944 u16 16) u80 80),Z525⟩,⟨Z1416,Z4423,(R Z7829 u128 128),Z1416⟩,⟨Z2083,(R Z5077 u20 20),Z2083,Z2083⟩,⟨(R u126 Z2775 126),Z5734,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z2989 126),(R Z6231 u128 128),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4031,(R (R Z7301 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1629 u16 16),Z4659,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2272,Z5258,Z2272,Z2272⟩⟩,⟨⟨Z263,Z3339,(R Z6566 u128 128),Z263⟩,⟨(R u93 Z1077 93),Z4168,(R (R Z7458 u16 16) u80 80),(R u93 Z1077 93)⟩,⟨Z1837,Z4815,Z1837,Z1837⟩,⟨(R u49 Z2490 49),Z5431,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3582,Z6802,(R (R Z405 u80 80) u88 88)⟩,⟨Z1322,Z4317,Z7705,Z1322⟩,⟨Z1974,Z4952,Z1974,Z1974⟩,⟨(R u113 Z2615 113),Z5591,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z561,Z3793,(R (R Z7053 u16 16) u80 80),Z561⟩,⟨(R u124 Z1452 124),Z4454,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2159,Z5104,Z2159,Z2159⟩,⟨Z2820,Z5879,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3033 124),(R (R Z6310 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z922,Z4074,Z7356,Z922⟩,⟨Z1712,Z4740,Z1712,Z1712⟩,⟨(R u45 Z2298 45),(R Z5317 u20 20),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z291,Z3413,Z6630,Z291⟩,⟨(R Z1142 u88 88),Z4207,(R (R Z7484 u16 16) u80 80),(R Z1142 u88 88)⟩,⟨Z1857,Z4843,Z1857,Z1857⟩,⟨(R u113 Z2511 113),Z5458,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z472,Z3639,(R Z6847 u128 128),Z472⟩,⟨Z1354,Z4350,Z7749,Z1354⟩,⟨Z2030,Z4984,Z2030,Z2030⟩,⟨(R u124 Z2668 124),Z5621,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z588 u16 16),Z3830,Z7092,(R Z588 u16 16)⟩,⟨(R u93 Z1484 93),Z4498,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2184,Z5138,Z2184,Z2184⟩,⟨(R u24 Z2849 24),(R Z6026 u128 128),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2854,(R (R Z6042 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z595,Z3849,(R Z7144 u128 128),Z595⟩,⟨(R u93 Z1490 93),Z4516,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2189,Z5144,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z128 65),(R u127 Z3042 127),(R (R Z6326 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z927,Z4080,Z7371,Z927⟩,⟨Z1737,(R Z4752 u20 20),Z1737,Z1737⟩,⟨(R u45 Z2312 45),(R Z5327 u20 20),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z297,Z3428,Z6662,Z297⟩,⟨(R Z1147 u88 88),Z4214,Z7492,(R Z1147 u88 88)⟩,⟨Z1862,Z4853,Z1862,Z1862⟩,⟨(R u113 Z2516 113),Z5469,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z480,Z3647,Z6854,Z480⟩,⟨Z1359,Z4356,(R Z7762 u128 128),Z1359⟩,⟨Z2045,Z4998,Z2045,Z2045⟩,⟨(R u124 Z2674 124),Z5643,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2893,(R (R Z6110 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z3983,(R (R Z7192 u16 16) u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4555,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2225,(R Z5201 u20 20),Z2225,Z2225⟩⟩,⟨⟨Z175,(R u124 Z3102 124),Z6386,Z175⟩,⟨Z979,Z4123,(R (R Z7407 u16 16) u80 80),Z979⟩,⟨Z1789,Z4775,Z1789,Z1789⟩,⟨(R u109 Z2357 109),(R Z5358 u20 20),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z340,Z3467,Z6755,Z340⟩,⟨(R u24 Z1203 24),(R Z4256 u20 20),Z7546,(R u24 Z1203 24)⟩,⟨Z1931,Z4906,Z1931,Z1931⟩,⟨(R u113 Z2549 113),Z5515,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z507,Z3708,(R Z6882 u128 128),Z507⟩,⟨Z1395,Z4388,Z7799,Z1395⟩,⟨(R u103 Z2065 103),Z5058,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2760 u62 62),Z5708,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 (R u124 Z2973 124) 126),Z6178,(R u1 Z43 1)⟩,⟨Z724,Z4011,(R Z7271 u128 128),Z724⟩,⟨(R u93 Z1582 93),Z4603,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2251,Z5230,Z2251,Z2251⟩⟩,⟨⟨Z192,Z3317,Z6506,Z192⟩,⟨Z1035,Z4148,(R (R Z7444 u16 16) u80 80),Z1035⟩,⟨Z1826,Z4800,Z1826,Z1826⟩,⟨(R Z2457 u16 16),(R Z5404 u20 20),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z366,Z3546,(R (R Z6786 u16 16) u80 80),Z366⟩,⟨(R u93 Z1281 93),(R Z4291 u20 20),Z7615,(R u93 Z1281 93)⟩,⟨Z1963,Z4931,Z1963,Z1963⟩,⟨(R u49 Z2588 49),Z5545,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z541,Z3739,Z6992,Z541⟩,⟨(R (R Z1439 u20 20) u60 60),Z4432,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2121 109),Z5089,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2780 126),Z5757,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3020 u60 60) u63 63),Z6254,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4050,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z4678,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u124 Z2278 124),Z5264,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z270,Z3355,Z6586,Z270⟩,⟨(R u24 Z1096 24),Z4174,(R (R Z7466 u16 16) u80 80),(R u24 Z1096 24)⟩,⟨Z1846,Z4821,Z1846,Z1846⟩,⟨(R u49 Z2495 49),Z5438,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,Z6830,(R u65 Z434 65)⟩,⟨Z1330,Z4323,Z7733,Z1330⟩,⟨(R u103 Z2009 103),Z4962,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2650 u20 20) u60 60),Z5599,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z567,Z3800,(R (R Z7075 u16 16) u80 80),Z567⟩,⟨(R u124 Z1457 124),Z4472,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2170,Z5111,Z2170,Z2170⟩,⟨(R u103 Z2829 103),Z5974,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u24 Z2858 24),Z6058,(R u1 Z11 1)⟩,⟨Z605,Z3856,(R Z7157 u128 128),Z605⟩,⟨(R u93 Z1496 93),Z4526,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2199,Z5152,Z2199,Z2199⟩⟩,⟨⟨Z141,(R u124 Z3081 124),(R (R Z6341 u16 16) u80 80),Z141⟩,⟨Z934,Z4088,Z7379,Z934⟩,⟨Z1753,Z4756,Z1753,Z1753⟩,⟨(R u109 Z2322 109),(R Z5334 u20 20),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z308,Z3434,Z6694,Z308⟩,⟨(R u24 Z1155 24),Z4220,Z7515,(R u24 Z1155 24)⟩,⟨Z1866,Z4862,Z1866,Z1866⟩,⟨(R u113 Z2521 113),Z5477,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z491,Z3656,Z6858,Z491⟩,⟨Z1365,Z4374,Z7769,Z1365⟩,⟨Z2049,Z5006,Z2049,Z2049⟩,⟨(R u113 Z2708 113),Z5657,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2928 113),Z6130,(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z3990,(R (R Z7196 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),Z4564,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2235,Z5209,Z2235,Z2235⟩⟩,⟨⟨Z179,(R (R u126 (R Z3205 u125 125) 126) u128 128),Z6410,Z179⟩,⟨Z985,(R Z4128 u20 20),(R (R Z7413 u16 16) u80 80),Z985⟩,⟨(R u103 Z1798 103),(R Z4784 u20 20),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5367 u20 20),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u103 Z344 103),Z3493,(R Z6763 u128 128),(R u103 Z344 103)⟩,⟨(R u24 Z1210 24),(R Z4265 u20 20),Z7553,(R u24 Z1210 24)⟩,⟨Z1943,Z4912,Z1943,Z1943⟩,⟨(R u113 Z2554 113),Z5523,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z511,Z3716,Z6906,Z511⟩,⟨Z1408,Z4402,(R Z7816 u128 128),Z1408⟩,⟨Z2070,Z5063,Z2070,Z2070⟩,⟨(R u126 Z2768 126),Z5713,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 Z2979 126),Z6198,(R u65 Z63 65)⟩,⟨(R Z747 u16 16),Z4016,(R (R Z7293 u16 16) u80 80),(R Z747 u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z4650,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2260,Z5241,Z2260,Z2260⟩⟩,⟨⟨(R u65 Z221 65),Z3321,Z6541,(R u65 Z221 65)⟩,⟨Z1039,Z4154,(R (R Z7448 u16 16) u80 80),Z1039⟩,⟨Z1830,Z4804,Z1830,Z1830⟩,⟨(R Z2461 u16 16),Z5420,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z383,Z3566,(R (R Z6790 u16 16) u80 80),Z383⟩,⟨(R u93 Z1293 93),(R Z4298 u20 20),Z7690,(R u93 Z1293 93)⟩,⟨Z1967,(R Z4939 u20 20),Z1967,Z1967⟩,⟨(R u113 Z2602 113),Z5566,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z545,Z3759,Z7009,Z545⟩,⟨Z1445,Z4444,Z1445,Z1445⟩,⟨Z2138,Z5093,Z2138,Z2138⟩,⟨(R (R Z2811 u39 39) u63 63),Z5796,(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3024 u60 60) u63 63),Z6270,(R u1 Z100 1)⟩,⟨(R Z904 u20 20),(R Z4058 u20 20),Z7314,(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4695,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2283,Z5293,Z2283,Z2283⟩⟩,⟨⟨Z282,Z3373,(R Z6599 u128 128),Z282⟩,⟨(R u24 Z1107 24),(R Z4192 u20 20),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u24 Z1107 24)⟩,⟨Z1850,Z4829,Z1850,Z1850⟩,⟨(R u49 Z2499 49),Z5445,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3618,Z6835,(R u65 Z447 65)⟩,⟨Z1343,Z4330,Z7738,Z1343⟩,⟨(R u103 Z2016 103),Z4970,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2654 u20 20) u60 60),Z5604,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z574,Z3816,Z7082,Z574⟩,⟨(R u29 Z1471 29),Z4487,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2176,Z5122,Z2176,Z2176⟩,⟨Z2840,Z5994,Z2840,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2869,Z6074,(R u1 Z18 1)⟩,⟨(R Z612 u80 80),Z3868,Z7178,(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),Z4531,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2212,Z5161,Z2212,Z2212⟩⟩,⟨⟨Z163,(R u124 Z3088 124),(R (R (R Z6347 u16 16) u80 80) u128 128),Z163⟩,⟨(R Z959 u20 20),Z4099,(R (R Z7398 u16 16) u80 80),(R Z959 u20 20)⟩,⟨Z1761,Z4761,Z1761,Z1761⟩,⟨Z2329,(R Z5341 u20 20),Z2329,Z2329⟩⟩,⟨⟨Z328,Z3452,(R (R Z6716 u16 16) u80 80),Z328⟩,⟨Z1186,Z4231,Z7525,Z1186⟩,⟨Z1870,Z4870,Z1870,Z1870⟩,⟨(R u49 Z2525 49),Z5494,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z497,Z3674,Z6864,Z497⟩,⟨Z1380,Z4380,Z7777,Z1380⟩,⟨(R u103 Z2057 103),Z5015,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2720 113),Z5667,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨Z35,(R Z2942 u125 125),Z6146,Z35⟩,⟨(R Z695 u16 16),Z3996,(R (R (R Z7201 u16 16) u80 80) u128 128),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),Z4572,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2240 u111 111),Z5215,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z184,(R u126 (R Z3209 u125 125) 126),Z6426,Z184⟩,⟨Z1018,Z4135,(R (R Z7434 u16 16) u80 80),Z1018⟩,⟨Z1818,(R Z4788 u20 20),Z1818,Z1818⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z5376 u20 20),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z353,Z3500,Z6773,Z353⟩,⟨(R u24 Z1217 24),(R Z4271 u20 20),Z7592,(R u24 Z1217 24)⟩,⟨Z1948,Z4922,Z1948,Z1948⟩,⟨(R u113 Z2558 113),Z5528,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z519,Z3724,(R (R Z6932 u16 16) u80 80),Z519⟩,⟨Z1412,Z4406,(R Z7826 u128 128),Z1412⟩,⟨Z2075,Z5069,Z2075,Z2075⟩,⟨Z2772,Z5721,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z2986 124),Z6218,(R u65 Z67 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4027,(R (R Z7298 u16 16) u80 80),(R (R Z772 u80 80) u111 111)⟩,⟨Z1606,Z4655,Z1606,Z1606⟩,⟨Z2269,Z5249,Z2269,Z2269⟩⟩,⟨⟨Z247,Z3328,Z6558,Z247⟩,⟨Z1065,Z4163,(R (R Z7453 u16 16) u80 80),Z1065⟩,⟨Z1834,Z4809,Z1834,Z1834⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z5425,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R Z402 u88 88),Z3578,Z6797,(R Z402 u88 88)⟩,⟨Z1310,Z4314,Z7698,Z1310⟩,⟨Z1971,(R Z4945 u20 20),Z1971,Z1971⟩,⟨(R u113 Z2612 113),Z5577,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z557,Z3763,(R Z7030 u128 128),Z557⟩,⟨(R u124 Z1449 124),Z4450,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2156,Z5098,Z2156,Z2156⟩,⟨Z2817,Z5839,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 (R u124 Z3030 124) 127),(R (R Z6294 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z908,Z4068,Z7345,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4736,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2288 124),(R Z5313 u20 20),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z288,Z3384,Z6618,Z288⟩,⟨Z1120,Z4203,(R (R (R Z7478 u16 16) u80 80) u128 128),Z1120⟩,⟨Z1854,Z4838,Z1854,Z1854⟩,⟨(R u113 Z2508 113),Z5450,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z465,Z3633,Z6841,Z465⟩,⟨Z1349,Z4341,Z7745,Z1349⟩,⟨(R (R u103 Z2027 103) u111 111),Z4975,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u124 Z2663 124),Z5613,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z581,Z3823,Z7088,Z581⟩,⟨(R u29 Z1476 29),Z4494,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2180,Z5131,Z2180,Z2180⟩,⟨Z2846,Z6018,Z2846,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2888 u88 88) u128 128),Z6094,(R u65 Z22 65)⟩,⟨(R Z617 u80 80),Z3975,Z7182,(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),Z4536,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2218,Z5179,Z2218,Z2218⟩⟩,⟨⟨(R Z167 u20 20),(R u124 Z3098 124),Z6366,(R Z167 u20 20)⟩,⟨Z968,Z4104,(R (R Z7403 u16 16) u80 80),Z968⟩,⟨Z1774,Z4769,Z1774,Z1774⟩,⟨(R u45 Z2334 45),(R Z5348 u20 20),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u103 Z333 103),Z3458,(R (R Z6749 u16 16) u80 80),(R u103 Z333 103)⟩,⟨(R Z1196 u88 88),Z4238,Z7532,(R Z1196 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z4890,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2529 49),Z5510,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z501,Z3690,Z6875,Z501⟩,⟨Z1385,Z4384,(R Z7793 u128 128),Z1385⟩,⟨(R u103 Z2061 103),Z5037,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2755 u62 62),Z5687,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2969 u60 60) u62 62),(R Z6166 u128 128),(R u1 Z39 1)⟩,⟨(R Z719 u80 80),Z4006,Z7250,(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),Z4595,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2244,Z5222,Z2244,Z2244⟩⟩,⟨⟨Z188,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z6446 u128 128),Z188⟩,⟨Z1025,Z4143,(R (R Z7438 u16 16) u80 80),Z1025⟩,⟨Z1822,(R Z4793 u20 20),Z1822,Z1822⟩,⟨Z2435,(R Z5397 u20 20),Z2435,Z2435⟩⟩,⟨⟨(R u24 Z359 24),Z3506,(R (R Z6782 u16 16) u80 80),(R u24 Z359 24)⟩,⟨Z1254,(R Z4278 u20 20),Z7605,Z1254⟩,⟨Z1957,Z4926,Z1957,Z1957⟩,⟨(R u49 Z2578 49),Z5536,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z531,Z3733,(R (R (R Z6945 u16 16) u80 80) u128 128),Z531⟩,⟨Z1419,Z4426,(R Z7831 u128 128),Z1419⟩,⟨(R u45 Z2084 45),(R Z5078 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2776,Z5738,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z2990 126),(R (R Z6234 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4032,(R (R Z7302 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z4660,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u124 Z2274 124),Z5259,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z265,Z3341,(R Z6567 u128 128),Z265⟩,⟨(R u93 Z1082 93),Z4170,(R (R Z7459 u16 16) u80 80),(R u93 Z1082 93)⟩,⟨Z1838,Z4816,Z1838,Z1838⟩,⟨(R u49 Z2491 49),Z5432,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z406,Z3585,(R Z6805 u128 128),Z406⟩,⟨Z1323,Z4318,(R Z7711 u128 128),Z1323⟩,⟨Z1976,Z4953,Z1976,Z1976⟩,⟨(R u113 Z2616 113),Z5592,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z562,Z3794,Z7054,Z562⟩,⟨Z1453,Z4455,Z1453,Z1453⟩,⟨Z2161,Z5106,Z2161,Z2161⟩,⟨(R u127 (R u103 Z2821 103) 127),Z5954,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3034 124),(R (R Z6311 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z923,Z4075,Z7357,Z923⟩,⟨Z1723,Z4741,Z1723,Z1723⟩,⟨(R u45 Z2299 45),(R Z5318 u20 20),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z293,Z3417,Z6638,Z293⟩,⟨(R Z1143 u88 88),Z4208,(R (R (R Z7485 u16 16) u80 80) u128 128),(R Z1143 u88 88)⟩,⟨Z1858,Z4845,Z1858,Z1858⟩,⟨(R u113 Z2512 113),Z5459,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z3641,Z6848,Z475⟩,⟨Z1355,Z4351,Z7750,Z1355⟩,⟨Z2041,Z4985,Z2041,Z2041⟩,⟨(R u124 Z2669 124),Z5632,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z590 u16 16),Z3842,Z7093,(R Z590 u16 16)⟩,⟨(R u93 Z1485 93),Z4499,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2185,Z5139,Z2185,Z2185⟩,⟨(R u24 Z2850 24),(R Z6027 u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u24 Z2855 24),(R (R Z6043 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z599,Z3852,(R Z7151 u128 128),Z599⟩,⟨(R u93 Z1491 93),Z4518,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2191,Z5148,Z2191,Z2191⟩⟩,⟨⟨(R u65 Z129 65),(R u127 Z3044 127),(R (R Z6330 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z930,Z4082,Z7372,Z930⟩,⟨Z1749,Z4753,Z1749,Z1749⟩,⟨(R u109 Z2314 109),(R Z5328 u20 20),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z298,Z3430,Z6666,Z298⟩,⟨Z1148,Z4215,Z7494,Z1148⟩,⟨Z1863,Z4855,Z1863,Z1863⟩,⟨(R u113 Z2517 113),Z5474,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z483,Z3649,(R Z6855 u128 128),Z483⟩,⟨Z1360,Z4369,Z7763,Z1360⟩,⟨Z2046,Z5002,Z2046,Z2046⟩,⟨Z2677,Z5653,Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u49 Z2895 49),Z6114,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z3984,(R (R Z7193 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z4556,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2229,(R Z5203 u20 20),Z2229,Z2229⟩⟩,⟨⟨Z176,(R (R u124 Z3103 124) u128 128),Z6390,Z176⟩,⟨Z980,Z4124,(R (R Z7408 u16 16) u80 80),Z980⟩,⟨(R Z1791 u39 39),Z4777,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z5359 u20 20),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u103 Z341 103),Z3488,Z6756,(R u103 Z341 103)⟩,⟨(R u24 Z1204 24),(R Z4258 u20 20),Z7547,(R u24 Z1204 24)⟩,⟨Z1935,Z4907,Z1935,Z1935⟩,⟨(R u113 Z2551 113),Z5517,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z508,Z3710,(R (R Z6886 u16 16) u80 80),Z508⟩,⟨Z1403,Z4395,Z7800,Z1403⟩,⟨(R u103 Z2066 103),Z5059,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u126 Z2762 126),Z5710,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z2975 124),Z6182,(R u1 Z44 1)⟩,⟨Z741,Z4012,Z7275,Z741⟩,⟨(R u127 (R u93 Z1583 93) 127),Z4604,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2253,Z5231,Z2253,Z2253⟩⟩,⟨⟨Z193,Z3318,Z6518,Z193⟩,⟨(R Z1036 u88 88),Z4150,(R (R Z7445 u16 16) u80 80),(R Z1036 u88 88)⟩,⟨Z1827,Z4801,Z1827,Z1827⟩,⟨(R Z2458 u16 16),(R Z5408 u20 20),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u24 Z369 24),Z3547,(R (R Z6787 u16 16) u80 80),(R u24 Z369 24)⟩,⟨(R u93 Z1286 93),(R Z4292 u20 20),(R Z7617 u128 128),(R u93 Z1286 93)⟩,⟨Z1964,Z4933,Z1964,Z1964⟩,⟨(R u49 Z2589 49),Z5547,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z542,Z3741,Z6994,Z542⟩,⟨Z1442,Z4435,Z1442,Z1442⟩,⟨(R u109 Z2122 109),Z5090,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,Z5770,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3021 u60 60) u63 63),Z6258,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4051,Z7307,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z4679,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u124 Z2280 124),Z5271,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z275,Z3357,Z6590,Z275⟩,⟨(R u24 Z1098 24),Z4175,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u24 Z1098 24)⟩,⟨Z1847,Z4822,Z1847,Z1847⟩,⟨(R u49 Z2496 49),Z5439,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3614,Z6831,(R u65 Z440 65)⟩,⟨Z1333,Z4326,Z7734,Z1333⟩,⟨(R u103 Z2010 103),Z4966,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2651 u20 20),Z5601,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z568,Z3811,(R (R Z7077 u16 16) u80 80),Z568⟩,⟨(R u124 Z1458 124),Z4474,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2171,Z5116,Z2171,Z2171⟩,⟨(R u127 (R u103 Z2830 103) 127),Z5978,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u24 Z2859 24),Z6062,(R u1 Z12 1)⟩,⟨Z606,Z3857,(R Z7171 u128 128),Z606⟩,⟨(R (R u93 Z1499 93) u125 125),Z4527,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2209,Z5153,Z2209,Z2209⟩⟩,⟨⟨Z148,(R u124 Z3082 124),(R (R Z6342 u16 16) u80 80),Z148⟩,⟨Z936,Z4094,Z7380,Z936⟩,⟨Z1756,Z4757,Z1756,Z1756⟩,⟨(R u109 Z2324 109),(R Z5335 u20 20),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z321,Z3437,(R Z6698 u128 128),Z321⟩,⟨(R u24 Z1158 24),Z4226,Z7516,(R u24 Z1158 24)⟩,⟨Z1867,Z4863,Z1867,Z1867⟩,⟨Z2522,Z5488,Z2522,Z2522⟩⟩,⟨⟨Z492,Z3660,Z6860,Z492⟩,⟨Z1368,Z4376,Z7770,Z1368⟩,⟨Z2050,Z5007,Z2050,Z2050⟩,⟨(R u113 Z2713 113),Z5658,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 Z2933 113),Z6134,(R u65 Z31 65)⟩,⟨Z671,Z3991,(R (R Z7197 u16 16) u80 80),Z671⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4567,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2236 u111 111),Z5210,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z180,(R (R u126 (R Z3206 u125 125) 126) u128 128),Z6414,Z180⟩,⟨Z986,Z4130,(R (R Z7416 u16 16) u80 80),Z986⟩,⟨(R u103 Z1809 103),(R Z4785 u20 20),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u109 Z2362 109),(R Z5368 u20 20),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3495,(R (R Z6764 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R u24 Z1211 24),(R Z4266 u20 20),Z7581,(R u24 Z1211 24)⟩,⟨Z1945,Z4916,Z1945,Z1945⟩,⟨(R u113 Z2555 113),Z5525,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,Z3718,Z6907,Z512⟩,⟨Z1409,Z4403,Z7818,Z1409⟩,⟨Z2071,Z5064,Z2071,Z2071⟩,⟨(R u126 Z2769 126),Z5718,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R u124 Z2983 124) 126),Z6202,(R u65 Z64 65)⟩,⟨(R Z748 u16 16),Z4022,(R (R Z7294 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),Z4651,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2266 u60 60),Z5243,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3323,Z6542,(R u65 Z232 65)⟩,⟨(R Z1040 u88 88),Z4155,(R (R Z7450 u16 16) u80 80),(R Z1040 u88 88)⟩,⟨Z1831,Z4806,Z1831,Z1831⟩,⟨Z2472,Z5421,Z2472,Z2472⟩⟩,⟨⟨Z386,Z3572,(R (R Z6791 u16 16) u80 80),Z386⟩,⟨Z1304,(R Z4299 u20 20),Z7692,Z1304⟩,⟨Z1968,(R Z4940 u20 20),Z1968,Z1968⟩,⟨(R u113 Z2603 113),Z5568,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z546,Z3760,(R Z7015 u128 128),Z546⟩,⟨(R u124 Z1446 124),Z4446,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2150,Z5095,Z2150,Z2150⟩,⟨(R (R Z2812 u39 39) u63 63),Z5798,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 (R u124 Z3026 124) 127),Z6278,(R u1 Z101 1)⟩,⟨(R Z905 u20 20),(R Z4060 u20 20),Z7316,(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4696,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2284 124),Z5294,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z285,Z3375,Z6602,Z285⟩,⟨(R u24 Z1108 24),Z4196,(R (R Z7475 u16 16) u80 80),(R u24 Z1108 24)⟩,⟨Z1851,Z4831,Z1851,Z1851⟩,⟨(R u49 Z2502 49),Z5447,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z455,Z3619,(R Z6838 u128 128),Z455⟩,⟨Z1344,Z4331,(R Z7740 u128 128),Z1344⟩,⟨(R u103 Z2022 103),Z4972,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2659 124),Z5608,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z575,Z3817,Z7084,Z575⟩,⟨(R u29 Z1472 29),Z4488,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2177,Z5123,Z2177,Z2177⟩,⟨Z2841,Z5998,Z2841,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2872,Z6078,(R u65 Z19 65)⟩,⟨(R Z614 u80 80),Z3875,Z7179,(R Z614 u80 80)⟩,⟨(R u29 Z1503 29),Z4532,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2214,Z5172,Z2214,Z2214⟩⟩,⟨⟨(R Z164 u20 20),(R u124 Z3092 124),Z6350,(R Z164 u20 20)⟩,⟨(R Z960 u20 20),Z4100,(R (R Z7400 u16 16) u80 80),(R Z960 u20 20)⟩,⟨Z1762,Z4762,Z1762,Z1762⟩,⟨(R u45 Z2330 45),(R Z5342 u20 20),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z329,Z3454,Z6729,Z329⟩,⟨Z1190,Z4232,Z7526,Z1190⟩,⟨(R u45 Z1880 45),Z4883,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2526 49),Z5495,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z498,Z3675,Z6865,Z498⟩,⟨Z1382,Z4381,(R Z7781 u128 128),Z1382⟩,⟨(R u103 Z2058 103),Z5017,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2731 u125 125),Z5668,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2946,Z6154,(R u1 Z36 1)⟩,⟨Z714,Z3998,Z7238,Z714⟩,⟨(R u29 Z1555 29),Z4574,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2241 u111 111),Z5216,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z185,(R u127 Z3255 127),Z6434,Z185⟩,⟨Z1019,Z4136,(R (R Z7435 u16 16) u80 80),Z1019⟩,⟨Z1819,(R Z4789 u20 20),Z1819,Z1819⟩,⟨(R u45 Z2383 45),(R Z5377 u20 20),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z354,Z3501,(R Z6778 u128 128),Z354⟩,⟨(R u24 Z1221 24),(R Z4272 u20 20),Z7593,(R u24 Z1221 24)⟩,⟨Z1949,Z4923,Z1949,Z1949⟩,⟨Z2575,Z5532,Z2575,Z2575⟩⟩,⟨⟨Z522,Z3725,(R (R Z6933 u16 16) u80 80),Z522⟩,⟨Z1413,Z4407,Z7827,Z1413⟩,⟨Z2076,(R Z5073 u20 20),Z2076,Z2076⟩,⟨Z2773,Z5732,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z2987 124),(R Z6229 u128 128),(R u65 Z68 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4028,(R (R Z7299 u16 16) u80 80),(R (R Z773 u80 80) u111 111)⟩,⟨(R u24 Z1617 24),Z4656,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2270,Z5251,Z2270,Z2270⟩⟩,⟨⟨Z261,Z3333,Z6562,Z261⟩,⟨(R u93 Z1070 93),Z4164,(R (R Z7454 u16 16) u80 80),(R u93 Z1070 93)⟩,⟨Z1835,Z4813,Z1835,Z1835⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),Z5426,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3579,Z6799,(R (R Z403 u80 80) u88 88)⟩,⟨Z1316,Z4315,Z7700,Z1316⟩,⟨Z1972,(R Z4946 u20 20),Z1972,Z1972⟩,⟨(R u113 Z2613 113),Z5587,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z559,Z3764,(R Z7035 u128 128),Z559⟩,⟨Z1450,Z4451,Z1450,Z1450⟩,⟨Z2157,Z5102,Z2157,Z2157⟩,⟨(R u127 Z2818 127),Z5843,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 (R u124 Z3031 124) 127),(R (R Z6298 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z920,Z4070,(R Z7352 u128 128),Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4737,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2290,(R Z5314 u20 20),Z2290,Z2290⟩⟩,⟨⟨Z289,Z3385,Z6622,Z289⟩,⟨Z1128,Z4204,(R (R Z7481 u16 16) u80 80),Z1128⟩,⟨Z1855,Z4839,Z1855,Z1855⟩,⟨(R u113 Z2509 113),Z5455,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z466,Z3635,Z6842,Z466⟩,⟨Z1350,Z4343,(R Z7747 u128 128),Z1350⟩,⟨(R (R u103 Z2028 103) u111 111),Z4979,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u124 Z2665 124),Z5618,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z585,Z3824,Z7089,Z585⟩,⟨(R u29 Z1477 29),Z4495,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2182,Z5132,Z2182,Z2182⟩,⟨(R u24 Z2847 24),Z6022,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2890 u88 88) u128 128),(R Z6098 u128 128),(R u65 Z23 65)⟩,⟨Z618,Z3976,(R (R Z7188 u16 16) u80 80),Z618⟩,⟨(R u93 Z1527 93),Z4538,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2219,Z5183,Z2219,Z2219⟩⟩,⟨⟨Z172,(R (R u124 Z3099 124) u128 128),Z6374,Z172⟩,⟨Z970,Z4106,(R (R Z7404 u16 16) u80 80),Z970⟩,⟨(R Z1786 u39 39),Z4770,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u45 Z2336 45),(R Z5353 u20 20),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z334,Z3460,Z6750,Z334⟩,⟨(R Z1197 u88 88),Z4239,Z7533,(R Z1197 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z4894,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2530 49),Z5511,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z502,Z3691,(R Z6877 u128 128),Z502⟩,⟨Z1386,Z4385,(R Z7795 u128 128),Z1386⟩,⟨(R u103 Z2062 103),Z5038,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2756 u62 62),Z5689,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2970 u60 60),Z6170,(R u1 Z40 1)⟩,⟨(R Z720 u80 80),Z4007,(R Z7256 u128 128),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),Z4599,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2246,Z5224,Z2246,Z2246⟩⟩,⟨⟨Z189,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z6494,Z189⟩,⟨Z1029,Z4144,(R (R Z7441 u16 16) u80 80),Z1029⟩,⟨Z1823,(R Z4794 u20 20),Z1823,Z1823⟩,⟨Z2443,(R Z5398 u20 20),Z2443,Z2443⟩⟩,⟨⟨Z360,Z3517,(R (R Z6783 u16 16) u80 80),Z360⟩,⟨(R u29 Z1255 29),(R Z4280 u20 20),(R Z7611 u128 128),(R u29 Z1255 29)⟩,⟨Z1960,Z4927,Z1960,Z1960⟩,⟨(R u49 Z2579 49),Z5537,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z533,Z3735,Z6951,Z533⟩,⟨Z1425,Z4427,(R Z7847 u128 128),Z1425⟩,⟨(R u109 Z2110 109),(R Z5081 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2777 126),Z5739,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨Z87,(R u126 Z2991 126),(R (R Z6235 u16 16) u80 80),Z87⟩,⟨(R u49 (R u1 Z849 1) 49),Z4034,(R (R Z7303 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),Z4674,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2275,Z5261,Z2275,Z2275⟩⟩,⟨⟨Z267,Z3351,Z6570,Z267⟩,⟨(R u93 Z1083 93),Z4171,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u93 Z1083 93)⟩,⟨Z1839,Z4817,Z1839,Z1839⟩,⟨(R u49 Z2492 49),Z5434,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3589,Z6809,(R u1 Z408 1)⟩,⟨Z1325,Z4319,Z7713,Z1325⟩,⟨(R u103 Z2004 103),Z4954,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2617 113),Z5593,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z563,Z3795,(R Z7067 u128 128),Z563⟩,⟨(R u124 Z1454 124),Z4456,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2162,Z5108,Z2162,Z2162⟩,⟨(R u127 Z2822 127),Z5958,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3035 124),(R (R Z6314 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z924,Z4076,(R Z7361 u128 128),Z924⟩,⟨Z1733,Z4744,Z1733,Z1733⟩,⟨(R u45 Z2302 45),(R Z5320 u20 20),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z294,Z3422,(R Z6650 u128 128),Z294⟩,⟨(R Z1144 u88 88),Z4210,(R (R Z7486 u16 16) u80 80),(R Z1144 u88 88)⟩,⟨Z1859,Z4849,Z1859,Z1859⟩,⟨(R u113 Z2513 113),Z5460,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z476,Z3642,Z6849,Z476⟩,⟨Z1356,Z4352,Z7751,Z1356⟩,⟨Z2042,Z4986,Z2042,Z2042⟩,⟨(R u124 Z2671 124),Z5633,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z591 u16 16),Z3843,(R Z7094 u128 128),(R Z591 u16 16)⟩,⟨(R u93 Z1486 93),Z4500,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2186,Z5141,Z2186,Z2186⟩,⟨Z2851,Z6030,Z2851,Z2851⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40513 ok40513)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s29573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 57349) (lf 57349)) (node (lf 132503030849709) (lf 1144052852273938448) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248672278) (lf 137998238924814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419347177) (lf 1098968476816965668) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751533025017898) (lf 9372080988917983051816) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1585320401457348688) (lf 138002668585016) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440148023) (lf 1099009158747635768) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 303139) (lf 12215148598) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 12214452278) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 140748628738056) (lf 16040911015) (lf 16040911015)) (lf 9445872513900345000124)) (node (node (lf 128104447402149) (lf 1135039060579942512) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523106831) (lf 109957605867592) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639757) (lf 9002947934765865107470) (lf 139104127639757) (lf 139104127639757)) (lf 3277079))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 7379517376979811090472) (lf 1482805) (lf 1482805)) (node (lf 2040009) (lf 138004547862548) (lf 2040009) (lf 2040009)) (node (lf 1990771) (lf 140749300875302) (lf 1990771) (lf 1990771))) (node (node (lf 918828891447050372) (lf 1597456) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548469) (lf 139649520484396) (lf 1548469) (lf 1548469)) (node (lf 1876131) (lf 1130531063107223622) (lf 1876131) (lf 1876131)) (node (lf 140204310421687) (lf 9076861048134287851600) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517413531813) (lf 14228676692) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 9150666024534118629430) (lf 14027399367) (lf 14027399367)) (node (lf 108807456308923179341512744) (lf 936857579513495560) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 9408965512754617893054)) (node (node (lf 15772000427) (lf 900815587817930768) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412305) (lf 9150666036628746534988) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298226494919463764140) (lf 1108015258624950292) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260711))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (node (lf 134153036538020) (lf 138549740404776) (lf 134153036538020) (lf 134153036538020)) (node (lf 2056415) (lf 17181925398) (lf 2056415) (lf 2056415)) (node (lf 66528305913909) (lf 1044942877501489220) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11678113926) (lf 13087604776) (lf 11678113926) (lf 11678113926)) (node (lf 565315) (lf 136351119769646) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 140754334580840) (lf 7852630117) (lf 7852630117)) (lf 1693419988264583224)) (node (node (lf 88859811120682653817520134) (lf 16912769148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772246155) (lf 138552156323916) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579048063176) (lf 1153051256375050252) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260675)) (node (node (lf 97318390243469) (lf 1144014369366392848) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422757064) (lf 1144052852273938528) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203907735787) (lf 108863462883350) (lf 140203907735787) (lf 140203907735787)) (lf 3522863))) (node (node (node (lf 40133315338247) (lf 3408241) (lf 40133315338247) (lf 40133315338247)) (node (lf 135252212596902) (lf 9371864816135868874792) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810637) (lf 1130537658029604902) (lf 1810637) (lf 1810637)) (node (lf 139104664330421) (lf 891820483057057848) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182981059645083369476) (lf 107213927071788) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8412670172896167502018) (lf 12080234548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 936826793187459080) (lf 7449944167) (lf 7449944167)) (lf 1007731)) (node (node (lf 1384489) (lf 1135019264605519939) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 131955757547606) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712141) (lf 7674593210272011567118) (lf 62129722712141) (lf 62129722712141)) (lf 3195149)) (node (node (lf 131403519221931) (lf 954875276826345488) (lf 131403519221931) (lf 131403519221931)) (node (lf 12544308438262509879364) (lf 138005219033096) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856913489) (lf 140753058463766) (lf 62129856913489) (lf 62129856913489)) (lf 3260741)))) (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 131953275027628) (lf 7379472340983537303592) (lf 131953275027628) (lf 131953275027628)) (node (lf 16577650887) (lf 1130531059349127182) (lf 16577650887) (lf 16577650887)) (node (lf 141303419347121) (lf 8560226089090658467876) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 24740152582155) (lf 3473789) (lf 24740152582155) (lf 24740152582155)) (node (lf 2056381) (lf 9371729710346070769708) (lf 2056381) (lf 2056381)) (node (lf 193520556802128) (lf 138005084799032) (lf 193520556802128) (lf 193520556802128)) (node (lf 69826975162455) (lf 7674737355146901635140) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1351843) (lf 1116999922186387510) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 131953610063926) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 114361021104136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 14093884496544902398014)) (node (node (lf 1044931881915957412) (lf 11274616848) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 61029271330887) (lf 1144024264971386952) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057823917) (lf 9076861011850404134926) (lf 132507057823917) (lf 132507057823917)) (lf 3408159))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 64325255864341) (lf 819747497601056808) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 17181925396) (lf 761931) (lf 761931)) (node (lf 16443662547) (lf 1153049059096592422) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 13086867472) (lf 3154255887) (lf 3154255887)) (node (lf 2072765) (lf 100067235512366) (lf 2072765) (lf 2072765)) (node (lf 1892515) (lf 1130538759688732742) (lf 1892515) (lf 1892515)) (node (lf 9372063017957968363734) (lf 1153056758496673872) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 99517413499013) (lf 786467) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 117661166649416) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 140751447654408) (lf 136905372803303) (lf 136905372803303)) (lf 141304224751857)) (node (node (lf 1417261) (lf 1116988373152940048) (lf 1417261) (lf 1417261)) (node (lf 44535388905489) (lf 1080981565829988430) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856929839) (lf 936838887815544854) (lf 62129856929839) (lf 62129856929839)) (lf 3457321))) (node (node (node (lf 2617319431) (lf 3359083) (lf 2617319431) (lf 2617319431)) (node (lf 65424767508519) (lf 7822320299542938452008) (lf 65424767508519) (lf 65424767508519)) (node (lf 1126021967398977738) (lf 936838890701586468) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 139104933028083) (lf 1044943977013116998) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361898505) (lf 918841537642201128) (lf 44531361898505) (lf 44531361898505)) (node (lf 1614019) (lf 918829986730311726) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1130538762238869612) (lf 6778560549) (lf 6778560549)) (lf 16712130805)) (node (node (lf 127005338443943) (lf 17046683715) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710789) (lf 786510) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579047833768) (lf 78069083848718) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3350935)) (node (node (lf 6936768500368374268044) (lf 14227767312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 16844505096) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 114354578456598) (lf 140203907735727) (lf 140203907735727)) (lf 3178809))) (node (node (node (lf 9740205138888510980100) (lf 3506547) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524279136309) (lf 1144006672785195048) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338127) (lf 138001864065092) (lf 6510338127) (lf 6510338127)) (node (lf 9298276040563618382004) (lf 140750642249784) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3691175943) (lf 1116999921515298860) (lf 3691175943) (lf 3691175943)) (node (lf 8412670172895966150788) (lf 131953475846196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 108856348950536) (lf 7986864231) (lf 7986864231)) (lf 2056435)) (node (node (lf 31338833174537) (lf 10939531342) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 16107044960) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722662989) (lf 1044931880103510030) (lf 62129722662989) (lf 62129722662989)) (lf 3375377)) (node (node (lf 105015240155279) (lf 1144026463994478608) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443416787) (lf 137998104707084) (lf 16443416787) (lf 16443416787)) (node (lf 1657386792662138960) (lf 7305658340891777351716) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 6715425583125804515368) (lf 3691421747) (lf 3691421747)) (node (lf 16711868629) (lf 137999715434516) (lf 16711868629) (lf 16711868629)) (node (lf 132506789224625) (lf 9076734923155465437220) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466539) (lf 112161729380396) (lf 1466539) (lf 1466539)) (node (lf 827427) (lf 1130517868833275972) (lf 827427) (lf 827427)) (node (lf 140204444672243) (lf 1153049061109858372) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1351717) (lf 13691543628) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 7896107283534492270646) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 107756703383560) (lf 66527500738633) (lf 66527500738633)) (lf 141304358953183)) (node (node (lf 1400875) (lf 92365419511824) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 1117004865827618892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 1153055654555844622) (lf 139104127590605) (lf 139104127590605)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 93091568025198314593337364) (lf 9371765736944066543656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 680011) (lf 138001863180310) (lf 680011) (lf 680011)) (node (lf 9224480056519836713138) (lf 108863462883384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723147) (lf 131954482479120) (lf 5301723147) (lf 5301723147)) (node (lf 8523341879) (lf 9371765740242601426990) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 1130534362313244752) (lf 1990851) (lf 1990851)) (node (lf 9372063017957162926262) (lf 9076870070726705397868) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8412490009117514285188) (lf 16107462768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 138551887888456) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 140753326931976) (lf 136904835915945) (lf 136904835915945)) (lf 141304291885296)) (node (node (lf 11068532865973856059428) (lf 98961281417232) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 62128917192777) (lf 1135023662652194900) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 891803990382395414) (lf 69826438324303) (lf 69826438324303)) (lf 3391789))) (node (node (node (lf 2617434119) (lf 3244397) (lf 2617434119) (lf 2617434119)) (node (lf 65424633159703) (lf 9150485872852442087464) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 138000521805862) (lf 8389402717) (lf 8389402717)) (node (lf 134706483601589) (lf 1098992670099800144) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1225023080250851336) (lf 92369916264488) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1613893) (lf 9298113871936450363438) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 140754334629998) (lf 15638241445) (lf 15638241445)) (lf 141303956283625)) (node (node (lf 100617059360903) (lf 1135017070347386952) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 17046683726) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261412394) (lf 1044913185855029262) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3547567)) (node (node (lf 1433647) (lf 16643981328) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 16844783624) (lf 16309199059) (lf 16309199059)) (node (lf 9372026984762366017710) (lf 936857579513495574) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3359035))) (node (node (node (lf 9740205152083120300036) (lf 3252619) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1405189058262908968) (lf 963862685677174824) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 8523604055) (lf 138004548419692) (lf 8523604055) (lf 8523604055)) (node (lf 2023543) (lf 140750776483896) (lf 2023543) (lf 2023543))) (node (node (lf 1548429) (lf 11678277678) (lf 1548429) (lf 1548429)) (node (lf 98531217785703672605851654) (lf 7896107282434980642868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 936838887815544840) (lf 7986798631) (lf 7986798631)) (lf 14020088513050675347516)) (node (node (lf 57728185999397) (lf 138551552344142) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886822541) (lf 136355548954736) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 1107963581578018830) (lf 62129722466349) (lf 62129722466349)) (lf 3522833)) (node (node (lf 131403384938639) (lf 138546787237904) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 1130511268005314572) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192107217) (lf 96768029556772) (lf 132507192107217) (lf 132507192107217)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 16308936883) (lf 7822230227550390878248) (lf 16308936883) (lf 16308936883)) (node (lf 2040023) (lf 138001863180308) (lf 2040023) (lf 2040023)) (node (lf 8892402629997261095088) (lf 1153055656032239652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13758472331) (lf 107213926793232) (lf 13758472331) (lf 13758472331)) (node (lf 4094074925) (lf 11543511084) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1130537660042870852) (lf 1892581) (lf 1892581)) (node (lf 140204444672183) (lf 1153035867104346182) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88253503491431971867082756) (lf 1335374) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101532530700077023240) (lf 8855401025763917086774) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 62129453998121) (lf 134148203675656) (lf 62129453998121) (lf 62129453998121)) (lf 9445881521099734106334)) (node (node (lf 7181033515) (lf 918828887084204048) (lf 7181033515) (lf 7181033515)) (node (lf 44535523155985) (lf 9298113888429124780108) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368016167116) (lf 17181310996) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 1098981675319574692) (lf 116559507521576) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810635) (lf 138004547862550) (lf 1810635) (lf 1810635)) (node (lf 68727329415253) (lf 134152230699064) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95667109314694) (lf 139651063988240) (lf 95667109314694) (lf 95667109314694)) (node (lf 12819292335) (lf 116559910174766) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1130533264412213352) (lf 7315726437) (lf 7315726437)) (node (lf 66528440393785) (lf 1153056760912593012) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 30239724216359) (lf 16644333688) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302214667) (lf 117661435084876) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803273) (lf 936825693676175372) (lf 136905372803273) (lf 136905372803273)) (lf 3187075)) (node (node (lf 97318390292645) (lf 1144013269854748688) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298487368) (lf 1117024657037197408) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110621361578709332567834702) (lf 1071947978161569814) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 135802505322663) (lf 7896125290236420390952) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804045) (lf 1130517866820010022) (lf 14832804045) (lf 14832804045)) (node (lf 136905641205941) (lf 140753327489132) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801122323) (lf 1144006672785104936) (lf 46732801122323) (lf 46732801122323)) (node (lf 97926090784102505085681668) (lf 7896026217641687826484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 78066802081800) (lf 16443547845) (lf 16443547845)) (lf 1153058410315284712)) (node (node (lf 8486322024707362447522) (lf 112156629106755) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827939109294114897932) (lf 136353669906516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 738668407972724750) (lf 16040943787) (lf 16040943787)) (lf 3260681)) (node (node (lf 11142328850567594852366) (lf 109956397858832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 138004279394312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144045712696983726) (lf 1098987168514752534) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3547567))) (node (node (node (lf 9814001136676590682123) (lf 3449251) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 516139) (lf 1144006672785342504) (lf 516139) (lf 516139)) (node (lf 1040479) (lf 17181925552) (lf 1040479) (lf 1040479)) (node (lf 69827109511255) (lf 140753058463800) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 157236471185422) (lf 12080930868) (lf 157236471185422) (lf 157236471185422)) (node (lf 1035945575462789314) (lf 1116991671688233012) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 96768163627016) (lf 15638257863) (lf 15638257863)) (lf 141304224719085)) (node (node (lf 10920940896786378440740) (lf 1080981571400237142) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8707854109071898132620) (lf 139654620758136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 8560181040999756775438) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3293461)) (node (node (lf 8781505959783715651726) (lf 1144030862041055248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232641372183) (lf 1130533258238197772) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192074417) (lf 1098975077108449316) (lf 132507192074417) (lf 132507192074417)) (lf 3391821))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 90117) (lf 90117)) (node (lf 132503030849705) (lf 6641602578033813061672) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134471) (lf 1130494775464869902) (lf 14430134471) (lf 14430134471)) (node (lf 132507057856721) (lf 140748494667812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 1564861) (lf 6715398563727063498796) (lf 1564861) (lf 1564861)) (node (lf 193520556818524) (lf 138004279394360) (lf 193520556818524) (lf 193520556818524)) (node (lf 69826975260759) (lf 140753461166136) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 116560447045686) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 11811618824) (lf 16577781959) (lf 16577781959)) (lf 9445872513899808129212)) (node (node (lf 128104984289447) (lf 1135043458626453624) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028331806735) (lf 1080973869248528456) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 9076734911060837531662) (lf 139104127639725) (lf 139104127639725)) (lf 3293463))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 64324987412501) (lf 819747496393097256) (lf 64324987412501) (lf 64324987412501)) (node (lf 136353804878024) (lf 138004682096660) (lf 136353804878024) (lf 136353804878024)) (node (lf 7986913395) (lf 1044926379994841126) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 112155286855696) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 900814489917128748) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 1130533262130511942) (lf 1925351) (lf 1925351)) (node (lf 140204310323415) (lf 1153051260938453072) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125905692598437) (lf 14362001443) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035271) (lf 112163608428616) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 1044943972181000200) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 141304359002361)) (node (node (lf 11745452171) (lf 918829986595848208) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 9372026965513663807564) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007367613317292) (lf 140753863868436) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 139649252048936) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 1130494776941264932) (lf 1728715) (lf 1728715)) (node (lf 68727329300533) (lf 1098986073030033476) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 95667109314694) (lf 900812289282998307) (lf 95667109314694) (lf 95667109314694)) (node (lf 581699) (lf 138550143057966) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1130534364192292972) (lf 7315693637) (lf 7315693637)) (lf 1693419988130267192)) (node (node (lf 88859811120685952352403462) (lf 16912449603) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053954476615417994) (lf 139651667968076) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9150666052579048063144) (lf 1153055654421626892) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293443)) (node (node (lf 130304007577765) (lf 13422362640) (lf 130304007577765) (lf 130304007577765)) (node (lf 16107839692) (lf 137998104625160) (lf 16107839692) (lf 16107839692)) (node (lf 132507192090799) (lf 114361021104150) (lf 132507192090799) (lf 132507192090799)) (lf 3391797))) (node (node (node (lf 22541129293829) (lf 3457393) (lf 22541129293829) (lf 22541129293829)) (node (lf 135252682399910) (lf 963862685006020648) (lf 135252682399910) (lf 135252682399910)) (node (lf 2072797) (lf 1130538757541249062) (lf 2072797) (lf 2072797)) (node (lf 134705544077493) (lf 936856480001851448) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3691175955) (lf 94568939520044) (lf 3691175955) (lf 3691175955)) (node (lf 7822338331541218279556) (lf 116560312827956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 1044913185854963720) (lf 7986815079) (lf 7986815079)) (lf 1007723)) (node (node (lf 31338833174565) (lf 1135019269370642508) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871693) (lf 136353804124246) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722712109) (lf 1153012773601722382) (lf 62129722712109) (lf 62129722712109)) (lf 3244301)) (node (node (lf 105015240155303) (lf 1080976068271767568) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544200348022960848916) (lf 17181925384) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129722695761) (lf 1108015258624950294) (lf 62129722695761) (lf 62129722695761)) (lf 3293509)))) (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (node (lf 131953275027624) (lf 7527046293573482151976) (lf 131953275027624) (lf 131953275027624)) (node (lf 135804653068487) (lf 1130533258372415502) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057660081) (lf 8707800041680603316260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 42332338626571) (lf 3506557) (lf 42332338626571) (lf 42332338626571)) (node (lf 1564851) (lf 98967589650476) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 138005219033144) (lf 843877) (lf 843877)) (node (lf 69826975031351) (lf 1153030369411907652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 1144021519950659638) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 136351656640566) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 127555160834056) (lf 1908841) (lf 1908841)) (lf 14093884496544365527102)) (node (node (lf 127554691580068) (lf 900812289282998288) (lf 127554691580068) (lf 127554691580068)) (node (lf 61028197523471) (lf 954875276826361932) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 1153051256509267982) (lf 139104396091597) (lf 139104396091597)) (lf 3440927))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 64325524299797) (lf 8855256902879259574312) (lf 64325524299797) (lf 64325524299797)) (node (lf 778323) (lf 137999849668630) (lf 778323) (lf 778323)) (node (lf 16443662515) (lf 9076861025044543668262) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 117660831105040) (lf 5301739535) (lf 5301739535)) (node (lf 1564735) (lf 819750794927980590) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 140754334302278) (lf 1990891) (lf 1990891)) (node (lf 9372063017957968363702) (lf 9076861061328427384936) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125906229502117) (lf 1335392) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 13422559304) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 1071984262045827080) (lf 132506789404873) (lf 132506789404873)) (lf 1157564759124410608)) (node (node (lf 24741897609229) (lf 1135002771930857488) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 131948912312398) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 96768163627030) (lf 69826572574799) (lf 69826572574799)) (lf 3506473))) (node (node (node (lf 4764803079) (lf 3391851) (lf 4764803079) (lf 4764803079)) (node (lf 65424767508503) (lf 7896107275837910876200) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 1130531060825522212) (lf 1810525) (lf 1810525)) (node (lf 136905641320629) (lf 140750777352262) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44531361882121) (lf 92369916117032) (lf 44531361882121) (lf 44531361882121)) (node (lf 1630403) (lf 7822338317239982850094) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 140754334613612) (lf 15906709733) (lf 15906709733)) (lf 141303956300009)) (node (node (lf 100616656707719) (lf 17047249022) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162629) (lf 16107044942) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052578913616040) (lf 882783596853772302) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3416479)) (node (node (lf 8707709976289488486564) (lf 14362001424) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7718215763) (lf 137999715434504) (lf 7718215763) (lf 7718215763)) (node (lf 140203773485231) (lf 134148203675670) (lf 140203773485231) (lf 140203773485231)) (lf 3211577))) (node (node (node (lf 79791760605864921497911300) (lf 3178869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524279136297) (lf 8855392010868080934952) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523620447) (lf 138001998282822) (lf 8523620447) (lf 8523620447)) (node (lf 9150688575524852891828) (lf 936857579513495608) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5838659591) (lf 1135001672419401772) (lf 5838659591) (lf 5838659591)) (node (lf 1630279) (lf 136351522422836) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 747687700647411720) (lf 7449927751) (lf 7449927751)) (lf 2056427)) (node (node (lf 57728185999399) (lf 6443089987) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323533) (lf 16643981408) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722662957) (lf 140749300678670) (lf 62129722662957) (lf 62129722662957)) (lf 3408145)) (node (node (lf 131403519221903) (lf 116553870327824) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832804037) (lf 1130494775330652172) (lf 14832804037) (lf 14832804037)) (node (lf 1657386792527921232) (lf 7674593222366639472676) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 7717969971) (lf 98967321215016) (lf 7717969971) (lf 7717969971)) (node (lf 1761493) (lf 137999849668628) (lf 1761493) (lf 1761493)) (node (lf 141303419117745) (lf 1153035864822644772) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2056371) (lf 11543363628) (lf 2056371) (lf 2056371)) (node (lf 876611) (lf 1130531062973005892) (lf 876611) (lf 876611)) (node (lf 136905775538359) (lf 9076861041537218084932) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29140078370853) (lf 13690830915) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 8855337975369133785142) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139051561) (lf 108856349229064) (lf 57731139051561) (lf 57731139051561)) (lf 141304358953151)) (node (node (lf 3154485291) (lf 1080956277062172688) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 1144026463994495052) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 1153056754067488782) (lf 139104127590573) (lf 139104127590573)) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573477) (lf 109962437656616) (lf 134702322573477) (lf 134702322573477)) (node (lf 12765696389844770111562) (lf 138001997414422) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2007157) (lf 114361021104184) (lf 2007157) (lf 2007157))) (node (node (lf 5301723143) (lf 136347495194640) (lf 5301723143) (lf 5301723143)) (node (lf 516143) (lf 109962840309806) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 1130537660848177232) (lf 1990819) (lf 1990819)) (node (lf 9372058511608756486326) (lf 9076897092324469669996) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8412526037914533249156) (lf 16107044931) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 139651399532616) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 140753863868424) (lf 128108608430249) (lf 128108608430249)) (lf 141304291852528)) (node (node (lf 11068532857727317475340) (lf 954862082686615568) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750363153) (lf 9298239993616737894484) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324271) (lf 936839987327189014) (lf 69826438324271) (lf 69826438324271)) (lf 3457325))) (node (node (node (lf 4764917767) (lf 3162479) (lf 4764917767) (lf 4764917767)) (node (lf 93696104730989123407855638) (lf 9298059825442386935848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820749) (lf 137999849816102) (lf 6241820749) (lf 6241820749)) (node (lf 139104933028069) (lf 140751448440912) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1225023080250834952) (lf 1080956277062172707) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 46734412161093) (lf 9371900848231422787630) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1130538762775740532) (lf 16443613413) (lf 16443613413)) (lf 17249018101)) (node (node (lf 127005875364007) (lf 1144024269602144328) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344237589254090412032012) (lf 117661971955796) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1071934784021905422) (lf 16040960235) (lf 16040960235)) (lf 3383707)) (node (node (lf 61026049777679) (lf 16912449552) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 138001863180296) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 1044943972181000214) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3391803))) (node (node (node (lf 1138699) (lf 3277175) (lf 1138699) (lf 1138699)) (node (lf 516157) (lf 9150548923247225389096) (lf 516157) (lf 516157)) (node (lf 778327) (lf 138004682637422) (lf 778327) (lf 778327)) (node (lf 69827109511283) (lf 1098992666072973368) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1810573) (lf 13087653934) (lf 1810573) (lf 1810573)) (node (lf 98531217821732469624815622) (lf 8855355988668131672116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1044925280483049480) (lf 6912794663) (lf 6912794663)) (lf 14020088513050675216444)) (node (node (lf 57727112224777) (lf 139651063988302) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132676) (lf 138554572243056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429613) (lf 140747018272782) (lf 68726792429613) (lf 68726792429613)) (lf 3178773)) (node (node (lf 7010555477762724118670) (lf 139646433083408) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 1130512367516958732) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 936845490522816548) (lf 132507192107185) (lf 132507192107185)) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 810740298346299432) (lf 12282388627) (lf 12282388627)) (node (lf 16711852233) (lf 138001997414420) (lf 16711852233) (lf 16711852233)) (node (lf 9445818464107209818288) (lf 96768163774502) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11610988677) (lf 286736) (lf 11610988677) (lf 11610988677)) (node (lf 8389107765) (lf 131952938975276) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 1130538759554515012) (lf 1925349) (lf 1925349)) (node (lf 136905775440087) (lf 1153049061244076102) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88255274378863047984037892) (lf 639043) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 9298122883533751631926) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 17180327944) (lf 66527500509225) (lf 66527500509225)) (lf 9445881521099734106302)) (node (node (lf 90068884478223274941366282) (lf 1080958476085461008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 9371900864724097204300) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167084) (lf 114354578456596) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 134153036538034) (lf 11275075624) (lf 134153036538034) (lf 134153036538034)) (node (lf 2056413) (lf 138004682096662) (lf 2056413) (lf 2056413)) (node (lf 68727329415221) (lf 135251742343224) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9597698182) (lf 774711497837576227) (lf 9597698182) (lf 9597698182)) (node (lf 17114325175) (lf 117659421818926) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 1130534363923857512) (lf 7852597349) (lf 7852597349)) (lf 66528440295481)) (node (node (lf 56628540153895) (lf 16643981379) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 13690994764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803241) (lf 1153035863212032012) (lf 136905372803241) (lf 136905372803241)) (lf 3195139)) (node (node (lf 130304007577771) (lf 12214255632) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901283135817486237712) (lf 1144046255204073568) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110621361578709332567834670) (lf 1098969576328445974) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3408175))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (node (lf 104465887019174) (lf 8855355982071061905448) (lf 104465887019174) (lf 104465887019174)) (node (lf 16980353237) (lf 1130531060959739942) (lf 16980353237) (lf 16980353237)) (node (lf 136905641074869) (lf 140753461706862) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801122309) (lf 11544059948) (lf 46732801122309) (lf 46732801122309)) (node (lf 97926681079912863791333380) (lf 9150404814656219037748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 738668406630367240) (lf 16443547813) (lf 16443547813)) (lf 2056315)) (node (node (lf 8486285992611741450374) (lf 1080976068271767587) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082885) (lf 138552693194836) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 7674584203072756809742) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293449)) (node (node (lf 11142328850567594819598) (lf 1080973869248479248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 138004547862536) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1107994367903711254) (lf 1974385) (lf 1974385)) (lf 3178821))) (node (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 1007679) (lf 9150666016837537234984) (lf 1007679) (lf 1007679)) (node (lf 17114587351) (lf 138001863180344) (lf 17114587351) (lf 17114587351)) (node (lf 69827109511223) (lf 1099008059235991608) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 157236471513110) (lf 13087703092) (lf 157236471513110) (lf 157236471513110)) (node (lf 963880284776317062) (lf 1135006070466150452) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 91263223513096) (lf 15638257831) (lf 15638257831)) (lf 141304224719037)) (node (node (lf 10920940888539839889416) (lf 138546787385411) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8707854107422429315212) (lf 139654889193596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 9002902898769591320590) (lf 139104396091627) (lf 139104396091627)) (lf 3326229)) (node (node (lf 8781505959783715618958) (lf 1117024657037197328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65427317907479) (lf 1130534357749841932) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303419363537) (lf 140749300858916) (lf 141303419363537) (lf 141303419363537)) (lf 3440973))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 155653) (lf 155653)) (node (lf 132503030833321) (lf 6715389554328785485864) (lf 132503030833321) (lf 132503030833321)) (node (lf 16577650899) (lf 138000521609230) (lf 16577650899) (lf 16577650899)) (node (lf 132507057856689) (lf 7674728330355460833316) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 909820592747806859) (lf 3416479) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1548467) (lf 95669054717996) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 138004547862584) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69826975260727) (lf 140753863868472) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 352291) (lf 900827140072210486) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 117659958689846) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 107763951239176) (lf 16577781927) (lf 16577781927)) (lf 9335178535360133824700)) (node (node (lf 128104984289445) (lf 783718697226534928) (lf 128104984289445) (lf 128104984289445)) (node (lf 61028197556295) (lf 1080973869248675912) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091621) (lf 1153035863346249742) (lf 139104396091621) (lf 139104396091621)) (lf 3326231))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 31339638464533) (lf 7822239234749645635624) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 138005084798996) (lf 778333) (lf 778333)) (node (lf 111830139851395719213236274) (lf 140748628885542) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1140973579) (lf 112163272884240) (lf 1140973579) (lf 1140973579)) (node (lf 1548461) (lf 9298113870836938735660) (lf 1548461) (lf 1548461)) (node (lf 1990887) (lf 1130534361642156102) (lf 1990887) (lf 1990887)) (node (lf 140204310323383) (lf 1153052360450097232) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517145063557) (lf 14362001475) (lf 99517145063557) (lf 99517145063557)) (node (lf 15638012103) (lf 13422411848) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487591464) (lf 140750776483848) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 141304359002353)) (node (node (lf 15772016811) (lf 954858784151683088) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395977) (lf 9372062994310682837068) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 96768029392918) (lf 1957999) (lf 1957999)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 31339772796951) (lf 7527172394363048755240) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056403) (lf 138000521789476) (lf 2056403) (lf 2056403)) (node (lf 68727329169461) (lf 140750643134532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 900827139132686376) (lf 9346855575561) (lf 9346855575561)) (node (lf 614467) (lf 139649654702126) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549)) (lf 141303956300021)) (node (node (lf 100617059377319) (lf 16913031292) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 14227767374) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 738668406630432782) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3318163)) (node (node (lf 130304007577741) (lf 13690830864) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107839688) (lf 137998238859272) (lf 16107839688) (lf 16107839688)) (node (lf 140203907735783) (lf 17181310998) (lf 140203907735783) (lf 140203907735783)) (lf 3424567))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 1107989974220161190) (lf 1080956277062484008) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 140754334040102) (lf 1826911) (lf 1826911)) (node (lf 9298276040563618513108) (lf 1044942872669356088) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838659603) (lf 94564442988588) (lf 5838659603) (lf 5838659603)) (node (lf 8412634141899923931268) (lf 117659824472116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 140747017928712) (lf 7047274567) (lf 7047274567)) (lf 2072827)) (node (node (lf 22542605918217) (lf 1144026468625399884) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 138552827412566) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792478797) (lf 96766553161742) (lf 68726792478797) (lf 68726792478797)) (lf 3162383)) (node (node (lf 97318524477583) (lf 1117004865827602448) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879316) (lf 1130481581190922252) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13577312605488510992464) (lf 792724804888477732) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131953275011240) (lf 95668786282536) (lf 131953275011240) (lf 131953275011240)) (node (lf 1108007568553951430) (lf 140754333843470) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419314385) (lf 8781587017975575740452) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 24740152582149) (lf 3359103) (lf 24740152582149) (lf 24740152582149)) (node (lf 1564843) (lf 100067101294636) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 17181925432) (lf 942181) (lf 942181)) (node (lf 113039213253971786519593014) (lf 8560226106682844512324) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1400995) (lf 13422362659) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 138550679928886) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642341) (lf 134152230699016) (lf 66528037642341) (lf 66528037642341)) (lf 115457101795695841518534718)) (node (node (lf 127555161366694) (lf 918826688060915728) (lf 127555161366694) (lf 127555161366694)) (node (lf 100948774286038799349235726) (lf 112156629123148) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091565) (lf 9003083042754686468110) (lf 139104396091565) (lf 139104396091565)) (lf 3473695))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 64324987297813) (lf 9150404808059149271080) (lf 64324987297813) (lf 64324987297813)) (node (lf 778315) (lf 16845766678) (lf 778315) (lf 778315)) (node (lf 16577880275) (lf 1153055656166457382) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863553039) (lf 10939531280) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228309039) (lf 7896026214343152943150) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1130531063778312272) (lf 1925315) (lf 1925315)) (node (lf 9372063017957968232630) (lf 1153055660595642472) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 6641602578041397330052) (lf 786499) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 131954818023496) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404841) (lf 140753058463752) (lf 132506789404841) (lf 132506789404841)) (lf 1157564759124410608)) (node (node (lf 59926403915789) (lf 12080021520) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395921) (lf 136347495694414) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574767) (lf 91263223513110) (lf 69826572574767) (lf 69826572574767)) (lf 3309867))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (node (lf 30239992635415) (lf 900812290893873192) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321749) (lf 1130537657895387172) (lf 6510321749) (lf 6510321749)) (node (lf 139104664576213) (lf 1044949474571255888) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1224988445433233416) (lf 107213658636328) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1663171) (lf 8855355985369596788782) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1130537662861443182) (lf 16443580645) (lf 16443580645)) (lf 17249018103)) (node (node (lf 127005875314855) (lf 963880284506996808) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388872717) (lf 16643981390) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 891790796242731022) (lf 7449976939) (lf 7449976939)) (lf 3449251)) (node (node (lf 8707709976289488486540) (lf 786448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 137999849668616) (lf 5704933395) (lf 5704933395)) (node (lf 140203773452463) (lf 17180327958) (lf 140203773452463) (lf 140203773452463)) (lf 3277113))) (node (node (node (lf 9740205152082650513412) (lf 3228021) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524279119913) (lf 9150539916047970631720) (lf 66524279119913) (lf 66524279119913)) (node (lf 794719) (lf 138002669371472) (lf 794719) (lf 794719)) (node (lf 9298262528114529304756) (lf 1044943972181000248) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5838921751) (lf 1135014320024813612) (lf 5838921751) (lf 5838921751)) (node (lf 47834058006599) (lf 138550545711156) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 96768029392904) (lf 7449927719) (lf 7449927719)) (lf 2072701)) (node (node (lf 57727112241161) (lf 131954482479182) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 16912449632) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 936826793187803150) (lf 68727060930637) (lf 68727060930637)) (lf 3440913)) (node (node (lf 96218744414351) (lf 131948912164880) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482325) (lf 138000521592844) (lf 16443482325) (lf 16443482325)) (node (lf 132507192107241) (lf 8560036937906308562980) (lf 132507192107241) (lf 132507192107241)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 7379508369780556333096) (lf 12282405043) (lf 12282405043)) (node (lf 16711868617) (lf 16845766676) (lf 16711868617) (lf 16711868617)) (node (lf 9445818464107210014928) (lf 1153049058962374692) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9887797121270128132100) (lf 3473791) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056363) (lf 116559775957036) (lf 2056363) (lf 2056363)) (node (lf 942147) (lf 1130533261996294212) (lf 942147) (lf 942147)) (node (lf 140204444672231) (lf 1153055658179723332) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 29140078338053) (lf 13691805772) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259970569) (lf 9150485880549023481910) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 114354578456584) (lf 66528037642313) (lf 66528037642313)) (lf 141304358887647)) (node (node (lf 3020251147) (lf 1144006672784883728) (lf 3020251147) (lf 3020251147)) (node (lf 53331750412365) (lf 8855392030659290234956) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307497500845) (lf 936838887815544852) (lf 130307497500845) (lf 130307497500845)) (lf 3260709))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 134702859460773) (lf 112161460944936) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827037) (lf 138002668584982) (lf 1827037) (lf 1827037)) (node (lf 68727597867123) (lf 127555160834104) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301985295) (lf 138546787147792) (lf 5301985295) (lf 5301985295)) (node (lf 8523341871) (lf 112161863598126) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 1130538760359821392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2039929) (lf 1153056760375722092) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113556504708) (lf 16107724912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7181279307) (lf 13690847308) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388457) (lf 7674584201973245181964) (lf 132506789388457) (lf 132506789388457)) (lf 141304157634800)) (node (node (lf 11068532865973856059404) (lf 1116991671687872528) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62127843385361) (lf 9372026969911710318676) (lf 62127843385361) (lf 62127843385361)) (node (lf 61030076637231) (lf 1044926379994693654) (lf 61030076637231) (lf 61030076637231)) (lf 3506477))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730988573316399126) (lf 9371846801737359360040) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369941) (lf 1130511269750145062) (lf 8389369941) (lf 8389369941)) (node (lf 139104933028053) (lf 140753059053672) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1543675923) (lf 1080971124227833896) (lf 1543675923) (lf 1543675923)) (node (lf 55531042086981) (lf 9372080992216517935150) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 140754334679156) (lf 15906676933) (lf 15906676933)) (lf 16712114409)) (node (node (lf 127005875298439) (lf 112163272900684) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827885064449117683724) (lf 14227865684) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 140747017994254) (lf 15906726091) (lf 15906726091)) (lf 3178761)) (node (node (lf 11142112669538808283150) (lf 17046683664) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 138001997414408) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374702) (lf 1062958370958917654) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3506491))) (node (node (node (lf 1006739467) (lf 3342711) (lf 1006739467) (lf 1006739467)) (node (lf 499755) (lf 1080956277062631464) (lf 499755) (lf 499755)) (node (lf 8523604047) (lf 138005085290612) (lf 8523604047) (lf 8523604047)) (node (lf 66528440377431) (lf 140751447654456) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 14765490316) (lf 95668451147822) (lf 14765490316) (lf 14765490316)) (node (lf 98531217821735768159698950) (lf 98962489589812) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 1062939679260966920) (lf 16040927463) (lf 16040927463)) (lf 14020088513050138345532)) (node (node (lf 57728185999369) (lf 116554675683395) (lf 57728185999369) (lf 57728185999369)) (node (lf 8117504253868195217548) (lf 139654083887216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 7674728318260832927758) (lf 68726792233005) (lf 68726792233005)) (lf 3195157)) (node (node (lf 8781505959783715651750) (lf 1117009263874179088) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 47834326425623) (lf 1130517865075179532) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303419363561) (lf 1044931881579905060) (lf 141303419363561) (lf 141303419363561)) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 16308953267) (lf 9297969753449839362088) (lf 16308953267) (lf 16308953267)) (node (lf 1745097) (lf 138002668584980) (lf 1745097) (lf 1745097)) (node (lf 9445818464106941382832) (lf 936845490657034278) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13758472325) (lf 1335312) (lf 13758472325) (lf 13758472325)) (node (lf 8389107757) (lf 136350985551916) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 140754334285892) (lf 1990885) (lf 1990885)) (node (lf 136905775440055) (lf 9076861042636729712710) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88255274414891845003001860) (lf 1597518) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 9371909859828724056118) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487820872) (lf 936856480001851400) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 9445881521099733975230)) (node (node (lf 11745468587) (lf 1135001672419213328) (lf 11745468587) (lf 11745468587)) (node (lf 44535523123217) (lf 8855401037858544992332) (lf 44535523123217) (lf 44535523123217)) (node (lf 8855504637150434525356) (lf 134148203675668) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 134152566751396) (lf 131952670539816) (lf 134152566751396) (lf 134152566751396)) (node (lf 1827027) (lf 138005084798998) (lf 1827027) (lf 1827027)) (node (lf 68727597867093) (lf 17181311032) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95667109314694) (lf 819747502097350696) (lf 95667109314694) (lf 95667109314694)) (node (lf 17114325167) (lf 11677728814) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 1130537662458789992) (lf 7047258181) (lf 7047258181)) (lf 66528306077753)) (node (node (lf 88858040197222780681601030) (lf 16644595832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 131955086458956) (lf 15772262603) (lf 15772262603)) (node (lf 132506789159081) (lf 9003074034455920082956) (lf 132506789159081) (lf 132506789159081)) (lf 3219847)) (node (node (lf 95119232770189) (lf 100060793061392) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579145) (lf 1135043453861691488) (lf 132505178579145) (lf 132505178579145)) (node (lf 110620845065368920025317422) (lf 1107976775717404694) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3457327))) (node (node (node (lf 108862792384647) (lf 3342703) (lf 108862792384647) (lf 108862792384647)) (node (lf 1107989974220161190) (lf 9150503887250951602216) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810645) (lf 1130533259983028262) (lf 1810645) (lf 1810645)) (node (lf 139104664461525) (lf 140753864360052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243022085866012676) (lf 13087637548) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 97926681115941660810297348) (lf 109963242962996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 96766552817672) (lf 15369543845) (lf 15369543845)) (lf 1024123)) (node (node (lf 8486322021408760414342) (lf 1080976071694614604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082829) (lf 139652204838996) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 8560027918612425900046) (lf 1941613) (lf 1941613)) (lf 3326217)) (node (node (lf 97318524510375) (lf 1135017065582231568) (lf 97318524510375) (lf 97318524510375)) (node (lf 46734814781461) (lf 138004682096648) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946281) (lf 140750776483862) (lf 62129856946281) (lf 62129856946281)) (lf 3195205))) (node (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 417835) (lf 9298239969427482083368) (lf 417835) (lf 417835)) (node (lf 17047478486) (lf 138001997414456) (lf 17047478486) (lf 17047478486)) (node (lf 66528440279127) (lf 1108015258624950328) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 157236471513102) (lf 98962489499700) (lf 157236471513102) (lf 157236471513102)) (node (lf 1035937878814244998) (lf 109963377180726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 891803990382395400) (lf 16577847527) (lf 16577847527)) (lf 9445872513900345131228)) (node (node (lf 10920940896786378424328) (lf 139648916504672) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8707854109071898083468) (lf 918844280381472840) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 1153030365788028942) (lf 132507057873101) (lf 132507057873101)) (lf 3162391)) (node (node (lf 8781505959233624260750) (lf 1135039055815114768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 1130537656284774412) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363505) (lf 936838887815708708) (lf 141303419363505) (lf 141303419363505)) (lf 3457357))))) (node (node (node (node (node (lf 90119) (lf 3539279) (lf 90119) (lf 90119)) (node (lf 97318457409704) (lf 94569274638376) (lf 97318457409704) (lf 97318457409704)) (node (lf 14967038151) (lf 1130511268139532302) (lf 14967038151) (lf 14967038151)) (node (lf 141303419347153) (lf 7674737337554715590692) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 1548459) (lf 9297942734051098345516) (lf 1548459) (lf 1548459)) (node (lf 193520556818512) (lf 138004682096696) (lf 193520556818512) (lf 193520556818512)) (node (lf 65428660084791) (lf 140753998102584) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 417827) (lf 963877534855512118) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 12214599734) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 108863462883336) (lf 15503777959) (lf 15503777959)) (lf 2089087)) (node (node (lf 96768366002340) (lf 819747494782369808) (lf 96768366002340) (lf 96768366002340)) (node (lf 61028197556239) (lf 1117002666804510792) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057823949) (lf 1153049057485979662) (lf 132507057823949) (lf 132507057823949)) (lf 3359007))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325255864357) (lf 7896026211044618059816) (lf 64325255864357) (lf 64325255864357)) (node (lf 761939) (lf 138005219033108) (lf 761939) (lf 761939)) (node (lf 16577896691) (lf 1153035864956862502) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 5235040272) (lf 1140973575) (lf 1140973575)) (node (lf 16980091053) (lf 98967723868206) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 1130537660177088582) (lf 1892547) (lf 1892547)) (node (lf 140204310192311) (lf 1153055658985029712) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229469349) (lf 14362894422) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399365) (lf 116561655005256) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205353373736) (lf 1044949469739221000) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 141304358969585)) (node (node (lf 15771984011) (lf 1080959575597105168) (lf 15771984011) (lf 15771984011)) (node (lf 62127843418185) (lf 9372081008709192351820) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574827) (lf 891802890870751254) (lf 69826572574827) (lf 69826572574827)) (lf 3424553))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1543577607) (lf 1543577607)) (node (lf 31339772698647) (lf 900812289685913640) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 137999715598372) (lf 2056395) (lf 2056395)) (node (lf 112434528969722038816768052) (lf 936857585956028486) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 44531361898509) (lf 918826688060915747) (lf 44531361898509) (lf 44531361898509)) (node (lf 680003) (lf 900815589428756526) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1108015258960576620) (lf 7852564517) (lf 7852564517)) (lf 136905775554793)) (node (node (lf 96218610196615) (lf 17046986878) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388921925) (lf 14362001486) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150634525732254580904) (lf 747675606019391502) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326211)) (node (node (lf 130303739076749) (lf 638992) (lf 130303739076749) (lf 130303739076749)) (node (lf 131955422757064) (lf 16844488712) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192058031) (lf 108856349229078) (lf 132507192058031) (lf 132507192058031)) (lf 3522871))) (node (node (node (lf 9740061023700435124228) (lf 3424627) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339772813353) (lf 1116985074618318888) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338135) (lf 16845766712) (lf 6510338135) (lf 6510338135)) (node (lf 9298276040563618513076) (lf 1098986069003108408) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47832446984211) (lf 1080971124496269356) (lf 47832446984211) (lf 47832446984211)) (node (lf 8412670170696942895236) (lf 12080382004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 91262015422472) (lf 7047274535) (lf 7047274535)) (lf 2089211)) (node (node (lf 57727112241189) (lf 117660831105102) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 139652339056726) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478765) (lf 936845489046421518) (lf 68726792478765) (lf 68726792478765)) (lf 3244303)) (node (node (lf 131403519221927) (lf 1135019264605519888) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308438262509764628) (lf 137998104690700) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1657386792662171728) (lf 747687701855387684) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 7379481348182792060968) (lf 1466419) (lf 1466419)) (node (lf 14430150857) (lf 16844505108) (lf 14430150857) (lf 14430150857)) (node (lf 141303419314353) (lf 9002947946860493013028) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 2056383) (lf 109962706092076) (lf 2056383) (lf 2056383)) (node (lf 827459) (lf 1130512371275055172) (lf 827459) (lf 827459)) (node (lf 113038991888536552793096246) (lf 1153035866970128452) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1466531) (lf 13423370312) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 139650191573046) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 17181310984) (lf 62129454227529) (lf 62129454227529)) (lf 141304358953199)) (node (node (lf 127555161366692) (lf 92364211552272) (lf 127555161366692) (lf 127555161366692)) (node (lf 100949364644900102929465358) (lf 1080976068271784012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 1153052356020912142) (lf 132507057627309) (lf 132507057627309)) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 93091568025198314593337380) (lf 9297978760649094119464) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1007711) (lf 16844783638) (lf 1007711) (lf 1007711)) (node (lf 16577880243) (lf 107763951239224) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 6442999824) (lf 3154239499) (lf 3154239499)) (node (lf 516151) (lf 9150404811357684154414) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1130533262801600592) (lf 1925283) (lf 1925283)) (node (lf 9150697582724241866934) (lf 1153056760107286632) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526040113757855906) (lf 1597536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044949476249747652) (lf 136352864600136) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 1108015258624950280) (lf 136904835915977) (lf 136904835915977)) (lf 141304291885304)) (node (node (lf 11068316684945203691532) (lf 918833285130780688) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62127843418129) (lf 1117009263874277460) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856700463) (lf 882796790993436694) (lf 62129856700463) (lf 62129856700463)) (lf 3375405))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 65424633258007) (lf 8855337967672552390696) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321741) (lf 140754334023716) (lf 6510321741) (lf 6510321741)) (node (lf 139104664576181) (lf 1062963873080770640) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1225023080250851340) (lf 954870334661230632) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1728707) (lf 95663954706478) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1130538762373087342) (lf 15638241477) (lf 15638241477)) (lf 16712130793)) (node (node (lf 127004935774343) (lf 1117002666804314147) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928820162573) (lf 16912449614) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960523) (lf 936826793187524622) (lf 7449960523) (lf 7449960523)) (lf 3482023)) (node (node (lf 8707709974640019669132) (lf 16107044880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 16845766664) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374758) (lf 891820483057057814) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3309881))) (node (node (node (lf 9740205152083120300038) (lf 3342709) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11511308765289750364200) (lf 9298113868637915480104) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6376054863) (lf 138004279984232) (lf 6376054863) (lf 6376054863)) (node (lf 9298276040562678857908) (lf 1098987168514752568) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10256777044238822162438) (lf 11677319203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 98530627489893313900199942) (lf 139650057355316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798663) (lf 90163711868936) (lf 7986798663) (lf 7986798663)) (lf 14020088513050675347548)) (node (node (lf 31338833158153) (lf 138546787237955) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793800333) (lf 17046683744) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 1044913185855307790) (lf 68727060930605) (lf 68727060930605)) (lf 3457297)) (node (node (lf 131403384971431) (lf 136347495546896) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416773) (lf 137998104985612) (lf 16443416773) (lf 16443416773)) (node (lf 141303419363565) (lf 1153012775078117412) (lf 141303419363565) (lf 141303419363565)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 7527082322370501181480) (lf 12148170899) (lf 12148170899)) (node (lf 1761481) (lf 16844783636) (lf 1761481) (lf 1761481)) (node (lf 9445818464107210014896) (lf 9076861023945032040484) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 1126004373065187498) (lf 117659287601196) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 106994141370981130044981282) (lf 1130534361507938372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204444672215) (lf 8560226107782356140102) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 55528894341157) (lf 639011) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 8855355989767643299894) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 127550328602632) (lf 66528037642281) (lf 66528037642281)) (lf 140204310388959)) (node (node (lf 7181017131) (lf 11543085072) (lf 7181017131) (lf 7181017131)) (node (lf 62127843434573) (lf 9150539935839179931724) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127393965) (lf 127555160834068) (lf 139104127393965) (lf 139104127393965)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3260771) (lf 2483200005) (lf 2483200005)) (node (lf 103366241173668) (lf 11274928168) (lf 103366241173668) (lf 103366241173668)) (node (lf 1810643) (lf 138004279394326) (lf 1810643) (lf 1810643)) (node (lf 66528306159701) (lf 129754184122424) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 81605370723237347941498886) (lf 138551552344080) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1040447) (lf 11677581358) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 140754334384208) (lf 1876069) (lf 1876069)) (node (lf 66528440393833) (lf 1153055660998295662) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368103) (lf 16643981347) (lf 1368103) (lf 1368103)) (node (lf 7181295691) (lf 116561923440716) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899561) (lf 1062946278478807052) (lf 136904835899561) (lf 136904835899561)) (lf 3162371)) (node (node (lf 11068532865973856010252) (lf 1135006070465789968) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 62128917192721) (lf 1135024762163822678) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438094895) (lf 1062940778772611094) (lf 69826438094895) (lf 69826438094895)) (lf 3522861))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 7822338313941447966760) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369933) (lf 1130512369261789222) (lf 8389369933) (lf 8389369933)) (node (lf 139104933028021) (lf 1108015262517346412) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14094319763) (lf 1116999921246863400) (lf 14094319763) (lf 14094319763)) (node (lf 46734412128261) (lf 100067638165556) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 140754334695542) (lf 15906676901) (lf 15906676901)) (lf 17249018089)) (node (node (lf 6715398561535624495238) (lf 954875284275494988) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947084) (lf 131955623329876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 792723703900438542) (lf 16040943819) (lf 16040943819)) (lf 3211529)) (node (node (lf 11142328842320922066958) (lf 918844280247222288) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 138002668584968) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788341934) (lf 1071965570347876374) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3350935))) (node (node (node (lf 5033287691) (lf 3424633) (lf 5033287691) (lf 5033287691)) (node (lf 516147) (lf 1116985074618466344) (lf 516147) (lf 516147)) (node (lf 778319) (lf 138005219508342) (lf 778319) (lf 778319)) (node (lf 66528440377399) (lf 1099005860212703288) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 157234323701774) (lf 12080021539) (lf 157234323701774) (lf 157234323701774)) (node (lf 127008023044231) (lf 954862083492184116) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 140748494503944) (lf 16577798375) (lf 16577798375)) (lf 114852565098911132447113276)) (node (node (lf 10920724715757726105608) (lf 1135023662652096579) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8707800064226900869260) (lf 138555109113976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630988) (lf 7674737325460087685134) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277077)) (node (node (lf 8781442908838841073806) (lf 1135023662652096528) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426781003799) (lf 1130531059214909452) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192074449) (lf 1062946280089419812) (lf 132507192074449) (lf 132507192074449)) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 8929043885775664726162) (lf 9371756729744811786280) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2040021) (lf 138004279394324) (lf 2040021) (lf 2040021)) (node (lf 9445818463007429755056) (lf 1044931881714122790) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13758734477) (lf 548880) (lf 13758734477) (lf 13758734477)) (node (lf 12685058221) (lf 138550008840236) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 1130517868967493702) (lf 1876163) (lf 1876163)) (node (lf 140204310421719) (lf 1153049061915164752) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414894044026257412) (lf 14227767363) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147973) (lf 1144014369366736950) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 140750642249736) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 9445881521099197104318)) (node (node (lf 11611234443) (lf 11677319184) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 1080976068271931468) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 140751447654420) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 1098981675319574692) (lf 136350717116456) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827019) (lf 138005219033110) (lf 1827019) (lf 1827019)) (node (lf 68727597867061) (lf 891820490170613828) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11678113930) (lf 11275624488) (lf 11678113930) (lf 11678113930)) (node (lf 139650796011694) (lf 131953073193006) (lf 139650796011694) (lf 139650796011694)) (node (lf 7047258149) (lf 1130538761970434152) (lf 7047258149) (lf 7047258149)) (lf 1693419988264583272)) (node (node (lf 88859811084653856798556166) (lf 16912449571) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 136353133035596) (lf 13758980235) (lf 13758980235)) (node (lf 136904835670185) (lf 9076861010750892507148) (lf 136904835670185) (lf 136904835670185)) (lf 3252619)) (node (node (lf 103915728511141) (lf 1135007169977434128) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027423944) (lf 1144050653250650208) (lf 14027423944) (lf 14027423944)) (node (lf 110621361574202983892762670) (lf 107763951239190) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3506479))) (node (node (node (lf 22541129293831) (lf 3375473) (lf 22541129293831) (lf 22541129293831)) (node (lf 135252682399922) (lf 9298077839840896450600) (lf 135252682399922) (lf 135252682399922)) (node (lf 16980353229) (lf 1130534359494672422) (lf 16980353229) (lf 16980353229)) (node (lf 139104664461493) (lf 140753998577782) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1243039678052057092) (lf 918841537910636588) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 117111747322053) (lf 112162266251316) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 78069083783176) (lf 1892455) (lf 1892455)) (lf 1040507)) (node (node (lf 8486322024707295297670) (lf 1080976073842098252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 14362083414) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930667) (lf 1153011674090078222) (lf 68727060930667) (lf 68727060930667)) (lf 3522827)) (node (node (lf 97318524510351) (lf 112155421147152) (lf 97318524510351) (lf 97318524510351)) (node (lf 64327135043605) (lf 138005084798984) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 140751447654422) (lf 62129856946257) (lf 62129856946257)) (lf 3227973))) (node (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 1007659) (lf 9372026945722454507560) (lf 1007659) (lf 1007659)) (node (lf 1585320401457348688) (lf 114357464334392) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440279095) (lf 140753326932024) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1288081174635397134) (lf 12214255651) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8486466154191170060422) (lf 112162400469046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1044926379994693640) (lf 16040911047) (lf 16040911047)) (lf 9445872513900345131196)) (node (node (lf 97318121824421) (lf 1117024662070427760) (lf 97318121824421) (lf 97318121824421)) (node (lf 61028331806791) (lf 8855355999663247949896) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873069) (lf 8560226076996030562318) (lf 132507057873069) (lf 132507057873069)) (lf 3211543)) (node (node (lf 97318524526761) (lf 1144050653250650128) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248672326) (lf 140754333827084) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507191877809) (lf 1044925280483213348) (lf 132507191877809) (lf 132507191877809)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p29573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c0248db11b8201146a681e51b6e374c08580611bae14040ad80cb1ba23bfc00484e30aef376c3878ddc80c3011c003804b1b82032c6e880610e8a371c2bb8f2d1bb915de35a80470096010c0248db1008a35340f28db71ba61af46ec8ddd064e184c39a8dcf0dda1be46ea83510a9a17742bb4745808e001c0258043009236c46e080451a9a07946db8dd309c2032c6e880090e8a37723bcc2bb0e351d16309820a8013011c003804b008601246d88dc1008a35340f28db71ba6032c6e8805f00c20024000817f1b4e12fc291883f0e7a1e4c08d81a9035a08243058dd4800f032c023804900860b2c0038db30a0e0c0420b873e83d31d143bc40c189fe370a003c0491bd2011c02180451a8e030400380491bd2011c0228d471b5607a435a8049008e010c3cc8db51b5a2c5435e86bb1b7636f420485031a9d001e0248de9008e010c0228d47000e0302796c6130789001e0248de9008e01146a38dab03d2001c58ac0430596098c28184090601001e021800700c20b2c19082fb08322c5277fc5ff0ba937a602185071b870c8439f4dbf8c220c8c2a44db988120bfa6dbc10b09f6060c0ad41ed810207b405c448d8d1e12342914daf804202ea6a5c21d052d20c610a825c8f9b11841e147cb9aa61f2a3b1c2291c1d1ce60d482088e431b9c390415f90b21f32003c2430196017c03080470092012c02280430012000400387391ba235346e78dc11b620794085815f02ae126425184df0a0a13ec0bf8ddb1ba6369c6e384bf0d76148c41f873d0f26046c0d481ad1dfe375239cc243008e012402280430e72370c6d987631e2d1ce612180470092011402188311b5e36ac6a3831b0e7e13fc2818db91b7a37a46db80c10092011c02187991b6a017c03081d10e721aec6d64831808e011402185071e2e20c46a58dbe9e070b240848041004d08d61198235052d3bfe1b3860b0b393bee1b283be9bd30d9c1e0c60b0781214e43f877490630c6c39f47e389ba0104172473989d2002c00484b90bba1534291883d0e7220c442984970d0a16ea19fc8210fc5001e003824300be018402380490096010c6f48dc11b62042c0af81570a0a140427d817f1bb6375c6e98da7067e371a6f4c243000e011c024804500863c5c05f8d469aa721fc3c9433f8d760cfa6a7c6270d5d1e66191874989f21cfa19fc4e1097a00240008efb0a46023c423811b0e921e620f1c1e303ba0a5a003c0070196011c02480450ec6011c6e14007800e017c03080470092012c02280431a9e354c19f83c10e7e182c10185071b6e0d44522433f808a012c0248047067d354e6a681e51b61353e02380490096010c79647879e061e1a6a2c2cb05f51d8e6a781e51b650cfe6a281e506423532003c0cb010e001c0d482d1048601240258045008611847998d5306ea0cfc05d8d771ac2141c085876302b9354e02f80611aa60f141018a329aa7011c024804b077a08343b18d45864236c23b1c34500be0184023804503ce07940c1817f1aa2354c6a28d491dfe3bea39fc2cb05f9025627f850703e9001e1a282430196017c03080870016001c0008461012a1d8c39f87df05b612f42648de9054a03d2799c0470092012c0218dc31e5b37046d58f2d1e530b2c7944de9808e01240258045008637a46e18f2d151d37a623082d11bd20dd419f80bb1aee358408585071e6605726f4cde91412080c1e24de9877a08347998db5064606146f44f3383ca05fc0c18d5c9e433c843c34f318b4a07e2797c0f508760a5a783c74f0f19225678387868ddf1b7437747538f0e1d4c4118486900b22544024f2d808e012c1908dc09e570aa407a4d4b83ca352a794c50705f93c9e085815e9e4b06740ff81f89e47117407a4f21911e208a78fc19d03f13c7616583009e373c142424f198596141c1804f178216141c0af4eff84d23bfa78ac72516d93bee2708efa8eef1ddc0704efd897a3bf2401c88f10053c4e07087e11e1321643bb45778016000426182db1e1215da428c87110a13c4631386649e1f1b943814f0d90fe1f72785c50702b93c2642888710fbd204e44788128e9f1d3c40247b1910a1ec2783c75310461212782cec910493c0e4478880902f20b440b4f018e9a205277fc00b0012000426482db023a1f8c41087969dfb130c2f5471b8dce1c6a77dc00b000212f416d85231df31f7443f883e9def18fc14d86f29deb145c779c1131be93bc62a9859a90bf217c2f34eef833a07d22cac19d0b2a048c0e5454b89321aaa2a4c5490932152a776c4990936173a446c4fd0d55217e446888f10bd218e3a788629dd73afc4404ee984ca3b9e14881fc9dcb043408782969dc706740e64ee18dca0a9c2cb87049dbf145c2f44edd8e9e1dbc0674edb82420a7c0e447c3910a1f0a76cc2cd059e112276bc3c907c93b5610a8ebd833a0a7c14b48618dba0a742b785e710be21843a9874b1006220c37a84251d793b4e05a89d89da308441294ecf90fa1e6a2ebc087019d17562ea84a30bad1f060558ec4817f02fc00c80c08ea31d443e04ecd8e7220c424b4ecb9d961c2a44ac86511293b2e44a87bd90ca1ef23dcc88f0f713b2644288829d8b1b7c7624ec7911e1e1a762c4770b560adc3858ec381fa3b0644b878f905a1e3a75fc88f11193af6214838e9d770e7c244c4690909121e2448425090d) (ReplayFast.packedGroup 6 0x31241218fc91bd613ec1fc86b50eba1f5c3f882c31b523e1c7088fcb09d63834709870f0bea17540a28eed0a853f2e0258e091f6601ac3ad88210f4631241218fc91bd63ccc70484fb02163f2c0ad8df31fa33ef40f28e0d0716356a7e5cf9b1c11253e33583db07de253a7e4c10309e60502624c3f90d6a012c7d9806b0eba1f5c3f882c31b523e1c7088fd11f9237aa536c6d71c25253e16e8e0487f30fe4708804b1f6601ac3ae87d70fe20b0c7e643f98d9e0fe42758e0d1c261c3c2fa873287f3012c7d9806b0eb620843e7875d0fae3f2c6f58da90fe21b3c7e88dfd048609bc3ab887f0e761f741618c491e660bcc1fc83f5129e2944195841d1c0a29b453b82db089a0d24219881b110a2094240494f844237f436781451b2a035411480c31c1e253c2668627083a19aa061c00d00e602c40618d5a9fa313ec0858fbe9f97012c7d9806b0eba1f5c3f882c31f963f3e7088fcd9f0e36a27e5c4f30206012c367806f0eb63f2441082430f4605027e4cfc11be53f16081824702823f143cd4fc189ee13cc08182c30eae1d743ad8fc110fe1f5c41085f910661fc43d18e0d1f8e153431084969f8f0b0c08184f302820bcc12183f30d5d3f06279810305861d5c3ae875b10fe1f5c41088330fe21e8c179813f07e607447e086ae9f8b21f43aa806e9e9b1c3c279810305863d3435684ab07e6174417981d11f871fbc7d6813e9f8312ac31085d3092e15347064fbf9f3605727dec1e71b6d3eee3658e129f73088413746fb8df633c27afc1031ebd1bee37d8faf82ea37f237dcfaf0df60c0c1878e0700b637ac6d48fa91c1e36547db8dfc9f1b3e343d24fb7848e1af411487c91ee53ea6007801f09b20fbc17346fb9c16010c37d805b1bd636a42738d95005a01b43ae875b0fae208442387a30a46148435a85db0bba38347d48e128df73ebc7d98e071c16010c37d4fb58fce21f43aa806c8df737f4272806d1f0a1d7435a86bb0d7a1f5c7098e111c1e211c26c83ef0c4e1484332866b0bba1bec7068237042a3d327d9c02d1b293ebe7058dfd1c0a33c418a803100863ebc35a86bb0d7a384c7088e0f0c4e3ecc02d80590812140c6f58d5b0d52139c3878f7703a638327d9ccf102ea381418a80310a16381c19784e500da0b043ab875d10fe1f5c3ee87f105ba0bcc1ed8fb187e6108a7d7c175062a010c7d78e0700b637ac6d4810309ce091c7d18f3502813ebe0ba831500623e127d6c8210f453e863f78fa10a393eae21f83729f53040c0a08f8f027e090c70881d109fa1c3c7a684ab0ba13e9e0e280a1068a0dc4702803105b53e9600780190972382c25e81c51c0a0dc40504fa38972148a7d0c82110893e7e6e8883c9f3b12ac3324f9b830637ca7ccc22901c13e5e7a48d5a9f2b138c0ba868f04de1884110866a9e53016c7944f938582014c18383fd0fdb3e1c3f680ee9f23011c077800500d93e3e1288f729f1b1f5c423851e9f170c0c18e8523097a38127c4c02f005634d23f6cf6d0fd93e1e27783fd05e53e167b0804b1f0721147c0c06d04c720843ad426184c20a2c1314f7f899a1b542a34dc38202370a7bec6650432168a7b9c1031ee53dee081824902d6050479a85249ef321c43b34f77820605a409f8f75936e01b27b9c4e700a205027b8c2cb05f13dbe08180d5048e050407787a11edb21643c0424180b20bf2092c125047b0904142823c9e17016c7854f6b88120be27b4caed053a2a2a7b3c43b086a0aec38e466f8d321de2334c109007a04b22d1c66f093a19a22cfc5a30936167a7b2c8890f6721943d94f638c7e19045ad47b78fb21eda7b0c4e50a453d7e3cd87e7027e02b47a14f5d89ba04d27adc3a310c13d6631386669eaf0ae412d4b8d87460edc1d78b8c9d97076436f8eca9eab1f5c4234f5380f602e2388c71108913d4603d80a09e9f1b9c372872e8d633b9414b862f043d1ab635684a50d611f1643c87c49e9b13f438786aa9e970f443184f4980f602ea0cfc10d033e009a799c04b1e653d1e12481409e8b007425a4f4389e63d0616182f09e7f0b0c02a82f29e7b085414b4f3b8216140425a49b79d9e1d524d9cf3b136e18f44d94f3b8c7e19044fb4f3980d61e4e3c98f3790fe1d5a79acecf10793cce16182f100d636be3f3887d0ea9006e00d8dae9e5b0c5c1858bd49e030e7c1db898e9bd332241128c24902321e4408462d896a1ba431684489bbb0b0c081879b0fce050434082f29bb7040401984bf023d376619585409baf13d42a14883801a1e4443e87368e97220c3a58877904a120a3a6c74d10ed375622886ee9ba70b0416d4dd190fa1f9a08dc10102351bc636e86f09b9f1b7414d86f08c531ba43144dc7858212f418882da8c5318a42244dc3844a12fc01b811c8f9309bc3cd887d0f91370633087009b7b0eb40674dbb8dce11ec353871c9b6b0acc05a80fc9b67197432684b486b30a742ba86f486ab0d5421483589b5b1b9422d86550e09369e2008f010f151c0e22f87029a9f1b9438087030c4e134c25a4d4d8eae1cf6006873d0e75351e2ab834286bb01fc1ae80a0962b1b9c348871d087a18c23a2c4850e1615de75f882280c30af4390400989a206042a240078196011c024804b008a010c0038dd11a9a37046d881e51b6e374c0308dd71dfe371c00486bb0aed002602380070096)) (q (ReplayFast.packedGroup 6 0x17c1818df30306151c2678e05061233c23e8c88f0fa20a023bdc24b07de1ddc707877b0c461ae43eb88750d1d1dde1ed83ef1b2a383c06a8f9880bf382402f877700b637ac6788da90086007c6fe87ed1f76091c0b4810309f205043cd87a110fa21643aa878100da3e4401883f31c0a0c7c17c47ed9bd637f40b48da9048e37cc3f684f109da384470685f915e23814018806d0eb620843d18fd71c252bc627c8fc08fdb05a412381031eea05023bbc05f0eee38223f0c6270d51039e1c580e70efb13ac1c58f408eef33c47038da90efa37f40218fb30656108420b841d1c0a2bc47d98dfd0586010c27d8d9501aa1ddc70883fd04961fb23bbcd951bfa31243f587e11c1e216411483df0eed31266ca87eb1c1e13141ef82dc8fd71334313866b0cca1abc10a82a3046d1df66d48cf11c0e1df46fe80431f661fac578cdeb129f05a403689b70e751fae6fe84fb1efe383c6f98d95047a08a47a386cf083238441fe8af08efb05846d48cf11bfa010c7d9806d0eb620843d1873b1f3637aa39dc2471f91017e02f8cf08b7f042c785449180de188c3478fe70f490b9e16482e681cf02dc7bc87ea8187126c2e9407390fa1df202fce09018637f4536807300be12440b480e6892336a402f8073129e011c036875b10421e8c24780e79bd637cc27c84b7030637747ef80e6891f124424580bd848e0502039c0bd1c0e017c25b8fb30daa383c6fe84c1098a382c702832b07f234d46248df31bd605a403943f9859200fc7e540e787f2382a05ec0bd01ce3f721fcc4c31c09039e70380bd1be6012c2df40bd9c0e37cc7de8dfc80e7012c02f8491091e122c03687570eba1d6c3aa887f0fae208443e873b0fe21e8c17983f91bd63d7c0a08d5b017a01cc00680e71b510fe61fc8db69f7b3ecc025805f0922122c0368fbd0eba37ac3eb8db70fe20fe27dec04b00da1d6c41087a31f7a050202fca6d00bd01be081806e8fcf1f9c43e875500963f1a7dec2471b513dd67d98f7486df15342bc405f86de3f741b7805f02c237cc2df83251e8d16fe7de8e0d09f6042c0b0815b03a2381c7f08fd107f213ac2df8e0a9fa7011c6d4494f89f20b2c4a74c49818a37cc6dc8d5a86df0dbc6248e069b7307946db436f9f660dba05ec1030eb620843d180bc86df0dbc0258db900d93f3616182511f0e3f247d6cfad0fdd36e602582c31f9a38422dfc7ef0a9a208442d85bf0b7a1c1c2ed87331c2516d6025806c86df36e46f984f706de132c6ee8deb009216d47d9804900d916d63ab875d0eb621fc3eb882110661fc43d185b51e853f3e3ee887f0eae01b27e5c37105c91d9e023806c86df1d9c6dc436186de0d842244fc1899e3f3a4a7c0311fa51d9e7d987671bd601247058df300da1d6c7e088210486253a05ec13f03a202f23b3c7671b73381c16584f7064a36e23b3c10b09ee012c7cd815b0ece3f1e7d9806c8ecf012c3ae87d70fe237cc1fccfbd1fa238342758f40818738241fc8a6d01863f740618161096e13ec2a38dfd064a1d9a061ca6d01853ec634884b49e9b18ac14b40c39892030a6eec1830c0a150a12cc25704b20a5a061ce070096030c27d84f71bd638447d98ddd00d5030e70380c31c22012c7d9806b0eb620843d18f4d1bd63f241248dfc9e9b3ec425b8f9b1e99030e703804b1f6212dc247848b1f663ccc03587570eba1d6c43f87d710421cec3f887a305e60fcc0618deb1f8e189c7e540c3896e3d347d984b701863f2e70784c51c0a3f646ec40c38922123c31386af028a36a406180d51b293ec670584c31c0a0b247d884f91f953ec67d88e069f9b1d743eb87f11f993ec670584c31c0a1304707848f0916012c7d9832b07de01ac3ae87d70fe23ec417943f99c123f6c1fc4fe78fae21d27f2c87f1066125a7f1c6f90e693f8626581611e990576085815c9fbf13e418f84cf0a8d3f6e6248fda9fbb37ac0b48dfc9fb71d9c6fe4f478a92183c70947679c0e012c161816102d237ac6f9810b09f6056c7de8fd103ca07447068d5b09d60bc43f387eb10fa21c43aa8767016e000c03443f99c1231241fc407182060124037c4f11e8d0006037800100e13f3e18f85408c430b0401882dc87f30fe43108dea9f7f154c2e94ddd9bfa1d6c1248821129f1e8c7e446218c4237f22dac4f3020604fc0e882c30b69188670384f300963f146d443f99c1229b46fe8e0909f6042c1fc862104863efa310ce0700963ecc035875b10421f3c3ae87d70fe21d5c43f87dd0c420b0c7e78fb3099609bc110894f1c1e08a46ca494f8c4e253a310ce071bba37f22dac4f71f8e12ac31084970b6a38342f685d29e9b3f642a14ddd8d6a012c1618fb300d61d5c3ae875b0eaa21fc3eb882110fa20cc3f887a31fb637ac08184f31e863f2409f8ddd0486384427b8fc70c42125c2da8e0d1c2617b47a64fdb80963ecc035875710fe1f7427d8fb30d6a0b0c2658fd91bb2381416e82db07b60d147ed8e110d72383c70986f91f3a16627edc4fb1fb23ecc16184cb0d6a376470282dd07b6384c7ed8e0f07be36527edc6270df219927ecc6011c250fe67048c4907f13eee2788fbb1c213f5e0818141027a13b40e88e0d0bea1c3c2ea4fd5834a0a5a7e9ce051f970c7c17e4f379e6e1f72624c4f905960c9417e43f99c16381c704804b1f6601ac3ad88210f46) (ReplayFast.packedGroup 6 0x376237bc6dd0ded047e080811e8233040408c411d8202047216cc2c105b1050e0818142827b040c09e42f385860bca09fc103027d1c3636f870c8e131b7c384459583fe16523ecc6dd1ded1bce36e86f285df0b0c17742f585860bd237ac6dd0de91c2e36f870a80f31f6403c47c78fb21f1a3b8c7d90ee11ffe416882a8fe720b43ff47d7905a1fca3a3c7d70e8d1d763eb875c8ebf20843af474390421d0a3f7c8210fdd1ff643287fc8f5321943d4476f90ca1dba40ec87910391e9e43c87a69037221440d47ad910a1eb23a0c8850e811fe644287f88aa3223c2a847d3911e1f4a40fc85910e50cee438833a901b21c4406476190fe1d8239bc87d0e6d18964348624903b219c31245519092154240dc84b0aa1125e41d8496903320e424b47f7906e125a3fac835092d10ce40e84328fab207c21947d3903210ca3d6c81b08650cee3fa833a8ebf1fdc19d42818faa0a023a0c7d30501066e3d6819a80f31d7c03c400d8e82003239bc73700191d0e3a1800c8e8f1d1c0064dbb89e601541c08f408efb013c3be4db980aa3f22120c2cb048136d60848f5c9b531ba47a54d9580aa3d0a6a3c2cd1a8d1c0e37287029ab711dc6da4d3582e2370a004c4fb001107b602b81ec8c631ba431847198dce1c6238ec6e70e391c7e373871e82b7042c0ad4159821605621a1c2cd068504d6084813482670424099412f821204ba098c1090261055e085815685c70b2417142e985920ba22adc6eb0ab51c0637287008dff1b9437f46fd8dca1bf217fc2cb05fd087e087821e87b30b3c1ec412d821204b2382c6e50e090b9616482e485c30b241704cf180ae36e2624c2bb1b752bc602d8f168fc70b243f14a7388be3b82525c36905c91e16148828d04b9050627381030f0a0502514c5dd0a390bee16583f305f5253e27f873e87f313541fc487585723b523d2c7d70f4902f60b580bc85b700d404782da90bb3cd4290485788f60182423c16b1f6d2056219881508011f3e0b586bb00de1e1679a85228f073e7c290477b84963e4a178c443081900160028cf11f5e33c47e982f0891b140c7b543fb80b61cfa178cdfd19e2365401682f10606001418a8e05061e381c2468da901aa0fec1f984091c22138c125877b01de1e143c187d7104221d43e7868f0c46383c26c8e130da63e521fdc2f106060014678830f1c0e37f46ca83151c0a36a442b82c90a160bfc26f85030a0e38441308deb0316092c3f58f6f10ba0fdc1fd841f145228942268481101f0f843f3c8250fbb2214407448d8592001435e86bb1c1e38447d484090a060bfa180c03100d90bc6678800505e20c041f984091c2236a46fe86bb04962bc4271848c85bb0b0416e430186023f4c67843019bfa0c047e38cf0860333c47e983008eb7040c0a043018eb620843d1875d0fae211c17882cb000a36a43ee80bd1bd6016c283830105fe38442718f8a817b040c27380bc86030c0417847dd8eb620843d1875d0fae211c16580050d6a1af435d8e0f1c22384c2818d351e16090c7068f7309c237ac02d82ff063a381425e85210bb617747f18e0a8df7040c3be81d31f850bc67038dfd0fce37ac6d48cf10096001427282c3129e3f1439d80291f121e743d2887f0fae1f743f886fb05e202ac7cb47e799e2012c00284e505861f9c6d48c491bfa00146ad8e110d760ff453984211495356e6248dfd19e2012c6f98d5b0fae1d747e34d5b8a0a042c00284e50fe2211c6ee815b00ae356c3be8e0d1e163e8c2928e0b0bb63efa785c0050d6a1af47078e130c4e1c3c3544c4999e2012c00284e5058631243f3c3f30fce0bca704c0c500d53126678804b18923f1a6eec1e503ce356c3be8e0c8df737cc678800500323e947d386fa9a6b001435a86bd0d5e189c7074c4999e237f46d480050a16062c02582c30eba1d6c3eb88210fe2211c3e78f871c2214146248f61096e12ec25e8e0f1c0a1b2431383ef0d5e19ac1218fb898930014285818b19e2012c1618da90eba1f5c3f88f871c2214146fe86b50d7a383c70986270d521abc38781451c1a33c4025875d0fae1fc43be80bf1ab51236423887509192bc63eb875d0f0a3e42536c02d00d90c0628182cb060121766fe82cb000a36a442b82ff0a06141c70882610d76092c5164857800a016c7d48deb1f6e383a180c05b0601213e1ff8433102b205443c881c9067016478e47ed8aa61c3c2e7479b80b63c623c0cef91ec11d8e3ae8f550a411d264db806685fb16f417cc49710aa21fc419405f80a23dba002ce0914da0bf46f58dfd19e201247048005099a383c02f8e110fd6365202fc05f1c121d8c27c82cb06063daa002cdfd19e21d8c3a48da905fa37ac12380591ab605a402481031c1213e4165805f0606151c2a081870bb617e43028e0d1c1613b40e9854d02821e943cd87a10fae21f442c885d0eaa1e042de82f907e603bc055800500cd12460b4804909e21ae424847498ec6017c18187491c110bf6704876309f20b2c02f830300b60bf23a2c46b0e891fae11486b90eed1f2643f884e8ec71d8c5368e088eef05a412487c900dd1d9643e87648eeb21c442b476399e2381c3f68deb1b52382402f83091c0a37f40b48fb309e6015439d879d10fe1dd43bb8d951ede03541f983fd1c2213dc3f5876301b921be3d286470fae21ba3f6ce0909f6))) (q (q (ReplayFast.packedGroup 6 0x12c0498fcf00063aac25e8d2f0096021c75884e10126331c03687551ba23d04179838507120dfc20840038006395a263c03f106d104616e8dd308a60f24191c3570ffa1f5218fc227063d039e26686d10a81000e0498eb11a5e1e540018d3f0056039c0c18e7d1c5613b420883231b1203140e98749027d0c8e18183231d3a016442583f31daa3682191c3031a5e0c341918ea088233ac420880e6865313246e9431f898e0472073c31f01cd0c8e30883c4863f0c8c70b8329060634bc0018d3f00561e540498eb1019601ac3ab8f0d0e720c7c74947398992223a191cd2f000634fc0498eb10e720c8c26f84f91d3a1df4750832d01cd0c8e26883231d4218442a2832306530cb4750432386523a4c69780031a7e024c1c9832286531ce426880031a7e024c7588d2f0f3e0ca475080cb13160c7e18f8e9d0fc313ac3be43298c220ca42a2479f8e72000c69f80931d6234bc26f84f909f63a74715877d1d420ca46d7477d8056032c1bf8f328e730c0c073433d867a156a191c37701960d344c640039a5e1f840018029005e3dd470b400380061f84308879501263ac469783231c5613b43be875500da0c0c39c8e9d09f209042a28d8909a2074c70b879f027d1df675884ed1cfa024c75a43239cfa000c3f086110f2a024c7588d2f09f633c46c48db700da1d543ac8dd102be1df474e83231b7e16fc00485450d6a090c70b84cd04de089c7594db789f60c0c39c85490012151474e86b51c2e12dc26685bf1d66090c113811d0f971f2c13747959a5e01240228e2b19e23622070c79501c11f8675881831c5613b46978049030a385c73e80030c22024c6db879f9a5e00bc3d182630f3301b418183c48e7334bc79a8309007e3a4a001c0931d6234bc7508003030a060c70b8e7d1c5600bc276873906060c4c749803f099e0b9c6d083db1bc603541128f6f01c23c243d047399d62000c208c1831c5613b46978049030a385c0178e7d01263c0a195c739023102de0e8883a80073a8469780031c5633c46c480c9016e34bc6788d89008a13ec0498eb106563a4c018806b0eaa37443be8e9d064a039a195c03f099e0cac173841f0a8d02de697830306260c347498e9d007e133c1738fdf00b61042001c0931d6234bc02484ed0f323624064838303a604fc3cf87a31ef2098c05b800300cd1e6675884ed1a5e012473e80930f3236bc3f08e9d063e3a4c0188f0380da1d5475acecf1b6f3dbc6f147e19d62024c1bf87e11bc536be09b8e7d1bc609844dbc24714411e66697830306260c347498e9d007e133c1738daf00b21046208884a8ecb13b402480c903a601ac4db813e81cf21a475a40939d6234bc0498f191d561d940738d3f007a3e123b2c00f002600446978e570f323a4c18987650c223a823cccd2f1e063e123b2c30302c234bc1848e9d09f2151473e84d102de385a073ce571e323aac014800f1a5e3e1c6978cf11b6e36240e8804500ea03140738e9d00d21d543b287989e333e4c69740939d6234bc7bb8d3f01263e547bd8e17060605846978cc91cfa05a472b8e2b1e32002402d86111d3a0c347504f7b9ef634ba6d7cd2f1fbe36fc74983131d41024e697802b1b5e3a747c48d89008a031403487570eaa1d843b28f951a5e031403a80450126385c0b28e2b1cae016c6db81d10f3302dc1c187991d41024e27c8d2f0056058426881310352024c1a28f971d260d3475083230a8a184472b4f97863e0b927c4cd2f1f2e3e247554f9780b20584697816d1c56395c0f28f8b8a0e056a6d7cd2f1b5e36247c58f959d563e4e0ba8e7c9f1734bc7c4ce5719e23e1e71581691cf936be01580c51b5d3dde6978f771f0b385c7bdc16f1cf93cd66978303061a0c2479a4daf808a36ba7bbce7d02c234bc0ba8e571d563dd60e08f469b5f1df46d780688f071e0c7a04f738072089408e4f6f80a2091c3ad4f6b89b604ca7afc2150572097a7aec4990e7d3d5624c81309e970a7c7714f4789a204c27a1c4bd1d253cd67508e93099e20da78cc4fb09a23c5e0ae815b026621d40984f0b89ba04ca77bc4dd02613ba60e081309dc317f475a4ed580be378a3cacf090f29384e1b483c69c230c0c18e83211d263a842f0887086fb139c0b6813e86ef0ddc21c837c8f0312f43c0886690b307c442c487d90fa219a442c6490969202601a834d1011202e24187ad104920261dd880b10123c346e888849c1f085411b4e0d8d1e207c4214e0b843a36a2703c1a5096938167d08f409bfb128c2cc4df389ea132c2f685429bd70d2c6e34ddd85760a5a6ecc4b90bc6147205ec0510179370e25d86bd0a45219e01a88669b83131416e48698dae37023f0c24710d11b1e27b86c70fc1149e40687de8a4b149c245852490931aec4244dc18c1e15224c8c98f07362642525c2b91dd1223e1a68dd2910b374c2458f4090ff1b541f8487d9df221c243cc871097a00e441f8f0d05b921ce2728f4090e312f429048699b2a3eb46dc4867869a371a29bc5370d9e1b5431884b490cb079c42cc50102b50bfe28382fe909713e417f484989ce3dea41dc0491eed20e61878f8485b70b0416d47cf89ce1f3a37dc4eb0df51dde0248776906f0b245254491849212423f5c0490fd5123e028848e906b01547e6482d85863e1a39dc0550e750d6636e835890571b946e04821899e) (ReplayFast.packedGroup 6 0xf4c06b4dbd82ca387a6dbc5ab0e1536c676486f29b5f19e43844da189ae04ca6c4c5170bd5351e199838e9a7f015c0134d2f8b1a3c3a67ec7ff08fd217e42f870a99e30adc761870899d313f43544ce78a063dc2664c5b70e1520163858805071d331e22a863d0de5223e77586f290b31fcc44b484b90220f821f4c3e9089120de3458708902f0ac4403c67b0e111d463a888068f97205c44b479f8fe6222a3ccc4db025d1e0e3a686c28efb0d0c224476391121ff41ab47618ce2097a3a4c14503e5151604780a901fa36f4245c76f0f190fee1fd848b00aa014c673448b87f633f40288ce887f7011c024804b1b610fae18f82270f95001e279813e8003000403640038006001c1f581eb1cad0fae05f8006871301644a7437d8bee15121b2c4171e3908d61ef8dc081030044040823502650cae26e8327098d024602b885880eb12ac3354045807a04c2003cda11a5e39f40038e2b02d200b46c4804506ca122c1958ea10192019c3ab87551aa63b3c09f8e5703a2024410481a900ea0df470b40919dc2000a03acd2f1b4200b40038e2b1cfa05a46c480450192019c3ab87610352070469f807501210cae1b2848b1b4234bc73e80071c5605a40168d89008a1d2472b832b00da20ec3ab81d10ec2354c10481a906fa1e0c70b437d844a0462195ce571b421d241b284b71a5e39f40038e2b02d200b46c4800306060df475584f50efa15143ab8755030a354c7678e1707f608940e8832a86fb0c0c25b84bd097e12ec7498e170ec63aca1b2cda11a5e39f40038e2b02d200b46c4804507123a843a483eb1d560df4033806d018a0c5469f83651d250df60038e2b07d63aac1c48ea11cae36843a48d2f1cfa00b46c480450eae1d543b08d531d9e34d41be8e1703a208240d48783838234fc03a80c501210fae1c48ea11cae36843a48d2f1cfa001c7158169005a36243be87570eaa354c76783eb03a20fea3becd2f008a1e621fdc0071c5634bc0b48d89008a0fea3a4c0030bfe395a1c4cda11a5e39f40038e2b02d200b46c48045000603240338263108a0e242ed8e570bf23aac27383170a410e2672b83891d5634bc6d0802d000e38ac73e81691b12011406480670eaa3b3c3ab8d5307d607441fdc13d048e378a1f5c20b041206140d4811b1c2d0e266978da1005a001c7158e7d02d2362402280c900ce098c42287551d9e1d5c6a984e71a6a0c5c1be875b1c2e395c29181d104160824134812113590d961938e1286b713743a441bf807e0b8a003c0071cad038626e804105d1030e03f8d46800f000c6978007018617e47ca40c38006079c28080c30006079c280816102b6003c0ac81611a5e000c6648e7d02de385c0988133037e06e410a829705761752003c00303ce001c75581830bf2082a003c0030a02362469780e1000e0c0c18783fb1d39001e6978045000e34fc1ad8e17005e01b21adcd2f02fe070401e813109ba0c0474940e18006079c2808d2f1b12011466487551ba2038470b817f02b60564007805b1d3a0c3c2728f4107023a842ff8eff0ba60aec24d8559026204cc0df8f3c81c31d5c6a98e7d1a6a3682049c4ab093619aa001c0031bc5001e01580451c110006003800080070d6c69780e11a7e00ac049804700da0e2470b8d2f008e0d6c0708d3f1d62000c75584e101261d5c1318f0d108a0fac750877d06ca219c74e84b709763a4c75980411c220fbc17343eb84c621141c48e170f06176c1f5478386b63ac40018eab09c2024c2908871096e12ec7498eb3064e1d8e1f7874980820b9a1f5c7571e1a000c75583c507d60c9c7a143eb86b634bc0708d3f00561d221c4cd2f008e0d6c0708d3f00563ac40018eab09c2024c25f83651d420e2429085db07d61d5c786874987860f141a283271ba63a4a1f5c09306b634bc0708d3f008e00ac0364389808e00ac7c143658056138406585e10ec601aa1adc0031d56378c1ad8e17097e0faa1adcd2f1bc6011c0708d3f0606000c75583171d420c3c74e83151d260e24015809319921f8c1ad83650e72019c6a287551d9e1d221f5c0e11a7e0c0c0018eab1a5e0c5c750830f1d3a0c5474983890056024c02380671a5e000c75583151d260c3c74e83171d420c0c0708d3f0056024c66487570eaa354c767811d0e921e0c1f5873906b61cfc24c84a305ca00441a143eb86ca0fac17084d91b4208b4759474980063aac7588d2f00b601643a447839a5e000c755830f1d3a0c0c6a247499c561e546c44739880e100c22443899a5e33240628d8900b2351477d83bf080e100c1ad844881c3000c75580931a5e0e241818317061e0c547508e9d1d2600fc1b487830fc60b8c25b84d91c2e0f6c759802f1b42378c11680d501c204721c4ce571a5e0e240228d89009238ac02181e51ea50e260018eab0712385c25f8739012634bc03687571aa6047473e82251b410e2639c80931a5e0e246c4804500da0e246c487491cad0e261c48e9d00b23d223a4cd2f008a00f40018eab1d621d541318ecf108a1d24715879583a60df23c1c31b098d1d2675880031d56138404981c102fe04c425b84db1cfa148c35e8eb28e731ce469743899a5e0e2439cc02d1b410e261c48e930e921ce475047499a5e012c75880031d561384049837f1f6a3d0239cc32706d20efa208c4e10bc20dfc3c143899a5e)) (q (ReplayFast.packedGroup 6 0x3af4772821909691efe6ad82b30f7d1fce0c9829d08ae15d4047907f0f6a1fcc84f424d83aa093407b509fa1022d2284ec08701e916e635285b8a12707d484981f8a1370af437386a50d42381e7728e07052d426601e8f46a12f175c07a5095817e2b3c6b5509380ae057278fc2bd1e3d424610c8296a11f02a407e506981da03da24ec49d09321aba11fd069047d2b3e05480ab159d423601f82e8a1170dac1e15089810e034a843c0ab08ee03f2842c5cd096916e635084b485f30be42dc5083811e42061cc8eb4a0ff15d4833507d815241e283dc5c90a7a080c30c507988e603f257ac5af15e941de152809f039941d62e482010c2d418e29e90629dd300f4774507381da11cc07d5071842a414a837c29f20db027c07a4f438ada3d0a835c4b50d26054c12e50698522073a31cc6391fc91a4e349869d0969419e04781b4a0cb0a8407a5063840a04840c75061853e0804095905f833a072a82ec5c30b8e12d2818c46101e91516159854490130c1440447458dbe1d1242ec6d320610c2e185885ca017139c8054fd988d23f6282dc44d07c9104618584108f030c2c3c0487d862221f2817c65b1cad0b9e26c82e69d270ad47494a2989c228a280ac4bb205d3fa602590149f5b0aec7d64ecb872a3fa2678c4751d951e5623c8cf08dc70a8411d46e180921e522a8c6e30aa118963708624903b1b8440e481b8dc6206a0cdc10503350cee162833a8ebf0b143af505783fe416a823c47920ad20de158883686530a8c823405580760ca2003c055000d3b862318ee09d4311547504235807208d2775c29d1dd51236165848c905b014c416436d89ae0db277bc0411ded3f0e2318fc285ff016c17f4db5808236d275dcdb70aee3aea82dc2bd0b9a05247775059889e0eac2424f039e0606ba82bc2b70e11415615186610475414e0a28f56906f11c441b42e785c21184173505188f23b1c75f80fb04961c22827c46b0905413682684b50dd2086475e504d8292171c7774da79b4e03ea245c0fd09160342825c483209315dc384474985721d22823c6570dfd410e14882850242072a69fc1f503f201ec69f504196560aac15e8ab3138602a423680fd0f1a1dbc14190412086270c054846d01fa3b1c4118b2507421212822c5970e05410e22580f4a083021c59589c3164a0e84067503f857a172438d4fb18d2a3ec281ecf4f196d0db601e81c702690d7e1af836d08910c7602d831d08120bfa81dc4d3064d40e615e80bea06f00bc25f8838945312e4514501d89ee407281ac553206713fc2e750318df21caa817c4e30d6e148a42ec055082104fe42e813ea05b091c0a0502b8caa1c021b3c3670b3140a612f8af08df7015437d4f45803e3d127b9cf73204f3e043cb4f7389923dca812c6270969408e25e8dd2a03f0c6c80f50219e361bd280fc3670fc540763678546a03300f480c501b8082405a80cc4d7038e04c280bc1c31ee940561848f409e73132401d8f390235404e0f580bea0231074070500f80b202ea806c47901f9402e25c816d0a41402628e8ef910cd3e2e02d8f8a8fc30c343f04ed39da626823c9c7930231401e32b823aa00b13d42e747ed8bde13f43f6400180560002801c04b05e50c9e2a98f3a85cb1354193836705c940060b7806c9fff074c5644ffd8996180c19685409ff709245084ff98096032c0344ff7808e019a7fac4cd0daa15027f9c351062a374a74bc46d1d2d3fc6204825e9057116c151882a9fdf051c0a48f1c8b0f05140c6457d8afa161c25a4ee18e523b827f6c7290552118c7e18f0f0c923f9a7f5c6eb0aae11227f4c44f1d693f9e2c2857b09693f8e327865f09693f8623588070aee120a765c193015a3b2a7eec4a5093219aa765c2b50b6e3b2a7edc203028a3d5c0c682910bea07d2403c2b1100d3f6605583a10ea603f27ebc4871fa7033c3b8c771105d3f4603280d285cf13641738fcd813a03d274bc0fd036f3c8424141b3836e09d40d94e8d84063f1a693ce8d1a4e0c2474b4fcb86260c446964fc99d1e347c18b8e909f8f05140fb4fc5829609827e1c2a90e013f0606184488cdb118c77044ab89a6166c255866c9f7b136c09a4fbb8296061a0fdc69708f61c720fbc1fb051a07da1acc44f1e360d627dcc58b06e53ede1e487d29f6705141304faf8b923e827d6c6a704bd39762d18e5c9f4f05143c281f49f4b142c35f4fa1857a1c7a7cdc7fd0f193e660558e109f2f08447084f9589b604c27c9c50502b13e2622887d882af015c0ab4f87832602d40ec4f858b5a3dee15b84790e153de643185ea9eef38dc37c8e389eeb135c098475183b21d441c7407589a601d42ce4f4388ae1bd2798c0a31e613cd63e887af03611efe3df81d8825f135c0974f198d321c723dfc78f0f7d3c261ab842d08fd3c0e13e822e9dff113423f4efb89b6135c382480788d6201a775c57508ae1bda770c2a91e1d3b5622b83589d871c9c2e4866e9d6b0ccc1ab485f88ea217a759c1511ead3ac63a188189d5716242bf84b49b5f11c46d74ea1853619143794db788ee0adc6db4e9d824208da749c5ad0e1539f609081869caf085411d4e2b8a2e38d21a3c7d310220d1c1f04e178ce20982709c479102d3846157847301da1a0407f82531c131f143c54de38a0205626e0c5c9057a07d402b81f89b7f3afc38543d38436) (ReplayFast.packedGroup 6 0x13dc355442f8b4a10ba6a4c3d90891336623982b7106e03b486a47c58566441a2cac2b51b5d06e66b982471aa900ce0198b6d0442082c2ca87c5042a0a7c11b81c103723cba3e2cabd015228ec58381591f26055c27d87c516d6445c66c8d4902ea35423e2c26b19be35c4032867b1c222caa2cac5950f17443c5834595806628ec1058abd027202a41598b6d053e08848368b3b22262dbc2ca907d0f1a1e2c3de87c5222e433c3459114a22f03b488ac41916bd444e38391131c22019459551138e0e384459583a9091611dc5a451119c4a34040b78dee8b2b2dac397826b1c49022e10a869904b900ce1028b69157a0acc8838b6f00661654583403396d22af41599107015204845b6822100c62da459583b5125a24a45b6829f0352088411e863320da2cec1e384570ada0014377888111123b1c3b7886301ee033c2f580e301d2022c019510f842a096a886c19d03e63bbc05185a521de4032885c4fb03e944262c485c30b8e4174374909ea09b16242bf904ca20f16b483e90ef9d823dea830c2bd21dd376e2388e928b131624830488381360722019cddb0066220a87accf702ce34b2847c215211e21d437490f4a20b1a9c39051038cae44063948fc2a1ff080c87ec1490a5a06320e3c2a3038d432e8658296a1f719c43ca50678326419a87cc121047943de2c68729065107662c681d8a1eb085443a82b90dd641aa879cef704791c3633885a50e19071e231823d01ea071c38250f18cae1c8c7e150ef8b9a172c84f50ed8cae1b8a875c2bb0d32097a093c1270479409e813811ca1cf0e8c87350e987322eaa873d08721cb02ac76e4fd187523f4213ac27503a910be3388720849b093421780fca1c70e8c06750e18dce1b945e050df8b161c0a664c4751991435e37890d7036543761d490db85a60d5286cc5bf03f9435e08886330479435676080fa8ec31d8482350d38a76185a868c201033a0af42e4903f212614147774f319ef63cc480650c58b4a3dea852c0652111425e225909c83431bac0d08296a11f0a7c09586590471093676387b9049a1f4283ec479211d41ee393866ea0630e7476ecedd0f1921860439030855b0e74176838c82fb019428d817c83b3081482140639c222da45738b6f00c62a644308ae71c222dbc0ec806315322da42b78f25157a10845b4856f0e6a0ab47d08279169210d472d83a301561dac06782a121393c9610a8fad16be064c72d878920c538ee15980fc83b3018c54c8b6903b221862d28b49074602ac43041d9960e07641578421055b2da439a8fa1169210d423283a3015603f43c682a10ede425a0eccb6900c62a642b78abd0412064c1568e5b0f121eec0ec8255855a02a407b81d504a2091c71d41d980c62a645b4856f157a064c72d87bb041209542d281d91dbf02b45a4425596d215bc55e81931cb61e2412a869720fa2d7a72dc29d0f6206d483f808716760a848184255957a2da439a82551cb5018e5b486e700c621d42cac2151f5a2d7c23982bb157a02a415980fd0f1a1ef4862869904ba04dc0ed82558b5e2d22031c29f16d224bc3738b07055e434415e80630b4a17342e58b49074602ac23b80fd0f1a1d3c1c783331676095451d8595213d09565a4847701562da41d180fd0f1a218c76f907a80c7434415e830300c6429438d413b842e3af2031c19d057a2d240318f2503fe3bbc76d81471e91018e0558b07055e11dc07e878b0f8a2da41d18671057a07443738a3b0916018c12a8fa108f604ea12aca3b0ce20af40e88b07055e1b9c39a885702772d7c076813b041e3af209dc25504a604ec41d50d1960e2da455e85e58bca2d22867c1d504fa09522f2c0a9055e0a7c1d185af1ab61efc3c681910ede1ef443180cf03b6021c09b8139147604840e7818b0aba142c2f250cd9c4e377c1238e748f3f3b543cf90b6a18303d4047909b88c22cea7f7cd6502ae386a708c92f15ce2dbc7088fef219a172485e821505421b8c11b84db213604c4030803d2181433610a8fad16be0aec54c8abd032602a4159847301fa1e343de90c783aa04dc12d4fef9c222b9c5b78b0715322d248638abd015611dc15780fd0f121fe485b8b3b0542118407a8fef219a41ee2108b6a9fdf0ef429e820320f606341b8832f082e3fba866c461147642e4135820f2199431e14e86dd0fe6064c1568b3b0542118407a8d5b010e42fe3c487b10e8206bc1078111046d38465738b6f218e3842831c0a9056641e2708cae716de10845a48b0720c628ec3738b6b04d602ac86782bd0b9242fc030847b1d7a2d7c1078e10a19f2c1c1578b49015611dc07e878d0f7a28ec1358abd0272075413e90cd9c22105c5af4f539ea6003c7a84d378aea023c69b50cb853e43260de82369f8303cc04f8fc0a18f1084862c29f0576085437386e3052e08dc09581bd01ea117433286a104bd430e332823aa18310d407a50bf84020674777850520c6424a85ec53d2177080c2c350b985421b8c07a8237013a3e5285bc4570aea420a85ac727207e1a542e4866f057a067478f90931b823d2476d50b3959e02fc1048d6aa16305140c550af85220a1c70350ad87460342855c291050e08ea318c2190c612c5610c864b162942a60e280f490af1a5c42b50a7853e41b6230906ca14b108439a50a3899a08f2850c5cb0b9a0af4373909f853e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d465b6803315322af414087070442384415fcedf0fe62cac59d8461054203d455e8087169240c46ad428196de0a0455e82bf00662af454c81930542437c59d8b49056a02b42db847507320ccc3a84d4d8ff21f741a9843107c12eee6788b48850300cc55e82b315322eec0c986e316da2dbc10786dd053a0a0483e4bbb8c660a840198b6d157a2a645b786dd053a064c15a8bbb1676118407a8087217e41f2690c19314e50a063c782808def109437b4cff88be162c3824cfb89ae3bc2675c033153133761a5805498ff14542f54bbb853a3bac7b2907e94e716bc3df44018d020f240768400910714143554533842a3eb21d7cd4d00d9076666e8d6502de355a0a4ccfb19d605c467f40818cb212d47d885c50e3500ce01990f9010100ce019829f010204840ec874f0df2165c2c1858d0dca21d432f864f0cae07fc497892b16d62cec5b48b07096a0ebc82b814916de062433d853309ee0f1c754484189ea444a2f2c399015a033a0ecc0330102048414f8abd046e08540ec8b070bca2da21abc35708620f92402c68107921da62398da68e9f06740ff81ca87bb0f746fa8dbd1a150f763b4816d02e6379217cc4751009071e157848a82af21444204081810200cc0e3821502ad071e019808114760a7c58382f904022da423190a7038e2cec07a86570cc2197c15783af01362dac5aa82e904d6114c5a483c308ee421c1998d9b18fe398c3c483dd0f590be658380330102082c55e858d21ee2dac3368725015243d45b74157853e118c07a81c1046d020604080330dca21d401981c7147600cc0408883125224ac49786e50276067414f864f0cbe118c3a7815701ea34fc2c6903b20c20be2494c657038d220e040803305160af415c86e3160e2dbc32b80d082af0a7c0ab90cb103b0a4411981ca82af0a7c07a408182ae00cc51d8abd0102443c58381391c3609ac5b5865721ee29cc5b48b3b075e0f0c70e41578556207415d8abd16de41f43c7889702ad2076019881d14762c1c55e813916d609ac0548fee903b0a2c14f90068f4f343c71081651bf51da6676816719f11d3e14f812911050ea625384ad0b9d0be60ce8eef05f20ea40ac8bbf1c562eea1d4c29f1bae37cc09581ca85f305645df826b163d09d628085d082f713ec2a140e1851608ea068cb6b0cf6022e0bb8794806700cc145829f1d3a022c5b6803305560af415c8b07214e2cec14f828b046e1b8c31980d116de05dc806878f112e384c5b5865b01c20a2c371865b16aa28ec2108b2b00ca0b4c682417781562d22068c45716de08040e18b690e6215b473f86ef20a22202045c03305160a7c74e8a3b0066022c5b687070442018c5958abd05762c1c09c8dab015224b449482ab05160a7c85386e3167608dc31983a90222122c068842b08ee1da43b68ec70f721e9c07b81db03aa05dc0bd824b048a13840cc85190a26207417c408b811604dc5b78abd00660aac1458b6d015241f485386e30f121e3459d86331d921ef422b82750de50e3e33c8794857f1f145b4408b96de2af401982bf015243ec13040338066348437388750066348458382af011616942e48b69169202ac23b83a3071d022e019808b0e9e37f43a78033033a2c1c5b6808b1a421c1c495892f044238446b390b5165628ec8498b6b00ca146c27d826b1a2d37f60ce81f900ae0a7c7a48edb1dc60724849812b214e37f2690c08b125624bc0198f27042a054c0a288751a4228ec095858921aa1cc48674f27925624bc0198ec5221200cc3a78b0716de0adc23c819d03f2028c07e878f112e384c5b5883722293b165b7878b8f162da23a7c03304022da40ff8a3b0116079c5b682210e9e1c1c3738dab10ae2d7c43a8ec5160d215e42b847b0e6a3e82762c2af08e603b481280fa8f171f045a4474f8066022c100873116de2da40f38b490b560e8c75290a70785022e019819d01163bbc0f985a501461e2c5b48b4908ee0e8c8878b07055e0e3e6b4878d0e9e0e3c19990a716751e2e777892b125e4422045c78b011600cc1008b6903fe28ec5b68221055e3b143838f26a04b2d243c6876f1cf93b1615785a516de3dec44b878f1ad1022e3c58033033a07f4051808b04022da40ff8a3b16da08841578ec50e0e3e846d58b4908ca0e8c2454ec581462da45b78ec51691022e019820116d207fc51d8b6d04421cd4398870701162c1c1578f279ad21e343b78dab169239f605590ac9b57019488f4d69a10e2d226b3c19d053e048482681ca9a4321d437486eb0969056e1838d2082b30adc886415799922d22019c033053e36ac04081211c1e00cc6d5808102422af4495892f053e02a411e906d046e063c59d8219208613ec7558f2716d2015c1d78d670daa3ff2040cabd125624bc14f8a3b02ae085405486e3034208dc095808102aa409412f408182b613ec88e80811ad1055e55e8a3b02b2055c27d8edf1ad136ae3c580331cfa2af40198a3b0272386c1358b6b222e36aa88fc0631655435614f90d49ad333746b48d64a23b2f3c633817518dd35a60ba8d68a23714b425a5119a232319a040c081017144666288169179d444e27b8720a1eb19ec3ca506fa1ea3402671c8510af1337e22e906e99b7336c66f817119c5435609584cd0471433e6468cc102e2313a797cc8d198205d45f14d718a86375c27b871a9aa3) (ReplayFast.packedGroup 6 0x6ae3cc812f0cd236d40d54af78c7a2bda7bcc195011206d27b2c66d0552118c85482089e6b0a94836462d8a0618b2798c3c905a60f82793c19305321d02792c58f20ed3c6615390449e2b0a9c32487009e170a9c14b4ef18a6a446a775c4d70b313b7e34086c08107020c1a1427d84fa083c8634edb8d321c825d8c6411761396e5738b6b04d22c1a727c21d04b9391e108822e9c6f07fc0a282b91ddd38ae1e280f71ca521ee7638ebf10f5387621083be82af055c2bc4e1388b640aa708c21b04bd37f67638ebf03623dec0518dfc9c130ae47ed4df388be37ca6fec5a503f937ce2c88dab8ca61bf2442c2bb22091c0e22f87030e0216042c888849b4b13e425a4d5d828a292a69bc6451a03107c5aa4cfb8436414a5ddc19d1dc6072c5d6c03d09a204ca5d5c6990cde2e7e0f3826083b73b1c75f8761052221ea0ebc1db04f2075a5c6c7870fb12c560b78d5c90f70adc7984861855e41ca3d9c1731cf11ebe0208f0a84a703b423982531c1203ea3a8c4cd0ccd1bde71e8697960e099c5734475839a072c01e8f6a827300f411b40d18cc211d40ee40cd8b964212019c13900661ebc0688b6900c603343a840d18d2e00cc03186ed02721ca478a907101a11a5e019892b125e018c3a881390cda3f0c32786970dee1ebe8388b068def2da4066c08701991a5e87f8fe68067018c3a88087054600cc37b8b070f5e1a5c019806305461d4437b86ed0e523c5406846978066018c15187510dee2c1c04386970f5f03345b446f7842a011234bc06310562d5415190df1676114c336855d0ea2021c5838b490d2e0ac2378cf4900b20cba293c2a3047511d680c823c88b32e348748b9e8033006400780a0888711e415b80fa849f3d2429341dd8546198422d870483630adc80641ab88b20dec22183f081ef03dc5d583b5170103de1d180f6819b2eec5a4408182d63402031c13900c60ae410a8081054224bc4958255221e085415c8ceb02a607743dd84b480c7093c5b58b0716da00cc54c8221019a2da42b781ab1c26018c5958b490a2a0ed40d882b0819b093c5b680cd010204e41108203147636ac38380d0849f2c1c0198a99019a0204150824f16d22d245dd80872181093e09c8203147601942108b2a848b35c40e3c4d1214506ae150803315320a744488ebf0f623b2472d87af0356435a066cb0716da0884066870700c62cac5a4839d038d03360688b0716da04e411080cd0e0e018c595824516d20ed45838b49038f11dc0e342458b921c9c7d0846516920e740e3c0ab038d03365838b6f169211d415082b101561e340e3876f073203344308b3a83633de43c6419181562eb2040cb6d010204e40198a9905420ae410a8ceb20e2095411b8dfd1ace168459d803d1a6d02060408b6c81ef0e745c240818322020470e82a1027200cc1108a99160e2da42b780f7047a04440d8870700c62cac1da824519f61bc2122cb2b0522215c0fa8b5f05fe2d241e282ed1c8d06c65b4856f053a2dbc12787ae81ef00cc54c8b690ade0a745838291041e1b7409c82210c6608cc122870700c62cac1da80f70b9606c4378c3c51c9d03de58382af10ae07e45af80a301da03dc6d287890f1a1d043b781ab019d09165b786f1049e22020d8c4d30b35064609c82a11c3a33ac36e808100661b8c54c8b0716d218cc12a8237053a0abc2b7859b022231c471b82970322396c0d88f350f121ecc12288890dee03ea040c08116d91f1e3e3887a810302041488e1d054204e40198a99162a17246e081f916923d243cf909b01e936c67d0871b08f634fe28286ae962b2c1c0198a990102085c148810f1c3a04e45b780d1162a16945a490ef05612c5658382af125e0a8470887891d923b5459d8461057e34fc07a408196da38746d8808105421b9c772813919d600cc3718a99125e2c1c5b58255053a2c543288b55198e37cc5a44b158cca12d487e8dbc81030a843738ee5027233ac3938b150dc624bc0404db19b62034658380d116dd36c60198b0716de0abc6d84e1d82720a2c15582bd16da00cc5b78b0701a236c654c829d0dc618cc32d8b5508aa38446d887889c2311e4583911701f537f623090b89be71e1c1584dbd854201147914da783f207d402b8f489acf08dc12a81308f5f0a743d788810366425c37a4d5789ae166a32cc2150cb2192c8354ceb8dd63f520f7c1ef04b9217e2d583a310bd2eee05583a31dba0ac2127cebf218a1b7c1578ec71d7e403412780a30fa206440fc47f3828a443a158c2af210d093e1588479208e093c07d47bb8dd242422a5c03d0479149e0fc81f30a0205721dcc52707710afe23082a11f990756313854b0cc904e655e813903aa1fcc39287bb19d504e615f803304122af43f9813916d118a611d82550c52199215fc7f303aa3c5455e87f30e0e088470882bf19d529ce32d86e2808b095402282368fe700cc55e8a9917762dba3b0cebf0ec107560ea8033157a2a643ddcb69032602a45398b488ea3118c83241d583aa19b415090df0aba20ac0198abd15322d5459d8453011e2d246ad86979f364202140c2bb1e31095611b84db04750756019875116d2082455e828102730acc054803315322db42b781930e0e08840318e5b1e4a2cac3c487bb160e0ed483180f704aa07545af81370272091c34b86a3147638dc7198ffd0319)) (q (ReplayFast.packedGroup 6 0x412a71dced5132d38b60548e3a81f703ec2424e2b8a0e12d270fc2b70e89336e1b88cda9a27113c2268a56834f069c2ad4d119a220c1c6894d0b862a38ba683ce4106123922171ce65061239b211fc23f05c534166858d05060e341a70dc2a30e0933f667e88969bff41242424dbf9b7e208a6f6c021002602826d4c2191b5136460848d909bcf118c3824ddd852208548494d9985423c8a6c9c58d03b9364608681ca9b1f113c2268b369597113c2268aca9b17135c2d0454b8a963d426c3c8711df2408a06bc3d701ad2786227844d13c1360e15b8e969ae7134c7ce85a09ae3133426882389ac711442268b5a9abf19ec3458b62847f010411f481d853e20724abc44f089a255a6aac2a31fc61c126a4c46b209518a63148d31842e0a4c10c8d4899f311841b94cf38212042c0c544d582121352677c46d112a03e20dbc46d036e03e21f6c451089e279a05cc011001e02e21f4c3ed07d1095e1d68b2283bf095c0ef4ce5961a21845b244d58216061a170c4d505c1336e26a908c98ff0aec3508e4e977703b45db40fb9e4203ea5dbc46d036e03ea5d8c6e7042a37725d5c467090505265d58bb71762059c0b98148976f2eac0ba816b02912ec6677816d1bcd2eae5d58cdb02c605bc0a44bab9bfe37b40b48cf2847f0a7c01f823e973313842904afb95f6386c70f817519f12bee57d8d0b02d6340a57dc16d02d238d206bc21701ad2bde26b823c95eb21845544acf90c226ea503c451089e2d0242bc4a50932199241dcf7d047920867648ed48def121479080fc8d630acc74b469788a2113c2268b9889db08ec313845984aa430a1dac46707fd0db6542829d1585095e520829d140d077e51f8a39198e29020ddc3a718fd0646258849f0cd503de77b812f0cd20dda031c45b1b661c0200dc03300c63b1400d82bd0416425200dc01b076a03dc37b401b876a03dc34b81df054a3b1400d81771ae503de1da819106da3b1433786990322018c37381df054a3b9484a819d052e087412b80f70375095e0ce8bbb08ea1b620c8c3b516d2077c22c82571d8a0a94031820b033a064437381e704b21de20c8c0631d8a38942328e03038635c473f8e790bba145c0c884ec88cb059468d43b580c628ea0efc06314763ff4031820d1476077c1b6ce3d04af35bc57341df9d8a018c0ef82850d3219bc12e81770122095a0f6c15104c1077e031820d03be1bdc51d41df83be018c10681ed02ee35aa0f6c063041a3b1451d909503da07c481541ed8dce1de40f681f50522068c75980ba83bf3b1434c81770cde42cc0ef825780c608346b541df83e2098200dc6e7017e404c0ef801b0d621c6a0dcc25703c503de26584d30db1018e01981b901ee018c0f0ce5b1c7904f600d8fda81ef090c03181611c560c0c687909503a205147108049027a1e8c131806d005a3662031c03300c63f0c33684d305523b1437380f71eca0af4772871b03c20a5c31581bb925e033207bc17703723b140318fc30cda134c313866b17560824154846301ea0db407b8e5b1ae6077c81240f78d4a05140c5841d0a81018e03181bb076a06e40bb8ec5057a1c6c2e681eb03ce2dac6b98d931cb61aec12e8d87043a03da1dacacf037206ec05f84651ae6364c5b586b91b2210742d141bb80c606e40dd81771d8a2dac1da8e5b1ae6404c42b8b07093a2bd47ac8e850c7e2b9a1dacec50d4a1a840a28af701ef2dac0c28751076a2bec2ac841d08ca0f1407b90131d4913b66b990131d050ed676281d10b4a3e8421e8435076a156441083f0876b3a147168d331c322da4276802f10760c0c1da83c51d4d2bde76281ff16d6062c6da866715ee2bec2ac845d07e2107421e846520263e8257dcd9120263ada57bc1d11d8a16947d0843d086a2bdc1f8855895ef3a147168d331d5a3a545b484ed0062145441d466789b6199a57acafb1f2e2eda2acc55917622bea2acc63f15ed06ee0318acf03723b1405f8d731cb61a840dd81850ea2357c6c8822715cd06ee0dc8209017e06ec6b98e5b1b0e3b143528d73054a05843738ce51f7e174c2328d8b0936156418184b91eb209646c88d631aaa1af4024902c83773b146b98e5b0d422da415286e71b1e11941818ce50376060c0c287511ac6357c6c884ed005e089c57a883a8377361c69885dd04b206ec6c54d6180623dca0f6c1ed04b1350625a801702691e160a287850e9106e60dc84211c5511961e28d6083733b140dc82bd08b2119438d81e703d62c1c0bb8421078a03dc6a044659d8a06e415e81fb08b21a5458386cf02ee108476282bd1ee20f1407b8e991d3e361480982af0e3e11942458d7d861e2caa6a0cd831a8235b20dccacf08b21ad40b08b07017e06e46b1818302fe2bc46c38ce51abe40dc6be4d6181ee3612698c18b1b0e07040e185dd1a6135061248d6097570a9423190a90cd911667628bab04120a947628acf0cde404c836845907863612698cd311a8203146c5502b9c4238f40b0816302d637ec6b88e549c47004400780ba9ae313446b84d6f84da2daa66dce2302ca345a58accdb02ea2c526accd591ade05cc66d5025857a1b9c14b801b043d40362c986530dfd401e0898df09ffb1a5c0b0820d1c793fbe23d8fa09fb718bc10f4fd58f6206ba129c2af04a53f3611280049f5b196c11d4f9b856a41f20edc2b903b5) (ReplayFast.packedGroup 6 0xc0c18a830f107a147c25b82710d6708843bb42718dd61ba408482711b6a350427f8c968a7b1a3c28486b3097230e429e8c5c8d671aec271851f107a3b3c34d80710d66317a34dc6bb0d361bee02487ce8d3730ac1258b2108422c4a347c6bb09c6176c284868f18ba30ac62f84b90d66148c41e8dd1105a1a6a359c30f0d3714b462b468f8bb6142435d84e3009201bc767883d0a7a30ec61c8fa3061e14b461945098dd61b94284453d809201bc767883d0f46098c35d84e30eee088429e87cf00da00047d184b7005204d40e181c117f114f635d87770442012403787a304c60c04181830f04e214b464b835b07de308c4238ccc8a5b1bac373903284e319c42208445081a323c1ad83db07de1a3a028c18517b22f345e484e70d7609c4028853117ba13fc5ea83fd0a5901460b08f8f1d9e20f402886bb09ce212428f8303097a12ec5e98bdf07de0d6a298c6eb0dca176c2ee8bdb0a13070c6ab427182c23e3c767883d09ce1bac37486e7021241345e984bd208a147c5ea85db059612d426b8bdb0bba173c5ee407b831a0614149828f04b6058437486e700f609c40a08be084e31ba4373827118c60506281814084e301241fd8503197e30fc05e87a304c60c0464d827106060d6c1f7886e86030c5418043fb80920b2c37586e90dce042482684b5096e136c1fd8509028230fc66986bd2059142637486e70a110fee37486e707f614260a08cbe87f71ba437383151936050620486b280f706340c28293051e096c0b086e90dce01ec8268141181e242c82486b320960fcc29682f5861e0c54647414187f61ba4373853105ea2f645e68be117a6091c35584bd0d6a050217ac5310a120bd2298c6e90dce30dc61f8c331862412c35986ab07e61ad41798f9f2089142612385090e7602f465045098dd21b9c3d087a31eda098c7c8806d07e600c43598c9a85eb1ba43738c5b18ae318c62a86ab097a00c435a883880f70fec0c6818505260a3c12d81610dce137c03d8c5b179a315c631830f05ea1d541318dd1108a0bcc6e183f318c21b2435642f5861e01b40168c1280f70fec0c6818502c201ec27e8cbf17c230fc654830f017a1e8c131827180da00b4613407b89be0fec0c6818505260a3c12d81610dce14241388247179230dc6198c3b061e1bec60085310d5a0bd441e88451d9e3744131800710e60dfc2d78c350a7a30c4020800117d201ec0e08369014114f61878ebc8a6330cc187849909be1ba437283f30d360bcc3f487ef1e1a21146e18c3d0cca0fbc1ed8c31097a1882138c4df030a05843ad87a30fde09c41f985311866017c60d453182c20bcc296830f186e017c60f452d82c22f2402f8bc689f312e42ee851e84e3058426f875b0f42057c13842f5979230dc1878dc318821b1461e42718dce1ab435a8270831b0a4c147825b02c21104222818d15b214f426f85310a5a13d427c840d05ea2c6c66b42f587f60a3c149825b18ce31ac14a828f03ea1b9c17a8c2b18be092c1fe8907163a16b458c42f580de1e8c3f782f51859241e5578aad0cf22ac217ac2490dce0ff417a8b1d1632017c2d58c22920b32ac29fcc9d06122f8a29ec10905260a3c12d818d09a22b6437586e90882111482684b50596103429e86d50dae14fc482890b181e32ac4838309186231ec64c83fd0921241e5e88bc904920ff4483453d831a110422282cb081a0a4c147825b0a7a24144858909181f2f84654830919352426373890904920944617490b979a315c1848c548a7b0b2c149828f04b60584181853d106a2c6c6328441088a0b2c20686e719ae0924484c90b120e19e44844b1b8dca1b9c395483598a630bc63e883519152416220844505961034149828f04b61b9c482894d12a61a2c6458c63048e30fa56cc6e90dce13dc36786aa90df309c4238cd28d1f412c3478c2b18ae304c630824b07fa08a456c468f8d7609243478c3d181e30cc25d82290c4621bc6dc468f8d7602f43d0881f0d1e0ff4653884718351a3e12486e500be2c6c56c868f0c763092832cc8d0d76335a830c4ff18e541463668cc0a09b1bac37481090592137425a504b89ca139c62b50499942324c1848bd893fb12f425d8c98877333741a583b893cf0eac2b68e7e93c7279c4fe857513c5279e2b8856f13cd411625e83071ec1410e273852285eb014c1fe82f4827f139c09f50378b5a1d12818c3b701523e0a690c0b51a4140ae14e856f1cfd3e0e23684510ded123e06a803701ba1dcc0f48ecf0f2e123c08e4ebd806205d42728f8310e1339e14f8ebd0342174a205c40b19cd4096888816902c633da810c185201b070484c4f3f89e63cfa7fec0ab169d047e01d811e9fb70bfc12d4fbf88da12142bb90469f3b3e744ed83a513c53e761d983ad16fd37fe2358dfe93af0ec41db89d684d7145c13586c28ddf18f422b86dd0792119c77f8823104a1f7476483e10dde0d243e94e1b8cae386a7cbc5e71ee7218c4144f65857a1c6a19ec58106793c0e2c8865d0e09356615b8dae81ff0adc07f4b15962a356271fc2b51a91341e6838315061e38fa200c47308012176303885c9d8b05cc81b4eb7854e4032752c2af20d1332615a8cc89d070a6478145378a6214da73fc451204136fe2358dbf090539b614e86f29ccb2a847f08a8c9c930fbc11d46b181521ac2720c46d056e))) (q (q (ReplayFast.packedGroup 6 0xc0c1ad83db0fc60d1400087af04423bdc0d4832b17b220e4249849500162f5c2f083ef17be1adc323886d10a215e43d2400b907209045e9904d09fe2f7422082cb021210ec375844709ba18b45f08835179a0c0c26f80011dee0cac5ec829505121b9c80f84c704ca073442687c90a623b3c41f87ef00161d6c28f867b11b120e6084824117a6137441a8bcd209a13fc5ee8441059610ec37584470c5a2f841958bd902060c0c1ad83db209a137c00087af04420fbc5ef86b70c46191c4358ecd0a9a1e965ed901b179d099682684ff17ba1f8c1a280011dee06a426e832b17b20a54144901f098e07345ed853106dd090627883150212090441a8311179a1ba437582cb096a13fc5ee84410876111c3168be117ae00041478293179209941288bcf0a621e943f7c16b17a11e9651584978c262f8a120c4f106220c541818bd70287136c26b8499097a0b04147829304823d74021805b17922f345ed8bdf178a139c1c48bdd0a9a074c0a18be104b605020a1c1030c46094424b87a5028513c619584f117b10cae08484d106551fae3098cc087131bac37384ff07121dde2ff85ce89e30c0c02fcc8300021ba414786e50dce0a4c61b804118b6096c0b482471462050465f84f100be1ddc35a86b90cf232f451384db082619923bbc1690dca00045178a2d0eee107c1108a251ed6191465e41418dd21b9c0a040418b7e3fc417f4001800201041818f2910dd04862fd8caa8083048442487eb0fde00040bf818102c20424283883509ae136c63788390081223602383008083319c63a8c2d0d7a011c0208524907331c437586e70bb617742e78c728fd71fac090800102fe042441c486f82422126000817f18d5211e0188dea9073137441c484389ae31c241ccc6b106b1bac37482cb1c551fbe000817f179d07c62e785fb17c50486000817f179e00040bf8181024231ba0c6c6eb0dce14042ec85cf03e230241c08cad0bf63302090c00102fe058437586e909ca0c3c09082c909ba413479d85050fde20d46e188390d76063466948399f4614942ed883906cf1bac3728c7106ce31b241cc5e118e520d60008121209a1414187817f107a374463b882d18591fbe000817f18cd0486090800102fe1fac63a84bd0062012c0b086e90dca136c18088390eae1ad4786866507b61aca3f5c00102fe31a2090c00102fe31a40b0830f0096010409047a18dd21b9c3d04121897613947b088711b861ad42ed81208f431414354473b8a06102435446b3897a0c54310469b897212ec6628cb3203e329a333cef920850e263758295051e1b9c27f838903e61762284c5f30a11124657e8add04d22cba195c6eb0dd20b2c6d2431b807a07047a8430b8c161422172c6eb088e110421d8c9b191e0b2c31642719f9e18820c6c4dd0dd21b941f786650da6335a0c2c6bb1f1a01c20afd04d0bb614240af8c571946012425c85dd194a13f465487cf06060d6c1f78c1b0fd6329a0afd04d09ba0b243758447088210ec084862d09fe057c66785dd0005057e82684ff02be330c62f84b900921f3c181835b07de308c3f58ccc82bf0b442ee85e104de32bc18d835b07de30843f58cc482432c6c64640518dca1b9c35a872a80571b9c1d4400182c20a3c149825b031a06140288bd118a6320c02484e70056322c138800118f6010425e86e90dce21c429185db0d6a1424446815f190901064228263060100065e88185190609c402481610dd6111c220843b02120b2426e904d0c5a13f463e8c87008220f44228dd104c621cc1bf800119020cac5f74041a09a13f4643844102120b2421d86eb088e13743168c7d00822f440c28c8304e2139c0b086e90dca0b9464484910242070c3338c850d6a3e8a172c4e709760c2c2908c810bba0b9464244919b6a0a2437282930d920fbc2764271862a0c3c63d8c7d0a064132015c05117a2314c0248c2f031a0614641816105120a4c7c787a304c600ac1388303062a31ec6da82fb9c920d6a138ca6d182d00ae0c6818500a2320c6298161185e3e3c767883d0f3a3c342738bd1040a070c0e08c8517de00ac63d827106060c3c1ad8c7d07de14b46448c870d6e13e2138c4b918a630bc7c78ecf107a19c427388350a4214b40afc5dd190d00ae01584b91fe501ee1a88dd280a306340c2816100f601440af8c5b186e012427880710f46098c34d8c93006201b41819049062632b4359822100be09c47de8135197a126424883f31ee1017e0078c1f05f6017a359c6e50dce1ddc35a8cc10c261cb234dc161030a316c03887a304c61ba437284dd04e236d411087770d6a1ae465e853d87de1992138c18518b601240b081c103fe2fdc0158067018a02fc604415f831a01ec0288293051e096c35d827102be142429e8c2b18ba092c25c85dd0d362c84181831518aa107c1ad453d82be142435d84e300a2058402480710f463b3c131883d09f21ddc110853d0602325229ec50902c236d40e08bf900020c0c18b83c5195d057e35d84e300a205842ed820502be149428f8317062a0c3c25c826f0a7a32443098c9c8a7b1acc6da426f98b2315462b901f18b9057e35d883d10862114767815f04c601c46158047049609bc18082211b6a3152138c07b031a0144149828f04b6058429e820504e21a3e62f85fd18c909c634786bb09c6012403888491d9e) (ReplayFast.packedGroup 6 0x2974530840f14b21b1c33c8c2685cb1bac37284e505ca2f9c43e85db0bc6166461042e580023ba460a413380a60bec60e82e50dd21b9409986650da630a2099c053183a0bac00580010dd61ba414486e505260424612823b098e04cc00b803d096a2f1c1978be70fc213d461142e580020a2421d86e50526111426b84db04aa308461283f10696295c52f8645142d06362d885ab11a618e4535405380a60c0424b800b031a0b945f18c8d097613946e1883f107a21147868dd105dd0b960c682e51e5d0bbe64e82630db615e20c6c30100a612ec24b82e500161b6c17786b50d9a326c0c68be1208a20fc41e88451e1a3744131857885df12ec37286e70e56176c309911d09ca14844228263107a374441f8f0d0db631a42bc8bce831b322c0ba8be080a7125c1728cbf20a2125c1728cbf19260c04374828f0dce0a4c249849909ae1aa43558cb907e630dc12d8bd900a6002c01884dd223a01b43aa8dd105e60bbc275818d1975137626e8cbb09df17fc13a44dd8062014c26286330016000414984eb05e61fa47868dd306a22fdc0e086e30cd1124e24b82e5197e0c046418c930c66000437586e9051210ec1498445021208ec1f88c1f026608a41ef8017143212d45ec850502d2316a1c4c61307110c0618082e5197a136c0008289087631bc77480f486031b9c18084bd0972124a180c49700161b6c180883f107a21147868dd104c613746448c9909de2f7c2bcc4e50062188444690031fd2374c1e4846f0666114c40a44dd892e002c2bc84dd18322f4c0258a6c800f374476786eb0dd21b9c4628a55096a141427e8c55192e36542db800689bb136c00586e90dca137433283db05ba1acc01c8bc689bb1b4c3648cd68603139400586e90dca137426d85790a42148c2ed86b5163619941ed8c9d185200e416e87e50eba2f8c02583008af3136c272849700161ba43728531191631ec60b86c9007219941ed82dd0fb637442bc87a1185e0fcc02982f28af3314c0b68bd08a6305d40b58bcd09b61ba43728be10d92199420987a089bb002c64484dd09df05d45ef44dd8a42148c2ed86b516363352263ca531492191450a4497892e0b9426387eb18dd125e26e84c705ca13bc2988175092e4472298cc8d0c26319a277c5db09de002c438883d1ba220b4617800b0bb615e42988be28af3002c3098bcf0bb614c60258ebc89bb3274263861318d1131e26384dc8a27108458d450f98b619c41478293190609740b48249145513e66058c95009e12f470242758dd61b9c0f38274860b0c145ed4495897a12e424a44dd89ba0b946608cd1193a31e42878ccb0dce3bb400580010a263ba45ff8351204613e43ed4513800200a401a81310a2307045ff450f861631e226ec4dd098e143c2ee8c790616332a287c2e509ba131c000850f00a23cbc53d450f8d6a137426384ef0016327425e851d107a13e66e8882d188113c6642817517b513761728cc1098f1b9c372873087131b4c58d40518ce201448324379852608ea1b3ccb9061631ba172c32d05c901c60b4807085cb0e241b3800109a20de40058295051e1b9c172800903ea446452a8a4f0b5a283a1c4c00109a20de463983678c220d9c1e3430586162f3a172c60d18f1094629784b480170c0c12882e50fc6002c18282f50a7d0c16182830d06123242182cbd7060a2f4a005c30305ca1f8c005825117aa323c1898c9f06fb0bd4655437989ea0df21b3c2fb0002111c21d830b201a0dea172c25100160c0c172835b05f6241417ac6e50dce0bd217dc001088e10ec1ba901906e50bd636b860d0e550b96128830300020a2414982f50a920b945d68e4904a2000418182f50a920b9480c800b088e10ec1b9860d12090b96000844708760b9477b83750c060dea17ac251000210ec22282f50f5e21fa17ac28905263eb2172c295088e0a2421d858f06f218440e6425184a2002c181800105120a4c82482fb0f5d09460058303000209943d7835b04a2099617a8bd5060e2f4a120cf2d17ae0c3c64f400b801613c41208303062e0994137815702ea05b41728f2918a90b9608484dd106a314a137c15f06b600043d7825185120a4c724415f8d6a1ba4373815f0e76326a0afc6bb18f503061c4805b0181055e16582eb00021bac2238441087604241288ef709ba1ebc82687e306b606a441a862d0442137c27f834507b6055c0af8ccf07de3334311864710d63b3c7c78c3a82bf413426f810909ba20d4175800104de147c27c85db06ce406c0af8c8484df1f8c1a280011dee06a441f883d0f923b3c137854d0bba15e2137c00104de32bc80d8c6c84df1104165810908761bac22384dd0c5a407c0018f8f1871055e1378c5f0a9a17740ab84f884a3000464882e51932094462a85bf00b60bfc121894f07e6102464b8c9b09c2131c3118e0c84a304dc27380490712325c263883d1d9e1d6c12181411862094464d44c789f2125664a830b18d10b9616582eb00021bac2238441051e10ec149810909b620d431682e504ba31ec62a8249145a1b4c64e426584820bac18186e709720994648849393fa325442e8c9c84cb0d6c1f7869a80170904195830300022f645e98ef70f5e1f8c1ad800b0a2612e425d850f0a222f6c5ef858f0cb629ea005c24117a6413427f8bdd08820b2c084843b0dd6111c26e862d17c2)) (q (ReplayFast.packedGroup 6 0xc0627284bd2011031e02982fb038631e2027c04f0702031c40442d986020b64003841b18e6183c668441b97ba32ec0ba8c8685e70e04179430185b2014c09982fb060232ec63984d105de330c261800b00023ba45fd803500f61f943ae8ff917b90c0609982d900a60bec1778cc306960bac005850b0bc60b961978b7e85b3014c17d813305d60b641bf82e500160c041778cb90bc20cbc5c142ef8dd61b9477542e580a60bec09982d905ca04cc000901900a60bec0e182ef07770d345f642ef86fe014c17d82eb00160bca172c05305f604cc17582d906fe002c000861905ca126477483bb06fe04cc02982fb05d6002c17742e586fe04cc02982fb05d6002c17282ef86960bca172c37f0266014c17d82eb001632e417284db198a0bbc1ddcbf9069a0bce1978b7c85df176c1bf84eb00a60bec005803d03823d4427c86bd19090b9600086eb0dd2042477484b517f20d344aa42d986fe1bac374810909a20b6425a895506960d3417282f31996183c63842e580021bac372859905c90b66268837f0016000437586e90dca13ec1778599060231746ca87e918e23c347748bf9006a0d3416c8b7d1ba614bc1ed84c50cca3312180c34b0bbe2e3a177c4d10016000437586e90212176c177834b069a0b94179c00120320bca099c05305f61bac3728133192613441808c950b32180464e43018266324c0298c910dd61b9c18085db0bbe401464b430180a632441dd8c9706fe0c021ddc55d0266324c268805319220bec00086eb052a1ba4144810909ea12d400b813107762fc40e6834f0bf2257a1ddc0010266324c268841a860304cc64984d100a6324417d800b00021bac374810909260bbe5c78b7d12aa14ac25a4251869e031c1dd41c38dd61b9426b81c30b4104ce0038c7b02ea2f4a015c04f070221ca003c05302660bec37586e5000e325426b85a1038631a2003c0530266324417d800b00021bac37486e50dce04242ae802b1926139425c85e30a4220f417788c514a629145278575069e28245f881c10c320c040038f3b1936094462a43018016000421d86e5088a136c09583f1098e3262177c02b00a60bac19742519ba23b3c16181031b723cfc343868b1d9a2a042b28a60805704cc029800b00020424268802b19221bac37488c5096a13d464b837f148d00ae26880530266324400086eb0dd2042418082ef04a2177c64b84f5005612d2177c1090002014c09984d119220bec1778493869e2fc420dcee918d10c0664886eb0dd214ac64e84b50bea325c1bf88cc84a30c0446a825114f50c0629c852b11ae12d2177c6b50dd61ba437286e7119212d42bc8c9c8267014c17d82c30016000437586e90dca1b9c084813300720bbc261830109a2106c1a58a4514be23244638a611ba612d43ed84df0a5e13d427b852b14ba296c2ef855f199e19cc766441b8602134417784c3026600e402982fb00160004084841b09260f6c16e87e50eba16d45eb44938dd21b9436a866488371bac374843b0dca11141f88cb309260f7c24b8a6f119e15b425a852b14d50c0617781330072014c17d800b000210ec37284450602136c1f8841b09ca16b465983df14de295c2b688788b5b37ac77c85b0883732b465e834b07be295a180c2ef098604cc01c805305f60b0c00580010dd61ba437286e70212106c1808cad0696297c46488c714c2374c52d855f096a1f6c2ef84df1d9e32ec7668f3b09fa316c65f86851b710c0620d82ef00a60bec00083010696178c52d430189ca0bbc26181330072014c17d82c30016000437586e90dca1b9c08485091dd20c045fa85dd06a201ec6588a5f1192231c53087db1e1a157c25a883f1d9a13f48228673196914260298c6c88370bbc261855d026600e4029800b00021ba437285db08361394290830110f220fc77483db07be3c3430f8deb19661b4c332441b85de014c17d82eb00160004656834b065e2912180c4c309ca148441f8f0d1bd601ec5fa42ef8266014c17d800b0dd61ba437282ef195e135c2cc85db060232b4272887907b60f7c65986650da632da177c13300a60bec00580010836188428486390b5a0f7c52488cf0c8e0bbc65c464780021bac37486e50212406426b8bf7096a14ac2cc4639851210ec84e450980a60bec20d8621026600042728639069a21f452b85e107be31d46668509198918e609980530836188428582eb001600042d683df065e2922310c6e90dca136c33286b50da61b5466087811996000480c8bfe883704cc02982fb0016000421d844507e2136c31086470c72196c522841b14b9196e000800b0c8e18e434d83950cb51a6e526841b14ed196e533841b148d191e2078a45149a0e54523463980021b9c31c86470cb629c41ca8a628cb71b9c33c8a79072a29a2323ca610cf2296231cc4db0dd61b9431c85a1038631dc37386c718dd18e63738cb90d8e000a310c3db0dd61b9437384e510f2176c2cc8ccb0da61cb22d8c4e50bc621c22d6c001198a40645fe45798a561caa26ec6eb0dca0c042cc449794be232452b84b50c7a14bc52e44938dca2924529863d14a21b5c65b407b806a01ea180c601196d0bce3008bfe85df134400082e597f23ba463841338266014c60e82f305f6002c000843b088a0fc426d82ef05ca307a179c00106960d34610901917cd0bbe36a86e7148a) (ReplayFast.packedGroup 6 0xbec1778601195500ae0158007006900ae003802b17a903060e18c6a8057000c1c982fb00562f6c0e18bce816f0b2c001839305f61bac374810909ae070c83084b480f7325402fc1c318d1010665c81c318dd00ae015855d0596000c1c982fb0016000437586e902122f645ee8bd30bc613fc1a584b509b62f7c020805f1bb220fc7868235178d017e5ec84e709c62f345f0805b10ca447452d8a5d0d9a187a020c6bd17a100ae001800b0002177c5ec8bd309c22f3c0208bc310fa219c3ef880d00562f143f78bcd03ca3e2a015c5df005501060018bd3069616941c982fb0016000414a828f1dd20c6c24c84db178a2f7c1c18b7d00823c7402d8bcd03fa3ffa020c409082a2f8435b8b9080570e0c1284003800e000c0158bd9006b0cac5ea402b800600ac00380351942001c1be4035800600ac195832100bd000e0158007006a000c6478c970a5a17ec64e4003806a00ac001800717aa1bac3738bdd09fe07c2001c0350056001c0208ca50006001c63e8175194a0484655800b0002144c52740038062000c25c800700161bac37385db18d613bc62b904b009231f43e78ca909fa02dc2e8405382da012409f4041806a00ac00184b906420304190850b001600041478293190e05d4029804104b630ec62f8a2104960fea029c5070a06317c37d8cce80a31bac37384ff0eed00d601580030972142c00585dd09c200d46348bcf223a14844228263111a30b201ac02b00a6138400185dd0972002c00086e5006a031c786832100a205d45298a4f0c26040c018807b204615d42888a08820709bc0ab4051800612e4005800105120a4c63d807b00a22fba063c4e10bba12e4005883f0a42402c0ba8c5306423ca201ac0030972002c5e88035107e148428e86bd0d7614c45ef403597a6000c25c800b00023c3403d8bc3006a3ba2048d00b18a1014e0018007191e31ac5ea84e10bba12e4005800105120a4c63e817510e220fc786807b17e601460e080450cd100d619081428007001c0018ca3061631aa001c32b06ce0b2c37586e90dce042400184ff096a173c26b85fb1995000e0058001051e0a4c01a830b092a325466182c100a20c840298cc50122000c2048fdb028102463738a551186138480a8623107a3b3466585a70c26293a029c30b0712332a028c30b09e100d6084803500a2210c41a405198a205b41824035806a31a2027c88d187100d601a84bd0596002c3758447088210ec0848c7318e2138426b852310e218b42ed805118ed00d60058001107e3c34638901917da00d4811834505de181c63c402b85f600ac0998cae805700ac6488007193e0cac65684bd0016014c659804f012232c40638a28812332040038c9f065632b40298cb3009e00ac64884bd00161bac37384ff0122040c2ed85d118da07040f38bf518b2199c03d4103800e327c1958cad190202440298cb3009e32440058525107e3c3411a8c1c818f20fc786807b0205014e0038c9f065632b41658c910dd6111c37484410876042426d88350c5a12d426f84ff1962177465a8c59097a32040b5818517ad00ae6488007193e0cac65684bd05f6002c00086e5021200ac5fa8275195e0d4403d8f0d107e014c65984db018e20d452f8a0b18b215bc8058bd680a7324425e807b1e1a20fc1a882c1009e32045148cb109fe0b64048805285b31b940488a5e84eb1bac3728d8a80a71ba43738cb700a632d420486cd0d51014e80a862309c620f40298a0b1176159476640538ace15d44638ecc809f1af4640402b800200f4098866905120a4c12a400780a6001c015804f018e32b2099c1c318d9040e0818bf4818f3204048c17517ad013e029802b05f6134426e84d1005604cc02982fb0016000437586e9021232bc0278cb109d6153404884b509ee13ec65a8c59018e2fd484c8103838231b2063c10309860b0c373835100f61f6c6e88ecd1e7e188c33a868319661b545d240918056014c657804f1962153409984c309a20bec00580010dce005c7a381a901223ba45fa835100f625944aa87df0b56338a048c02b0a11013e0158053009e17d465b404f8dd613d437385ce80571bac37382d9005613d42e785f90bea31e2015c2d9026600ac1a5834d009e000404890190bde2ffa048c091026600ac1a58c7081230b64099802b0696001c02982fb0dd61b9c0e18497018e32e2027c05305f6000437382ef19722fe40278eed1dd100ae16c813300a60bec015809118de0bbc65c86e704ea07ac2ea427584ea316c261800b00021b9c6048eed1b763ba43f48bf71e1a01ea048c02b00a60bec175800b05ca0b64015809104ea014c17d82ef000e178c063cc5d02da2f6a048c02b05b2013e04886eb052a0a3c37385cf0baa14040f9402b85b2014c17d800b0002013c015901903862fdc063809117c900ae16c82f30bfa31bc16c82f30bfa04cc0058091180a00ac3f48f0d204600e460a409180020244628841b000d0bce02782d9000e014c17d800b0dd61b9c30f84971982031c179831b17d605b45e142f3980605b45e240c785d60bca027c5db05b204cc0038053018e013c30f8cc10dce1bac16c84970266002c43383010fb63744249449783ce14042ec44938d6a002c37486e718ca3cfc1f98ce920c9013e2ed804f000217f46378c050122314420dc16d179d031e16c85ef018d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd21b9c7ff09050cb645c83a112e5055e49783a9038624bc1d4832b06f20dd41c486e70b4a127c16684b1059219b40ab846106e60d3438b83c5065a1074332841512fe0fec1ef4415882a106c75786b91cf1106e35b86bd1d0d10567428eb90d763ab21fdc97f11d215bc4c141578cda055c1e18ea286f30de41d4437587120ea437384ad093e16741ba871506990dd61d4838906ea12b424f859b0b3a1b9c2d282cb05920d34154892f08f61c5c243882910c603d41b58d9f1d1e3a646ef8ea91cea03541fe877b0bd225e2183c3071a590dd6256849f06ea16720abc157130223b42b8896287130e2479a83c287130fec1d48379125e0cac25684a7093e0b2c16485d303ce07fc713854307123a7c1978d2902da23121fdc3a906f2394a1efcf97090d0eee00081ca87130b2c1648e8f1d320c1c74f437d9f963f22132c26520910de6497832b0e2a094439a437588be166a0e1c01703860e7c1db88a88267249c099890e86df3e741d589d686cf0c3c68e435b8e463c62195c421002e0f1420c82cb003e0b2401280bb065625e44b388ab129a0e7c0558d771aea0c24670432b804a007c05d8421002e0f1448e842105960d6c1cf890f065622821adc01712690cae05582ed1aed0bee16682c90bee17b467c42e5890208163fe882883b30af4172401788da009400f80bb040a228419586e7094e127c00b891d118202ac17d88f30b920d6c0fb8f1703b10d6e460849f002e080409888dd06b624541b3890f00ca33843088b1486cf0b2c16682c9077a0cbc3028cf886b7113c0478fd309010bee0558d5b05663b1c245882300ca243c20e8481089a2482102c8a106560d6c1018205123a23cc46e80ad08d20b341648d5b0a8a1e3448a876f019e021c23082fa86b72284195801f004a247405d875306b50d962c5866c86b7356c15888f3120617247e3434f88a2113c4b1434d88c23b62195c91d07422282190cfc30c121c1218dc58d1dc10c2e2c58ee0860b190476b4301854e163437f42e3854e34ba0adc45f02b509d613a82e31a2d0bee1bd860b06e90bce0c980b50f7d0bbe1cb8eb485d710841e242e58b9207e216fc58d20bd0b7622e83f085b3085487542759a220c3c18a8e6084df1ccc00d4253842209a4340825284a31b942318ed8846b22dc1d0897083e30edc24241c391620e844b6418d904a3b24750415f875a12120adc2cd05923ee20abc15712be15d447341578ada15bc46f414391420b2c00f8025123a02ec0558d78827f11ec224413385da2472096c46d055e03ea081c31502b5032e14f8e9c818f0b2c16480410c1a392c1848d0e818304140838740816f0acc818409184023d2a03dc0ab036101ae1d0895480bf1264251859c80a7011c0179000809f0f7c11a82291e2501066838d04806b198472b402b853a15bc22886f48017002c53b8bb90a322e1a005c00b14ea1454526400b8a2e146c5c2400780760b72001c3ad1741000600584210006002c00380010f5e111c144844108761b9401582df0c5100ae001901100170a24001835b07de00041bc87ae800f000c20b841306b5000e003800300b6141c1b28f28800701046348003006a002c01580070656010463785e3108e3c3441f8090808300d4003832b0056000c00580411926316c01884c3069601246e987e50eba013c03581691905013e003832b0056000c1c982fb0192032c604831b17ed010601a802b00060e4c17d800b00021bac37385e30972010462a84e702da01248058053107a0744767875b009e0d3c5f88ee90636126460386e10bb2325a027c243000e000c1c982fb001600043738a4514c205040af8c9b14ba1a2c20a8a588083000c01a85e30056002c4238f0d107e402c020817518a50106005802b006a000c2f188471e1a20fc805834b07260bec0008a5b10e213843474035800e0cac165802b00060e4c17d800b0dd61ba40848041009e325465c8031069a2fe401a8cc309fe12d426d8cc500be31740b6804918e20c6c60580c900d61d5c78682351841017e0278007006a330c000805b10ca31c201ac04f192a001c1958cb9097a0b0400183930016000437286e7021216942f084e100be317441a84db198a01ec01a861910e2293c53f8a7d107e1e6c532840f031901ee0278c950006001c02f8c5d00b600042df85071f1601041a68bf9007a07040968f1d08123d7a02fc04f0006010464a834d17f2001c1958cb9005600c41c982fb001605b43b28c0b063631c2027c04100060e4c17d80012032070c1dd800307260bec02f404180060e4c17d807b000e0cac001839305f601040158031000e000c1c982fb001612f46e387e51e1a1d7441f80c1009e0bbc05b85db1731013e060804f00550306015800307260bec01a81750386321201ac007065600ac0848c6f18e205b426b883518a1001e001839305f6001c01a80c1194500d60038c8f006a3284001839300560cbc17d800b00020d2c522817518f900d60158007191e00c4001839305f6002c000810909a200d465184c30696374c3ef8851020606a40908ca5018e176c6eb86d7195504862ef836e8207001c6478003006a328c1a5802b0062002c2618dd30fb63b3c26880010dd61ba40848f47002e12d427b84fb1952315c0388c7c818f1bac37484f5096a257c2fa8caa806b001c19580030726) (ReplayFast.packedGroup 6 0xa4c88e818f04823cb413280530da608e40378a1280a7015c028800105121b94373829316360504303823900b6287450f8a031436014c235836906b2285a0b3c02f0ecd046e00081670236311a0b3c00102e205ac621416380020a4c144823900de284208dc17102ce314a038cbe100022f2c5e8828f05262f3412e81631ff50126024805100e2183c0c840718092014437586e90dca01c403382f50dae2c6c0d6800118ce31140378bcf18da05bc08d41ad802e1354778411b942a0c4c1868c691fbe31aa038c00105120a4c11c86d1065501be0008c67188a089c63a40678da21d4202dc00100b6311c62682291821016e6f48227045a305a029c001188a2fb40d68c70809331bc00b80011896320c02886eb0dd20a3c373829317b205bc01780530316316c024806700b601c465f825d049201bc45e8a310f3a354c18f8cbd023612d427f8cbb03a632b4309850f0b56288a0e9c31319261b4c0a0411b8dca28bc0008c4b005e12dc26c84d30236324c65c83130ade32b43098a2a80e3316c0008c4b005e320c0b786e9051e1b9c1498503186e096c12386ab0d6a1b141f58cbc80cf01440298c5b0002062c6418c4b17b205bc1478293186e096c4db4053802e00046258bd9005e320c0b786eb0dd21b94373810b186e011c03380530eae1d547868d531ba2053c18f8cad197a074c41a8f3b096a328403884df1e81074e0008c4b09b2134c6498cdd1971019e5ec86e50dce016c0338c9306260752033c10b106a320c61b80470002312c017816f051e0a4c26c8cbd063e1e5c131806703a632b40648c09063a0794814405b8dca1b9c0a7805a83ab053c65641d38dca1b9c0a7c6130e61050637486e509b214f208ec001097e12ec626407199760dfc650405b848232b45ec830d1941015e0008295051207241fc80c680a32f8c02b805b00a23304038814100023b1462740718002313c0288cc100ae016c5f180711e523b14655407180a2335c6608c8d0002313c5f18c6500e21e746a98d351851014602b805115b2335a028c01700ae01446468001189e2f8c0b7802f0dd60a4c222811d0daa335418f87911d9e01c4632810b09f614dc0ae411d991a0d3402b805b00020a24149832b04722b6c1258c4080b7323435a805b0596335c35c832b19a9016e35a8c8d00021ba414486e50dce0a4c66086bd20ca335435584990591015e1a8805719560bfc14782931fe1015e00b835102161bac3748057198213ec25a814f030631e202bcc8d0002313c5f1816f005e0c3c25f8c4100a61d5c6a9825102390146147829300a2096c0288c8d0002313c5f1816f005e1bac37486e700ae052c02d815502a230346558f45029e330418784e514aa283c05480f31e65053e6468001189e2f8c0b78289052613342678d7119aa14fc1138a1480a332340008c4f17c605bc37586e908821114028805b195631040e98cd7081a092c1fe8a271622053c29f830f1e8a133c66041d380b632ac5f18001189e1ba437385050d561b3c35a8ec5198101460288cd703a605060a08caa83a731946468001189e2f8c0b784f303a61e8c0ea41d398ca13cc0288cd7191a00046278be302de00bc19f81d319aa0c7c3c88ecf03ab3dbc62041d38dca1b9c36481d51f520b2c1ed8c9d0d663302028cc8d0002313c5f1816f005e3194021806f0f3a354c18f8cd50f46098c1248295051e3104029806706f232ac02c8c0d019231e465b805119a207f40e980ab15550de67d4853e86a30a3c149825a8657000437482890dca0a4c195434d8002313c37486e50442089c66a86d50ea10cae11b875085971ba43738d50859308dc7ac42518002313c1128c2883870e8424441918dca1b9c36b872c8287044c0d94133802e31fc066410184c21c3c366873281e733247608d5a80d71134241403b8cae08f2012c101099200ec758401f90221fea00bc92f002e0cac4a582b706f2228200bc8a1002e0e244a54017927a24bc253849f002e24d400f841d0826243c2a085150266050a00fc92f0386005c373893d093e12c41648921090e2094764801f04a20d3476c89450cca1cd448a80f30c7a375474a83511a85007e49781c31242113424388251d92208c4098ec7127a1b9c23688a1003e009421a847b124e247405d83c90802418c84380ab120623cc139827b198e202c4a282a900d621d410a80f520a60112035c921127a01ac16588fb032219046bd83851b190e2615b892f06f33f6448e434f9056364c399432d82de3582183c2b5206d057e235815e85f733f440341b983723d5a16ec63d1cd90596837816502e638a2167c17502e233da166c5771dfd056e15b8fd882af028c7eb40ad856a16dc05682f8818f0a541dd406b925e01ac16782cd018e056c20f8413207a0fa40ab801708f9031e03582dd018e16944ab8e1e80d7031c03588a5072a22a2035c0c7075a01aa16ec157002e252a167c157002e252c06381570bf617c416783930b4a387a167c66d069d056e16482cf05b9031e0ad8157059a0b240638cf90bde17cc72940c782ae0bec0ad83bd02ae17ec2f8866d0bfe005c2d282cb0592031c183804112a50c1e2288e1e818f0b244a880c71c8908d668f83071a49056e16682c9072633e40ab858f0aba0e4c0ad8017065a08d486288911d92114437a829d11320e8447043758e96)) (q (ReplayFast.packedGroup 6 0x97615a83a10b6e1d120afc44f02bd08e668781691c4108b61458ee6802b005424441ad802a0e5a0cfc01505d1059e00a8166832300541314163802a058a099c0150265005e00a801680c70054031416b802a08e20a7c0150459033600a80cc828300540d6411d802a067a08dc0150321043e00a816a821b00540a7410b802a0502084c015023903c600a811a817b005405e4071802a01c202dc01500b5014e00a805280a300540284027802a009a033cf4d0e01007619982ac802b0074085846502120f741f484b3021e22740788941002a0a0c15282a111b623e403381131be237e41dd825d07bd00562328161002a043c0868d67003a042c2328109021a236c1f388f8821b2274078801d0216119408483dd07d212bc250810d1b220724300809f0b31129e0898e8285e716dc17943e988ca00741f44465803a135445f43df927218fc47c43838c1e1814336437d9f920df474f83151a5105968128e2508ca380a05dc16520de37bc0b68e1480470e0c0d8401d9256129c00e89471232227425b88231d8e01ea00ec10d021612ec1ef85c9057a07f400e802301750f7e253889d07be2274498892b097612f40ff88db098711b425a44bd89760af437384bd0419129e2538940897b0a9477244bb894e24ac44e894111e20b2c7638823123212de22881c2896b0edc81544b188a23c6c75044ad911e3562188ce671cee0c4473944a99d7e385c82344a781e22272251c1230e9d127e22f8704892f378c7c98718892b1954880447984023b8a138c2a91bcd00c6018827087f7035412580ee870b0abc1fd436382ea2232081c31102050a1e392828685130af41c24035854600d213ec45f1e05047e264811e81ff11e407f41d3851a074a120c3630481031e14480c684ef09dc13e449385420112170c2bd1b6108b615c822c847f0b8411f448b85163772156c46f05590a560478fd083a70a540e9448988f6018419e82e8888f021c19544458e46384a21dc4870aee356221cc72521bd0ec61d083b714c90da62288a40864f067479242df8dca3c2a147c2bd052d073e15382de81e30ec40e7828f01e2042415382df07bd073e078832705560a9c086810906d216340e7808711e224ac48883ad08350da621d828f81e20a9c3728327088a19b42c6828f021a043c14b82bd095e12841b480870871111607882a7064e0434372810f052e0af4392832b010e10e44954327854e04340848597013e073a078c4a90942042c084832b010e0ec4155844709aa03c419383dd07d21c94391854281e3111422384d5002a008c19583b1055602840788087095e12a4085801d021202ec19381f707ba173c2fa90de888b1114471896911ea33c44be444586560ec415580870889111e00a80230656028407884470412437c3078cf3040d111e1d882bd07be0054011832b07620aac05080f1010e042c08490df0c1e080c0a4832791a20c9c4654445864e2462190c2a908c60c82220c46d0a890eee1dd88f8887723c444e8931220e251a21cc439113a0eb41db895c887323c444e841b859602a476e440d9e0a2eaa200c46d00d50fee076880487d7114424143e9821604243d3425d8d9609721f3c11319da37c40b48de486bb0d7422443df87be251a1f2c0ab21c50f7e49887c112310c8e23b83228777099c480432386660c8a16fc20105bd0ec637282a91dc90ea63998f0e850f15ec1d4871f086a10fc78782870ab50ea6141828d1e1e10e42ad4397833e1de21c8c6a305250e261cb8d46870b1724390437f86f2276c1cf89d886f30ecc1d8839b13d90dd60a2883083e7278c4cc899b0ada26720c4c1f9031207ca1b4cf3501ea118c2cc435181da09a434082af1da10d361a9843107c50cfe237839d05da0e4219ec1a506790cae2318f2a864f421c1d090e4863f0ecc243431d8d2a17347b2431785a6114c1f3430d80f63c840e142ff88ce01aa17ac3ad090d0ba6351869f00a10b2e2368e2c85930f2424087e707c90a4e23d8718851f006c45642658e0210d438e8ee50321058e2518215094a12640b14263854e3c5475b8f0f0b0601420b3c4fd1e1e154c02940078992059c79b800684a301646a242499f0609cc73f40fb88da03ea123c6af17621aa201fc03f19b60ba426c87048483155403f8342802f005c6aa4063802e018a11cc0170e0508b600b8658819b005c0664229802e4282113c017213d075600b8e0683a7005c85741ad802e423a0cfc0170b71064600b8fb08313005c1934185802e40ea0b5c0171d55058e00b906a829f005c82e4141802e1a4a08ec0171fd9046e00b8fe6817b005c2be4071802e3f8a037c017033d016e00b8db280a7005c6a74051802e12d2013c017004d012602880490d9a3d3a024c0530092014402d806f18a20144029804900b601bc149828f04ba31dc63380010a16062408d86bb049228b4369816280df1b94373814f00de316418b8bcc80df3d3c369811d0d6a046c37286e709ce1cc42ed851f107a3b3c0378c8b017a30fa037c11b1f1e30bc37386e50e62176c273811d00020a4c14482390236142c0c2818b00e22f7c1138bca80b70124029811b0a1600040c58a3280af1144235837480a700041498289046e014c028805700b62b7202bc6d31e9d014e02880491e521b943738053029e0902029c05100923ca428580010512) (ReplayFast.packedGroup 6 0x40fa02fc46300bd12060a28e4e8217160408543bb8c821b0a0c8c19116bd0c0639482a70b1a0c0475b864907750a1e2e482871f5e10d481f86950d22046c0788daa88ef113c1698481040b08141aa411b82363d920c8c191018e272c154847708722d9c15b8fd9168d11de06389cb167211dc54b852316ce057c4118ec70a2105e609b826d02f1148e04783ad089e1c94336855d08da121441287f91d962d1a23bc2a9072e163418d8b6704e22d8c0af88231d8e3afc4038b0503623e6c7bd904701462aec2d286711ebe3574100819d08e906460c88b5e8137026c0134117822a045c0e64191939611dc291405f83220af415486e521e21c8c0b58fc30cda1924329805f019a0754337821f1bda0caa0b5c2a90e463f0c6f9816b0c9214920c8c7231d6e064478a8525819a1a547b24523818e272c5a380ab088e3f5a006c0ef1eda00320dac08f0ae206d2290c5930b060142286c50d0ad217aa28ed0570b920af429d872720ea1c6c348810e8a272d9c6af8b0484b309643178d3e8a1f14541d742f585963b1c41182f4818f031c5b244a784da129a284c10f1b4e11e2283c5352175139e34c8fb289ab1d7c27341cd89ba139a063c9cb16be11440e68b63018e2a5c14e846d09922d4c2838ae50fb2222c3ff841d09aa1212283c29d08da13245a9841d1b322ca404383b30a123f5a063c9cb0a0e2d7c0e68b630a1e031c1938b388123172415e8201033a369c04840c7875a031c54b82fd06b1031e1d68451033a08042368485104620947638ebf1d921f6457282a50a262d9c40b80c68a272ec458282b1168d143e5af89cb16c2144c28742fd88d22d1a0e6cb5f0a0e272c0e6851d064e074423689230bb62a5c228852116ce0bf41d08b468a43172483d8b05168e147e0e18f21056114760e68b5f13962d84289c46d096a3cd454b41cd96be141c4e58b39075a143c23681cd06b22a5a0e6cb5f13962ce423683ad08a212144118ec7054a07345b3851180f62d1a287c9cb16be2ce41d68b610ada11b4124850981562d1a283c9cb15762d7c1658ec7104611440e18b4689fb145c13686c2810305d404044f988da225416544f58b7a1dd427544f38dd2352a26fc81f09bd0b0642884ea804b0b0401243af85820eba006c2c1001913c6160874689df0b0439b44eb85821fd2273c2c11031138e1608fe489bf0b043fb44dd85821d0a26bc2c10e79031e0638b04864f080419342478f76091a23bc3a108ed130614d89e6815b0e8405642fd85820a7415b8451090a1d1441188251d8e3afc764807b208e39b437a862309d213042b382fc89ab0ecc59444d19d7e411c338826102a21d8410d83ce88ef0edc5d443df821e0f7a1c4c4770b5e02d46ad8f070711004e00983d8899f067471b87490b4a028c1c444cd8e961f62264ccc71e0a01aa0fcc10d03f105661cf902a818f067415c887502b21eec0638153021d05e608981790d6e427474144c78e4a0b8a262c65707b912f622d805b0df912863198e5688e30f5431844658b820a1a214c6a70511103e2d782b31f0d0fe639a801a87d30e442a142c585520b9c162832a879f026404e802682cf1c3c0b34391899a132c1384353879e1174207866103ba36641fc83f0858b336c13842c1925a0b1422682c1123d0b96392866d1f8615ec02d82c78b8a0e42160c41305810b1616382c5113e11b4405827b1fb2246a160c2c112490b0e234838c858324b4161891305860fa42338353075a113c16082c505c90fa6233835305820b14451844f07d20b96172832a87d30e544534353885211c41a9846708c90d4e2148471115e25641a98033097a11cc22e83e886a71b7416082c7058a11cc3ea87fd09420d4a25ec087011e03d415288e489430e644b54429916a25844bd844f08ce0eb416082c50942120441287f906a6023c47582a501ea11742148976894325ec2278467075a0b0416282e488e3114422b895888cb1b7425043e992ea0fa447e42c3858624b42338465128510a6226846708e209ec25e8429104512f625e848088e311342624465858a0b1c36e84510f5a20941f543e98dba0b0416382c508aa19141f442c3858624b2212c1db0952051410642c38552118444f8471123e107c07a893b010e0b0c4a4843912660edc2128fd685870b0c15a846488e31134263894908ca24ec238830b126511c623383b708fe11c441144c7889a119c15482c1058e0b0c21c8933076e11fc41188251052204c3ee8863076a0f8431982711f861574391893b0d6e17aa262c46709411036228840d0fb112f61d0896e8977172471b44b38e62006a257c2a908c600fc19544a1858e0b1440542e5810e0b941a94471858e0b1436f84710fa5122628a86be88cb1b7c16382c3058a11c433c884e803f0d4c00f83e28047008c7bd44338aba09c2214cec7210e25ba212c0ab12350ffe34082af01da1da215ac2b50f9635621f4c84b08650f9e01989cc837b366415090c91b7902860de80a082d339e469681691c510f7e0ce82850436072c23c803d004d0c3e1878e9106123a6a187c315061e3a2a1eec2150a4d0976055875301f102b612e842901590eee0ce8201021a434c23a43978b1a1c9433641cd833a08046e081d90e4e40fc7a486950d22043c0e642e985723e9a15ac427084a19e41ff42638ab22be45d786451779))) (q (q (ReplayFast.packedGroup 6 0x2d4021418187560c1a09bc3a107662c92095c9cf073e271a08fc3a1076e2d2a062c0ab0189046623d8fae820327a41ca89f281cf117c00b40dd88d20ccc1ca838c802b033400a40cb88f61c8c14040c988f610a2062c0a9156d02b61d08379076e2e0a04fce531ad60324687403f875a13e2016c413015a00fc016853308da027c1cb85550189027e056802d0a660aec62486a708f6221420c82a50e6a03bc04f85d3033a13cc0288521094609c45cf8474813f1404080402d815a00fc152809f214e2784016850908da120c411806d9d8e01764cf8d5b138d00b620b80ad013e429c01684af0a4a0f0c01f841900ba1a7c35184090a4209c47fa818080bb02b485384630aca0cac292803f08f6037402e811f00c1017624388270e9a208c3dc90a707860a9405f89bb13a2017407387210516032c11d854900da18cc081826b13b5039e09b85a51bc6140487c8ff502063b4c0eb89a081bb025c2b2847b0dce100c39c8f2905ee3f041a180610e42126c14585410196082c57d806c805b105c20c8735015a027c85383c3007e11ec0d4837f005a08fc1fd8fa104523a3c09581c71bbe34a4002837d008e05bc79c409f815a00fc04f839701b9027e20b8419007e02b406e80ef08f6118c37383c5058a027c010837f054a0464224873907aa087c0aa80bf00e6017407381818206270a0aac6e7033a0a3a08cc1190685027e04f859706ed046604b832a81bb155423680c589062094764855a80e70a942a2402d815a429c1b783c708321cd40168e7480db264c4c7898507122632021c46d0ded00fe20c8413018a02b41cb804301de0cac04f8463054a00fc1e1836708f61b9c010809b012e0d0c22483d5082e1014201806d00ba039c0818073110a07b40aa85d280e7087c24880dd00e5039e1c884fb1e8903767358d151cc60c2482040738e420b7c280819d0ba501b681c80bf033a07b410f82de808702b485380c5072e0f0c2578525065614cc24388231d8e06040c18073023201b423185650656105c021406d857a0372021c087008608841cb847b0dce06a43908fc107aa100c02e85010a42339c138823301ce0014081830f005e05bc3c9806c82330cac04384630aca010c1108397054a06a434f86a30e26148413880170cbe06841198005061e00bc0b78417081204642a0879702063e020c1c32b044206a46cd8e631b92035401c85688303021c0ab411f8b9608a42e68593002d03be2c1809304e1020e2ab8082818b104c0624003876e000a062c0ad054a03142848f350d2e157c41188251d8e3b2407782cb15822b0c7c48aa681df14cc06ec2cb156e0ac455440c5818a1cd479a807386ce060a016c221189211ec0d483f3082e0f1c11f8ddf1a52367c74780d5008e00b406e877310a607a403987570f2e03bc1b1811f219a3a7c0028181092d060e056847b0dce0f0c20b8ddf1b3e060c15e8fa10e3a10147e083d72026394a0c1c3c31a52011c05f83d7037e394c747820b03820584002832d044a123c1be81831c4d031606285a3059a3cd4297852d1ce5157e2368482818b0a9405690a70abe142405f8221035214bc2968d6d1b36105c11f8dc91a2a398c06a80c5005a34e42b4c0dd1c6607a40e08797023e00122afc36707f70f0c39a8e74859b0b345758b770c8a2d62166cf6315da18f457140ad815a275420980ad1e6a271422783fb059a0c6c4e784db9d76271a166c0ad0abe3cd44e2844f07f627447f089bb09b60b322afc3fb125202b479a89c5089e0fec37289d11fc226ec43a82cc87f710641fd455b9392274c75089ac87f7104c20b872f015a3cd41f683f308da156c24188231d8e3afc4ea9047088619c402689d10abe15a44d985a31b4634cc74280d5005a0fec3bf8f6d10a61d6406e826d1fed15a611f82a51cae3d7c10a82610196215c7c58f7f046a3b4a2b2c2a501ae15122afcfe11375156e236848310463b1c0d889d4859b11ac4e489c5138e0b344cf455588a211344fb4081810205a21b3c3b707420eb45c7423f854a0b9c11f41039a4e040c1b38e8887af0f1c1b783d68a7f0e841d68b92861f121c3b880d2846b0c3c11a43d79a5236140628d3a84af0ecc12b43538a7e2d12010c02107ae1df2056c0ad214e15542ad8451089e14ac1a98ba68ab7104c20c80ad0aaa429c2368b43075a12144118ec705962b144128ec916ba2de42ad8b7b198e09cc8438b508ab71b9443a84788ab30edc20d4555815a429c2aa84131b1d155620c80ad061a0adc23584831d2e352441180a90ce23afc55b8f5f0aa72d344038b00815b104c056841908da2bbc5ae806b104620947638ec905963a845628b7b09b611e658782b116a102b62098419054a154c228844d1b1e2d6c04f8f190b2e1ccc23c8b45015a2ae22a9c419061a0adc23584831d2e352441280a91d922d345708ab70cf61f6458084db169d151607a809b812e026a26dc2a5033a0ae427984db0e663f0c33685930cd5136e2c681cf04e2136c33545438b1a11e229fcea1169d14ae226852a8a7b086c16f4539966a1f0459e453796822cdc7508ade8a6b3f0c138858d0e6514c67f08b0c8393067410081c88a5f0e841d68b348a5b105c1df452b889e2e6a284c201033a11ec15e85c905121a7c35185088a4b105c1b7452393ca0eac4fd42cd872a0b346644511823a) (ReplayFast.packedGroup 6 0x27547f089bb042a0f7424981390c9e04d223bcd8f0d6227121f0c19108320db423b856908260f822b4c56909aa113405a44d5968a03cc5ae447781720db420982c707c3358c05a43cb969a2d3c5a282c9152502d615986b1016a3a5a1bfc2a308710dce14e846d099102e605c8190842711442268bb28173106405c41f3876e13e2095c637079619dc109862481730db40c8802d041204ac1b9859f0e6a39640f980a91ad602e47a88d990d2e0dfc27c437388260cac04382d50566106c4f08043016b02d44e3412b8322104c1b9812b06ff11b471683b71d8e208c0358b5686e70a8423080f5010e106c01689cf132e34844e3436d80762a9a0dfc37f037d08de31980a1839a0f8201dc0a1007608dc56284510b1d0b66228830d08da124415b86dd0792015c6a48e97101615cc2b386830d12029426a4237846e107c55c423788322aec17f88231d8e218416c8aa8829b0e9423b403b807602844948ac28077028420f80a1157200ec54390f1098a2a245418cd9029710640c8403b889a11b4561865700760cac1388111010e15740d983730f69028656080a108da1bb42288483104a3b244118ec70296053431986f304e608da0a6c2a10826395c57a80c682971bb41b68ab91e6a0fec4cf857715690286050814b15862b0455d814d10462eac17f844f15722ad42d0c5810ad105367638ebf10c2356455483091589052e05085a1158504d623684831b7e208c2d284a90296053401380f1026a005a2d0c2c708262ae4562844d0b1f0adc11bc58f1d2d028656185a1157d01f610a82a306562ec411b813900fa02822d0c99f076e121c414876f133e0cac043858f019d167623d82808b3711442268ad086db11b41b645998546437a1b6cac115722b0c1b684c88b2f267c1d08ab68b1f03144cf458b9b8a392c1fe8e5e8b031c94415457d87860214729457b938e2d2c5a784b51525144e28485128af3208c4128ebf1d9220dc1bcc37915fd15de1d686ee8ad30a8c330882b19fe1cca2b2c6791a91158620981908abf1c9c2e4861c86a30d443e38ede86f719a41bd44bd85761a64708428d8b261974138425b851a0a4412d447183ae14cc2098fdd0126174a232c5430a0a07da1c6c47116dd0a0e2c5872508ca10e425e82830b8a1c6c27b8614835b1c9423281ad0719149e15b8ec71d7e06c40518e8d0e1a1e12238c0f316910f463f68da901990ea61518e1b07510dee6da812f06f50cf610a852705460cf2031c6711ebd016e13e845f0dca172c2e680cd00c6016c1e88715093e0d7c1f8424d8326093219ecf5f0cbe0a5e22f8167067a047200ac2bd08f6157c00a872083df07bc14b40158b9a172c07380710b2211c400a455f8552118c34f86a302ce005419e859101cd00f615484631df600f22a1c465207e3ebc21a805287af0ccc237438d88ca1c9425e805b0b0a150c07842c78e4a0b1c1eb430988ca1c941c68f670d4a0c2203ac73300e9155e15d8eda874f098c72e4265874e436a126cec7049901d633680751f85038615382650cae03822a8c78710c1151616b83ae83330cd42d48561033215422a1c11d1c15041e08281070fa104a6094802688df11bc7db44899ab219e4449874d09110b7e27d82de8a83172481f869521250a06393828089ff13fc7b8453f857213ca29ec81d08e9128e1538593094513fe12884fe8a5f067415c853c89ff13fc79481f68a5b0a940aa4385966e0e1459f41bf837e268a1c6c72508ca0e340d6c499035909761d0825c86131a8408e80f1061106b62e281ac868f22041a388868a23119439285110b0a3c3a28ec7270b92147483d90d08a4b2a6c8418b4a8a4710d414445219d962c021cac86115190ca676589c684cb0a7c37387230cae0ca475b858304c9060e1ca81828347068c24044cf83fe133a284cd5f0cf22c2a280cc4901921cd226ec20321a5126e2f78016892f044c6fb4491875a0d62012c0250365123e71d89d289030ae479e421d8002087208cc725023111ae4318d8888b70eac2b88d88886f36dc42c8eca86ff0eac1d689a686c70e941ca83ad13b10b2614e84c8834f113c1b140858a5e069a037c06f0109000e001852284930edc124428788ce0b22056c0ad06fd017e143805e88530ae4240415988d205620dec291037910161538542860343dc18042878e460a1a1fdc02d03210dd615c837482c70ae40b142658e460992124c46d04910b2622682c8809f00e402743df854e163438243d78e4a1194151838d00e210dc37f858501e2067c31841018a7e04021c6c2a300e21c0216ac2d5167a0e545a542d5873e0eac59a41cd85ae0b540e64379961a3b5454641838566060a1b1c3591daa15d4216876286830534506432d811e1792184c2a30cbe1bfa17dc46b05f50c1e227876b0ede1fe44148f08834f27141ca89c6826b0d040d3403d826a00f419542f790820b7a10ec19d043908e611c8e3c82e705cc6fd4181889e060216fc3910a81019e372866d08c6019a147c2cf1a59019e0338520847f029c05284dc84773c3c37f845b1fb908760a88297043a054c1ef413f8dce04fa114c44f089a2e5a105c2af008507a621a8faa83af11ec44241c187420ecc523416d94a229544038a2082d305d4684408182d2020468d816d1c490216013809b010906fe1db83ad159906861658abe8307)) (q (ReplayFast.packedGroup 6 0x1cd40dc81d50472071c0bd40458002083439a8013057a09140228d991b7a06f4209841d03b208641238da7009e198c06640458e6a091410680451c7a012420b83c5015a05a2024c423041a1cd411c85bf054205cc0888ef7065e1f3422580f4808b1cd415083b1090e208c763804510c2031c23d84170e3a152424681df078a0352022cb09145e281426189868027085400982a3008a0caa009c21505423d7c0228d9909d9003e6b38857001e0572000c2a1000205c4024832b01a2124c14582910432085c00983830102105c162807f0b3219b41e0837d0186039a03fc049065603440b882a10002124c14582910432085c0098081082e0b141c183210cbe043411984630dca184c304807f012a0524441813101ce16ac061413199f207a417840e7890e0d8c12b89e08187208c75f8b3315fa201c59740958382121c08188231d7e05b203fc5bf0e7207f403f900e81030e0c195842307b20c8432f810d012a166433684af0c16020204ac6e50c2611f40408361095d020619786f121b1004e024832b0926085c10c82910516034423182a1000205c40098417058a02042cc866d0b0a03c480c810d012a07d427d8173046a344c5108a511fc22952040cda70b8e170c24d401388c60f6400985990032093a009c47d1b4e004c7f580e701850126150800102e21cbc02481311b3236f40de8413083a0764043828b08da031c3568081038e42642a384fb02ca0da424188231d8e37f44308a3081030a2c39781e7010216fc11a8569165e105411983fc83cf1cbc1b48a33090608d41be88230b7e0e4c2ff8ebf03fa055c1f0413180920a84000817103ce071c2fc8131057e0b1c20b8547094a215c27d845921560a2c71181fc858f1a5c23680c709062094764857916f60b7416341e782e20a8400081b90e5e079c20b81df010216fc11a837283cf01240b8872f0542000421181b91e5e02040f185bf03ce086410b83d90e5e06e479780c708fa0b8419786151dee0d7c6b9823c85c30e4c1de84871046209475f87f9089215e45a889d516f642dc55042c78af22de2024c2a1000205c40248dbd037a104c20e81d90516086412c81c70a8e043488542598d5a1cbc1238a3302e608cc128424789fe08d2024c2a1000205c402481c7048e105c2a384a510ae171c27d845921560a2c0fa42478e5e031c3568423064a162a098cd67026220ea024c2a102e200040ea841703be1cbc0248a3315f605cc0f282470b8e05740078f9504a3105459742478c3a185c1df82bf1ee9079627682191105077e17390f28093012411a837d080e100c1df8461057e0d7407a41d58e5e031c35681b915f616fc2c541b988da0da424188251d92077a000c2b9042a3d7c7ab81531cae383c12a8627000207520b8c1b902e107661f790f283730af415182c706121c942c0837f08463ebc81f8543086a1274281850509ee3c3c257832b065e124c305844082e3172415e86e703b20a8412381b902e236f40de841307de10743288663046609440f2901d0c1e3d920f2c5c903ca035412c81490c120b82128c5bf04a207f212cc46d0dce03540a48259051207a450380850906040c4128b31151e208459141e58b92184c7d7903f05c205942058235146505c612382bd03b20a842e48857087a0a441198f7d0b62071c26c84d30c2611a4211847b0512123406a83770292079458a817104ea0dce5938b31165e0dcc547417182de05c42368d231a560e2c1e54469865e11a486c443d8542124c27683f18a4603d20dcc21503723d7a123c2bd03b20a842e486e71cae08f485586e302223bdc3dd824703fa0b842df860f0c2618241978377082611741f8825908790dde1bb844b810e16bc23683cb01560b264e882c913a50dde07a837708960d8c4128ec908da122c04283cb020602ac4e14247847a3bdc08890ab057a07641508e571c46405c0988f47093216c430985ad082611741f88247087b10f414445b18b920af47f78247207d16b605184690b5a021c2d7cd6308da120c74b882504f209cc1578fd5151916b605180f506ee112c1b188251d92122e74b82af06f111a620b8833065d07662e482bd05420764234849304aa36f407a8f110a4511a6148848b1b4e366442b41d98b920af472b823d215607648498e231ea90d8e241848708d2095c1b189de8b57021408140d58382040c519404f815a0f1473a8e8f1bbe367c75380d5009d0ff61678e871b9a0ff473841f9840607e2275c3bd084511265a1883715fd0e1e22682ff0792203a0b4c1691c990cee38086070e09004e15186e51a6211240098d668183120c4118ec7104a0adc6df8d490362110c060854d09d21a0c1fb84eb10160e1c03b833a85bb2a8416e8b5c8b530c344dd459f82b22c02109c4b5042511ae235882884272c244df81591379082e109820b1611163e228874b1ba915de32581d4829f33ac0a745699d5e3a6c1fe8de082e739540b98d0e87633c041d8899281cf17242e385ef01ce1cba23bc0811e8e0592220c291043203340fa43e1930e20dc4ca4135826a27c20e0c1c11322262a1eecb571bb62d7209ac39b13b902e60c8841908260f841b680b91b1e04d423b803f07f6274423682c9932e0b244e441359b1e11dc09a802d13a2110454e4135826a04e635889d2826b035c163802d0656118c15082b30d62) (ReplayFast.packedGroup 6 0x49601a8221000200ec15980b908ce1ac42418bb7104a03b476482a1132e274c4dd84a11cd9040e3c39062806b039c6cc80870442000405c803b006a02544e8841b083a0ecc5974035806a26ec20d841d07662bf2073c0e71ac60884000803b0172039c23386b10591039e1108001017200ec07380b5089a0cac04389c916b2040c20d83b706122d5a081c9c916ba02a41c740b5800202d401d40e782e202061598bb70d6203b44dd401596ca040c5bb4001802a107c000405990463b1c0c88861161211b40dc816e800304940c8800120e2016423680810906109c2288b0d07fe2dda040c1250322005400090711b320204101805910463b1c75f8861161626ec5868d5901ce2c3c31982bd0b9242ac6d3412588260052040c00100b20054838808108da02b4209819101862eac2288103812a2c32061cb7113a212d45bb40ad953e265c54d845103e1020641180811d8e0054000907100b2104c0c888611612167c5864081800241c402c8131132d016600a841f002a36643308001024e4154855828b043201642d0854b03f1016600a800120aa19848558127024a366411e828b010e0774415873321160f446d3817f204208b40518f511e9210741b88059015a040c7eb89c280c71074056404b85aa121a024c07f161d00963938fae802b005402591031ac600540258025220601240c880630542030c3938faf086a03d4043807f0101030e03f8b0d160623fc4dd8b0f053a0b6203fc2af177501c603889d4809701240c8801505420004025844d1b1e358c5ac8439012a01fa025c001002a080c024819108da0a842418823104a3b1c764886100fe012c21c832b02e600647a4407fa0e2030a024c419009101f65a78491166901c65bd849116850126236800100e20b248388d6308da120c41188251d8e3b240244071802a05ec08c8071089a2d744e482b71fb22d12038c11900fe0464157846d0906208c75f807d1fb201c203ec55316a1018e031802500fa06140a7406380c600040c881c703a9018e20c8062829f03444cb406380fa2a544cb8a9f153a018c31e853301cd01f600a91030002053c0c8807d03a9053e00a91030232066a012c2a1042a0ae40a78e56802b00540128d630542070420c819102c611b40ef8483010e208c41280f51d8e3b24230886106f1058e15e86e7054208540b18e5704aa15da0e0c015004a358c23681c1032207940f4820d041611b441188251d8e3b2443080d703b6079a0f4cd6308da07a4105c2ff090a2d5c1db89c883d311b44118ec710c241c40f3cb0d137612d458441e583222a8415b8d4919b219c47af8a8c83ab2a8466c90711519070620c8014805f0c342bd402588c643c419590ed1c36090420c847d1a61005600a81d5054200040e0821509da0dd200ac015004a0cac0438191005e077c0b8c44d02e22d620efc46d090607664118ec710c220a43b789bb16120f9458041d5802a00940e3c46d00fa061424188251d92208c763804b800241c4025407d83222a7404a8a8d005f0cf403e4015804a14cc0178015038311b416483cb023e3f6405582af041606e61098b0c802b00bc012853308da0cac00a80870002363c0b08483104a1fe40dc8b0913762bfc2b89081160106e66c782af0372273c0dec04f169506e66c782af08da120c41287f9037a013c0dc8b44837b27142b8832883730abc5db80e31d2e01342368483104a1fe40278367014a0c3c20b8b350ae205341aa890d0a8900be012853308da00bc0c28483104620947638ec9009711b4025402f804a14cc00a89971b1e0342012c19b0372066c012846306560ea404380010aba05840c88221005e41c466c80c2804b066c01281b988da358c2418823104a3afc76480d7056e35243388f5f037200ac584881716e106e62988b7681af2dd40158b7a804b066c00082210e66118c1d481610aba0cac66d808701ae00bc8388025089a363c5ab89c916060f3c1b583b7028e4332012c73300fe11b424188250f620adc74b8bb7009a36fc6a484e91fc2038c125868516e2274473485a7014a0092017c46d16ba27545ba8b7900d60edc41288291fae0c3c3d88863014e06cc2f584bf005e1454813418588a2113455240639542358c15b818500c635220cdc001152a41c4226818483132a745508a97056e15920c2ce65153905ee15c87f3000105ce2e4872508ca3d920b8c095160505be1ca8a9682db1724393861a82b32c940ac8b2c82d3273c0ac89c682cb2d5c0ac8b4482bb2a841868a9282632a7c22880d0822311b416440e788da114424188251d9239b4068404980920f2a06ac23f03350346546851f1525030e5818b0f089a144c7204095855e03b41ff8427176d020658089bb01560e847eb407f960216a4587407193aa3f844e8404f874202ac021404b87960b24024cfd9056209cc5818b0d198e2c2a00bc3a1002702ac067400f801e0a3c68d400f801e1ecc701400f82de0b3c70a4001801e004c000832b08c60834068849305160a4410c80170e660ea47e18cdb0cbe06246d38e230092061423b40499b4e422c6eb9035065e025200bcda70b9a172c066807115ee005a022c04b1f6a3fa2007c01300020834022800f1b7a104c20e81d90a920962007c20d0e6a0a8402484170a92077c0dc823902e616fc0f2823504a208cc0074049841a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d2c1588b090d4e3ecc20b832b147a4294596402b823e106420982a91052218c373802b0576075c35385a50bd2179c2ae849f0c6611c40f78fb3041e016c28b8515082e28ca02dc8290ede20943e18aeb169a28fc14c8e7d022605d4117402b90463b1c015805900b62c0c1588b4480b70a64413874d10521dbc41287c310463b1c226864100b6245c58082af04d204b413580fd1c8e03a40528115024e4224195405b90521dbc04c405995c20ac456b402b969a0ac45854023802e208c76388251d92273c01589d30046274400984131392000401e889b135a11ec4e3805d00b226ec0eb86a70b9a3ecc1f48989041a3bd202cc39f0c82113414c846d104e1d3441287c310463b1c3ff82af04d204b409580fd1c8e1b0407480e3016219c433f8061022e16940cb8563066e206a013cd630de619145ab40138322119c013801310521dbc4118ec7000215ec05580f901d6039402c805b15d22dcc206841f0185016e1ed811f08ce12d449f83e501120234277877301be107c39a8d9f083a0f1202cc19108ce009c00988231d8e15ec05580f901ca03ac843827b00b220a40008d6302ca11bc19c805b15d201a60c18b7280b706440b284670af6047c431876f002e118400084b5127e0f94043808d09de1f6c02d8735059a168c1c38ea71dfa0f1418182da80b70aec34c80f504bd004e0c888231d8e218401384671c5a20a43b78017023e01a4195808700b6004c5a5405b8656021c15483e5019e2adc58080a3057a016c0b383d3041a0f3c0a881f680d3009c08f88290ede01a45a580ab0bae0caa034c017004e01a44118ec70322119c716800110521dbc03c807b0656035c04383e5156d035e15e811f104e1d34414876f0656021c0ec83e502ce2d1451b864109f901ee414876f01322b8203cc8290ede02645a6406982d61c8c10480bf018a35aa013c191104a3b243d888231d8e005c00089cf135a00ac430829913a626ec01e82a9004e09f41e9832b079e021c034899f0412064c7dd81af02262622034c29703d9009e4118ec7104a3b244e7802b13a6008c4e8819113920cac043844d104a1f7418280d901b619041c3889b139e209c3a6882f068a271c1cf80b3004e01e427880690fca0dac02a800480f302c40ca833900f101a627884d70fca1d5c6e9805500d215ac67a4027860614541e28fcd0775008e0b5805c802f005c550899702b62a4a00bc001004e008c00b807b026e00042368027002e01ec6b1848280f7008c2ed846d068a208c4128ec71d7e035c71681b100f6411c7bd80a509d205e40be84131d7e3b1c22190470dbe06441fb87ad08a22d3a0becec906a62b820bcc54f0b7a1d7c42d40d7904a3b245778b7b1d423e245ae841f16f1005e0008027004611b400b80d700d6056c5a28137883a04d609b848682170c345a640d780d62d7420e831f1665005e013830b05520004011846d08c2208c41288291d8e3afc3d887c30f5238b400b81b100f6411c7bd80a30ce216945708553169a2adc7468a4b02f228da00bc001004e008c414876f0656021c00b8b508103044c017c26d02f9008e23689d5005e274c22880811102222c3ff84850046271a040c9d308a226b414c83450ab6104c0408190805f00bc03589c9083a270c243839b138d00be18589d110463b1c75f88071376017415c84d10655009e2368135004e035c5b98b7508a200ba06bc46d004e042c09a4027826a009c04ec11f090d009e09a88231d8e027409a846d10463b1c7168ebf004e1ccc33685910aba3f0c000803d076e035c3e081b1208e19c40cd8191082619ac062882910c6208c75f8553169a10a46c48a3683373afc82382b707e636bc28484251581035e41488630bd6142c4118ec71c5a2de45628d89148642c423c4027826a11b401380d703362dcc25b857a8337009c09a846d021712d45bd87c10af5035e013813508da208c4128ec901ae3b1c03d857a804f04d4236841f004e042c5ab8b75089a0c345a5410b883e0edc242844d16ba1f045a2409d96ea01ec5a54027804e052a04cc44707c9009e09a846d10463b1c430802710463b1c0d8807b16021094062402790463b1c4308e2d158a2c3c195809d0132042c013418d8a1642c209ac46d139e27540b1813513a21ccc7e18633031a225c3ff806b1392104c0c88489083a270a0c6cdb7138d04d64ea89cf083e272422684da80c7121c1c981350506018a09ac41d0269061615484388307063417f417f87220a5a0b3ccfb028a0aa42308087079e033c0f680a304b6059c0fe40f5850a03d20bdc2671c8d05ce5758ae5012a2b5a0b8caef15d63f8456b416f9b062bba0b6c2b705662b120b2cb5b02ca2a52011cec71d7e008a040c6df010105a6227818282b3056459840b3816603ac0db411b8b92157c393816d0996046a085c45f0d9a1b246f9810b0df9009e0f682b91c22009a0b1c99702d2274a0a7c56513dd04c657685371daa2a2a093c641042209a411886c301b2143a073cb3315fa0bec59740b581ce3bfa01ac571075611ac23f4001806a000405a841f1ac503065bd8cd91619020602b85730181000601a8221000202e401d832b22061314043841f010211344e4855916ad04965ca8e93173501fe03f8b0281cf3dcc2f54035806a039c000803b024a11446cc808713a6106c1d9841d1661) (ReplayFast.packedGroup 6 0x20a443188250fba0dbc1e380050092007c5938b570ae206ea00fc08f08da120c41287dd0ff2007c01b809d0532190406c8d4d05a60224596409d811e2ba456e857121b901264d689c91386273c3208515062e08941dd400393a2000c5b8808f0ae20c1c01ac3e51699005603180131b1e003c000819100b2120c41287b10f861f747648ed5006a0b24166813116ee2d6c04783ad007e0e1c1438015053203640158ac305ae2cc40448b73217a129c52040358026363c02c8483104a1fe43e187b110463afc763819100c6003c00084630552108c01a807510c2356403e808f007e02640248b5c81330aa4392866d1f8615747ee8ecb0a862ada024caef00922b1432090bd094e290a03ec9bb13aa144402e407593a2218401f8b0b15821444035c10b16f100d6009800f00c6108c1818d8f00b2120c41488630ede20943fc806b00ea27245ab808f075a15c401a83550a1a034c0678031814e00c203ac001001e004c6c78063007a108c181806b00b2120c41287dd0ff206441e4807500fa0a643208305070e036c06c80890a4a0d24405827b0379023635f8873076902261d6808f090620a43b788250f6215c401a81b501a6033c7bc8105014e0eba03ec03f075a2ba40b9836d0ae200d405a818d142501d64e78571088e0ca2035c059090620943fc89d116e2023c2b882ef1699018e009800f000201ec03e89c5082e11b459b806b104e1d3441488631b1e1ac455a80011646095c03a811900c501d659b8b3f15be190459e80750a2a11ec15e86bf085e17a203ecb3f08da2cdc03588290ede208c75f8d8f138a1ac455a82a908c606441c28d5915fe2d0c1958511010e2cf41f28b3480f7281c56f8b3f168211b4266401f803e2cb456e8571075619041ab40798ce23e92038ce951b6a3862036c0050c660cea034c64104d20d42015c6411e61003e0098001001e2a44545844f08da265c1d68485104a3b240158a9f1d42107c54a402b801e004c548844f132e00fc542805f02b9003e009802b001e02142368358801f003c015844f13a611b41d6848510521dbc0478ffd019d016623382fc805f01a45ab400f829600ac227846700b21254223800f13920eb401f84851572208c02f8b5d005e01fa007d101021214a4770855d0e52119c000803d05fe05344118ec710c2113c21086c913862bf4130800f007e054c1a04059883e016202dc3ab040a416202cc01300b600ac227805913922d7403f803f02be2ae4212882280b7017c39182090af9016617f88231d8e218441287f90056111c02d857104ca108402c405b9d8e273c5848b75084a068202cc44f13862bf4599803f084a2aca024c04916cd00ae009846d138a00ac5a08a07096a2cf402c8aff00da167402d406d802600ac5a0800115be2ce40c1841f166d016e038830d00f9016623689c5140e0abc027807c8057004c4e2805915fe00ac6c7805b0196018e5a1830d166900ae1548013005612546d68b43167a157415b885f1669016e0098b39138a363c59b82ff0d62208c55a805f005e2d0a02cc01300b206442098013138a0abc6c7804f166901664308cd91d8e2d0c411802b05fe2cda02ac299022605ea017c4250952054c084401f889e0e94169802f104a11fc216842b003d00be3fc87dd069900ae1548444804b0bfc5c54017889e2eaa009c001002e004c545899708da009454f8451053600ac0c8847b005e104c54a84c9153a0a04068402f805606440098025153e11b40008a8b015a20947648ea108260592015c013004a2a7c0008a8b03062a54206841f153900960098017030a008e1958087132e2a6c1db848710521dbc1f28a928027005c0098023030a00bc209802b1ac6070c23d800108da2d145a783cb15c2121414e87270502009475081fb1602165c062888105560932015c001002e008c017841308f60614015811111020094036402f802e008c0c28013032200bc20e813508ce0fac4e9402f83220bfc0c28d631392070c5a240238026008c209809d08022722011c0130322119c17f802302c600bc18f841d02b100be6b181f116ad008e0098191002e027437682ff00c62722009c0170002208c4128ec71d92004c0c280230056104c2368e2d08f600046b1802f059a0f2c73682b115860324586402f8502009402c8ab91d422b0a015c4130ab5008e0c888231d8e21840008017104a3b2400981850046119c71685db10521ea440988030e0e00ac02d8055083a01e403d840d127e2d3c59880ab04ba0bb415680eb01ca10c419b8339076a19c433e8675022e00bc5618fb3148101ee00088f715c22bb47b48add0156114437a86f305da0cfc15685730ace18d421883b50cfa138c42a85ba80f32bac49b8b77169a2cbc14c84510dea1bcc05582ed067e0ab42b985670c7610c41da84e909be1a3202ac017002606140c8800110463b1c4128ec90046119c71684610056016c6b182cd079639b405980ab0742421c576893f15862d6c07c828704f60e1c23780e501b60cc419c84ef0fb6108c1a28303077a42f402a837b0009016e233841f1d86165c55c8ac309620db2015c861161a01640c1840d1606107c5854023935a274c2ad840d083e2742009c823002e004c011802b1d8e11b42bd82b103ce312420c87348057008c0098017000220a43b788231d8e047c236802b0342)) (q (ReplayFast.packedGroup 6 0x208c7638ce510c226ec57f8b01015615b4124401380ce000401386e710ea429c1fd80e10026113c59f809515fd004e5d58823104a3b1c401886113762bfc0098b0080cf001c5748099000e26b4236807d15be2b94227905910462094401801315c1016e16583b70ea501660438f22804f0264013402b80ea04e2013c00706da000c1fd82d5090e208c763906300b9001e013841f000d009e003802b0132009a01bc9d303062722013c0030442358c03e8059006a2094764855b0a6e208c0c88007010a00dc14d81830982009c28e84f9157100de7638b5b169e019c843403580fa064417f848513920eb459b402b80560d6c001402b88da017c05f87231b1e021424288231d8e01740628d85006e0baa003c00700f200ac15489d100063c8c23683971e6a021c5b88b3f20b220a43b78034805702640154037872e000a015c007045201f40c88bab10462cfc4e88b59169a019c7ec4007800600ac03c8099000e088401b40458c6610cc1aa403780fa064423184c706ce121c41288231006025476380591c5a00dc14682a9008a016c57f844f00250116791808702aa067415e83d309e6026c066815102ae08b201bcab5089e004c55b402b8006026403c800708c6131c03e81911b1e2eac4118803104a00ac01b8b3d00262d2a01bc07d0322025403c822101de363c5d5882310062094022826d00da004c01b8aff146a128c08e406d80b628dc251806c808b363c5d58823100620940228641166e004c5a24045833a0af404a8bab104e1d344118803104a01e4154822109fa1b04338803700b628dc27984a3019a38da01bc01315fe3ecc51a402b9b1e1ac404a8463098e0d9c5d588270e9a20943ee88231026200c7638ab51552068455c8013057619041e48387005613f416b8a0d0656021c01b86710d7e0ed42728045061d00de7088fc50135001e03e819100b2118c44d89c50006025422784c713762eac4e78825104e1f743a6809d1392190401b802b09fa2624046899f03fe001a046c38705ae0f242278bab104e1d3441188131d8e0eac0b482b3033241e407d804d015e13c43f8808d0cea19f40e6409d889e2eac413874d104a1fe441188031d8e118c00184c7139e02544dd82a91e4601744e380871d96133c2ae89890e0a18cc27e40999e6a000a03ec02d000501e60018079013201f2044c19d057a022204cc2a5033a0af40168191030610342338b591e6a3c8c59f84c116e202262e482011b4d01f603c8003005a064420689d115823cd403dc2f5167d01e6001802d032201d45d588251046200c4e98f3516822d3c009c4670156013c009833301ba09ec1fa87ac80eb3cd4503406d9c6e0514099406b87f6000a02dc05b169901a61008eee80c70af481f85c9063a13741018691017a3874031406784f60f5a031cec30abe046c0d2853b0a81016e580825315c101265b884c116ed007e153858d0e4a08ec00f403f8e0e144a018c2910a79008e1528066803f1c942a1401d8352000a00ac2210171004e233825c801f1464779400d9d8e0adc0d880d50fa1001e2c380791f6500164da8d591371000e0028413000a000c23680131522265c1d6844f090a208c4018a97083a265c5488a8f003a2a4a002c00308da004c548844f00022a2c54a8005000e265c1d6803f09622a1454f811902b9001e0028003001e2a5423680131522113c54e800115162a5c1e48069151a001c54f84630552265c01f81890a222a12003c641089e1b747c4834709610016001801315222a54236800115162a6c1d584b100462a7a001c00308260054002844f001a00fc1d68487104a1fe43e187b110463afc04781a7000e000c0008191012a356400f8b4f075a023c024401f875a023c00f81ad0e4a19b42ae8520803f0aa401e845d161e2bbc562801f1486044c03684a6803f080c0a28186802b000c2098003000a00341d683db000e00542438823100610740c88b2d16960076055801c802b0eb4243882910c620943fc808f0ae2116c1aa8fd7061e14340dd8030801b001c002844f000611742368483104620947638ebf1d92123c154832b010e00344e78561012a356403e400d889e11b424188250ff215c400f4007800a113c001845d07b6003c00089d115d611b4248848316ee208c154800716e21584763846d13a212445bb844f00e9001e227846d090620a443188250f620a641d6808f0ae206d40a1805b036617ac1878279062a001c5db40058006003c0098001167e271403d8005001a06441728b43056e3f6459a400d812a2bfc0d68b43010a10ea002c0130002003c03d832b010e27141b38fd701562cd2001c0131b1e003c0008063002a000c08882cd011e0eb40d3848716b620946a682d3082e2cc2001c01507e6018c0098d8f001e0004001846d000a105c24188290ede20943fc88231d8e01ac047800d164e00fc14a8099157228e45ae82031fc2149c581400d875a023c3ee87f9007e02640448641006e353416b82d3121a039c5998243088606c405280a70019022601f817115ba2bbc1b6816f052a0adc6df80a314261694746406b935a27244e18641074a0b4c2238d4c800b11b424188250ff22744047803f013201aa001c001007a00540318013001e000c20b8004809302ac7eb40378c820f3406c905a803f0bbc4e340059b1e11b424188270e9a) (ReplayFast.packedGroup 6 0x744003801d004a23fc57f80c1075a057c0218dff0e8a208c01580a7014a1a243418ec710f62b5c221828b01ca0fdc53986e30fa601fc319854f0141009603582b70aca3364585401d86362c2a006c00300020024100801500d60adc2b2830d033a0ae443d882302be009420f8b90801301ac00a80130ff2336415b8467000600b40008007001a2c241db8fbf090a010c3a28671007e1a2434188ff15fe208c05180a7014a16942d38ec70886039400e8731018213042b68ad70b1e18cc37186d9047a08b42108008803b01ac00e841f00fd00760e68447008a0e1a006c015056e0c3400083671bfe19c47af8ae10002000c00a82b706ce010c051819d057201ac2338485104637f40a886df1bfe3b1c22183f70fa60cc401387450a9e19c47af80e50d061a2405280a700263b243ee8565003a074401a841f005e14dc3b08e110982083c037893f16b600a40e6800d070e08ac1f1403580922cfa013c4630a5e01ca011c19d057213cc08680178402067415c84f300d2054c10e810f0395005600a806b000e013c1d080ab038609ec6778823002e0ccc5a140179006119c3e983f5058500560038b50800b001403580150002000c00b89ad0282013200ac0150002000c00b806b000e26e450090a7028211444e080ed020204b200bc01500d6107c01b4015806a000c0008f35060227144e7844f09b50016002806b006a0adc04c83ed0029001601182a90dca0004003800300d6067479a8027000a208c025834f002e26ba025c9e1209d001600080071d8e3afc56788750009009e0008007137227fc24080951381008e0358023006a088415484630002001c00180991e460a3429a80870c9a012c0868027009b33644dd404b800e1ccc025866d13de27ec4f2855d086d008e03580230442272417f88231d8e0aa42318001000616341ef80ef033a08040e784751fba2b3c091853f00a1008e0038733004601aa025c9cf138a0eac21d40278b1a0f7c0ce82011c6e11d2011cfc304423f744e482ff10463b1c0018001033a008c15c8ace804b057c012401388da21da000c0130002107c013402b85361b7c2368823104a3afc0838ec90e161c2402b86f30d121a0c2a6864309e9000603580030026000479a841f00560b2c17a878f112e012c6ac8b3e80970bd401dc007168500ae15983ed006a00562b289d08003004c0008495002a009e001809907f6267c0158ab515820eb421d40158026000400a802705961e3c44b8495000602641fd859500b9009e00a82f5000e02645a140158026000401a84950132005422789c4802b000c1fd80f30566053a009c013002a00ec013859b061a2ada01dc01505963b1c411800700060fec17f84d4804f001c013836d15aa2b4c0c1806a804f0b2c7638823000e000c1fd82ff16b900560018013002a00ec1fd90a7004e03cc4f889b1030627aa01dc00713f22804001800707f6429c0c189b8802b01f40638035002a009e1b689a5030626aa00ac9c900060a9403e80c719b20adc36f855508da0bfc1e4882510163a5c5db8e3f1b7e1f7476480770a9e013407286890d06156c4e289bb113608dc72b4013813201f40c884630002001c001831b07be05b43198013002a009c56585651581009e05487951d2e19e41144015800e05b44f085651d2e2edc6a48dbf135227944fa88b3009a039434486830b6602bc0254013800e14ac01a86b1005500062368027000200ec00a82b30026016416582f51d8e1e3c411889705fe016c66c8daf00da337c165878f112e3b1c41182ff000e0f72036c001053e001c58b8125205e2e8202dc001000e2e8c66f8bb480b3273c009c0270076016c02c800119be004a02cc015007611b401a8e93112e1ffc17f89c8806b001c4ea40278132004c013802b006a2b343e08ac8806b01f40c8815f10463b1c22181bf056e113c02187451bfe13a434183f70069012e0e68386806b0294053801d089e0adc2b28ac1083e113c236815f10461b7c40583351d8e110c07288250fba0db44778ab9039a0f8c1c380db044608ac006402b800e2b12013c07d000e0b2c17a80a90f121e3c7648897004e1bb422880b7018e13e45d18af312b61e547bd829b003a1a0c34485b30de61bd432182c10241009e165878f112e3b1c41180a905ea11b400380270f8a1e545ce867905fe2e8420f8124804f0b2c3c6876f01520bd40038ba7174607cc1db80030a56033c15380588027001c4ea89cf138a06044cf4007804e000414f80130dce001c15e85c9012216240ce820100d215fc6d382270a0a0fc2003c0270002429c003836d004e00041fd8467009600ac228806d00ba107c01a88231d8e0b2c567406d80561144025800706da009c00083fb0d6202544dd405d80f62742015c00706da009c0008013072e00aa025c00706da009c00083fb08ce004c1848075010a12144118ec709f20172013c04b0006004c10085c91e3e028c0ce8dc10a3a009c1fd8467005a001c03a8aed15d605cc5d58e97104a09cc76484c90dea2b8c2ae83d300cf0a9404d8ee28097000c013800706da000c00389ad00ea0acc0278ae0804f0e5c009c0670002004c3738027057a04ec03683fb161201e4853804a80f3208c763886080db0a7c0d182151c1e3acc094401380ce00041fd8467005a009c37390a710ea004c03a82d5090a))) (q (q (ReplayFast.packedGroup 6 0x75c72d8af11cee372c68c8e7b1d0239cc73784b9008e1042008c0070016080c008402180022a8c5c48ac705e62e0200ec001007a36d42d1872f04c6075c72d8e771cce367473d8e81062239cc27080390696361a005c001000e000c0c884170826001400e8e091cb600840c3818f1e52051c3068601003e000472d80070bb6000c0c8841708260cac16282711e9218cc7198d6500160e047184021800200f400fc5a304c638e200ec001000e000c0c884170826001400e818f0bea007c2d1872f04c6075c72d8e38803f001c008c72500210076000803d1b6a168c39782631c7234347218e5b001e0c4c0eb85fb1ca1003e0008b2a801700047bb8df11c6638bc68183130771001e00380010006064420b8413000a1cd4399803d058a003c005820d0a92006e0008e351bea365c00bc22515cd003e000847b007a003c10482bd05ee062c0a28f291cb609d4595400f830e0b7c0c740058006064420c8004801b00041be80bb149900160018191000a003c00b872f0026003410084130029005e0078005054a000c0c8815508f6140400f82010b920a2409e8f1e801f00040028f35033a0a944e68b3b16d62d2419983990156003c137853516de08042c682b705f211d42d28e3721ea2c1a007c001139a00145a480ab1e6a2cec1cc8b6b15ce000c0c883970786003c000847b08c609c420985930b062d540cf864100c23604066808307aa04fa007c001169202ac59d839908c6003c37c841300020a940aa862b072e2da423d8b6b08c61b94077866b00420e44251821f147600c40eb851703d635fa002cf350009005600083a6800b00140098001157a2b9c5b68b3b16d62d2422b82b3171a421a002cf3500090046000838d1579003e000801a800b000455e838d00021c1c0028b48801b00041fc4003801200045738001002a004469b8001002e2c1c00189cd0022003454c800f169202ac75287890f1e1f0c44b80551476007441b8b6e803b1c9c03140178002000c4e68011001e3b0c5b782b7002e22047638d68802f0004008801d0029003e0008011139a00540078b07002e220400ecea11a01005e0008ec702ee3a92007c001002a003400880031a6e000437689cd09662da454c8b4901563d6c2d28557087e1e7c59d8461074615bc6e7888910c617ac28584e7041a28ec1bd800f092e044c6fc8b2b083a12aa006c001002a004469b800100060054008800d064e2cec5a48333139a02ac22b851d16de0a6c15b84730dba1bcc4408ec71d7e1f4c07f83f70e1100360008003139a0a6c37684b316d2005c0068001160e15447a1401780020a9436e84bd0d3207b45a4809b1e462d5422a8ea1110211bc199800c8023000400a829b16d618fc0088b6f095a11545aa841d16560ad41768b488023007400080150dda007c5b5863f139a000c1f980111532005c51d8d6f0226008c012800116d610745a48b2b05da146c0408065073a0c643eb87aa804b168c700402380022a6409787990cd2008c59d80f7035613aa011c575011e34f200bc5c9057a080c0a282e918fe07d4352850703a5004600185c9054a067429684bb0402005c044821b1b82019c0088da10391007e39a8006802b000400a8b0719b2007a00ac00116da007c00a8003004604240a9869d04c1008e000878b1399007e00a801f0005006e171801a803f00045b6805f16dd005600a8001139a00045b58679011500560008013002a2dbc00e800116da00f400080030552118c2888b6915320a645a4801f16aa3c8c04390e707ca09e43b587b1036a06bc59d8113004628ea00fc00115320a6400182a908c614445b483c9003e2cec0008a990552118c2888023041a28ec6b7900680470cac67d82a9079e07b40bf90b0803f0e8c047857108a60bbc191880104fe1edc0da40158002004c8708003054a067400a8bbf178209bc29a858d0402073c202825308ea048c04b8023163d005600a8001000614b472d820f00022c1c5b58f99169100760008b0704a62daa00ac00116da000c79a8001003e006c296821b054a0af40ce84f316d62da45a480151e460a34043809b019a054471b8eef147607146b7851707ca09c43b686330f0500561f982a5057a0674279852d04360f6407784630a5a086c195809701360d0c38881ec802700044e6400980020f9a001c003000227340198ae68007000c0098001139a0004680800100122af2009c001157a27340548b6b00260e3c5b740138002000c55e89cd00262a6400082b301521b7483182530f121e345838f270f7a0aec13b40138002000c55e89cd1e6a2cec83184571719003679a8b3a8013040c75040038006004c0008b6d139a2af47cd878f112e00240068364802700040018b6d1676273455e8f9b08c61e243c787b1112e0024006866d05c6157454c829920cd003600087291ab22daa004c0011f0a2da2001c00116da00040018b6f000206144e68abd16d2418c3c687bd1692103c79a8a98800f000400d89cc8007000c0008b6d000b000459d89cd157a0e246ad8b690f1a00143b7832d15310016000839716dd000e5a4800180063cd40358005000e113c0048cd915fe000400180050012001c22782a500ea363c791828d012e008c29c4009800e113c01d4007801a000c00080090402176c035801500261f7415b8565061a336436f8467033a) (ReplayFast.packedGroup 3 0x118c154832b007a0b147e1866d06ca024c7ee80f10032014c31580110036007430581e300190076007873f0081006e01182070036340c685800e8023063c10185f30c160a4c1be80208017000400380030322105c209800b004600744348011003d0076000800b0046001c0018191082e104c002801d0b461cbc1318e771a3211ec0128289081235f47374025840e38e200ec00b0046000c0c884170826001401e82c50039008e0008b6b15ce09b451d401d8002003c13a8f29029228ea008c601072209c47ee85468017000400385db00060644209800502c2002c10186090c1e17f4309801d031600442d1872f04c6)) (q (ReplayFast.packedGroup 2 0x3400580070006064420b8413000a118c154832b1f8619b41b2838301263f742f6860300a63dfc00882e903c100467a9809f00250036000800b0006064420b8413001a168c131801105a2000413185a3000a005e7428da3002e01c2008c00f1d2a3ab418a8d32801b002c00380030322105c20980050dca) (q (ReplayFast.packedGroup 1 0xc0c884190002001400181910826001c005800d0022168c131800f05a2005a007c0010826098c2d18417001e3a5469983131d4e184400a40118002) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29573 : (runProg 6 (evenMask 217) (s29573,get4 s29573 0) p29573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h32 h64 h76 h78 h80 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1231,(R Z4903 u72 72),Z1231,Z1231⟩,⟨(R Z2212 u44 44),(R Z6108 u75 75),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2877,(R Z7519 u92 92),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5417,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6504 u92 92),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3009,(R Z7727 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4470 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),(R (R (R Z5655 u32 32) u96 96) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3207⟩,⟨⟨Z1019,Z4716,Z1019,Z1019⟩,⟨Z1984,(R (R Z5763 u103 103) u112 112),Z1984,Z1984⟩,⟨Z2768,Z7149,Z2768,Z2768⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z5353,Z1307,Z1307⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6216 u74 74),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2893,(R (R Z7577 u24 24) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4008 u32 32) u72 72) u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5463 u32 32) u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2510 113),Z6580,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3038,Z7810,Z3038,Z3038⟩⟩,⟨⟨Z920,(R (R Z4528 u32 32) u96 96),Z920,Z920⟩,⟨(R u108 Z1849 108),Z5702,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2651,(R Z6848 u68 68),Z2651,Z2651⟩,Z3263⟩,⟨⟨(R u93 Z1077 93),(R Z4816 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2039,Z5811,Z2039,Z2039⟩,⟨Z2785,(R Z7285 u74 74),Z2785,Z2785⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R Z5371 u32 32) u96 96),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2320 109),(R (R Z6292 u64 64) u75 75),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2962,(R Z7646 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4272 u32 32) u96 96),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5539 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6672 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z960,(R (R Z4546 u32 32) u96 96),Z960,Z960⟩,⟨(R u109 Z1917 109),(R (R Z5723 u32 32) u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2675,(R Z7030 u64 64),Z2675,Z2675⟩,Z3323⟩,⟨⟨Z1133,(R Z4848 u72 72),Z1133,Z1133⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5868 u112 112),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2815,(R (R Z7334 u24 24) u75 75),Z2815,Z2815⟩,Z3543⟩⟩,⟨⟨⟨Z148,Z3827,Z148,Z148⟩,⟨(R (R Z1410 u75 75) u92 92),Z5389,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6440,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z2991,(R Z7688 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R Z483 u12 12),(R Z4340 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1759,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1759,Z1759⟩,⟨(R u49 Z2576 49),(R Z6740 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z989,Z4615,Z989,Z989⟩,⟨Z1957,(R (R Z5739 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2737,Z7099,Z2737,Z2737⟩,Z3373⟩,⟨⟨Z1178,(R Z4869 u72 72),Z1178,Z1178⟩,⟨(R Z2157 u44 44),(R Z6024 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2846,(R (R Z7387 u64 64) u75 75),Z2846,Z2846⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5317,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u108 Z2223 108),Z6148,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2881,Z7540,Z2881,Z2881⟩⟩,⟨⟨Z250,Z3877,Z250,Z250⟩,⟨(R u93 Z1488 93),Z5430,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6524 u92 92),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3016,Z7733,Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4504,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,(R (R Z5659 u32 32) u96 96),Z1822,Z1822⟩,⟨Z2626,(R (R Z6821 u24 24) u68 68),Z2626,Z2626⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z1037 u92 92),(R (R (R Z4788 u32 32) u72 72) u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1994,(R Z5782 u112 112),Z1994,Z1994⟩,⟨Z2773,Z7165,Z2773,Z2773⟩,Z3462⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z1323,(R Z5358 u112 112),Z1323,Z1323⟩,⟨(R u45 Z2299 45),(R (R Z6232 u64 64) u74 74),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2927 113),(R Z7622 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4020 u72 72) u103 103),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5521 u32 32) u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2514 113),Z6596,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3046,(R Z7817 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z926,(R (R (R Z4533 u32 32) u96 96) u112 112),Z926,Z926⟩,⟨Z1856,(R (R Z5711 u32 32) u96 96),Z1856,Z1856⟩,⟨Z2659,(R (R Z6862 u64 64) u68 68),Z2659,Z2659⟩,Z3301⟩,⟨⟨Z1095,(R Z4823 u72 72),Z1095,Z1095⟩,⟨Z2043,(R Z5824 u103 103),Z2043,Z2043⟩,⟨Z2791,(R Z7312 u75 75),Z2791,Z2791⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3801,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1369,Z5375,Z1369,Z1369⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6371,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2973,(R Z7654 u24 24),Z2973,Z2973⟩⟩,⟨⟨Z360,Z4280,Z360,Z360⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6684,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u108 Z3081 108)⟩,⟨⟨Z969,(R (R Z4551 u32 32) u96 96),Z969,Z969⟩,⟨Z1930,(R (R (R (R Z5727 u32 32) u96 96) u103 103) u112 112),Z1930,Z1930⟩,⟨Z2679,(R (R Z7057 u75 75) u92 92),Z2679,Z2679⟩,Z3328⟩,⟨⟨Z1142,(R (R (R Z4852 u32 32) u72 72) u96 96),Z1142,Z1142⟩,⟨(R u45 Z2084 45),(R (R Z5968 u68 68) u75 75),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,(R (R Z7345 u75 75) u92 92),Z2822,Z2822⟩,Z3581⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3840,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1417,(R Z5396 u103 103),Z1417,Z1417⟩,⟨(R u45 Z2384 45),(R Z6456 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z2995,(R (R Z7696 u64 64) u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z529 15),Z4360,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1763,(R (R Z5604 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u49 Z2586 49),(R (R Z6770 u68 68) u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z997,(R (R Z4630 u103 103) u112 112),Z997,Z997⟩,⟨Z1963,(R (R (R Z5743 u32 32) u96 96) u112 112),Z1963,Z1963⟩,⟨Z2746,(R Z7112 u24 24),Z2746,Z2746⟩,Z3392⟩,⟨⟨Z1182,(R Z4875 u72 72),Z1182,Z1182⟩,⟨(R u108 Z2165 108),(R Z6040 u75 75),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7492,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1255 29),Z5340,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2271 108),(R Z6180 u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2885,Z7544,Z2885,Z2885⟩⟩,⟨⟨(R Z268 u14 14),Z3882,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1493 93),(R (R Z5455 u32 32) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2494 49),Z6540,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3026,(R Z7758 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z883,(R (R Z4518 u32 32) u96 96),Z883,Z883⟩,⟨Z1830,Z5666,Z1830,Z1830⟩,⟨Z2642,(R (R Z6829 u68 68) u92 92),Z2642,Z2642⟩,Z3243⟩,⟨⟨Z1042,(R (R Z4794 u72 72) u112 112),Z1042,Z1042⟩,⟨Z2002,(R Z5793 u103 103),Z2002,Z2002⟩,⟨Z2777,(R Z7171 u64 64),Z2777,Z2777⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1330,Z5362,Z1330,Z1330⟩,⟨(R u45 Z2306 45),(R Z6256 u75 75),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2942,(R (R Z7634 u24 24) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u15 Z315 15),(R Z4036 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u29 Z1566 29),Z5531,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z6616,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3050,Z7844,Z3050,Z3050⟩⟩,⟨⟨Z932,(R (R Z4538 u32 32) u96 96),Z932,Z932⟩,⟨Z1871,(R (R Z5715 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2663,(R (R Z6877 u64 64) u68 68),Z2663,Z2663⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R Z1117 u24 24),(R (R Z4830 u72 72) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2047,(R Z5845 u112 112),Z2047,Z2047⟩,⟨Z2801,(R Z7323 u75 75),Z2801,Z2801⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1380,Z5379,Z1380,Z1380⟩,⟨(R u45 Z2332 45),(R Z6404 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2982,(R Z7664 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4294 u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R Z6700 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3089⟩,⟨⟨Z979,Z4584,Z979,Z979⟩,⟨Z1943,(R (R (R Z5731 u32 32) u96 96) u103 103),Z1943,Z1943⟩,⟨Z2705,(R Z7062 u75 75),Z2705,Z2705⟩,Z3339⟩,⟨⟨Z1148,(R (R (R Z4856 u32 32) u72 72) u96 96),Z1148,Z1148⟩,⟨(R u109 Z2115 109),(R (R Z5988 u68 68) u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2835,(R Z7362 u75 75),Z2835,Z2835⟩,Z3589⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3854,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R Z1438 u12 12) u32 32),(R Z5403 u112 112),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u45 Z2394 45),(R Z6476 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z2999,(R (R Z7704 u64 64) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4378 u32 32) u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1788,Z5611,Z1788,Z1788⟩,⟨(R u49 Z2590 49),(R Z6798 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1004,(R Z4644 u103 103),Z1004,Z1004⟩,⟨Z1969,(R (R Z5747 u32 32) u96 96),Z1969,Z1969⟩,⟨Z2750,(R Z7126 u92 92),Z2750,Z2750⟩,Z3399⟩,⟨⟨Z1193,(R (R Z4881 u72 72) u103 103),Z1193,Z1193⟩,⟨(R Z2187 u74 74),Z6064,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2869,(R (R Z7501 u24 24) u92 92),Z2869,Z2869⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),Z5345,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6196 u74 74),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2889,(R Z7565 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z282 78),(R Z3992 u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1505 29),(R (R (R Z5459 u32 32) u96 96) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6560,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3032,(R Z7775 u64 64),Z3032,Z3032⟩⟩,⟨⟨Z904,(R (R (R Z4522 u32 32) u96 96) u103 103),Z904,Z904⟩,⟨(R Z1843 u44 44),Z5694,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2647,(R (R Z6836 u68 68) u92 92),Z2647,Z2647⟩,Z3258⟩,⟨⟨(R u29 Z1057 29),(R Z4804 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2034,Z5800,Z2034,Z2034⟩,⟨Z2781,(R (R (R Z7237 u24 24) u64 64) u74 74),Z2781,Z2781⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1355 u92 92),(R (R Z5366 u32 32) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6276 u75 75),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2952,(R (R Z7640 u24 24) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4048 u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1590 93),(R (R Z5535 u32 32) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6656,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3056,(R Z7852 u64 64),Z3056,Z3056⟩⟩,⟨⟨Z941,(R (R Z4542 u32 32) u96 96),Z941,Z941⟩,⟨(R u45 Z1886 45),(R (R Z5719 u32 32) u96 96),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2671,(R Z6984 u92 92),Z2671,Z2671⟩,Z3318⟩,⟨⟨Z1122,(R Z4837 u72 72),Z1122,Z1122⟩,⟨Z2051,(R Z5863 u112 112),Z2051,Z2051⟩,⟨Z2808,(R Z7328 u75 75),Z2808,Z2808⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1404,Z5384,Z1404,Z1404⟩,⟨(R u109 Z2360 109),Z6420,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2987,(R (R Z7681 u24 24) u64 64),Z2987,Z2987⟩⟩,⟨⟨Z469,Z4311,Z469,Z469⟩,⟨Z1734,Z5592,Z1734,Z1734⟩,⟨(R u113 Z2556 113),(R (R Z6732 u68 68) u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3100 u92 92)⟩,⟨⟨Z984,(R Z4603 u112 112),Z984,Z984⟩,⟨Z1950,(R (R Z5735 u32 32) u96 96),Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R Z7084 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3355⟩,⟨⟨(R Z1172 u24 24),(R (R Z4860 u72 72) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2133,(R Z6008 u68 68),Z2133,Z2133⟩,⟨(R Z2839 u103 103),(R Z7367 u75 75),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3620⟩⟩,⟨⟨⟨(R Z218 u13 13),Z3861,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u29 Z1474 29),(R Z5411 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6492 u24 24) u64 64),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3005,(R (R Z7722 u64 64) u92 92),Z3005,Z3005⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z4426 u32 32) u96 96),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R Z1812 u103 103),(R Z5644 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6806 u24 24) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3195⟩,⟨⟨(R Z1011 u24 24),Z4680,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1974,(R (R Z5751 u32 32) u96 96),Z1974,Z1974⟩,⟨Z2757,Z7139,Z2757,Z2757⟩,Z3418⟩,⟨⟨Z1198,(R Z4888 u72 72),Z1198,Z1198⟩,⟨Z2207,Z6084,Z2207,Z2207⟩,⟨Z2873,(R Z7509 u24 24),Z2873,Z2873⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1234,Z5314,Z1234,Z1234⟩,⟨(R u108 Z2217 108),Z6120,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2878,(R (R Z7521 u64 64) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1484 93),Z5419,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6512 u92 92),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3011,(R (R Z7729 u64 64) u92 92),Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4472 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,(R (R Z5656 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R (R (R Z6818 u24 24) u68 68) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3208⟩,⟨⟨Z1022,Z4724,Z1022,Z1022⟩,⟨Z1987,(R Z5764 u103 103),Z1987,Z1987⟩,⟨Z2769,Z7150,Z2769,Z2769⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1317,(R Z5355 u103 103),Z1317,Z1317⟩,⟨(R (R u108 Z2289 108) u112 112),(R Z6220 u74 74),(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨(R u49 Z2895 49),(R Z7582 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,(R Z4015 u72 72),Z300,Z300⟩,⟨(R u93 Z1533 93),(R Z5468 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6584,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3042,(R Z7811 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z922,(R (R Z4529 u32 32) u96 96),Z922,Z922⟩,⟨Z1850,(R (R Z5708 u32 32) u96 96),Z1850,Z1850⟩,⟨Z2652,(R Z6850 u68 68),Z2652,Z2652⟩,Z3291⟩,⟨⟨(R u93 Z1082 93),(R Z4817 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2040,Z5813,Z2040,Z2040⟩,⟨Z2786,(R (R Z7291 u64 64) u74 74),Z2786,Z2786⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,⟨Z1360,(R (R Z5372 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u109 Z2322 109),Z6352,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2964,(R Z7649 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4273,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5540 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6676,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨Z962,(R (R Z4547 u32 32) u96 96),Z962,Z962⟩,⟨(R Z1920 u103 103),(R (R Z5724 u32 32) u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2676,(R Z7035 u64 64),Z2676,Z2676⟩,Z3325⟩,⟨⟨Z1134,(R (R (R Z4849 u32 32) u72 72) u96 96),Z1134,Z1134⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z5956 u68 68),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2817,(R (R Z7335 u24 24) u75 75),Z2817,Z2817⟩,Z3564⟩⟩,⟨⟨⟨Z153,Z3829,Z153,Z153⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5391 u103 103),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6444,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z2992,(R Z7689 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z524 15),(R Z4350 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1760,(R (R Z5601 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u49 Z2577 49),(R Z6742 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z991,Z4616,Z991,Z991⟩,⟨Z1960,(R (R Z5740 u32 32) u96 96),Z1960,Z1960⟩,⟨Z2738,(R Z7106 u64 64),Z2738,Z2738⟩,Z3375⟩,⟨⟨Z1179,(R Z4872 u72 72),Z1179,Z1179⟩,⟨(R Z2158 u44 44),(R (R Z6028 u64 64) u68 68),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2852,(R Z7390 u75 75),Z2852,Z2852⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1252 u72 72) u96 96),Z5318,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z2232,Z6152,Z2232,Z2232⟩,⟨Z2882,Z7541,Z2882,Z2882⟩⟩,⟨⟨Z251,Z3878,Z251,Z251⟩,⟨(R u93 Z1489 93),(R (R Z5432 u32 32) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R Z6528 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3018,(R Z7740 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4512,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,(R (R Z5660 u32 32) u96 96),Z1824,Z1824⟩,⟨Z2628,(R (R Z6823 u24 24) u68 68),Z2628,Z2628⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4789 u72 72),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1996,(R Z5789 u103 103),Z1996,Z1996⟩,⟨Z2774,(R Z7166 u64 64),Z2774,Z2774⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1326,Z5359,Z1326,Z1326⟩,⟨(R u45 Z2302 45),(R Z6244 u75 75),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u113 Z2928 113),Z7625,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4028 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1553,(R Z5524 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2515 113),(R Z6600 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3047,Z7835,Z3047,Z3047⟩⟩,⟨⟨Z927,(R (R (R Z4534 u32 32) u96 96) u112 112),Z927,Z927⟩,⟨(R u108 Z1858 108),(R (R (R Z5712 u32 32) u96 96) u112 112),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2660,(R Z6870 u68 68),Z2660,Z2660⟩,(R Z3311 u112 112)⟩,⟨⟨Z1101,(R Z4824 u72 72),Z1101,Z1101⟩,⟨Z2044,(R (R Z5828 u103 103) u112 112),Z2044,Z2044⟩,⟨Z2795,(R (R Z7320 u24 24) u75 75),Z2795,Z2795⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3803,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1370,Z5376,Z1370,Z1370⟩,⟨Z2329,Z6380,Z2329,Z2329⟩,⟨Z2976,(R (R Z7659 u24 24) u64 64),Z2976,Z2976⟩⟩,⟨⟨Z366,(R Z4282 u103 103),Z366,Z366⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5552,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6688 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3083⟩,⟨⟨Z970,(R (R Z4552 u32 32) u96 96),Z970,Z970⟩,⟨Z1936,(R (R (R Z5728 u32 32) u96 96) u103 103),Z1936,Z1936⟩,⟨Z2680,(R Z7058 u75 75),Z2680,Z2680⟩,Z3331⟩,⟨⟨Z1143,(R (R (R Z4853 u32 32) u72 72) u96 96),Z1143,Z1143⟩,⟨(R u45 Z2089 45),(R Z5976 u68 68),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2828,(R (R Z7350 u75 75) u92 92),Z2828,Z2828⟩,Z3582⟩⟩,⟨⟨⟨Z164,Z3842,Z164,Z164⟩,⟨Z1422,Z5399,Z1422,Z1422⟩,⟨(R u45 Z2385 45),(R Z6460 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2996,(R Z7697 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u15 Z530 15),Z4363,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1765,(R (R Z5605 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z6793 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z998,(R (R Z4631 u103 103) u112 112),Z998,Z998⟩,⟨Z1966,(R (R (R Z5744 u32 32) u96 96) u112 112),Z1966,Z1966⟩,⟨Z2747,(R (R Z7117 u24 24) u64 64),Z2747,Z2747⟩,Z3393⟩,⟨⟨Z1184,(R (R Z4876 u72 72) u103 103),Z1184,Z1184⟩,⟨(R u108 Z2173 108),Z6052,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7493,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1267 29),(R (R Z5341 u32 32) u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6184 u74 74),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2886,(R Z7545 u64 64),Z2886,Z2886⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨(R u93 Z1495 93),(R (R (R Z5456 u32 32) u96 96) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2500 49),Z6548,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3029,Z7761,Z3029,Z3029⟩⟩,⟨⟨Z894,(R (R Z4519 u32 32) u96 96),Z894,Z894⟩,⟨Z1831,Z5668,Z1831,Z1831⟩,⟨Z2644,(R (R Z6830 u68 68) u92 92),Z2644,Z2644⟩,Z3244⟩,⟨⟨(R u29 Z1044 29),(R Z4795 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2030,(R Z5795 u103 103),Z2030,Z2030⟩,⟨Z2778,(R Z7172 u64 64),Z2778,Z2778⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1342,(R (R Z5363 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6260 u75 75),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2946,(R (R Z7635 u24 24) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z318 15),(R Z4037 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5532 u32 32) u96 96),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2519 113),Z6620,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3051,Z7846,Z3051,Z3051⟩⟩,⟨⟨Z933,(R (R Z4539 u32 32) u96 96),Z933,Z933⟩,⟨(R u45 Z1873 45),(R (R Z5716 u32 32) u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2664,(R (R Z6882 u64 64) u68 68),Z2664,Z2664⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R Z1118 u24 24),(R Z4831 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2048,Z5848,Z2048,Z2048⟩,⟨Z2802,(R Z7324 u75 75),Z2802,Z2802⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1383,Z5380,Z1383,Z1383⟩,⟨(R u45 Z2334 45),(R Z6408 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2983,(R (R Z7666 u24 24) u64 64),Z2983,Z2983⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4297,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1723,Z5571,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6704,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u108 Z3090 108)⟩,⟨⟨Z980,Z4588,Z980,Z980⟩,⟨Z1946,(R (R Z5732 u32 32) u96 96),Z1946,Z1946⟩,⟨(R u113 Z2708 113),(R Z7064 u75 75),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3341⟩,⟨⟨Z1167,(R (R (R Z4857 u32 32) u72 72) u96 96),Z1167,Z1167⟩,⟨(R u109 Z2116 109),(R Z5992 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2836 u103 103),(R Z7364 u75 75),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3591⟩⟩,⟨⟨⟨Z194,Z3855,Z194,Z194⟩,⟨(R u29 Z1468 29),Z5405,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6480 u24 24),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3000,(R Z7709 u92 92),Z3000,Z3000⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4380 u32 32) u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1789,Z5621,Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z6800 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1005,(R Z4648 u103 103),Z1005,Z1005⟩,⟨Z1971,(R (R Z5748 u32 32) u96 96),Z1971,Z1971⟩,⟨Z2752,(R (R Z7127 u64 64) u92 92),Z2752,Z2752⟩,Z3412⟩,⟨⟨Z1195,(R (R Z4882 u72 72) u103 103),Z1195,Z1195⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨Z2870,(R Z7504 u24 24),Z2870,Z2870⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1292 93),(R Z5347 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2282 108),(R Z6200 u74 74),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2890,(R (R Z7567 u24 24) u92 92),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z4005 u32 32) u72 72) u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1507 29),(R (R Z5460 u32 32) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z6564,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3033,(R Z7786 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z906,(R (R (R Z4523 u32 32) u96 96) u103 103),Z906,Z906⟩,⟨Z1845,Z5696,Z1845,Z1845⟩,⟨Z2648,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2648,Z2648⟩,Z3259⟩,⟨⟨Z1065,(R Z4809 u72 72),Z1065,Z1065⟩,⟨Z2035,Z5801,Z2035,Z2035⟩,⟨Z2782,(R (R Z7240 u74 74) u92 92),Z2782,Z2782⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R (R Z5368 u32 32) u96 96) u112 112),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2316 109),(R Z6280 u75 75),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2953,(R (R Z7641 u24 24) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4253,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1592 93),(R (R Z5536 u32 32) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),Z6660,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3061⟩,⟨⟨Z945,(R (R Z4543 u32 32) u96 96),Z945,Z945⟩,⟨Z1894,(R (R (R Z5720 u32 32) u96 96) u112 112),Z1894,Z1894⟩,⟨Z2672,(R Z7015 u64 64),Z2672,Z2672⟩,Z3319⟩,⟨⟨Z1125,(R (R (R Z4838 u32 32) u72 72) u96 96),Z1125,Z1125⟩,⟨Z2053,(R Z5865 u112 112),Z2053,Z2053⟩,⟨Z2809,(R Z7329 u75 75),Z2809,Z2809⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5386,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2361 109),Z6428,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2988,(R (R Z7684 u24 24) u64 64),Z2988,Z2988⟩⟩,⟨⟨Z479,(R (R Z4326 u32 32) u96 96),Z479,Z479⟩,⟨Z1735,Z5595,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R Z6734 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3105⟩,⟨⟨Z985,Z4605,Z985,Z985⟩,⟨Z1951,(R (R Z5736 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2731,Z7087,Z2731,Z2731⟩,Z3357⟩,⟨⟨(R Z1173 u24 24),(R Z4864 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2136,(R Z6012 u68 68),Z2136,Z2136⟩,⟨Z2840,(R Z7368 u75 75),Z2840,Z2840⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1476 29),Z5412,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2420 109),(R Z6496 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3006,(R Z7724 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4428 u32 32) u96 96),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R Z1813 u103 103),(R Z5645 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6807 u68 68) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3197⟩,⟨⟨(R Z1012 u24 24),(R Z4703 u112 112),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1975,(R (R Z5752 u32 32) u96 96),Z1975,Z1975⟩,⟨Z2762,Z7142,Z2762,Z2762⟩,Z3420⟩,⟨⟨Z1199,(R Z4898 u72 72),Z1199,Z1199⟩,⟨Z2208,Z6088,Z2208,Z2208⟩,⟨Z2874,(R (R Z7511 u24 24) u64 64),Z2874,Z2874⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1240,Z5315,Z1240,Z1240⟩,⟨(R u108 Z2218 108),(R Z6124 u24 24),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2879,Z7523,Z2879,Z2879⟩⟩,⟨⟨(R Z244 u77 77),Z3875,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1485 93),(R (R Z5420 u32 32) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6516 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3012,(R (R Z7731 u64 64) u92 92),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4476,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1819,(R (R Z5657 u32 32) u96 96),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R Z6819 u24 24) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3209⟩,⟨⟨Z1028,(R Z4785 u72 72),Z1028,Z1028⟩,⟨Z1989,(R Z5779 u112 112),Z1989,Z1989⟩,⟨Z2771,(R Z7151 u64 64),Z2771,Z2771⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1321,Z5356,Z1321,Z1321⟩,⟨(R u45 Z2297 45),(R Z6224 u74 74),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2916,(R (R Z7587 u64 64) u92 92),Z2916,Z2916⟩⟩,⟨⟨(R u15 Z302 15),(R Z4016 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5492,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2512 113),Z6588,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3043,(R Z7814 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z923,(R (R Z4531 u32 32) u96 96),Z923,Z923⟩,⟨(R u108 Z1852 108),(R (R (R Z5709 u32 32) u96 96) u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2653,(R (R Z6855 u64 64) u68 68),Z2653,Z2653⟩,Z3292⟩,⟨⟨(R u93 Z1083 93),(R Z4819 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2041,Z5815,Z2041,Z2041⟩,⟨Z2787,(R (R Z7308 u24 24) u75 75),Z2787,Z2787⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1363,Z5373,Z1363,Z1363⟩,⟨(R u109 Z2323 109),(R Z6356 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2965,(R (R Z7651 u24 24) u64 64),Z2965,Z2965⟩⟩,⟨⟨Z354,Z4276,Z354,Z354⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5541 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3079⟩,⟨⟨Z967,(R (R Z4548 u32 32) u96 96),Z967,Z967⟩,⟨Z1924,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1924,Z1924⟩,⟨Z2677,(R Z7054 u75 75),Z2677,Z2677⟩,Z3326⟩,⟨⟨Z1137,(R (R (R Z4850 u32 32) u72 72) u96 96),Z1137,Z1137⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5960 u68 68),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2818,(R (R (R Z7342 u24 24) u64 64) u75 75),Z2818,Z2818⟩,Z3575⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨(R Z1412 u75 75),(R Z5393 u103 103),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2382,(R Z6448 u64 64),Z2382,Z2382⟩,⟨Z2993,(R Z7691 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u15 Z525 15),(R Z4351 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1761,(R (R Z5602 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R (R Z6747 u64 64) u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z992,Z4620,Z992,Z992⟩,⟨Z1961,(R (R Z5741 u32 32) u96 96),Z1961,Z1961⟩,⟨Z2742,(R (R Z7107 u24 24) u92 92),Z2742,Z2742⟩,Z3382⟩,⟨⟨Z1180,(R Z4873 u72 72),Z1180,Z1180⟩,⟨(R Z2159 u44 44),Z6032,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2863 u24 24),(R Z7489 u24 24),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z5329 u32 32) u96 96),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R Z2241 u75 75),(R Z6168 u64 64),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2883,Z7542,Z2883,Z2883⟩⟩,⟨⟨Z259,Z3880,Z259,Z259⟩,⟨(R u93 Z1490 93),(R (R Z5443 u32 32) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3021,Z7742,Z3021,Z3021⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4513 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,(R (R Z5661 u32 32) u96 96),Z1825,Z1825⟩,⟨Z2639,(R (R Z6826 u24 24) u68 68),Z2639,Z2639⟩,Z3237⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R Z4790 u72 72),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1999,(R (R Z5791 u103 103) u112 112),Z1999,Z1999⟩,⟨Z2775,Z7167,Z2775,Z2775⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1327,Z5360,Z1327,Z1327⟩,⟨(R u45 Z2303 45),(R (R Z6248 u24 24) u75 75),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u113 Z2933 113),(R Z7631 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z310,(R (R Z4030 u72 72) u112 112),Z310,Z310⟩,⟨(R u29 Z1564 29),Z5526,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z6608,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3048,(R Z7841 u64 64),Z3048,Z3048⟩⟩,⟨⟨Z930,(R (R (R Z4535 u32 32) u96 96) u112 112),Z930,Z930⟩,⟨(R u108 Z1861 108),(R (R Z5713 u32 32) u96 96),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2661,(R (R Z6873 u64 64) u68 68),Z2661,Z2661⟩,(R Z3312 u96 96)⟩,⟨⟨Z1114,(R (R (R Z4827 u32 32) u72 72) u96 96),Z1114,Z1114⟩,⟨Z2045,(R (R Z5829 u103 103) u112 112),Z2045,Z2045⟩,⟨Z2796,(R (R Z7321 u75 75) u92 92),Z2796,Z2796⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1374,(R Z5377 u112 112),Z1374,Z1374⟩,⟨(R u45 Z2330 45),Z6392,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2978,(R Z7661 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4284 u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5555,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6692,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u108 Z3084 108)⟩,⟨⟨Z971,Z4568,Z971,Z971⟩,⟨Z1937,(R (R (R Z5729 u32 32) u96 96) u103 103),Z1937,Z1937⟩,⟨(R u49 Z2682 49),(R Z7059 u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3333⟩,⟨⟨Z1145,(R (R (R (R Z4854 u32 32) u72 72) u96 96) u112 112),Z1145,Z1145⟩,⟨(R u45 Z2090 45),(R Z5980 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2831,(R (R (R Z7352 u64 64) u75 75) u92 92),Z2831,Z2831⟩,Z3585⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3845,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1428,Z5400,Z1428,Z1428⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6464 u24 24),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z2997,(R Z7699 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z531 15),Z4364,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1770,(R (R Z5606 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R (R Z6794 u24 24) u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3158⟩,⟨⟨Z999,(R Z4636 u103 103),Z999,Z999⟩,⟨Z1967,(R (R (R Z5745 u32 32) u96 96) u112 112),Z1967,Z1967⟩,⟨Z2748,(R Z7120 u92 92),Z2748,Z2748⟩,Z3394⟩,⟨⟨Z1186,(R (R Z4879 u72 72) u103 103),Z1186,Z1186⟩,⟨(R u108 Z2174 108),(R Z6056 u24 24),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2867,Z7495,Z2867,Z2867⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1281 93),Z5342,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2276 108),(R (R Z6188 u24 24) u74 74),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2887,(R Z7556 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R Z272 u14 14),Z3884,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u93 Z1497 93),(R (R Z5457 u32 32) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2502 49),Z6552,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3030,(R Z7767 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z900,(R (R Z4520 u32 32) u96 96),Z900,Z900⟩,⟨Z1834,Z5669,Z1834,Z1834⟩,⟨Z2645,(R (R Z6831 u68 68) u92 92),Z2645,Z2645⟩,Z3245⟩,⟨⟨(R u29 Z1050 29),(R Z4798 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2032,Z5798,Z2032,Z2032⟩,⟨Z2779,(R Z7207 u74 74),Z2779,Z2779⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1351,(R (R Z5364 u32 32) u96 96),Z1351,Z1351⟩,⟨(R u109 Z2313 109),(R Z6264 u75 75),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2947,(R (R Z7637 u24 24) u92 92),Z2947,Z2947⟩⟩,⟨⟨(R u15 Z320 15),(R Z4043 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u29 Z1568 29),(R (R Z5533 u32 32) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),Z6624,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3052,(R Z7848 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z934,(R (R Z4540 u32 32) u96 96),Z934,Z934⟩,⟨(R u45 Z1879 45),(R (R (R Z5717 u32 32) u96 96) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2667,Z6951,Z2667,Z2667⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R Z1119 u24 24),(R Z4835 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2049,Z5849,Z2049,Z2049⟩,⟨Z2803,(R Z7326 u75 75),Z2803,Z2803⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1386,Z5381,Z1386,Z1386⟩,⟨(R u45 Z2335 45),Z6412,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2984,(R (R Z7677 u24 24) u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z408 1),Z4300,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1729,Z5586,Z1729,Z1729⟩,⟨(R u113 Z2554 113),(R Z6708 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u108 Z3092 108)⟩,⟨⟨Z982,(R Z4592 u103 103),Z982,Z982⟩,⟨Z1947,(R (R (R Z5733 u32 32) u96 96) u112 112),Z1947,Z1947⟩,⟨(R u113 Z2713 113),(R (R Z7067 u64 64) u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3351⟩,⟨⟨(R Z1169 u24 24),(R (R (R Z4858 u32 32) u72 72) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2121 109),(R Z5996 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2837 u103 103),(R Z7365 u75 75),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3857,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1470 29),(R Z5408 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2396 45),(R Z6484 u24 24),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3002,(R (R Z7711 u64 64) u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R Z4402 u112 112),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1791,(R (R Z5627 u103 103) u112 112),Z1791,Z1791⟩,⟨(R u113 Z2602 113),(R Z6801 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1009,(R Z4655 u112 112),Z1009,Z1009⟩,⟨Z1972,(R (R Z5749 u32 32) u96 96),Z1972,Z1972⟩,⟨Z2754,Z7129,Z2754,Z2754⟩,Z3413⟩,⟨⟨Z1196,(R Z4886 u72 72),Z1196,Z1196⟩,⟨Z2204,Z6072,Z2204,Z2204⟩,⟨Z2871,(R Z7506 u24 24),Z2871,Z2871⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1293 93),Z5350,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6204 u74 74),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2891,(R Z7570 u24 24),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1509 29),(R (R Z5461 u32 32) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R Z6568 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3034,Z7789,Z3034,Z3034⟩⟩,⟨⟨Z907,(R (R (R Z4524 u32 32) u96 96) u103 103),Z907,Z907⟩,⟨(R u108 Z1846 108),Z5697,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2649,(R Z6840 u68 68),Z2649,Z2649⟩,Z3260⟩,⟨⟨(R u93 Z1070 93),(R Z4811 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2037,Z5803,Z2037,Z2037⟩,⟨Z2783,(R (R Z7245 u74 74) u92 92),Z2783,Z2783⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z5369 u32 32) u96 96),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2318 109),(R Z6284 u75 75),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2958,(R (R (R Z7642 u24 24) u64 64) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4266,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1594 93),(R (R (R Z5537 u32 32) u96 96) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),Z6664,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3067⟩,⟨⟨Z957,(R (R Z4544 u32 32) u96 96),Z957,Z957⟩,⟨(R u109 Z1905 109),(R (R Z5721 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2673,Z7028,Z2673,Z2673⟩,Z3320⟩,⟨⟨Z1127,(R (R Z4841 u72 72) u103 103),Z1127,Z1127⟩,⟨Z2068,(R Z5866 u112 112),Z2068,Z2068⟩,⟨Z2810,(R Z7330 u75 75),Z2810,Z2810⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3825,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1408 u92 92),Z5387,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6432,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z2989,(R (R Z7686 u24 24) u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4328 u32 32) u96 96),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1736,(R (R Z5598 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R (R Z6736 u24 24) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z986,Z4606,Z986,Z986⟩,⟨Z1954,(R (R Z5737 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2734,Z7089,Z2734,Z2734⟩,Z3359⟩,⟨⟨Z1175,(R Z4866 u72 72),Z1175,Z1175⟩,⟨Z2145,(R Z6016 u68 68),Z2145,Z2145⟩,⟨Z2841,(R (R Z7369 u64 64) u75 75),Z2841,Z2841⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1477 29),Z5413,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z6500 u92 92),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3007,(R Z7725 u92 92),Z3007,Z3007⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4451 u112 112),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R Z1814 u103 103),(R (R Z5653 u32 32) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6809 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3205⟩,⟨⟨(R Z1015 u24 24),(R Z4706 u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1976,(R Z5753 u103 103),Z1976,Z1976⟩,⟨Z2763,(R Z7144 u64 64),Z2763,Z2763⟩,Z3422⟩,⟨⟨Z1200,(R Z4899 u72 72),Z1200,Z1200⟩,⟨Z2209,Z6092,Z2209,Z2209⟩,⟨Z2875,(R Z7514 u92 92),Z2875,Z2875⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3688,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R Z5316 u32 32) u96 96),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u108 Z2220 108),Z6132,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2880,Z7531,Z2880,Z2880⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨(R u93 Z1486 93),Z5429,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6520 u92 92),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3015,(R (R Z7732 u64 64) u92 92),Z3015,Z3015⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4492,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,(R (R (R Z5658 u32 32) u96 96) u112 112),Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R Z6820 u24 24) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3211⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R Z4787 u72 72),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1993,(R Z5780 u112 112),Z1993,Z1993⟩,⟨Z2772,(R Z7162 u64 64),Z2772,Z2772⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1322,Z5357,Z1322,Z1322⟩,⟨(R u45 Z2298 45),(R Z6228 u74 74),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u113 Z2921 113),(R Z7611 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4019 u72 72) u103 103),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u93 Z1535 93),(R (R Z5510 u32 32) u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),Z6592,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3044,(R Z7816 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z924,(R (R Z4532 u32 32) u96 96),Z924,Z924⟩,⟨(R u108 Z1855 108),(R (R Z5710 u32 32) u96 96),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2654,(R Z6857 u68 68),Z2654,Z2654⟩,Z3295⟩,⟨⟨(R u93 Z1088 93),(R Z4822 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2042,Z5816,Z2042,Z2042⟩,⟨Z2789,(R Z7311 u75 75),Z2789,Z2789⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1368,(R Z5374 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2325 109),(R Z6360 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2970,(R Z7652 u24 24),Z2970,Z2970⟩⟩,⟨⟨Z357,Z4277,Z357,Z357⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5546 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z6683,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3080⟩,⟨⟨Z968,(R (R Z4550 u32 32) u96 96),Z968,Z968⟩,⟨Z1925,(R (R (R Z5726 u32 32) u96 96) u103 103),Z1925,Z1925⟩,⟨Z2678,(R Z7055 u75 75),Z2678,Z2678⟩,Z3327⟩,⟨⟨Z1140,(R (R (R (R Z4851 u32 32) u72 72) u96 96) u103 103),Z1140,Z1140⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z5964 u68 68) u74 74),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2820,(R (R Z7344 u75 75) u92 92),Z2820,Z2820⟩,Z3579⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3837,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1415,(R Z5394 u103 103),Z1415,Z1415⟩,⟨(R u45 Z2383 45),(R (R Z6452 u24 24) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2994,(R Z7694 u92 92),Z2994,Z2994⟩⟩,⟨⟨Z528,Z4356,Z528,Z528⟩,⟨Z1762,(R (R (R Z5603 u32 32) u96 96) u112 112),Z1762,Z1762⟩,⟨(R u49 Z2579 49),(R (R Z6766 u68 68) u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z993,(R Z4628 u103 103),Z993,Z993⟩,⟨Z1962,(R (R Z5742 u32 32) u96 96),Z1962,Z1962⟩,⟨Z2743,(R Z7110 u24 24),Z2743,Z2743⟩,Z3385⟩,⟨⟨Z1181,(R Z4874 u72 72),Z1181,Z1181⟩,⟨(R Z2162 u44 44),(R Z6036 u74 74),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7490 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1254,Z5330,Z1254,Z1254⟩,⟨(R u108 Z2270 108),(R (R Z6172 u74 74) u75 75),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2884,Z7543,Z2884,Z2884⟩⟩,⟨⟨Z263,Z3881,Z263,Z263⟩,⟨(R u93 Z1492 93),(R (R Z5454 u32 32) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2493 49),Z6536,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3023,(R Z7747 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4516 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1828,(R (R Z5662 u32 32) u96 96),Z1828,Z1828⟩,⟨Z2640,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2640,Z2640⟩,Z3242⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R (R Z4791 u72 72) u103 103),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z2001,(R Z5792 u103 103),Z2001,Z2001⟩,⟨Z2776,(R Z7169 u64 64),Z2776,Z2776⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1329,Z5361,Z1329,Z1329⟩,⟨(R u45 Z2304 45),(R (R Z6252 u75 75) u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u113 Z2934 113),(R (R Z7633 u24 24) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4031 u72 72) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5529,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2517 113),Z6612,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3049,(R Z7842 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z931,(R (R (R Z4536 u32 32) u96 96) u112 112),Z931,Z931⟩,⟨(R Z1867 u68 68),(R (R Z5714 u32 32) u96 96),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2662,(R Z6876 u68 68),Z2662,Z2662⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z1116 u24 24),(R Z4829 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2046,(R Z5844 u112 112),Z2046,Z2046⟩,⟨Z2797,(R Z7322 u75 75),Z2797,Z2797⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1376,Z5378,Z1376,Z1376⟩,⟨(R u45 Z2331 45),(R Z6400 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2979,(R Z7662 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4288,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5561 u103 103) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6696,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u108 Z3086 108)⟩,⟨⟨Z972,Z4577,Z972,Z972⟩,⟨Z1940,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1940,Z1940⟩,⟨(R u49 Z2693 49),(R Z7060 u75 75),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3335⟩,⟨⟨Z1146,(R (R (R Z4855 u32 32) u72 72) u96 96),Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R (R Z5984 u24 24) u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2834 u103 103),(R Z7353 u75 75),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3586⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3849,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1437 u12 12),Z5401,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2393 45),(R Z6472 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z2998,(R Z7702 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4377 u32 32) u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1787,(R (R Z5607 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u49 Z2589 49),(R (R Z6795 u68 68) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1003,(R Z4643 u103 103),Z1003,Z1003⟩,⟨Z1968,(R (R (R Z5746 u32 32) u96 96) u112 112),Z1968,Z1968⟩,⟨Z2749,(R Z7122 u92 92),Z2749,Z2749⟩,Z3395⟩,⟨⟨Z1187,(R (R Z4880 u72 72) u103 103),Z1187,Z1187⟩,⟨(R u108 Z2176 108),(R Z6060 u92 92),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2868,(R Z7500 u64 64),Z2868,Z2868⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1286 93),Z5343,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z6192 u74 74) u92 92),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2888,Z7559,Z2888,Z2888⟩⟩,⟨⟨(R u78 Z281 78),Z3885,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5458 u32 32) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2505 49),Z6556,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3031,Z7770,Z3031,Z3031⟩⟩,⟨⟨Z901,(R (R (R Z4521 u32 32) u96 96) u103 103),Z901,Z901⟩,⟨Z1837,Z5676,Z1837,Z1837⟩,⟨Z2646,(R (R Z6833 u68 68) u92 92),Z2646,Z2646⟩,Z3254⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z4802 u32 32) u72 72) u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2033,Z5799,Z2033,Z2033⟩,⟨Z2780,(R (R Z7232 u24 24) u74 74),Z2780,Z2780⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R (R Z5365 u32 32) u96 96) u103 103),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2314 109),(R Z6272 u75 75),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2949,(R (R Z7638 u24 24) u92 92),Z2949,Z2949⟩⟩,⟨⟨Z323,(R Z4044 u72 72),Z323,Z323⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R (R Z5534 u32 32) u96 96) u103 103),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2522,(R Z6628 u64 64),Z2522,Z2522⟩,⟨Z3054,(R Z7850 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z936,(R (R Z4541 u32 32) u96 96),Z936,Z936⟩,⟨(R u45 Z1885 45),(R (R Z5718 u32 32) u96 96),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2669,(R Z6977 u24 24),Z2669,Z2669⟩,Z3317⟩,⟨⟨(R Z1121 u24 24),(R Z4836 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2050,(R Z5855 u112 112),Z2050,Z2050⟩,⟨Z2807,(R Z7327 u75 75),Z2807,Z2807⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,Z5383,Z1401,Z1401⟩,⟨(R u45 Z2337 45),Z6416,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2985,(R Z7680 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),Z4304,(R (R (R Z455 u74 74) u75 75) u77 77),(R (R (R Z455 u74 74) u75 75) u77 77)⟩,⟨Z1730,(R (R Z5587 u32 32) u96 96),Z1730,Z1730⟩,⟨(R u113 Z2555 113),(R Z6712 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R u108 Z3095 108)⟩,⟨⟨Z983,Z4596,Z983,Z983⟩,⟨Z1948,(R (R Z5734 u32 32) u96 96),Z1948,Z1948⟩,⟨(R u113 Z2719 113),(R Z7083 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3352⟩,⟨⟨(R Z1171 u24 24),(R Z4859 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2122 109),(R Z6000 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2838 u103 103),(R Z7366 u75 75),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3860,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1473 29),(R Z5409 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z6488 u24 24),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3003,(R Z7720 u92 92),Z3003,Z3003⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4425 u32 32) u96 96),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1811,(R Z5633 u112 112),Z1811,Z1811⟩,⟨(R u113 Z2603 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3183⟩,⟨⟨(R Z1010 u24 24),Z4667,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1973,(R (R Z5750 u32 32) u96 96),Z1973,Z1973⟩,⟨Z2755,Z7137,Z2755,Z2755⟩,Z3417⟩,⟨⟨Z1197,(R Z4887 u72 72),Z1197,Z1197⟩,⟨Z2205,Z6080,Z2205,Z2205⟩,⟨Z2872,(R Z7507 u24 24),Z2872,Z2872⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1304,Z5351,Z1304,Z1304⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6212 u74 74),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2892,(R Z7572 u24 24),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z4007 u32 32) u72 72) u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1531 93),(R (R Z5462 u32 32) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6572,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3037,(R Z7807 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z908,(R (R Z4527 u32 32) u96 96),Z908,Z908⟩,⟨Z1847,(R Z5701 u112 112),Z1847,Z1847⟩,⟨Z2650,(R (R Z6847 u64 64) u68 68),Z2650,Z2650⟩,Z3261⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4815 u32 32) u72 72) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2038,(R Z5807 u112 112),Z2038,Z2038⟩,⟨Z2784,(R (R Z7271 u64 64) u74 74),Z2784,Z2784⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1358 u74 74),(R (R Z5370 u32 32) u96 96),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2319 109),(R Z6288 u75 75),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2959,(R Z7643 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4270 u32 32) u96 96),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5538 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2526 49),Z6668,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z959,(R (R Z4545 u32 32) u96 96),Z959,Z959⟩,⟨(R u109 Z1906 109),(R (R Z5722 u32 32) u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2674,Z7029,Z2674,Z2674⟩,Z3322⟩,⟨⟨Z1132,(R Z4847 u72 72),Z1132,Z1132⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5867 u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2813,(R (R Z7333 u24 24) u75 75),Z2813,Z2813⟩,Z3542⟩⟩,⟨⟨⟨Z147,Z3826,Z147,Z147⟩,⟨(R (R Z1409 u75 75) u92 92),Z5388,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2363 109),Z6436,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2990,(R (R Z7687 u24 24) u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4336,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1749,(R (R Z5599 u32 32) u96 96),Z1749,Z1749⟩,⟨Z2575,(R (R Z6737 u68 68) u92 92),Z2575,Z2575⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z988,Z4608,Z988,Z988⟩,⟨Z1956,(R (R (R Z5738 u32 32) u96 96) u112 112),Z1956,Z1956⟩,⟨Z2736,(R Z7094 u64 64),Z2736,Z2736⟩,Z3370⟩,⟨⟨Z1177,(R (R Z4868 u72 72) u103 103),Z1177,Z1177⟩,⟨Z2156,(R Z6020 u68 68),Z2156,Z2156⟩,⟨Z2843,(R (R Z7376 u64 64) u75 75),Z2843,Z2843⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1481 29),Z5414,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6503 u92 92),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3008,(R (R Z7726 u64 64) u92 92),Z3008,Z3008⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z4469 u32 32) u96 96),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1815,(R (R Z5654 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z6812 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3206⟩,⟨⟨Z1016,Z4712,Z1016,Z1016⟩,⟨Z1983,Z5757,Z1983,Z1983⟩,⟨Z2764,Z7146,Z2764,Z2764⟩,Z3424⟩,⟨⟨Z1228,(R Z4902 u72 72),Z1228,Z1228⟩,⟨(R Z2210 u44 44),(R Z6100 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2876,(R Z7516 u92 92),Z2876,Z2876⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29573 ok29573)

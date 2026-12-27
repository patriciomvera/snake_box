import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s34593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 1153049057351761932) (lf 57349)) (node (lf 1071952929991475342) (lf 1135043458626453624) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14966907023) (lf 112161729380396) (lf 14966907023) (lf 14966907023)) (node (lf 130307497500845) (lf 1130511268139532302) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7453250302387237781643) (lf 810733699330375708) (lf 8707800041680603316260) (lf 7453250302387237781643)) (node (lf 499739) (lf 112160655638556) (lf 499739) (lf 499739)) (node (lf 48934106603593) (lf 7822320306140008218676) (lf 48934106603593) (lf 48934106603593)) (node (lf 69827109511255) (lf 137999850078246) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836371475) (lf 13087637548) (lf 9076897076931306881104) (lf 47830836371475)) (node (lf 175926223028284) (lf 8265006123018195828766) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114603743) (lf 9298122889031309770816) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131196) (lf 138004279394392) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811084653856798556166) (lf 13423370312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 7379562412976084877352) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 138555109113976) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 936838887815544840) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3309923) (lf 1153035863346249742) (lf 1204363)) (node (lf 12148170899) (lf 9371657643955939688476) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 7379508373079091216430) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040943791) (lf 90170355646484) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835717) (lf 1116999920441557020) (lf 1044926379995103270) (lf 112711552835717)) (node (lf 1466523) (lf 9298275991627431346204) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 138550545711156) (lf 680011) (lf 680011)) (node (lf 136905775308983) (lf 1130517868833275972) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164998020038606868) (lf 1116999921649516590) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 55531042086981) (lf 116558836432926) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821471) (lf 7896161336625625464904) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002361) (lf 1130538761970434152) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 57727112241189) (lf 1008918473160097859) (lf 57727112241189) (lf 57727112241189)) (node (lf 127557309112518) (lf 8265060171711282511912) (lf 127557309112518) (lf 127557309112518)) (node (lf 15638257831) (lf 138001863180296) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 1062957271447273480) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 1108015258624950292) (lf 11074117765)) (node (lf 1499191) (lf 7822203199355556839452) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9150449847353957941294) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 138005084798996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96217938911367) (lf 963877533244899358) (lf 1044942872669519940) (lf 96217938911367)) (node (lf 8389107741) (lf 7379472335485979164702) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 9298113876334496874550) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393817) (lf 936857584546742342) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1581213) (lf 918834390481076278) (lf 1581213) (lf 1581213)) (node (lf 8412670172896167502018) (lf 9372062969021915398174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 9371900864724097204300) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 639588113840177160) (lf 3195139) (lf 3195139))) (node (node (lf 11611234443) (lf 14227767363) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 7379481350381815316524) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 138005219033096) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440961) (lf 140751447654408) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 17180590102) (lf 13355835527)) (node (lf 1581239) (lf 9371765730346996776988) (lf 1581239) (lf 1581239)) (node (lf 65426915254295) (lf 138550143057966) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028021) (lf 1130517866685792292) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 963877533915988008) (lf 140750776631366) (lf 1204243)) (node (lf 4228309023) (lf 7527082316872943042590) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 9371846814931498893376) (lf 14832804045) (lf 14832804045)) (node (lf 1024123) (lf 140750776918086) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414891845003001860) (lf 1008911876090257472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430036103) (lf 95668786282536) (lf 14430036103) (lf 14430036103)) (node (lf 7047258149) (lf 136353669906516) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 1062927584632881160) (lf 3293449) (lf 3293449))) (node (node (lf 1062952877763674276) (lf 1144031961552699459) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 7084369473998944649260) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 1044920335097200652) (lf 15906726091) (lf 15906726091)) (node (lf 3244363) (lf 7305550241306580729868) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 6125057700878335901710) (lf 155655)) (node (lf 4362461229) (lf 1144052856904466556) (lf 4362461229) (lf 4362461229)) (node (lf 1071971074081079438) (lf 116559775957036) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1067481769849749676) (lf 1130517865209397262) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1946263557) (lf 864776894858919964) (lf 1153035864822644772) (lf 1946263557)) (node (lf 1007679) (lf 116558702215196) (lf 1007679) (lf 1007679)) (node (lf 66526426882121) (lf 9371846808334429126708) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975260727) (lf 1130533259983028262) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10256777031044682629126) (lf 1144021519279570988) (lf 1071986461069115480) (lf 10256777031044682629126)) (node (lf 2105537) (lf 9371810767442782191646) (lf 2105537) (lf 2105537)) (node (lf 2089183) (lf 9371954901322555981888) (lf 2089183) (lf 2089183)) (node (lf 2089087) (lf 134148673929304) (lf 2089087) (lf 2089087))) (node (node (lf 96218610196615) (lf 1135017065582231619) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333810761) (lf 105564391079976) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986815079) (lf 85221546491912) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 1107975676205760520) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3309929) (lf 8707908115977032499214) (lf 1089541)) (node (lf 16308920467) (lf 8264898035527627112476) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 9150395804158429397038) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 107762541953044) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891447050372) (lf 774706001822973982) (lf 1153049059096592422) (lf 918828891447050372)) (node (lf 2056347) (lf 6420223629252828135454) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 7896071254737473241142) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 1130531062973005892) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14832607389) (lf 918833285130903604) (lf 14832607389) (lf 14832607389)) (node (lf 97926090784102505085681668) (lf 117658348077086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 117661166649416) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358969537) (lf 1130534364192292972) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 2751766537) (lf 13691805772) (lf 2751766537) (lf 2751766537)) (node (lf 5167996939) (lf 9150539916047970631720) (lf 5167996939) (lf 5167996939)) (node (lf 16577781959) (lf 138002668584968) (lf 16577781959) (lf 16577781959)) (node (lf 3391797) (lf 108857557303304) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3162487) (lf 1044925280483049494) (lf 1105927)) (node (lf 11437512784544503578662) (lf 9297942725255005323292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134704470319301) (lf 9298059828740921819182) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329300533) (lf 138002668584982) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 783713206178758790) (lf 13087522846) (lf 1153049061109858372) (lf 783713206178758790)) (node (lf 12685058221) (lf 9371720695450234617886) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 9150593966940080570422) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988264484952) (lf 1044943975603830854) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 303139) (lf 12214255651) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 7379472340983537303592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 9298167931624653324364) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 76971719622664) (lf 3285391) (lf 3285391))) (node (node (lf 1417261) (lf 1135023662652096579) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 95669054717996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835670185) (lf 85221546557452) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 134148203937800) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2751537157) (lf 3539325) (lf 7674593222366639472676) (lf 2751537157)) (node (lf 12953493673) (lf 105563585773596) (lf 12953493673) (lf 12953493673)) (node (lf 103367511432038939215151174) (lf 7084369478396991160372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461493) (lf 1130533259848810532) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004465171) (lf 783720904101576748) (lf 1153055658313941062) (lf 29139004465171)) (node (lf 8523341855) (lf 9297969747952281223198) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 112163071557696) (lf 14832738461) (lf 14832738461)) (node (lf 2056435) (lf 1044949473161969744) (lf 2056435) (lf 2056435))) (node (node (lf 125905692598437) (lf 13087801408) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 7379508369780556333096) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 9372062998708729348180) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 114354578161672) (lf 3195157) (lf 3195157))) (node (node (lf 1062952877763625100) (lf 15033983072) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707800064226900869260) (lf 9371765739143089799212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1071941932861472780) (lf 1941613) (lf 1941613)) (node (lf 3391829) (lf 7674584201973245181964) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 7305793436785970806798) (lf 1138821)) (node (lf 532527) (lf 6715326497336932417564) (lf 532527) (lf 532527)) (node (lf 1712209) (lf 9150548925446248644652) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130531059349127182) (lf 1957999) (lf 1957999))) (node (node (lf 5167620109) (lf 963856087936163868) (lf 8707908128071660404772) (lf 5167620109)) (node (lf 1548459) (lf 9150548916650155622428) (lf 1548459) (lf 1548459)) (node (lf 66526963769417) (lf 9298077846437966217268) (lf 66526963769417) (lf 66526963769417)) (node (lf 113039213253971786519593014) (lf 1130538757541249062) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 237595) (lf 918841538044854318) (lf 140753998102616) (lf 237595)) (node (lf 680003) (lf 109961766567966) (lf 680003) (lf 680003)) (node (lf 53332555800657) (lf 9298276011418640646208) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304358953199) (lf 17181139032) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6715398561535624495238) (lf 1144024269602144328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99135164195684672269221896) (lf 7527172394363048755240) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927751) (lf 10402037768) (lf 7449927751) (lf 7449927751)) (node (lf 3195173) (lf 91265370996744) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 140750776483860) (lf 4630585349)) (node (lf 64325524299797) (lf 7084324429206577840156) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430134419) (lf 7527091332868290822190) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 114359611818004) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 900827138461597726) (lf 8560181070686570725444) (lf 1171471)) (node (lf 4362575917) (lf 8264898036627138740254) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 9371810780636921724982) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363734) (lf 1130534361507938372) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10551960982613777399830) (lf 1008913530995081268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 123155906297886) (lf 117111747322053) (lf 117111747322053)) (node (lf 827459) (lf 139651399532616) (lf 827459) (lf 827459)) (node (lf 141304224555201) (lf 140753327054956) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11342766245) (lf 1135019269370642508) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 123156577386536) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 138004279394312) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 1098987168514752520) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3342711) (lf 140750642249750) (lf 4764803079)) (node (lf 135801968418983) (lf 98966515908636) (lf 135801968418983) (lf 135801968418983)) (node (lf 134155184283858) (lf 9150503890549486485550) (lf 134155184283858) (lf 134155184283858)) (node (lf 112434528969722038816768052) (lf 17181138966) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 122889) (lf 1135014319085289502) (lf 936857580050448454) (lf 122889)) (node (lf 16980091053) (lf 7379481342685233922078) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 138550679928886) (lf 6241820701) (lf 6241820701)) (node (lf 141303956300009) (lf 1071965573368102982) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351843) (lf 1116999922186387510) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 94569274638376) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 9298276018015710412876) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 78066802081800) (lf 3449251) (lf 3449251))) (node (node (lf 7315234853) (lf 1008923970718318659) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871749) (lf 7527082324569524437036) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 1130493675819008012) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 1099005860212703240) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2885787659) (lf 3441023) (lf 1153012775078117412) (lf 2885787659)) (node (lf 16711590057) (lf 7527172387765978988572) (lf 16711590057) (lf 16711590057)) (node (lf 135804653068487) (lf 9371765743541136310324) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618513076) (lf 140748495216676) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 46732801187861) (lf 918828887084392492) (lf 1071971067906162768) (lf 46732801187861)) (node (lf 17114341567) (lf 8264961087021922041886) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 7896161332227578953792) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675216444) (lf 1071971070926241872) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526040113757855906) (lf 1144019866924638272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852103) (lf 98967321215016) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443580645) (lf 136353804124246) (lf 16443580645) (lf 16443580645)) (node (lf 3277079) (lf 90162369576968) (lf 3277079) (lf 3277079))) (node (node (lf 7449468943) (lf 16644595832) (lf 7449468943) (lf 7449468943)) (node (lf 14027415751) (lf 8265006130714777223212) (lf 14027415751) (lf 14027415751)) (node (lf 68726792233005) (lf 1107970729880502284) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424599) (lf 1153029266142167052) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 7674737325460087685134) (lf 1138823)) (node (lf 1466419) (lf 8264852999531353325596) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 138550008840236) (lf 14027432137) (lf 14027432137)) (node (lf 1648378493627318318) (lf 1130534357884059662) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 112710479093899) (lf 10940022812) (lf 891803991590617126) (lf 112710479093899)) (node (lf 1564843) (lf 9298167905236374257692) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 9298113875234985246772) (lf 761939) (lf 761939)) (node (lf 140204444672231) (lf 891820486613844036) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1269907) (lf 11678277678) (lf 1153055660595642472) (lf 1269907)) (node (lf 1728707) (lf 9150503881753393463326) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348688) (lf 8265060189303468556360) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099734106302) (lf 1130533264412213352) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8486322024707295297670) (lf 954875284275494988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 9150485872852442087464) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 137999715434504) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 891820483057057800) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 140751447654420) (lf 2483200005)) (node (lf 12148170917) (lf 9150359765465805717532) (lf 12148170917) (lf 12148170917)) (node (lf 64327135158293) (lf 7527136368864564609070) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 138004279394324) (lf 16309182643) (lf 16309182643))) (node (node (lf 25840603750407) (lf 954849988058832926) (lf 8707800059272789360708) (lf 25840603750407)) (node (lf 4094074909) (lf 9371702681051725103134) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 112162400469046) (lf 2056403) (lf 2056403)) (node (lf 9372063017957162926262) (lf 1130538759554515012) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1302685) (lf 1144013269854871604) (lf 1302685) (lf 1302685)) (node (lf 125907571875973) (lf 136350046027806) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 8265096220299510841420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124213952) (lf 140754334629998) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 127554691580068) (lf 963886881576763476) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162635) (lf 9298275998224501112872) (lf 59928820162635) (lf 59928820162635)) (node (lf 13282128667113555558440) (lf 138004682096648) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522875) (lf 1044949469739221000) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 1044949469739221014) (lf 2617434119)) (node (lf 12282405033) (lf 8264961085922410414108) (lf 12282405033) (lf 12282405033)) (node (lf 1761367) (lf 117659421818926) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 882795697320525860) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5435924489) (lf 878301994170105896) (lf 1044943972181147718) (lf 5435924489)) (node (lf 4362592311) (lf 9371729702649489375262) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 7896107289032050409536) (lf 15101305045) (lf 15101305045)) (node (lf 17249018101) (lf 1107994370387132486) (lf 17249018101) (lf 17249018101))) (node (node (lf 1351717) (lf 918839882200670272) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 7084333443002902364200) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 9150548947436481200212) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 891790796242665480) (lf 3383707) (lf 3383707))) (node (node (lf 130303739125901) (lf 1117010363385823299) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960662733) (lf 98967589650476) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742795) (lf 891797947766325260) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 140753326931976) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11476770955) (lf 756694358065217564) (lf 891802892078989348) (lf 11476770955)) (node (lf 2040001) (lf 9298059818845317169180) (lf 2040001) (lf 2040001)) (node (lf 135254360342726) (lf 105565196386356) (lf 135254360342726) (lf 135254360342726)) (node (lf 9298276040562678857908) (lf 891803996086911014) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182981059645553156114) (lf 963864884028997667) (lf 8707908152260916215888) (lf 10182981059645553156114)) (node (lf 12819226783) (lf 9371765731446508404766) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 9298113881832055013440) (lf 6376054815) (lf 6376054815)) (node (lf 141304224719069) (lf 140751448268880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1368103) (lf 963880282359513160) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 8264961092519480180776) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 136354475212896) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 5905760264) (lf 3391773) (lf 3391773))) (node (node (lf 105015105872015) (lf 17046986878) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040845521) (lf 109962706092076) (lf 16040845521) (lf 16040845521)) (node (lf 139104127639725) (lf 738675560569667598) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211609) (lf 1044912086343942156) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 9076861010750892507148) (lf 155653)) (node (lf 1071961176664260750) (lf 1144050653250650179) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040648847) (lf 9150503889449974857772) (lf 16040648847) (lf 16040648847)) (node (lf 139104127393965) (lf 891797947900542990) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 878300893853155356) (lf 8781587017975575740452) (lf 1155085)) (node (lf 1007677) (lf 9150503880653881835548) (lf 1007677) (lf 1007677)) (node (lf 66526426882133) (lf 109963242962996) (lf 66526426882133) (lf 66526426882133)) (node (lf 69827109511223) (lf 1044926383417786406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30238650327047) (lf 1116987273641484332) (lf 1153055658985029712) (lf 30238650327047)) (node (lf 1581247) (lf 105563719991326) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 9371909865326282195008) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345000124) (lf 129752774836312) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811120682653817520134) (lf 1117002669690388552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 7527136365566029725736) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074085041038983332) (lf 139654620758136) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359007) (lf 90165859352584) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3178857) (lf 1044913185855569934) (lf 1335435)) (node (lf 16308936883) (lf 6420223628153316507676) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 7527082325669036064814) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 137999715434516) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552966797) (lf 1135014318951071772) (lf 1062940778773020710) (lf 112711552966797)) (node (lf 2056371) (lf 9372062967922403770396) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 139650057355316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421719) (lf 107762542116932) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164998020038606860) (lf 1135002771931029550) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 46734412128261) (lf 9150539910550412492830) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305041) (lf 116561655005256) (lf 15101305041) (lf 15101305041)) (node (lf 141304359002337) (lf 140753058881640) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 2751782921) (lf 13690830883) (lf 2751782921) (lf 2751782921)) (node (lf 127557309112516) (lf 112161460944936) (lf 127557309112516) (lf 127557309112516)) (node (lf 16577847527) (lf 108862053597192) (lf 16577847527) (lf 16577847527)) (node (lf 3309867) (lf 1107993268392067080) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 140753326931988) (lf 13221601413)) (node (lf 65424633258007) (lf 7895990175650529263644) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632900) (lf 9298023799943902789678) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867061) (lf 17181925396) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671480967) (lf 10603487262) (lf 1062957271447437380) (lf 10671480967)) (node (lf 12953559221) (lf 7527046288075924013086) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 9371900852629469298742) (lf 1810525) (lf 1810525)) (node (lf 66528440295513) (lf 1130517868967493702) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1843357) (lf 954863182198366262) (lf 1843357) (lf 1843357)) (node (lf 7822338331541218279556) (lf 9372080983420424912926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 117661435084876) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 882782497342062600) (lf 3219847) (lf 3219847))) (node (node (lf 15772000427) (lf 14228676692) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 7527055302971760164908) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 17181138952) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506497) (lf 127550328864776) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 1062977062656868374) (lf 13356032135)) (node (lf 16711688375) (lf 7527136358968959959068) (lf 16711688375) (lf 16711688375)) (node (lf 65426781003847) (lf 139649654702126) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205973) (lf 1044925283906158628) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1543675923) (lf 11275624488) (lf 1153049061244076102) (lf 1543675923)) (node (lf 8523341879) (lf 7822230222052832739358) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 7822338327135587500096) (lf 16980353237) (lf 16980353237)) (node (lf 1040507) (lf 140754334302278) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414894044026257412) (lf 12885426211) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503777927) (lf 9297942731852075089960) (lf 15503777927) (lf 15503777927)) (node (lf 7852630117) (lf 138552693194836) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 1071934784021839880) (lf 3326217) (lf 3326217))) (node (node (lf 1062944631225090188) (lf 1144031966183538774) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 7896026213243641315372) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 1130531059214909452) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 7674485122781442850828) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 7674584203072756809742) (lf 548883)) (node (lf 385069) (lf 6198817663272125448220) (lf 385069) (lf 385069)) (node (lf 1071978771065159822) (lf 9150539918246993887276) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1135037413930401964) (lf 85221681332238) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3020005381) (lf 900827138327379996) (lf 1044925280483475492) (lf 3020005381)) (node (lf 94905178124558540946620442) (lf 9298113862040845713436) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287332425) (lf 7822338320538517733428) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975162455) (lf 1071947981182058534) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10256777044239291965458) (lf 878300895061114926) (lf 1108015258624950360) (lf 10256777044239291965458)) (node (lf 565315) (lf 7527172388865490616350) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 136352327729216) (lf 1826975) (lf 1826975)) (node (lf 14093884496544902529086) (lf 138005084799064) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005338443943) (lf 1135017070347386952) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852041) (lf 9150449844055423057960) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 137998104625160) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 140748494503944) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3342697) (lf 9076861011850404134926) (lf 872488965)) (node (lf 8929043885775664726162) (lf 92369446043676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 9297969756748374245422) (lf 16309199059) (lf 16309199059)) (node (lf 1144045712696983726) (lf 138001863180308) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828892453707914) (lf 878296495940796446) (lf 9076861025044543668262) (lf 918828892453707914)) (node (lf 9224227824150015983770) (lf 6641584558137745408030) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 105565330604086) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 1062957274601717828) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 990895282651873420) (lf 954862087988478004) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681079912863791333380) (lf 9150548917749667250206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 123158724870216) (lf 843877) (lf 843877)) (node (lf 141304358772929) (lf 1099008061853302892) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7046766629) (lf 1117004865827602499) (lf 7046766629) (lf 7046766629)) (node (lf 12175328511995280900106) (lf 9298113868637915480104) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577781927) (lf 10402594824) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 1044943972181000200) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3211639) (lf 140748494503958) (lf 1006706695)) (node (lf 11437512784544503578646) (lf 7527082315773431414812) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134705007206597) (lf 9371846805035894243374) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 16845045782) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1006739465) (lf 1116979577060089886) (lf 9076861041537218084932) (lf 1006739465)) (node (lf 12685058205) (lf 6641611579735509680158) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 9298167919530025418806) (lf 6510321693) (lf 6510321693)) (node (lf 141303956300021) (lf 1130531063107223622) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 319523) (lf 12215148598) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 7527046293573482151976) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 136353133035596) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 1062926485121237000) (lf 3293443) (lf 3293443))) (node (node (lf 59926403964965) (lf 1135023667417153620) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 9297942734051098345516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129425608) (lf 137998104690700) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195205) (lf 135247849783304) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899282953) (lf 3359103) (lf 747687704002871332) (lf 4899282953)) (node (lf 1581237) (lf 9150449837458353291292) (lf 1581237) (lf 1581237)) (node (lf 103366625961301253300994070) (lf 7822239241346715402292) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 1071946881670430756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46731190509587) (lf 878297596391964716) (lf 1153056757825585222) (lf 46731190509587)) (node (lf 12953575607) (lf 9371756724247253647390) (lf 12953575607) (lf 12953575607)) (node (lf 16980353181) (lf 9150503900445091135552) (lf 16980353181) (lf 16980353181)) (node (lf 2056427) (lf 1130531063778312272) (lf 2056427) (lf 2056427))) (node (node (lf 99517145063557) (lf 1116998268757762112) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964805) (lf 7527082322370501181480) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564517) (lf 9372081013107238862932) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 5905743880) (lf 3277077) (lf 3277077))) (node (node (lf 1433647) (lf 1135030259721961539) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 7527136367765052981292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478797) (lf 1130534357749841932) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424597) (lf 7305793435686459179020) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 7674728318260832927758) (lf 1204357)) (node (lf 368681) (lf 7084261378811794538524) (lf 368681) (lf 368681)) (node (lf 5436448841) (lf 123156845821996) (lf 5436448841) (lf 5436448841)) (node (lf 69826438324271) (lf 1062934733740933134) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5167751181) (lf 963877533110681628) (lf 1153049058962374692) (lf 5167751181)) (node (lf 1548443) (lf 9371909845535072895004) (lf 1548443) (lf 1548443)) (node (lf 12691900407449987498068) (lf 9371864822732938641460) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113038991888536552793096246) (lf 140754334040102) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 253979) (lf 954858784151855150) (lf 8781713156148537688168) (lf 253979)) (node (lf 1614019) (lf 9298059819944828796958) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 9372062987713613070400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358953151) (lf 17180876888) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8486322024707362447522) (lf 954875276826345507) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912455614661) (lf 7822320299542938452008) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 16844488712) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 1044926379994693640) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 114355115524116) (lf 1409392645)) (node (lf 64324987297813) (lf 7527046286976412385308) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 100067235512366) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 138002668584980) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080497675) (lf 918823944785068062) (lf 1153030369411907652) (lf 2080497675)) (node (lf 4362575901) (lf 92369580261406) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 7896107283534492270646) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363702) (lf 1098986071620747332) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551960982613777399822) (lf 12080021539) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 9150593953745941037086) (lf 125907840344261) (lf 125907840344261)) (node (lf 827427) (lf 9298276015816687157320) (lf 827427) (lf 827427)) (node (lf 141303956119745) (lf 140754334613612) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 128104447402149) (lf 1144026466477916236) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925323) (lf 9298167911833444024360) (lf 1925323) (lf 1925323)) (node (lf 66527500509225) (lf 129752774836232) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359035) (lf 1107994367903711240) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 3424633) (lf 936857579513495574) (lf 1543626759)) (node (lf 135802505322663) (lf 7084369465202851627036) (lf 135802505322663) (lf 135802505322663)) (node (lf 134154714497220) (lf 9298077843139431333934) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104933028083) (lf 17181925398) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5435940873) (lf 1144001175226966046) (lf 8560226107782356140102) (lf 5435940873)) (node (lf 16980091037) (lf 95668115193886) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 139650191573046) (lf 8389369933) (lf 8389369933)) (node (lf 17249018103) (lf 1130534361642156102) (lf 17249018103) (lf 17249018103))) (node (node (lf 1368227) (lf 1135007169977540662) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 9150359772062875484200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 9372062994310682837068) (lf 1990851) (lf 1990851)) (node (lf 3457285) (lf 738668406630367240) (lf 3457285) (lf 3457285))) (node (node (lf 7315234829) (lf 1008923977362178134) (lf 7315234829) (lf 7315234829)) (node (lf 112713566560397) (lf 7822230229749414133804) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020816129196200) (lf 747682759690207244) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3162439) (lf 140753058463752) (lf 3162439) (lf 3162439)))) (node (node (node (lf 5033271307) (lf 3506559) (lf 7674728330355460833316) (lf 5033271307)) (node (lf 2039989) (lf 7896107269240841109532) (lf 2039989) (lf 2039989)) (node (lf 1108007568553951430) (lf 7379562419573154644020) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618382004) (lf 140754334023716) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 46732801122309) (lf 918841537910636588) (lf 1098992666073038928) (lf 46732801122309)) (node (lf 12819292335) (lf 100066161770526) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 8265096213702441074752) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050138345532) (lf 1130534362313244752) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412490009117514285188) (lf 918844286085726280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 9150395800859894513704) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 138552827412566) (lf 15638241477) (lf 15638241477)) (node (lf 3293463) (lf 91262015422472) (lf 3293463) (lf 3293463))) (node (node (lf 61026049777679) (lf 16912769148) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415695) (lf 105564659515436) (lf 14027415695) (lf 14027415695)) (node (lf 13429788191944845590572) (lf 140747891376140) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490135) (lf 936825694213242892) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 891790797451083790) (lf 1204359)) (node (lf 3691421747) (lf 86871887822876) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 139649520484396) (lf 15101206733) (lf 15101206733)) (node (lf 1648386740300070958) (lf 1130537656418992142) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 112711552835723) (lf 10469531676) (lf 936839987864404006) (lf 112711552835723)) (node (lf 1564827) (lf 136349911810076) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 117659824472116) (lf 761931) (lf 761931)) (node (lf 140204444672215) (lf 1130512371275055172) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1269899) (lf 11677491246) (lf 1153056760107286632) (lf 1269899)) (node (lf 1613893) (lf 9298077834343338311710) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 112163608428616) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099733975230) (lf 1071984265065775208) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1384489) (lf 963882481382768716) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 9298059825442386935848) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040927463) (lf 91269867290632) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 936856480001851400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3260783) (lf 17180590100) (lf 4630683653)) (node (lf 12685058213) (lf 9297933718055750565916) (lf 12685058213) (lf 12685058213)) (node (lf 64327403610181) (lf 7822284274044454305838) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 129752774836244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96217938911371) (lf 954870333990141982) (lf 8781587035567761784900) (lf 96217938911371)) (node (lf 8389107765) (lf 6420241643651337650206) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 9371864823832450269238) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 140750642962500) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12953313437) (lf 1144021519816441908) (lf 12953313437) (lf 12953313437)) (node (lf 125908377247941) (lf 138549069316126) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 116561923440716) (lf 1892581) (lf 1892581)) (node (lf 1157564758855778496) (lf 1130538762775740532) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1400875) (lf 1008922871206674499) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 9372062974519473537064) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751456828358694338600) (lf 134150821412872) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 1062963868517138440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 1107999865461932054) (lf 4764917767)) (node (lf 1499317) (lf 100066027552796) (lf 1499317) (lf 1499317)) (node (lf 65426915254355) (lf 9150548926545760272430) (lf 65426915254355) (lf 65426915254355)) (node (lf 134706483601589) (lf 1130511269615927332) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 663565) (lf 900827139132686376) (lf 1062958370959065158) (lf 663565)) (node (lf 4362592303) (lf 6715425577628246376478) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 8265042170506912530496) (lf 15101305037) (lf 15101305037)) (node (lf 16712114409) (lf 1130538759688732742) (lf 16712114409) (lf 16712114409))) (node (node (lf 29140078370853) (lf 954868679756505152) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 7379481348182792060968) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 9371909876321398472788) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 936826793187459080) (lf 3178761) (lf 3178761))) (node (node (lf 130303739076749) (lf 1117010368419266646) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 9150395803058917769260) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742763) (lf 1130512367516958732) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 140753461166088) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624254603) (lf 878294296783290396) (lf 1153030367264423972) (lf 13624254603)) (node (lf 2039977) (lf 9371846795140289593372) (lf 2039977) (lf 2039977)) (node (lf 135254830145734) (lf 9150449850652492824628) (lf 135254830145734) (lf 135254830145734)) (node (lf 2023543) (lf 1130512369261789222) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 963864884029186092) (lf 9003056057440805912656) (lf 10182981059645083369476)) (node (lf 17114325167) (lf 7527136360068471586846) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 9371900858127027437632) (lf 8523603999) (lf 8523603999)) (node (lf 141304224653501) (lf 140751448006736) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 30239724216359) (lf 963880277192015939) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 100066832859176) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 138553498501216) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 129749620015112) (lf 3440925) (lf 3440925))) (node (node (lf 131403384938639) (lf 17046683715) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730767) (lf 9371846803936382615596) (lf 16040730767) (lf 16040730767)) (node (lf 130307900154029) (lf 747682759824424974) (lf 130307900154029) (lf 130307900154029)) (node (lf 3277145) (lf 1062926485121859596) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 936826793187508238) (lf 286725)) (node (lf 1071961176664227982) (lf 1144050657881211000) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978771065159878) (lf 9371864818334892130348) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1135037413930598604) (lf 1130512367651176462) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1946263563) (lf 819740898585133084) (lf 9002947946860493013028) (lf 1946263563)) (node (lf 516147) (lf 9298077833243826683932) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 9150485879449511854132) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440148023) (lf 1130531060959739942) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447049751) (lf 1135001672419401772) (lf 1062977062656868440) (lf 47832447049751)) (node (lf 17248559295) (lf 9150449838557864919070) (lf 17248559295) (lf 17248559295)) (node (lf 17114587351) (lf 123158187999296) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513899808129212) (lf 138004547862616) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120685952352403462) (lf 1117002666804314179) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 7822284270745919422504) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 139654889193596) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 1044925280483049480) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3211625) (lf 1062927584633487374) (lf 1597579)) (node (lf 12282388627) (lf 7084306414808068325404) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 7822230230848925761582) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 91269867290644) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 774704907278172292) (lf 1144021518205829148) (lf 140748629147686) (lf 774704907278172292)) (node (lf 1400987) (lf 9372080982320913285148) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 7527136373262611120182) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 138001863344196) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12684861581) (lf 864790088998453300) (lf 12684861581) (lf 12684861581)) (node (lf 55530505150469) (lf 9298113863140357341214) (lf 55530505150469) (lf 55530505150469)) (node (lf 17248821469) (lf 9298113886230101524552) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002305) (lf 140754334580840) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7046766631) (lf 13691543628) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 9298077839840896450600) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 138001997414408) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 140750642249736) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221798021) (lf 3195253) (lf 747687700647411734) (lf 13221798021)) (node (lf 65424633159703) (lf 95667980976156) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 109962840309806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528305913909) (lf 138001863180310) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222791) (lf 10940039198) (lf 140750642413636) (lf 11745222791)) (node (lf 12953559213) (lf 94568603549726) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 117659958689846) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077785) (lf 108862053744710) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1843393) (lf 963870381587324982) (lf 1843393) (lf 1843393)) (node (lf 8412634141899923931268) (lf 6420241649148895789096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 9298122895628379537484) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 891789696731021320) (lf 3227907) (lf 3227907))) (node (node (lf 11745452171) (lf 1117009263874179139) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 7822203208151649861676) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 17181925384) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522881) (lf 129749620555784) (lf 3522881) (lf 3522881)))) (node (node (node (lf 108862792384647) (lf 3473789) (lf 140753058463766) (lf 108862792384647)) (node (lf 1499305) (lf 7822284264148849655836) (lf 1499305) (lf 1499305)) (node (lf 65426781003799) (lf 9298276001523035996206) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641074869) (lf 1130531060825522212) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14161436819) (lf 13087604776) (lf 9076861042636729712710) (lf 14161436819)) (node (lf 4228243487) (lf 98966650126366) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 7896125303430559924288) (lf 14832803997) (lf 14832803997)) (node (lf 2072827) (lf 114359611883600) (lf 2072827) (lf 2072827))) (node (node (lf 99517413531813) (lf 12886237248) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 9371729708147047514152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 139652204838996) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 1107963581577674760) (lf 3457297) (lf 3457297))) (node (node (lf 1062952877763674252) (lf 15033720928) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 100067101294636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 1062934733606715404) (lf 16040943819) (lf 16040943819)) (node (lf 3391821) (lf 639588118806249484) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 7674593210272011567118) (lf 77978150488493595035746308)) (node (lf 4362461225) (lf 6346391615862070296604) (lf 4362461225) (lf 4362461225)) (node (lf 1071978771065127054) (lf 9298113870836938735660) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9298226494919463764140) (lf 137998239465486) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167489029) (lf 918841536836894748) (lf 1062939679261392932) (lf 5167489029)) (node (lf 1564861) (lf 9371900838335818137628) (lf 1564861) (lf 1564861)) (node (lf 66526963769429) (lf 112162266251316) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975031351) (lf 1130534359494672422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777044238822162438) (lf 900827139535339566) (lf 140753326932056) (lf 10256777044238822162438)) (node (lf 581699) (lf 7822320294045380313118) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 138551351017536) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902398014) (lf 135250333057112) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100617059360903) (lf 1144024267454660680) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 9298023796645367906344) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 85221680726024) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 891803990382395400) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 936838887815544852) (lf 1409359877)) (node (lf 1482805) (lf 9297915703657241051164) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 9371756733043346669614) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 108862053597204) (lf 7986913395) (lf 7986913395))) (node (node (lf 7527046286980775231620) (lf 864777994370547742) (lf 7674737355146901635140) (lf 7527046286980775231620)) (node (lf 1548349) (lf 7084306415907579953182) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 9150449851752004452406) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 1130533261996294212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 954862082686738484) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 9298122870339612098590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 136352864600136) (lf 876645) (lf 876645)) (node (lf 141304224751841) (lf 1130537662727225452) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 57727112224777) (lf 1117004870861127756) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679563) (lf 117659019165736) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 16845045768) (lf 15503777959) (lf 15503777959)) (node (lf 3522869) (lf 1062958370958917640) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 891803990382395414) (lf 1543577607)) (node (lf 12282388647) (lf 7896017197248293535772) (lf 12282388647) (lf 12282388647)) (node (lf 1098999269653364932) (lf 7822338317239982850094) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187077582389332) (lf 138004279394326) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 122893) (lf 1116999920575774750) (lf 1153051260133146692) (lf 122893)) (node (lf 16980091061) (lf 6715398556030482104350) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 9371954895824997842998) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554793) (lf 1062958374113345606) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 352291) (lf 12214362166) (lf 352291) (lf 352291)) (node (lf 12027736550504451858498) (lf 7822194198753371848744) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990891) (lf 138552156323916) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 140746883694600) (lf 3350935) (lf 3350935))) (node (node (lf 59926403964941) (lf 1144030862041055299) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 6715425585324827770924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129425576) (lf 85221546573836) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260741) (lf 17180590088) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 8707610890496253411364) (lf 9740205152082650513412)) (node (lf 16711688373) (lf 9298023790048298139676) (lf 16711688373) (lf 16711688373)) (node (lf 103367511432038939215151126) (lf 100067638165556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 1130538757407031332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801122323) (lf 900814488306475052) (lf 1044949469739286608) (lf 46732801122323)) (node (lf 12953575599) (lf 7084369466302363254814) (lf 12953575599) (lf 12953575599)) (node (lf 9298167940976408625308) (lf 9298077853035035983936) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2072701) (lf 1062963871671484496) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499013) (lf 1135012667535679552) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 7822230227550390878248) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 123159664394326) (lf 6778560549) (lf 6778560549)) (node (lf 3162391) (lf 129749619998728) (lf 3162391) (lf 3162391))) (node (node (lf 3154436111) (lf 1144037459110920259) (lf 3154436111) (lf 3154436111)) (node (lf 8707854107422429315212) (lf 7822284272944942678060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478765) (lf 1098963530625744908) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539285) (lf 882782498684698636) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 882783598196326414) (lf 1335429)) (node (lf 532525) (lf 7379409283991684235292) (lf 532525) (lf 532525)) (node (lf 6510223437) (lf 9371954890327439704108) (lf 6510223437) (lf 6510223437)) (node (lf 69826438291503) (lf 1130533258372415502) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42334217805837) (lf 1008913529384468508) (lf 9076861023945032040484) (lf 42334217805837)) (node (lf 2056381) (lf 123155772080156) (lf 2056381) (lf 2056381)) (node (lf 12691900403601495457864) (lf 116560312827956) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204444672243) (lf 891820483057057819) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1286299) (lf 954870335063883822) (lf 9003074085033454960744) (lf 1286299)) (node (lf 1630403) (lf 7822338308443889827870) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 9372081002112122585152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358887647) (lf 17181925464) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8486285992611741450374) (lf 954875282128011340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147973) (lf 7896107275837910876200) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 10402054152) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 1062940778772611080) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 1044949469739221012) (lf 2483134469)) (node (lf 11363716799950764785700) (lf 7895981168451274506268) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8929188018558074372242) (lf 9371765740242601426990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 16845045780) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080497671) (lf 918821190502998046) (lf 936856480538820676) (lf 2080497671)) (node (lf 8389140541) (lf 9150341752166807830558) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 109963377180726) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968232630) (lf 1130537660042870852) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14966579343) (lf 13087703092) (lf 14966579343) (lf 14966579343)) (node (lf 112713432342661) (lf 9298167906335885885470) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 9372062992111659581512) (lf 843843) (lf 843843)) (node (lf 1157564759124410560) (lf 1130537662861443182) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 15637749927) (lf 1144026468625399884) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 136350717116456) (lf 1663115) (lf 1663115)) (node (lf 13282196222757368004680) (lf 138004547862536) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391803) (lf 140750776483848) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 140750776483862) (lf 2617368583)) (node (lf 1107989974220161190) (lf 7822239228152575868956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1098999269653364932) (lf 116559910174766) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320661) (lf 747687708499165220) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 663567) (lf 1144021518340046878) (lf 9076734941847163109446) (lf 663567)) (node (lf 9298023808193998979228) (lf 9150368773764572102686) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241755165) (lf 9372080996614564446262) (lf 6241755165) (lf 6241755165)) (node (lf 16712130793) (lf 1098987171132375110) (lf 16712130793) (lf 16712130793))) (node (node (lf 1400995) (lf 1144014369366499382) (lf 1400995) (lf 1400995)) (node (lf 14430052551) (lf 9297933724652820332584) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 9372081008709192351820) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 747675606019325960) (lf 3514795) (lf 3514795))) (node (node (lf 59926403915789) (lf 14362001475) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 7896017206044386557996) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117020815994978472) (lf 1130494775330652172) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211591) (lf 1099008059235991560) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033287691) (lf 3539327) (lf 1153029267752779812) (lf 5033287691)) (node (lf 1581225) (lf 109961632350236) (lf 1581225) (lf 1581225)) (node (lf 122060220809414) (lf 7822284277342989189172) (lf 122060220809414) (lf 122060220809414)) (node (lf 9150688575524852891828) (lf 882796796832153638) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10182836931262867980292) (lf 954857684640227372) (lf 1107999865461997648) (lf 10182836931262867980292)) (node (lf 12819292319) (lf 9150404802561591132190) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 116561118134336) (lf 6510338079) (lf 6510338079)) (node (lf 114852565098911132447113276) (lf 1130537660848177232) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526037914533249156) (lf 918844280247222339) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 9297969753449839362088) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 139652339056726) (lf 15638241445) (lf 15638241445)) (node (lf 3326231) (lf 108856348950536) (lf 3326231) (lf 3326231))) (node (node (lf 96218744414351) (lf 16912449603) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730823) (lf 9150449846254446313516) (lf 16040730823) (lf 16040730823)) (node (lf 13429720636300764741676) (lf 85221680775182) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3539287) (lf 8707800028486463782924) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 936826793724870670) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 9150296715071022415900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101206729) (lf 9298276000423524368428) (lf 15101206729) (lf 15101206729)) (node (lf 17114718443) (lf 140747891392526) (lf 17114718443) (lf 17114718443))) (node (node (lf 95118293049477) (lf 13087506460) (lf 8560226090190170095654) (lf 95118293049477)) (node (lf 2056383) (lf 138548935098396) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 123157382692916) (lf 778323) (lf 778323)) (node (lf 140204444672183) (lf 936856485035114564) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1286173) (lf 13087653934) (lf 9076870070726705397868) (lf 1286173)) (node (lf 46734412161093) (lf 9371864810638310735902) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401323098192) (lf 9150503904843137646664) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445881521099197104318) (lf 1130534363923857512) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2751782949) (lf 963882476215304259) (lf 2751782949) (lf 2751782949)) (node (lf 114362699792580) (lf 9371846801737359360040) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577798375) (lf 137999849668616) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 107758045659144) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 1062977062656868372) (lf 4630814725)) (node (lf 16443154597) (lf 9371720694350722990108) (lf 16443154597) (lf 16443154597)) (node (lf 48933972254741) (lf 8265006131814288850990) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 138004547862548) (lf 2007157) (lf 2007157))) (node (node (lf 10671480971) (lf 963857187447529502) (lf 9076734940747651481668) (lf 10671480971)) (node (lf 4094009373) (lf 6641602572536254922782) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 116560447045686) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 140750642700356) (lf 2039929) (lf 2039929))) (node (node (lf 1581215) (lf 864791188510081078) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 139648580960286) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 9150539935839179931724) (lf 1925349) (lf 1925349)) (node (lf 1157563659344150720) (lf 140754334679156) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 90068884478223274941366282) (lf 1008922877850550356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 9372080988917983051816) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282196222757367775272) (lf 138005084798984) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375425) (lf 1098992666072973320) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 140751447654422) (lf 4765048839)) (node (lf 16711606453) (lf 9150404801462079504412) (lf 16711606453) (lf 16711606453)) (node (lf 65426915254343) (lf 123156980039726) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028069) (lf 891802896575283236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 663561) (lf 918826693899681832) (lf 1071965570348023878) (lf 663561)) (node (lf 4362592287) (lf 7084360459103108497438) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 109964048269376) (lf 16980386013) (lf 16980386013)) (node (lf 17249018089) (lf 140750776483867) (lf 17249018089) (lf 17249018089))) (node (node (lf 29140078338053) (lf 954870336271843392) (lf 29140078338053) (lf 29140078338053)) (node (lf 118210990497927) (lf 7822203205952626606120) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 123159530176596) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 78071231266824) (lf 3211529) (lf 3211529))) (node (node (lf 130304812884109) (lf 1135024762163740739) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 9297969755648862617644) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960523) (lf 936833944040112140) (lf 7449960523) (lf 7449960523)) (node (lf 3457353) (lf 140753863868424) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11476787339) (lf 878296495806578716) (lf 936838888352776228) (lf 11476787339)) (node (lf 1116998272919437480) (lf 7822338307344378200092) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 1108007568553951430) (lf 9298023803242437673012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827109511283) (lf 936839992360697894) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10182981059645553156100) (lf 1008900880973979692) (lf 1153049061915164752) (lf 10182981059645553156100)) (node (lf 17114325151) (lf 7822284265248361283614) (lf 17114325151) (lf 17114325151)) (node (lf 15101321431) (lf 117660629778496) (lf 15101321431) (lf 15101321431)) (node (lf 139104664527069) (lf 140754334384208) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88858040197222780681601030) (lf 963880284506996808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852101) (lf 9150404808059149271080) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 139653010145376) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 17180049416) (lf 3473693) (lf 3473693))) (node (node (lf 855780147877691534) (lf 17047249022) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13624729743) (lf 7822338316140471222316) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590605) (lf 1130494775464869902) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342681) (lf 140746884317196) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 936826793187524622) (lf 548869)) (node (lf 8781505959233624260750) (lf 1144052852273938499) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999913480043151502) (lf 7896161321232462676012) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1135037413930598572) (lf 936833944174329870) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3020005387) (lf 878301993364799516) (lf 9076734923155465437220) (lf 3020005387)) (node (lf 516123) (lf 8265096193911231774748) (lf 516123) (lf 516123)) (node (lf 66526963769431) (lf 9298059832039456702516) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975260759) (lf 1062940781927301158) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10256632915856606773254) (lf 1144008871808360492) (lf 140753058463832) (lf 10256632915856606773254)) (node (lf 1581245) (lf 9298023791147809767454) (lf 1581245) (lf 1581245)) (node (lf 14967038111) (lf 9298167925027583557696) (lf 14967038111) (lf 14967038111)) (node (lf 9335178535360133824700) (lf 138004682096728) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059377319) (lf 1117002671837872200) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 8265006128515753967656) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 9372081032898448162936) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 1062939679260966920) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 140747018534926) (lf 7158066364012550996100)) (node (lf 16308953267) (lf 7527028272577902870556) (lf 16308953267) (lf 16308953267)) (node (lf 5704933395) (lf 98967723868206) (lf 5704933395) (lf 5704933395)) (node (lf 16040911023) (lf 137999849668628) (lf 16040911023) (lf 16040911023))) (node (node (lf 918820095354028164) (lf 878294296917508126) (lf 8707908129171172032550) (lf 918820095354028164)) (node (lf 2056363) (lf 6346436652957855711262) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 7822284278442500816950) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 1044942876092203076) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14832345229) (lf 878307492533633076) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115943860034904130) (lf 9371900839435329765406) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17248821457) (lf 9371900862525073948744) (lf 17248821457) (lf 17248821457)) (node (lf 141304358969569) (lf 1071986464089030764) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 57727112241161) (lf 13690830915) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 116559507521576) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 114359611817992) (lf 16040911015) (lf 16040911015)) (node (lf 3375413) (lf 936857579513495560) (lf 3375413) (lf 3375413)))) (node (node (node (lf 107763146522757) (lf 3277173) (lf 936838887815544854) (lf 107763146522757)) (node (lf 11437260579116744491030) (lf 9150368772665060474908) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632852) (lf 9150485876150976970798) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300565) (lf 138001997414422) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11745353871) (lf 10603749406) (lf 8707908145663846449220) (lf 11745353871)) (node (lf 16980123837) (lf 9150359766565317345310) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 123157516910646) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988264583256) (lf 138001997561926) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 123158188507292) (lf 963877534855512118) (lf 123158188507292) (lf 123158188507292)) (node (lf 8412670170696942895236) (lf 6715389554328785485864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 123158993305676) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 936825693675814920) (lf 3260675) (lf 3260675))) (node (node (lf 15772016811) (lf 1117009268907638868) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 8264925065921484406828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 698136016963354636) (lf 128108474212521) (lf 128108474212521)) (node (lf 3547567) (lf 130849266401288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751537159) (lf 3506557) (lf 140753326931990) (lf 2751537159)) (node (lf 2039991) (lf 7896071240443822080028) (lf 2039991) (lf 2039991)) (node (lf 65426780905495) (lf 9372062977818008420398) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 1062939682415673380) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 115460667555987) (lf 1116999921246863400) (lf 1153051260267364422) (lf 115460667555987)) (node (lf 8523341871) (lf 9150395795362336374814) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 8265060184905422045248) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 138002668650576) (lf 2089211) (lf 2089211))) (node (node (lf 95119098552453) (lf 12885450816) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 7084360464600666636328) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 9298276022413756923988) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 140747017928712) (lf 3178773) (lf 3178773))) (node (node (lf 8707709974640019669132) (lf 15033172035) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 9297978762848117375020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 1130533258238197772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457357) (lf 1152999579327774732) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 8560036925811680657422) (lf 1106053)) (node (lf 385065) (lf 6641539521041959993372) (lf 385065) (lf 385065)) (node (lf 1071978770662473870) (lf 117659287601196) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1135037413527748780) (lf 1044920335231418382) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3020136461) (lf 954870333855924252) (lf 140748494929956) (lf 3020136461)) (node (lf 1548467) (lf 117658213859356) (lf 1548467) (lf 1548467)) (node (lf 66526426865737) (lf 9150503893848021368884) (lf 66526426865737) (lf 66526426865737)) (node (lf 113039213253971786519593046) (lf 1130537658029604902) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10256777044239291965446) (lf 918829986596020270) (lf 140753863868504) (lf 10256777044239291965446)) (node (lf 614467) (lf 7896107270340352737310) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 139650862661696) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 138005219033176) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875364007) (lf 1144024264971190339) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 9371810772940340330536) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986864231) (lf 137998238859272) (lf 7986864231) (lf 7986864231)) (node (lf 3178789) (lf 936839987327189000) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 140750642249748) (lf 2483101701)) (node (lf 64324987412501) (lf 6420241642551826022428) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309215443) (lf 7084369475098456277038) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 138001997414420) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828892453707908) (lf 900806791725080606) (lf 891820484265033796) (lf 918828892453707908)) (node (lf 4362575925) (lf 7379454321087469649950) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 9298023804341949300790) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 1071964473856475204) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551816850382935736334) (lf 963877534721294388) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115943859833552900) (lf 9371909846634584522782) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 138551887888456) (lf 942181) (lf 942181)) (node (lf 141304224751809) (lf 1108015261108060268) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 7046766601) (lf 1135019264605519939) (lf 7046766601) (lf 7046766601)) (node (lf 15772262603) (lf 9150548923247225389096) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 127553751547912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 1071965570347876360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3277175) (lf 140748628738070) (lf 2617319431)) (node (lf 16577388711) (lf 8264952078723155656732) (lf 16577388711) (lf 16577388711)) (node (lf 120960574963908) (lf 112161863598126) (lf 120960574963908) (lf 120960574963908)) (node (lf 112434676557187077582389300) (lf 129752774836246) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5435940877) (lf 1134993975838007326) (lf 1153055658179723332) (lf 5435940877)) (node (lf 12684992669) (lf 7084333437505344225310) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 136351656640566) (lf 8389369941) (lf 8389369941)) (node (lf 16712130805) (lf 1130533262130511942) (lf 16712130805) (lf 16712130805))) (node (node (lf 417827) (lf 13087719478) (lf 417827) (lf 417827)) (node (lf 12027664485213765386246) (lf 7895981175048344272936) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925315) (lf 139651667968076) (lf 1925315) (lf 1925315)) (node (lf 3416479) (lf 78066667864072) (lf 3416479) (lf 3416479))) (node (node (lf 3020201997) (lf 1144030866671910996) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 7084360466799689891884) (lf 114912724082829) (lf 114912724082829)) (node (lf 1049465172316979368) (lf 738675560435449868) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293509) (lf 1062977062656868360) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006739467) (lf 3408255) (lf 9076545771971115532324) (lf 1006739467)) (node (lf 1482921) (lf 9371810766343270563868) (lf 1482921) (lf 1482921)) (node (lf 135804116164807) (lf 9297978767246163886132) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513108) (lf 140748495478820) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46731190509573) (lf 918828892922937388) (lf 1062963868517204048) (lf 46731190509573)) (node (lf 12953575583) (lf 7527091324072197799966) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 9371864829330008408128) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 1130533262801600592) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125906229502117) (lf 1135014321366990912) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 8264952085320225423400) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 9150593984532266614870) (lf 15906709733) (lf 15906709733)) (node (lf 3211543) (lf 17180033032) (lf 3211543) (lf 3211543))) (node (node (lf 7449468967) (lf 16643981379) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898083468) (lf 7896071249239915102252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429645) (lf 1130537656284774412) (lf 68726792429645) (lf 68726792429645)) (node (lf 3359063) (lf 8560172032700990390284) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1153029266276384782) (lf 1597573)) (node (lf 532521) (lf 7895918118056491204636) (lf 532521) (lf 532521)) (node (lf 6510223433) (lf 136350985551916) (lf 6510223433) (lf 6510223433)) (node (lf 13503584176538450182190) (lf 1071941932995690510) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 95118293049483) (lf 10469269532) (lf 7674728331454972461094) (lf 95118293049483)) (node (lf 1564851) (lf 9150593952646429409308) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 9150539922645040398388) (lf 778333) (lf 778333)) (node (lf 136905775538391) (lf 891820488761327684) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1302683) (lf 963865983540813870) (lf 9076861061328427384936) (lf 1302683)) (node (lf 1663171) (lf 112160789856286) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 7822338331533634011208) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099734106334) (lf 1062977065811017832) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322021408760414342) (lf 954875276826345539) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035271) (lf 109962437656616) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 90170355646472) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 140748628738056) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 1107999865461932052) (lf 4630618117)) (node (lf 11363716799950764785684) (lf 94568469331996) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1744981) (lf 7379562416274619760686) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 127553751547924) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154370575) (lf 918841536971112478) (lf 8560226106682844512324) (lf 3154370575)) (node (lf 4094074925) (lf 9297915704756752678942) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 7822338321638029361206) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 1107993270875504708) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 999903581552459918) (lf 1135006070465912884) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377215173) (lf 9371954882630858309662) (lf 125908377215173) (lf 125908377215173)) (node (lf 942147) (lf 9372081006510169096264) (lf 942147) (lf 942147)) (node (lf 9482770506747171569856) (lf 1130538762373087342) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15637749925) (lf 963886874261880899) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 139649252048936) (lf 1679437) (lf 1679437)) (node (lf 13282196222757368004648) (lf 130852286480392) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506491) (lf 114355115524104) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 114355115524118) (lf 4764852231)) (node (lf 12953510069) (lf 7896026204447548293148) (lf 12953510069) (lf 12953510069)) (node (lf 134155184283844) (lf 9371900848231422787630) (lf 134155184283844) (lf 134155184283844)) (node (lf 139104664576213) (lf 1130494776941264932) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 106505) (lf 878296496611885096) (lf 1153035867104346182) (lf 106505)) (node (lf 1564735) (lf 9297942726354516951070) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 7822320312737077985344) (lf 8389369885) (lf 8389369885)) (node (lf 141303956283625) (lf 1130537660177088582) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1466531) (lf 1144021519950659638) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 9371720700947792756776) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 117661971955796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 882783596853706760) (lf 3547567) (lf 3547567))) (node (node (lf 95119232770189) (lf 14362894422) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 8264952087519248678956) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 882790748511567884) (lf 7449976939) (lf 7449976939)) (node (lf 3260743) (lf 1108015258624950280) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597722763) (lf 878288799225069596) (lf 7674737337554715590692) (lf 9597722763)) (node (lf 16711688361) (lf 9150485866255372320796) (lf 16711688361) (lf 16711688361)) (node (lf 135254830145746) (lf 7896071253637961613364) (lf 135254830145746) (lf 135254830145746)) (node (lf 9298262528114529304756) (lf 1130511269750145062) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10182981046450943836164) (lf 954870334929666092) (lf 140751447720016) (lf 10182981046450943836164)) (node (lf 17114325175) (lf 9297978755151535980574) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 9150539929242110165056) (lf 8523604055) (lf 8523604055)) (node (lf 141304224719085) (lf 1130538760359821392) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113556504708) (lf 954873085252239432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 7084369471799921393704) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 9372062999808240975958) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 114354578178056) (lf 3375389) (lf 3375389))) (node (node (lf 131403384971431) (lf 16913031292) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027382927) (lf 7527172396562072010796) (lf 14027382927) (lf 14027382927)) (node (lf 139104127639757) (lf 137998238908430) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178841) (lf 1153035863212032012) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597575) (lf 3260771) (lf 8560226076996030562318) (lf 1597575)) (node (lf 12282405043) (lf 9297870667660967264284) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 7084360467899201519662) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773485231) (lf 140754333843470) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112710479093893) (lf 1116978477548462108) (lf 1153035864956862502) (lf 112710479093893)) (node (lf 1466539) (lf 139648446742556) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 136351522422836) (lf 778315) (lf 778315)) (node (lf 136905775440087) (lf 936856482887630916) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10478164980977407000588) (lf 1116988373153112110) (lf 1153056760912593012) (lf 10478164980977407000588)) (node (lf 46734143692805) (lf 7896161313535881281566) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101321425) (lf 9298077857433082495048) (lf 15101321425) (lf 15101321425)) (node (lf 9408965512754617893054) (lf 1130537662458789992) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 22542605918217) (lf 963882483530252364) (lf 22542605918217) (lf 22542605918217)) (node (lf 127556839325892) (lf 7822338313941447966760) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638257863) (lf 107762541953032) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 1044942872669356040) (lf 3309863) (lf 3309863)))) (node (node (node (lf 78582687194285503361908741) (lf 3309935) (lf 140753058463764) (lf 78582687194285503361908741)) (node (lf 1098981675319574692) (lf 6641611578635998052380) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327403610133) (lf 105564793733166) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415221) (lf 130852286480404) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222795) (lf 963857187447791646) (lf 1153035866970128452) (lf 11745222795)) (node (lf 8389107757) (lf 7084324430306089467934) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 9150539923744552026166) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 140754334285892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1843359) (lf 900827140072210486) (lf 1843359) (lf 1843359)) (node (lf 125907840311429) (lf 9298275992726942973982) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 9298113888429124780108) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 140754334695542) (lf 3187075) (lf 3187075))) (node (node (lf 11745468587) (lf 14227767331) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 6641611587432091074604) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196222757233557544) (lf 135250333057032) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408193) (lf 1107999865461932040) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 135247849783318) (lf 11208351879)) (node (lf 12953510057) (lf 9297978754052024352796) (lf 12953510057) (lf 12953510057)) (node (lf 48934106488855) (lf 136351119769646) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028053) (lf 936838892849070116) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1225023080049508360) (lf 954870334661230632) (lf 1107994367903858758) (lf 1225023080049508360)) (node (lf 8523358271) (lf 7379508364282998194206) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 9150485886046581620800) (lf 15101304989) (lf 15101304989)) (node (lf 1153058410315284712) (lf 140750777180230) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88255274378863047984037892) (lf 963875879145463872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503909063) (lf 8264925063722461151272) (lf 15503909063) (lf 15503909063)) (node (lf 7047258181) (lf 9150593983432754987092) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 1044913185854963720) (lf 3260681) (lf 3260681))) (node (node (lf 846771849111306380) (lf 1135024766928781398) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 9371756731943835041836) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 85221547114508) (lf 16040960235) (lf 16040960235)) (node (lf 3195211) (lf 140753998102536) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13624270987) (lf 783712100156727324) (lf 8560226089090658467876) (lf 13624270987)) (node (lf 516157) (lf 7896125283639350624284) (lf 516157) (lf 516157)) (node (lf 53332287348821) (lf 9371810779537410097204) (lf 53332287348821) (lf 53332287348821)) (node (lf 69827109511271) (lf 1130517866820010022) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 30238650327059) (lf 11544059948) (lf 9076861048134287851600) (lf 30238650327059)) (node (lf 1581121) (lf 7896071241543333707806) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 9150548936441364922432) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131228) (lf 127553751547992) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811120685952419553314) (lf 13422362691) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874309) (lf 9297978760649094119464) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 9372081019704308629600) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 891802890870751240) (lf 3490077) (lf 3490077))) (node (node (lf 1071961176664260774) (lf 1135043453861691459) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040681615) (lf 7896125292435443646508) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590573) (lf 882790748645785614) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359067) (lf 8707908114877520871436) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p34593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c95b9046a5730c342ca845d06a54ade186845f069d4a46948806ca56b2164959c75b00d94ac63699088a55f1eec3ed52ad90121e7a955c54d0c554aa62ad85baa54b4a942dd52a7a43e4a968fd8822a54707bc0c052a18dee4a7e303929d8a9a19ba949c30b0ad210ec196528d83360e741d08f8106ce0e5483e928d210641dc2c88051061a4a4c1a9929b8fa64a6642c875b252f01b494ac02d20594a4e83b845f208d4a463b1928f8f761f6c90f528d9f0207ec945c0d120154a26186834ea50f0344805922d03f607d492783e307a6078420282c509fe051a23dc30d0fae0d3a23cc479095e11ea942c42908ed4a0e317857d0aad4a062019082a4ff10f41965139862644e293ec04d021a000c036527b806201b2935c24524d549e61868353021249843eb52778b2a119c1a95275a4a60144939c82900da49c64048760a4df15c436d85d0a4db19bc111860ea4d7052c9335269a42e01b2933c58d00b2060a932c62f0d9e1ada931c10d0f3b1e74930c83d0ee1497e281835508e5461e0319186a4bb141c23b525b89ca11428c8c2fb232149661cc92578ae6172a8e5c2b5055e0ac45ee46798d3a472a339c3ad080d183e33c853f0ce5182e307853d0c154956321864519f101fe206840500fe0322929c58b0b7549462c08176a49f01dc052524d8c5e19c2925c62f0afa19c2924c555004d491e29d92458a7a18aa921c57907c6183a920c57922dd48fe42c87d3243d057e0a4803503aa057a91ec62f246548ee03b80c8a47301dc05446b98dce1b9439b46b58d6a151c35c523782a648d62d58198a32f0bb48cb47b990ea0a2c3e387b88f6321543d852338b461c4435941c183c207a40e080a6a46311d4358522f84d209dc33c522d80ee029a915c11b022a029a914c42b0c75211642d8844a44f05540e08026a44b1c443155223803a155a910c599243f0c341a8521d861a01741a9521b8f26211e41e8846a433054c2d38556a42f20643ad521589fe101a3c8c7912427216c3ae52118b72483e0c0920d9032208a905c7d310b21d6a904c38d06e63692903c1bf03f9481622188630fd721543f552038c5248060648406a3ff155c37486350981217e2cd85cc8e9f217c3a7880d0a2d47f6159830090a7218c36387518ea2214a195c30b065547ee42c87d2a3f305240af46ef8dc20aec37751f78dd218c426051f58abe0e0c2dd407d837e01f406451f38cd61c0a8f8c507026d02be28682fd0e3902ae0558011015d47be270833107cd47b637385050d5a1c6a8f5c6670cae155a24dc2bf0be21bca1e6c813102a1f0a1e4c3c909360f328f4c4c50916144a8f3c6e509c6197c38351e585e21c728f1c46d23c31fc43c351df8222145c21f81208e0b139c38251dd87661bac284861d0e3a0a642f347438dca1c0c382862f0aee155a3a0c00d0e861d028edc6e70d2a1c6c257863aa3b3146438791d790d6202a8eac2fb0e3d474e2b98340a3a315d40d985cea39f161c2de51cd8ac2057a8e5c2f70e314726356873a8897112422584c0a38f143c0a351c580fa07d406451c38d2614bc2dd51c1844e0aaa8dfc4e107d51fee18a83970b3e0d923a4c7490ff6125238fc6e70e3d46de18991b6a37b0c4c0a88045004d46ee21484c0a373152429d91b7869210641a351b589c213023b4c85b0ed120d642c883485870b0c0a34e199c32385c26051b38f2e20928d8c581008a0d128d7c8090f9d1fe63fc879790b61e423a6c74d0f2d020608d8080a35b20f43fd519d82a646728d5c4db075a106c1f351a982ce009a8d1c3f7234546760cb85a10b5a0e7a3c1d19d0f05469e30882028eb31e0c3ac91a5901614628d1c3f50405468637381990b4e16ac38f519f82a606628cec86d1015466e2a68670a333031c8cbc1bf04054656270844ea327460c28c51918dce1424314871ca31f054c2d68198a31b351c3918d4c8ed720f43b54831909a20c23d6c4db07cd1d5e3ab87aca3171b94382518990b61f2a8c3c5ad032d1fbe43687eea30b1de44065183a26220323f9c8150fe51fc63a887f0a2ef45dc5848141144145de09e9176a3031f3c4048794a2ff04f458e517d89ce0fb28bdc2c522b545e624a87cb10b61fe23bdc7ab10aa1dea8bbc13914dd1c663738718a2eb1f2c42d8824a2e70b7c1738c36a2e3190c15d86f0a2df177c303516d8f562154431516b837e07fa8b4c59d0b9517560df860102d207822e9c5d30a76175210cc1df0556056410c8234a2cf1d544335165810617a48ad51638b461aca8a9c2b922a5458612a915f853e081a8aec15502ae0aaa8adc1bf03c9456610a8bf8a2af0ec426051558dca0b443018706a2771b8489d51538dc2135c32186f0a2a344f4180514f8f7e1de64308778a29b059416481de8f5321843d4514b862e0c642605149890610942235147814205b40f35145867a009a8a1c63d08a1087e10f9141837e0b24155513f8222135c090513da2621efa89dc4d70de144e62be8346a26f1e3c40cc8590f311f163ab87c48e7f1cfc40c8538a26b0bec1768734a26710a4228513190c2217a897c7bd225b21b43c1512b90e61e2e40a878a90d721b4435512981060792893c2c903c11dfe435886d0f791d563aa877ea24b044426582b30241147608984f505ba04c228dc51d092e146a891c5e7054a1302890c3b30809) (ReplayFast.packedGroup 6 0x41dc0318067035e0e3c3b187bb10a2463c0f58841105616b430b91cf255d185e03386bd0d8a4214844862f24661acc84187090b0e185c29685b890a3214441580670482093c84385890d86470a347c067071e0c342c5805120e60d4a297c55d0d8a494a1a8cf8120fa0d442979047251a019c1c781af0d1e41a43cccbaf25321e625d7c0670b1a052c0d78181201649e2347c06702a6461c12790870d8611845d7452f86a2019c7c0907d0b6206e429790468c3700b4036452f80c614bc81641d9a10a422436c81d88a5f0134033838f035e00b403687630f761ff441588510c36421c2c486c308c216ec954926d092a14bc2ac9081210a10dc34790890dee1c2436c922f0e69186e42092b10c354ade05f8026a547117c1a952a182964a8a94dc153049e461a805c58d20154a562af85870b710d461a89076a4c7162c95352578b564b6a1a8cf8100a2019c1bd858b061a41cc1a852358bc2130230dc15300ce093c91a86b503d618a438490830b0e186a83fc62923a941ce033837b035e4a6a033d07f25923e0483f926320e6019a238c47124ad100620084c09037186429c883710b6206a943c4e108a149e60f792d6a3b313cc8ec5073a0fa0e14839482f90b620ba931d07700ce41f41bc8f80881b0eb42604409881212c42064839909a20e23e9c1d30aca0f1408347cb848a119c93192be8f6718643d087bb10811dc643687b305151d7e3b8883d0ebd019e03387d300c21f2a839d0730b3e4b72936c43f09291f4e3e98066a017052c0d192ba9fd313fc29448598c5e1ac23e9cfe920d201248238f8120ee1664186907d08be0d4c3e988590eb640b401681a300d93fa602f87cba01603447c0476d8ade49b2033c0671f011d860a9918688af1a4c97687a088a7114c25384568a671a8423c434786260d1a0fcc59d0b9907d625b84b108e5065e3e5885b00ba4b4209ac03b087a038c196810d0f92038642c876c80cf41fc0708067026a1b6c84285630ad242048399303256d04d6070859f00ce156497392950a6614ac09a9069009e1d8403641358b3e06d497190730aca4a8484040e1a5920382092c31300864c02070d07701c2066c02881a301a241a480581530b42065c1278135210d038683b805100ce15642958e611cbe034406b900b1fd201dc83e92f920d2054c2d081b5032a065c2e8904703f207d4126839d08be0aac1898043024a4a1c013812d01c249e2033d2c900cd4b2e1d6840a80cf019c95bc0d71fd1041e2eb85f480cf041c03392dea51715cc2e6526988b21ad22cac0e30219019e2d08153020e066c0cb824100ce0344805824f208e421c09a907720fa4adc23092cb0f9104d62d08153033606540fd90830b1e07ac974813521021f642eb92e0820f4a3408390870b2a41a482392950b2e052c12292690305165694a928b0b2a41dc06b8fe902a6398472f807707fa1004966907300da1d7442d92fb20f94b3618a857300860e541a2834707c2009c21684c0a56f01dc2cf831520fa4b3c8398043072a009c1b28401255b10c423b5281861a091493b92bf0f9f4ab43ec4595820e421c02881350fa621643ad929500a201b209ac595243d041e08380d101ae402c7f492b720ee41f409a90690296013c966930320e64b3c3e788090f3e06042c99280a6070c542b78043072a4c061f18344826b4adc09a52ff809a01b295bd29500a241f495b806c87a70f841e984c0a5bb15cc96e4107a52a041a92bc46f0981041e97f907720fa041c834804f24ae01b297fc10725f241a297ec503098111ee3b8883d08f54be694a804f256b488495a87d2820f041c09ad07720fa04d497192f8a5f71f2c9674135a0fa398472f80d101ae402c7f4813525f341cc01892cf0f96216c3ae806d251b013482341358ae60e5409a410782a642042ce830d00a2041c0ca81970482411c946806d000641f422f810d0ee220f43eb83530b224abe068908303f6402a946c1eb0ec61eec42080d1201607ec84185d7069f164430c41998b22487a083c0d101ae402c0838fe8826b01dc0a9831300860d141a3802707c20f4c2168134820f41f4028834b0b3a041c839839d0062172c03685710eba421442d87cb2525041e83e807706960c340a9859d062615cc02185cb004e4a340708199247609040969047020e117c3ba92af069d04d62608503026a48ec28481870d694a3e94787a0a5ef16842e652f58d2a155a979c051257118ce31982aaa5e3142438f42538dee1cd2128c25104a60aaa977c3950b9d4bb63dd8850a5d7216c40d8538a5d315bc973c19b0b994b960a981969093216442452e38b3e0e542b985d0a5c31864404883ea5bf068c83452d18faa48823b0c76110121e7c96852d7a106100c80552a18ade4b52936c5df0c11076696b92a10dee07740ec926d226a0aaa96ec3950b954b6e1278196a5b30c2c018832ca5af4a8437b81bf229a183a96ac1b50b994a7694e8604a5a718bc37b866ea4af1d7442d87cb25a6167c92b52d3872a4b3c83952d183024b3696681ef2105495e967925720e54b3e1858031065a10f481652cd880607b480552cb90b21db408680e320594b2636e9088a58f1de43c252c5838e0aaa909d2130f954b0e0189292a583052c2cb824503054afe0a5859903054af64068514a57707b40c04baf84ce2eba95bc7630f76)) (q (ReplayFast.packedGroup 6 0xff420052a18b264a8299dd02b01a23f5a99ccfd7208300b482046d78ae21b5c2e553378ada0caa99ac36f243d4cce1d785e68ed71dac07d5331887a4c4a98cd2bf0eb542ae7eb931906de010c86543958b3e0e5493750959fae42ac998900300824252998c0d71fad4cbe2d68194a1573f5c85590958352425298ccfd706ce0dd41b79318a1573f5c99781a321554cbe0cd8fd7035e445c2ba85a102ea4cb613985cca6570dcc2dc5329865645d42dc4035806a073c8fc53278afe05d2992c4a508ed4c8e2ba8172a6431e5c41285b8a63f0e245fc52fd88524bf298ec7d10e9a058298dc43d06594b2696485b8a63343fc865857310294c5e22f837106a54c562cd85caa62715b48fc918106594c462c08174a61f0a640f2530d8b0205ca3a4c7490fad1e4e28184728ed71dac3c952678b1a499a985c58d034e06021f7c04f034e186a1f4c3e909520fba984c59900ba07bc843530783f6169c8cf508183f64202982c4330c6e039a3bac05b0ee94c0e3298556a603202c28b52e98a2e1e94406452d8a5a4ba28f6c22723d94bee0e38556a5f312bc25b840aa5e7118434952ed896a12fc20352e983e21862973c5450c094b862858136a5bf45d42da52dd8b3615bc2e652db8dae48a296bc5710b3a1b342e652d3875a0f92968c57906914b3e08e8146a59b136422750778da641da933d26724a1185e31786cb0c2d4b2641192bfa3f6479295dc4db07c94ac68c492af904a16f22b4c56906594aa636e85d2a54b142c17a8136a54707b40c0529f851a095294cc57306894a5e2ce86d50ba14a3e20583ad251b01ec0535283887a494a42cc59d0d9a2162940c44f096e0f9a2dfc3ad07cd16f62df852b0b7949fe2bc9068a4fb166c2e752798a1a04da93bc3b1010145861799160a4eb15bc2e75267a41a48c292bc7bd0601494e918855f007620948c4832ca4a301540f6858d030148c62af85b8a45f16941b251f38d7e16da3e7c7cf2421477e02b9170a10f421c8f251cd8af20d128d0c4af096e101a8b8d1e50b3207b48435123895e1142843c7db0f420602840c5a7032921562528854a0e7156c2db504789fe19ca436c76b001921862d6836490b7167c1b248558952101a427c4cb23bd21362d5923090870dec93a483d8b1a411a410c58d20e51f2e02e87ca903f054c8d0481d8dd6448a40ac313210d14be1bb852e90270c4c941480980ba4a02403c30d24ed20160a491cc89371b8424d48038dca47ca090c111024104be089812e8267044c09946f58dc21bd20b1c14902c505860a4816082470444091411f8222047a193c30b064d0ca61858328865f0c2c1974131822604c20c2c14b030905f60a5817c86a70c341a94181829606020bfc14b02fd1c2e371870a8e1b1b8c38648018dc245c2378c6e10de11bce37086f28e1f1b8c38747c7870642021a8c6cb06a11e363e3878c8f031f1c3c047b5902a1ed23ddc81510251d8e3dd87628ea720243a9474b90121d2a3ecc8090fb11dce4048772807f210c01f47e790861f9a3eec8430fb91d9642187648f5721543d547a590c21e923a3c8610e8d1f9643087e48f6f21b43db47af90da1eba3ffc83d109d0eae42683aa8f47216c3d14539904214e23f1c81f0a711f8640e85388947201c25147df9006128a3dbc7ff09451ed640284a28f4b200425143ab8fc20eaa3d1c7df07551d4e3f183aa85171edc14547478f6a0a2a10ec7a5043906f63d181bc807f1d4c01f400d8e8e00323a2c74500191d2e3a5800ca4531bdc2bb929ea4431534303419980ae0662908c05d257d483e1bc92f2a3e3054492851ed8dd248a20afc56702bd479602e9220a3a7045c8f847058dca1c128e8c6e723c9471618991d2a38716848e851b180be4712073c11901cd18ee374863a8e2f1b9c38b471b8dce1c6a38ec6e70e3906560a981948327054c0c9412b822a04aa0bbc15102ed05d60a8817482e305440b8417382a205ca0c8c15303210d0e189834286930c4c1a445e78dd6179a381c6e50e051c0637287008dff1b9437f4365862a0d92115c157045510d618c8434826f045c09b47078dca1c1a89dc2c122750d16189834486830c4c1a0507f8a1241fa8c7c2f723d902be37380aea30f018c8c75155862646c2844c4e722a9421e1eb8344869b162c18692a50699421621484729f030e0c7c041e98e76197c39c41e383c60a440f450838952102a3cec059029616543ce92668f330e0c3cc508180761e62823c1a5208d41f62ef8604824b15e4092421f85e6087a3d0c7bb0f4141de38886b4a0e706940a591cf03de483a834c3ad07d5185e2d18616a08f052c0f79210a05b177c890500b8b164a3a7c0c03b23ea45d43cc4e61a54e16e272fc4b708f92ebe281847690a3054c12785ab032521061d684049057054c92b47fd888620343f4c8610fd11e66185855f24fd1dd618692a28d1f052c0f98180865b0c2c19641838296060a30bc7110d610d462bb92d283b3162c90f40679f0241f41a881d900ce06bc22c868f20ee185c834928d071e1e6230bc067071e054c8c3824110a2411c3dd87630eea49f20eccf8120fa0d4403385b10372411c033838f035e013494b84590d1e41dc0318067071e06bc7308e5f0ec61eec3fe882b10a2463c30b90870b121b0c2dd92a9092a15642ae9081086e076230bc4590d1e) (q (ReplayFast.packedGroup 6 0x12fc08d8119237a0fb40af8293054a07942eb88eb168a375c6c485650f66374c0ca85ad0b4237646f0836f00a206bc73047b383461eca5a2c1d3168a0f146004b4583a6367c5a28e75032a168475381af16a12d160f781a3168923ae08d8119237a00a40b588eb1786035c6cf4e25871e3a8a5e1c1d3022a0f142b287d3178628cc5e8883303de46bc195832f01e238946c881b3070e38da475c19b0bae36243d981b11ba51ece0f78593009e1ecc0c0415f85260a940f281190536046c0af927302a20564013923f27e6074c4758de91ba607fc0f7891ca47f0a4c15281e5247d49ce14982a503ca23cc91fc11902364c8a479c8f327de3792479c1cf03a6399a0f8c8f303e207b474548f3897e12d425684bb1bf607bc70c48e98236045c064415f85260a940f284bf02320a6c256811b24e64fcc0af81fd247e4fe40a891bd004e0fb418a88e91ba6371c6eb8dd900aa45c41b78d8891d3074c47988e8a7f30a6c14982a503ca49cc0af81fd27e612fc08c84ad02364ff40e993f911d2009c18983ed11e723cc1e28e7503da37fa9fecdd31b8e373c0f681d111d14fe614982a503ca4fcc0e988fea47f49cc08c811b247e074c991c90127fd48fe0cd932282bf4fcc14982a503ca49cc25f84ad07f60fac0af819b247e4c8e6e9819d034a373c9918de0a47f046408d81d311e64fe41e191bd1cfa0674033415f88060fec08c811b27fa074c47993f907860c4c8de8e7d1d82009c033859900ba150c0af83450f1e0d9c91f53fd87f6046408d93fd1b9e074447993f906264ffe47f8026a7fb0fec08c811b02a246f401393f913514fee16e830091e7046408d88ef11e6009a9fcd3f907860efc6eb53f99bba0f1474e53f7a7ee06740d48d9aa7ef39540d18d96a7eb4fd41fa8ecca7eb166402e92a307f6384a939c1190236054c013927327e7379406b8db2a4e749cc47553f183564c869908804a4e7074448048eb8a820c5418988eb03a62402475cdd71bb2373c2b28173033606cc6c48de100620e1c028858b24e616e2474c119023623ac4748026a7df07446e753ed80da03440288dc707ee3762401c4e3059a200a3a4c45d0e924ae20b8c23d02e1025604a8122a7d70c6418a8474a7d315e42bb844ca7cf13248a886f2a7cb1a8423b53e38dd617962f284c0a7c313cc371811109961e929efc429089d4f7632c86690aad4f6e279934d23ae145a9ecc5470a7619d29ebc4cb277d4d36171934ca7ab132c9df93d3a30a145a9e8c4cb277e4f3e8c28518a79b15f41a393cb813e04aa258c4b7096211da9e4c133278f1e0c28b53c590d644b4174939d02661844058840e9cbf140c72f840ea78710a49e0c50306aa11d29dfc2bd011e048a9dec4f309ea2c22177c2ef05fa1cea9ddc3ad07d94ee61c0837f1fa54ede85f8fa5071a43229dac2d30e054e3e275938ea0db3e1c84881a720d94ece2818361081d4ec63148200a75f0bec102c69b0a0a1c6a100c205053208029d6c69b20fd4eae17d871ca753190c3228d24832716ac0c953a7899220029d2c43101cd4e8e163918aa743129c23b419180be06429cfc76108114e7617484fb0e1d4e6e28291d081030ed40405399857e0af453c53438aee4d0c30452ab8a8e4aaa3dcc6e30d06086c3dc870ca72f18d421a51a78162469a9cac57f0af61c1a9a6c4f326994e4e1a5840ea7231234223538f85a6462a24dc4d3093545b6325916ca71b1cb43308702a6e713dc9b9538b85be1c329c4c2bb0c961bc29c3c1bf05f6080a9c2c65f27051fb62bc83468eaf1d5c3f6538385a21cb49c0c4dd0e054dfe0bc8248a2db0aec8b686f08f0f1ec43c3537d8afa0d129bdc5a703254de6435870ea6ef10b407353758f021fb242bc7c510ad4dce340870ca6e310a423a536f86be155a9b6c05f004d4dae1b08478990319043218c80a6d3219c3dd851295a30b9c1748ad0a6cf121c28d536585d21c349b1d12b02654d862d186b0a6bf47dc33a535d8d061a346b8516da2da08da9adc29f03c14d66214844ca6af133c32086f0a6ab190489d53538f6a21ca9a8c68d0e194d3e171934d8d061c329a5c3c70fce1df29a4c80117b11fce3f98872a67715fc0b8486590ca1f9c1e552ef83be070c302504d830e07f27bac57502e11e263b287889ee741347ba805d00b63dca7bad04d1f1a01647ba504d809a013c028904ca417013c1bc859900da482c1a940358ada00d28bcc43d007645e419650ff8ae64bba7ebc27b0b9514b6296933b1fae0fec06e90fea68f16640c053458d7a16f2983c05f260d484e2b085b88f3300b430d92130f3115a62208568a103017c84053438a9a19d29a0c02d070a4c6a801c58120054ce60ca821f25c944760218342a22f158401a510b8b0201141a450e5a4e220a42de50958a9a14f433a50418ac2161c9908034a057013c9505003808a0d1a296d003222e3f5c296838f22151dae3b581608a5b4ce484a8fd7208240ac025806d208240ac88e9003222e161c84a875b24e220d4414852d0b71410682090e507ee43fc06e8fd6a52307cc98550cb87262052820cfd72082432a730c5871cc1432e80191171fae014488e8587252142ae2b6931aa0073f5c06e90ff01ae400c99e90cb00624cec1fb90e5215644742c8805125234254948533fa47e1e3a99ec5730732205602188148803) (ReplayFast.packedGroup 6 0x378613992dc9baf0a9414d811b022e032420181fe9b9f0d2c6e74b919b861bdc6dd4b4b873a2e42416c153036a20b2479c8f31d460e0477248f3870a0e2c74e435189f64d9201ac03506a2362406d8da6905b15bc15084bb0bbe4b742ab86db0daa18ea1a8c0351059011e1fb8e0e806b0d446f08047169612fc25a80350b3e103a01ac047054a2d2c149803503be057c2b78eb302a2046408d8315072e009c0b385ce808f046c08c8293054a00d40ef91bd02be15bc5a5829b022e03240ff85a1238606cc2e68267233900d60af856f16960a9414d88f3006a011c20c80d71d16375c6f483f711d200c46ec81ff00a20dbc2c885a1243e173c3ed819b0ec637b25a7c5a1169d3ace25f84b5081d2ff68cd8606808f057c2b78b4b097e0a9414984b5053612b4304860b0a8a011c38186dd0b9a172c0da839703fe23a4207404782be15bc304854516960a9414d804711d207fc36d92d4808f057c2b786090a8a011c0cd86db0b99011e1528b4b0536080c0af856f0c121514023819503e22d82023c15f023604642b786090a9e154401388f3036e011a479c56f095a12ec1ea839906821824305854511d6496201acb4b1b12057c2b780350c0e182c2a288f3036a2ff25a7c1b5032923ce152829b03fe23a447940359b3e36dc2b782a5053612b425d8035169e366c0ff81ef036e05c46dd8d9108aa110462a4b4f8b4206cc2e68f75145f097497240359b6e15bc14984ad1b2e00d47598a2f1d6e365c0e784b5097606d44158dbf1b2a11dc6d58461169d28be6cb81cf1b6e0a9408a829b1b3607fc0f78091145d00d66cb85850b42167c6cd93f71b4607bc02e8035205744dc0c04eb3852612b475980351d6f066c2e686dd0db61c0a759c56d006e1e548d780cd065636341fb8eb31b452d2e75b8b4b1b1137866f080d71b5d3b6636e85cc9dab0a9414d862b07f607f275bc3fb1d153ace1b58daa9c17382c1b783851d89382e74b83791d4537c61fa8e0b070e0dec6f84e0b9b460db46cf43519c160d447598da7071236aa759c38f071a3b92705c3511d660e3c1bd8ddf1d8a0fdc0668e0a9d670d446c480cd1b1a0fdc6d183771b55385e0258e0a86a30d446ef80d71c2d3a2e06880d71b8d385e1a88daa9b9f12fc25a840486a3057c15281190526046c70b83511b12367c2bc91bd03be365c0d5911720821e5c6db88250bbe373c3628dbb1b861bdc3034dcf823604648de8d97035616f21a8c3511b9e035c6eb4df187ea3a5a6e7c1af0232046c8de80d71b9e00bc2de882924e237b69f6882c86a3057c15281190526046c36286c31d1646f40ef8df106a2035c6f64df181ae37c21a8ceb306a23ada759ceb31d6f035c6f94eb38dee3aca416c0d710593ace2bc83130232046c303860b0aa24512745c4ad09763acc75d8e8b1d6d385e0af831b1daa1b143618ed9035e385a76cc4ad097636ec6e18dbf1d17113c1a84e17a056462441292311daa40ac8c48825252a1b0c36286bd063612b425d858b0b1a3a2c2268e17096a12ec7688ed91dbe39e4388862f10993a2e0af8e8b1c2f037470b521980a20d4a76aced5035e4ac48154e179c2e377477880cb0806381a70bc3f507ee37a40658e16a0571f1c06b8dc89dab157c6c48ed5033606946cd902b0f8e3642815c82b1b7e162496f4ed59daa161c2c4858d1b6e36fc6cd824f260e23ca76acf811b213abe2ef92189d173b6476f83511da939d61898315073d38de2bc8e369cc3162436185ba9c7f046408d8553249138de1ea834497fb10642e748eb8cbe11420afc15f11d636ca5e8c3f71c2523ae0af80d71bc90d3e1c28f0282bf057c1a78d8911d62d2e1fd88f3819a3632475c1d305260a940f284bf095a0fac6d383c3180120b606e8ddc869f035c0af834f01a2371a1a7c0dd07f637720b5c16b1d820e2c762416b86ea0de4772415f82be005400b8293054a079425f84b5053612b425d881d02d607fc1a7819b105a06a40d788f3054212ec6e78de10aea168441588ea91e7035c4164833906646bc19548eb8aae05c431d482d869e066c152829b02d607fc25684b5097e12ec40e815f002a005c150882d063623cc0d58daf0b4215cc41585570c7649bc1ca8399080920b66c4816b1b6e175c0f58d9f0fa620b441a8b4a869f05ac0af802911d60d3c47981d10ace47e43c788351b6e07ac2eb8b4b8c321644152829b1b12368c06d91a31b4d0d3e15281eb053636dc2eb8d8901b61f4c6d3882d234620d41a78da291e7367c0228d9691d705ac0af8029169623cc475856723f21e3c41a82a5053607ac06e80d71bba37a48d185d70c3216446ec4b4b854a0a6c0b5820303d6046408d91bd01ba035c6ee8de91696468c2eb8dd90b22014430c921f0fb220fa5a5cdd706de2d2a5e1c3f71de12d2e6eb8dd907020fdc6ee48eb81ae373a3d9c4f5279105ae0b5811b022e03343d980c91b191ece06b816b82be05ac3d988f30052373c6c48567035247e43c7881911d62d2c8158dd29697373c2b38029035247e43cb8825169606d46f04b4b8b0e16e41c78dde968b01342ca48eb85260a940f28b508f6737a406b8db682d7057c14982a503ca12fc08c8115095a12ec08d91bd07da1ecc7578de91b6e38fc1e281d3146623ac0b58bd101e2113c5fe48eb9696068c0d78e8b1e3616840ca47b3895a)))) (q (q (ReplayFast.packedGroup 6 0x37d488b80431d3a03441fb8dfe9beb021c3a680dd178637d40af8119023638648de8e1700ce3bc473e85611bf138666eb80d11bfd385e2bc90ca9beb057c07b800f24552f0e06e874d010e057c5e1800f00c207cc7014bc381ba1d347038df50abe03743a68dd701a237ec5e18df9809e20f26fac0dd0e9a021c0688df91c620fdc6fa4df99c0e0c5488b804110b2057c08a80d1178637e42c388251052494c8c4879724e210f472a806d0156385c0e483f7100a019a703c40307ea380e0688e069bf34a545e1c4bf096a12b425d8bc31c311f462c685b88e9b021c0af8e3b0e9a00a4018802f005a1f442088df907c638a26fcc115023602b40ed8e031cb11f460af8115023603dc05681db1c411d3642c815f022a046c6fc80dd014e07cc0528e550392076c3e8874d00cd39561db8ded01ed380e1d081249bf3057c0078df91caa0edc70191891bda037407b4df98082003c42c81c91c061e5c40280d101ba37e41fd80669c07399c3ea80d101ba076470183fb1d81399e08d811700a2013c0258e791c0607ec0644e55822a02aa727c5770c111d363a688049c77021c42c815f022a037471d80510b16393c77883dd03e602ac0148041039239ac99f88049c9f162c42c815f022a393c07b922b015600a40218041039239642b093209c9f162c0288859254e4a5271dc85902be04547688ec107ba07cc8a280ab0052010474b81c91cba4a548d988049c27076c03340f787ba0f8c74e402b805603da150c2a11bca1d0a150c4b505360a8425d863b0dee1c6a6f6c55f065537962ef92249b930e4c5e84db3a3261bca5e8c3d522a921660af819b10b236cc6e4834f006a373402f8bd09b9306bc0d48e6297a32f446d9c8590336021c6d7834f0356365a5e8c859035e0344707485990b2066c043834f80820d3a42cc19b27ee168442c87991b8521669fb819b0352168473787998ade3b622e8c7990ba236ba3ccc7991d06067c7314799834e06b472a45d19b3606846cb434f8af6076c0b941f387ba48aa0afcdb31e0617447668051069e3aac0af8e67007a07cc1b384b50976393c23a8799035201b23ccc1f30ba20d3c1cf8ecd1d56057c733856d007a0d9c14984ad0eba1d6c8c491fb25860cb490787751e5610dc79785910ae218bc36688591e4e19bc388918a8ba338ec0af8e671d663bb40f983971e2e06b4781834f1d560d9c3cc804b17a1057e2e8800f0082057a2e8ceb31dda07cc2e88f171b660e5c766805106ce38ec6e4819b0366186c98c8e869b93174478b8dc90aea08f40ba4dc99d663bb40f985d11e2e36cc1cb8ecd00a20d3c7558f030aea0d9c79592c30f921f448fd8763241e3cbc2ce8e3b0c36066c6e445d19b660d3c75585b102a207cc1b38119023617447668315222e009c7818ded00921e6471d45d1835e162c028834f1d5600c40f98367256601441a785d11d551dae2b582330ed50d3e7598eed228a021a0f9c1f3069e017c8158e12869f36cc7458eab03e63acc776902b1c2601848a28de500560d3a815cdb31d163aac7598eed228a032c6f24e8b83e640ac02f8e8aa05736cc018902b069f3a1c6d98ecd069e3c0a815cdb303e601840688e12869f068c1a98e4e83e7057c1a78f171d663bb48a28eab0abe410476683f51e4e07cc01480411b66399c1c381ad20560cac1db912ea0573acc77691451d564624412929483e70d3c78b8eb31dda410476683f51e4e161c18a91451d56157c08c81150236029488b802707ee072474381511c26399c02a81f3007a0684815514580860f5c9155041869e3c5c7598eed225e0f5c755836d1d663bb489783d71d560edc1a78f171b66157c2c5803120820caa897c2a50526045408d80a7015601040f0504180a21f242e8d1fb26690d3e6d98eb31dda057c99e8eab022e41042e88e87009e068c1a78ecd06de16648f28aaf0fb61e840c081eb016e48ec709434f9d0e068c7598eed267a3aac152829b07ee0fd47098f27040e07cc1a78b5a8ba341047598eed054a0a6c2d08195234641042d092e51d663bb40af933d1d563b341b78b970352399c020857502ea09742e85041a08206d4743504182be38ec8978e6703363acc776804f20821f2440c92a127ea3c9a820ceb31dda4cf4755856d208144be0cd8eb31dda4cf475580310232046c0a880410366009c7438315009e3b341b792b4832f065c99b51178232046c0a98063004d41069a08f02a05740ac8fc4f7583c23ade25f8115095a046c05580a500860f92759c0dd1b653a2e70980d11b65389627d81329bdb3a1c0d38f169bbf156c0d385b89bbb135c16086f29bb344bc1804dc7870e38926c4c063265d036606c8d890196033c6d34d899b12034c6ee40d99b1a371c06c8e069ba7045408b81469b9b068c0d78e829b931b542e6486d90da03ea2cac69b08e5021e04380cd01a23622043c035010e36246e3806100be37646e98dcd034603dc6ef835388be482a07bc02d1b91021e06b8d8d01ae36ac06b803500c2368c02f8d9b0b32052c1868d9501b6369c024800f054a0a4c08a84b50976117c23a8d9101c600cc2ca82451b7e37b4745879b0f3e1da43a087d9010a021c1a980f7146a0d9c1b5843703ca1fb46cf4e8ba5420fec6db4ded9b36066c9fb81a51b5e15d46f4c6d503f116562ca87738ee61e7c0c1820f0309) (ReplayFast.packedGroup 6 0x1148f84e5d8dca045416987070bfa17dc260842f0aad396643584fb1c6e19ec23b409589aa025272ad155024a077a71dc527084138de174870c9c6313dc9a84e2d8a020bdc38d4e29875a106c2054e21868213a49e64e1989a24efa474c4d511d1385e17c80c7026d384e2d4846f06c9383e27985169c1749fc1f34e07a75a380e39e91909bff13c426585169bf7136c20d85289bf3478c0984df5853237c614681e090db01bc019886c9bcb0eb427390890c0645f41f581e30afa01148db866b02e9375e28b8dcfa3ae1c326e3c2f3209936fe28682fd0e3536ee33284509b6f07fc101807726d9368e15a93569b3f135c0914d9b8c461a6438b4d97875a106c1f54d95824636463c088690de5363602f9236905b20b42054bc3899614625c8c6030e092d3e30e855691e71d6409948e98122048a416d23b00c21012404c69925e91e8617e92788edb01040ed817687bf0f441ef84c08ebb15dc757474d8062157c2c5806d10861d743ad918923f60cb424192188c37013c985459189c20eb497e452b8a5606bc0d1900e8a573d540d28f5e83f73d540ce8f52815b046408d80ac83e7162435f85ba832f08cc0b0416b883219ca07bc6c50b75015e32f870280930f54302402b8056015c6d3804901aa363202bc049005636ac043885902be0a9408a829b07ba015c0fe820302d636bc07b8da3062a445c70b80290082367c6f88d911b2e02ac21e81c9262503de015816b1b5e057c6d5808706ee162c0f9804301ed05ae0af8049054a0a6c02b82030bbe07f4015808707ba36ac42c856f032e4cf41fa876d0c0a365c6cf8da3039200f41b5931308762e4202bc16b03f62d3c01580491b56021c42c815f1b5e015c6db85870a56368c70b8d9f1b220e0c941452b897e12d49c94057805636bc0fd816b010e057c1ee80491b1a36ac42c84b50536177c1fa85a70c56368c8cf805706ee162c90f87d9105214bc6dd85770c0a1bdc127871a83f700ac0248d8d1b5621640af8d9b00aa07ec6d1852b1b5e0ddc8b8452b8056057c6d580491b1a366c02a81fb1b46021c42c933d1b3e0dac8b841fb9b36021c70b83f51b3e36dc0fd8bc31b5d07ee2af8383107905ae043815f001e07ca024c08702be05ac00781f3005605ac0308da31b56365402f8d9b0b32012442c815f1b4e0dc49849317101236dc3ed8dbf0f42168c9a381eb1bca370a0b5c02b1b56021c42c8117247607ac2958da702d6366c6eb8da306e207c20b5c52b03f605aa295c02b1b56021c42c815f022a0f740f983f7228a02ac01480411b46367c0e48d911b2e0dac998416b805636dc6d5808710b2057c25f84b5095a12ec6d38405062a445c01480430082367c6c8844f1b2e0df421e856d26260cb40b581c9231236ec41292951b5e4b6c6e142a185423b14760837d1d2d0a861508ea306e23a72150c36b06d23b920c0c56d030107c602e8df4830300f415040f781ee367a0b5c56904664c7207bc55f02be0f7442c811503e602ac0148041039236446cb804726261e543cb8441235e20946dd85bb0aee1af46e186f7007a15b499b832d076e10dc94e4047807a15b48fc402b82be060401580f7008e382c0f8816a81ef021c18a8181222e03dc0d9c0611bad03de015836702be049407b83f511e503de25f84b50816057c0c081f280570604015808703e6057a015c0f70056037476040f783020c5488b80f71bae186a07bc0610c3500ae0d9802b01ed06ce0af818101ee00bc01881b30e9a39620d9c15f0302045408d81db014903de0c0815f010e07cc07b8dce832f06cc1a740f7810e0d2c0af80470ade12d42ef852b0c0a181c1db83dd03b6164433981fb01ba39f40cb80f683f7046c08b81fb00be032230dc0dd1c05164606e80668a570604043815f022a046c053860301490e6600f9222872f106430242a1865646048fc41f1873238da0c0c15f072e06040f8800f006a0104021802910b212fc08a84b5080a0f7405581c905420144036875d0eb61e5c8fd921f0a5616448fc8e6a85433a5c7168e5d26623b120f8c00f006a010c705418182be011c0c085a1002e20b20c0c18102be011c0f882a11b8d07c600788e901a237ea0c0c397001e00d4021804710b2057c0bc804f1c16186c15088e903e237e43ad8819254206042cc8ed09bf300a403642a1801e00d42ef859b1daa18a4150461b801e186c01a4df58b32421a474c2a5053607fc4744397801e00d4023815f072e2f0c30dc0431bea186c06e8e308c37010c479804f008200a442c861b0eba462406e806721563b92150c015002e15bc14984ad0bbe155c31582a10c0a02843034df581ba3a721cbc0470b3e003c0af856f054a12d414d84bb1bea37e41cb87fb2346172c9f291869bf337d4023859f02be03740da87991df137d6023815f1786371e06e8e7c9787167c2b783971fae49d2023c15f010e011c1b381251b8e011c043815f06ce049475383851dfd02b60a88041004d011e05680871786037406880471dd12f0e0af8ec91786398c0208df4978701445e18ea7006221640af81150ada03740688ee91c1e0f741fd80ab1e3607242c8933f23f137d606e81f31dd12f0e0af80430e9b0f8c91540ad810e057c08a811b0e9a03745e18029006200bc01680f71c5202b470b8e12978703743a68e07010e1d3406e8bc3062a)) (q (ReplayFast.packedGroup 6 0x44437087850f1644c4379913b0bd208bc0f281bb051552362ba81e2a9171e044349152a913140c94253f78b4246f25afd3f716bd521e15c84d101e204828b6c4d701e245b2a42c7bf29070b6418051658582135c3bc913122c94b5617492d49e2f0b8478b54818582135c3bb885d22cb367c8b286f2a6231de40904787808a4c42125c10509f2092c3c381308ef71dec11b547fa6163272a3ec6630aad1bd626b82c10dea367aa3dc1e503c251e60209326a8ef008c00a80a6a87350e43de51178c3e445aa3ac40f06aa1082985c26b261551ce00c800f015151c63929190a8df13ec1748130a8db0b3433584e30e0d38961748e24a8d713841f684b708a951a61ad83a0a8cf071404c9276a8cb0d549a8c50326a1518e8c08d04a8c318440588200a73f4e7c100545f86624652a2ec5770c0d516e2d586b6a8b321d43875457838a0202a2ac15502a607faa29c3b325f95146282871e848f1e1c1235363a73a0ba427d9362a89f15ec30352c58dd64b12a26c6210c4e155aa25c5450c0d090e17184fb1c6e090c0985449827a2cc2609cbb10426304aa23c20303fa169c97251bb89c246eaa22c6610e42399aa21c4e905964f2aa20c779277d50fe3f98468a87b10c4260536f881610241d9936e97e3199495a447d8cf611f25e3cbc717e150ee41285b6a87321ac71b524f8086493aa1bd13d227550d627083e4a86716a4359446d8d0a1094241810508d950c62d586b2a4ff49fc77646f58f021bd2a17c2e505ce2cdaa16c4a5089d50ae25c84ab089d50a63bb82e7225a34e2a13c50d22954fe62cd93f8a84b453c18054238d0a10946fcc4f91bf1506630e9418a84348ec007922ca1ff43fc68248279062209aa0fc50b229550761a4910b0086077a9c4c2c902da4e22a0dc5090e3a1c6c30e86a4a833188c9ee5417841e3172a0ac2c111d1504e308939ca8231a041a8540f858244faa06c35708114c2e9858d04a8170b2491154098c5241fc2d59218a80f12ec25a8474a7230ba49c85405880611e2a01cf97034a3f4a9d6c0832759500603e82aa9b2b0b0426b8d948deb21a437a4e1f9b8a034470f53ff817a4b829fec3ad081d4fe62ce871ea7ef083c5d853f58d060d429f9c35527df140c20253ed8ef2367a9f3c29f03bd4d069a08f96a43f140c90f4ef989ca3be20cac5ab00be06529f2c59d0d654f3621f886c969f14246cd8b4f0e394c1e27c82e91c62041498353b585ce4dca915c1c324554eb63aa8d9ea72306fc0fe916b016218449c88e24a727063c0ff5391a2564e729c4c09d03bd4db6272812aa6cb134c1e186f2a6a3468423a53478326461c23c53419f1606847e9521ba436194240fc50d05fa207a99fc2b50de14cf6356871ea66f19ec71b533585be0c02998c62523a94cbe1d683ed1e4e400a995c35707394c8e0e3922aa43f487c23a45e7876618742f3532186aa0e7298ec13916694c6e02180a4a633452c3a15317a0fe48642d581fea6270bec31281ff0b5645c2986c2b311d14c2e13790fe90eb40ac43a40fd86aa102207cc35d08f1000e07e800301f14c1e8958130a5f7129c25b83ec982b085460a52f582ae489296dc2df22a14b569ce91a71c494b0e70b8146a46f18a491b52b78dd6070c1554d3989f634e2929c69d24a5488e0519222817b030c05e52b58852496a959c083237d4a9e26b86f2a09b413470152a385ca04ca94ec0c5256d450608c822122814a4626b82c124fe048205dc0c101754a0e05b82e51fad49fe8b3913aa4f305b4916527386624f7a8cdc4e1233502f605e8026903f207c02f87a0a4cf084462e52538a121c6a928c29f05220a948f140bb8176009a924c2230c7548fe4f289e90aad48de17d9198a4570ecc2f352258442009a61ec4e106623c0c2264bf197e2082c61e4d91857e135c6c88eeca44713a409546ab869e08fa352c6ab0d49487e25b8404a43307fc8de82029d6f1b9c8ea84c10b5218d423786b6897f12b425f8eb707d547c602183a2a3c7457497d82aa95e30b7416c8af0978f084410a8bc6a3b3017c41551bd80be4b928d9c165037134e605b8132825f04140974a87950e23a469c519f8a7e14ec35b4ba1974223a4514519d80860d228cdc33107c9460610a8c12847308e415551718a1a0bf438f51178c4a155a87fc21717611a963528556a157070c999508788320fa2826c69d20fd410616c9150a0571f14180500fa27618f42294fd789f204ca797c77911d13cae20c91ee9e4f10648344ef189d20b3c7784f1b859e028c8ad4f17820a13e40984f03896e0f9277cc2c91de3028c0954eed89ae4efa76ac33108a53b46281840a9d9b06fc0f04ec986aa11e2762c6e323b11d361b6874c9bbf16346ef4ec1856a4f9a759c4c527213aae2c5932a9d4f0dfc9334e218afa3882705c3ad1c1507ce2ae81f2832f15ac0cb4baf88622eba1f7c38f07dd3a8e02792909d2f00ec98d4e8b80aa4a8a10ec14f043906f60a681bc87570c3c1d547a3861e1e8a3a9c30f0ea5025615e80949c6f13ec71b4e3185c638c2714c4ff1c5137ee27f8dfa9b3f0b046cf4d9b8a12366a6cbc4db1b2d3a1e01e933682e315fc0b84e83899e4e2273ec59f21fd39e61c292c28ad300ec2b44e6f834a4942403c05b100d385e2858e168edb15ec3b64e6b808a4c32733c4eb2769218603188609cc7) (q (ReplayFast.packedGroup 6 0x78414f823e99e3530467f848d19e153861b285470869537e2378400954f08545534a31812228c2a6ec4c9098e2c6aa6dc4c9267d536621492fd29af0fc423a54d58992131c67654d385960454912d15d244a0aaaa68c4f50a312b3e06880d51f6d2afe55f820b159d2aa6a688211042e2aa2a68cacf041e2ab2a67c1ef21e153366d182b522a12aee10a82111575532e27a82dd11e5531ea638aac99af335c67b848b19bd53261098be0a98f084c55f54c59bb204caa61c2e50f65234645b88ab0936234266bc491091a335a69fc4c9098e131469f54c1890e11fc67b53c989ea0b749e454a7896e103aa3ec7bb0a35518e27884688d6f154c2a486b6a6f7521c9638f168cab1954a3e52a79b36142495385f723b94a9e3829463051a1c6a256c4ad294e2162922c4e323d61c0a5d0c85f0b3649123d8c2c10ef244c46cf92a701062e82124c7b1049143fe2148e5893cb21449bd87168217279408590fea95f0aac12681fc93cb27948c88275295d52fe2b7916ea42f186c90b83eea97715fc33853df89ca4f7a8d8d1b104a11e46036879123f11eae3d594bb0aad042e0a0810aa82f1394227410b821627948c89416a97b008400d80c8a9770e6401280c8a97314241fa91d0a95b17fc32e8700a92318dc115424b85c2092a609c4e3089927966be930b193a279460990fea90319ec0588611289312c45af4d3989ca0b3c04e812a83770ae40dd4c139826050454a4c139826520410c8d47057223a43bb912d1a7206fc1768b01289134e662e82e71a71520660982c51af60504a408c5d05da04f4a48548185ce35ec54a82791af2454c42e912d1a7334e4a24547f86be11e2911c2e71a7135be283928498272794609477b84361dea59ac2c700ad27966be819b166a09ec085930b244651fc6b789e5193a35e466382af266a1a0c3de886b1c6e385c59849e5837e4e3c733857705a61b9408a942f05e62794155822713d25132911cb3504f6042ca3f82cf261632746bd8d79055e4cd43df91311002134c9118d46a8ff460459a547581622d7a9bfc5031cb14cf608a859097af0abc1588bd6a3ff0d840324d6fa4ce2cd26afc2b50de5352634b842f08e533ce27292fc999316a48ff4b918cf61b1a5b7c4d310012d7e28194751da12cd659a8d048f7302c43dc4b358282042a3d7d16f0bbe52b210cc2d11721042e10c8147267a042c91b87ae82cf059c5b74b3385a2194c3814a998c2250ba54bc2d105552a1e1fd906894b30cfc1f44a4f8afa19d23d7d2670f5d28662bd86048f5f0864682477b85721deca4347ab8046007406447a78bf217fc35246ef8d364a1210cc10b0f5651c499e810b0f562d7c5d882f1058a4c2c13b8bb30432293c54b8a9914b22864321821b05c21ebc15d87a710ba08d454386ee84334c2c64e8bb305e20b1413b81bf0dce0ae459982191996352459a821b11d20b843bb87af8f5e41fc314867b26fe45aa10cc2191af12cce2ea8d7b037e1b9c59982198c86454c43387551b3e020c043821896675204896887526162ccc6648d5f1e2e35bc83f84290d4619c49434bb38c5250ba5afd33d0f5648dc08547ab84ea2d7a10cc2bb043207943d585e910c61bba5d0c5e903c52e1e28485570d4a188c38f4b798d5a4a125b7c0a103bd2ac68b287be8217042c6be4a298c7210c4115410ba67a042c0df930b28fe28a45b782b91766385c55894b9170e33cc5d087770ef21efc58082f329062de2a5cce1715624cf49858b6f14520ae40df82ed19e62e84580877699e70b44301947b21112ecea3f810b267a2ecc6798147156228a4a47c2ed058a523aa58c683287151fe13a8cf3028d51660c382f32721420e2529082a85f061c179916aa5ab0b7ca2c4827904e1c3a89fcff701b603747a65021a04203447e04ff79fee035c7e04cf39c2e042a114c6e904520aaa673c0210026029a580d12d10d64b52543c5e902b23b32085cbb11afa042c54a410f855e4cd2085cc5d0216043ca58933d285e2a1c5808d390f0a1de4168930b0e762e446a38d05193a0abc4744b01816e0d446bc868304be331a543d4b11661042e54a947f267a043ca588c5d285e042c10882b9160234e43c2877911d2521c67394b319e5042ea1782d10e5e2e4402b810b0572521c543410f9afa51fca58933d021e3172145c0cd1c49043e0a38a95058a0ae4a178d7b021e042e3bb912d0215043e6cf913f01060a2c085cd39166100260878009021552de1aa83a0a96b1b942718429080211d2a59c65f2111527ea4f913a90eb521c8b38e82904f0b0443a45f5904e17d2970c3fb25c152c609e94afa4ce341202bc4e300ad1dee078877aa95b14ec31541838b1a060aa54c7bd10d64dca0ddc6830375081e896886b1c4a4e740588206a8c74584404533da952518a8b0c4e726791ee633d861122c1081e308820683770b8c10d811309f638dc1a887b910e202c40dd87b126fe07f2a55c62f0d6552a613a8c12a94f17a49d1533d8bfa197437f530385ee4cf2382c4e70e0a1c0c2fb85fd260508de0788645046d52962cf8556a947061c8b054a18c5207faa4fc63d2265494e17b92528397072c11a549d8e5246425fec57717f9526e0df915b29330784a4bc041292b15d40ba549381624e1e3149386a9232a545988d7d291f06fc8b2886f0f0a4b52145c2c109ae) (ReplayFast.packedGroup 6 0x16be78e819b009e498c2d7474981ba3bda2d7d5870b46169476d926b1c8d14be11e94ba8093066c02792a11e3a39bcac380491046035c29785a50b5e0fec70245af9e3a013c93180488a5f16046f590cb257e3b4a024c19b009e4a84ac3858106263c740db86eb097a1ba415484b309561b940a88ddf0092168c6648f291da60f54783860d0a5e46cc79a86cf297501266ef804f254239bcac385810dd61b942d785a50e92012429645afab0e16bc6e48f288e9307ccac38045009e1ba437285af23720fec21b8e1b047a52ec7068e050d7a1d2278ed583036e36c4742819b2b42384678e8e111d953c7698491df2b3e3c72ac1c1b71b62569c754958307023bac708c3f701a23842ad3c1b71b62569cad4cecb06f23c02ad3c1b72b4636c2ad2c26f1cc5568e2c080d71bc6432cad0c0dd1dd5567e1fd8e10ab3b1ba437386b10d66116412087ceab371a0479f55998a4e3b9a3e7c7cf1065565e3688dc4a94b1bac3748315294956562018db8ab271bac25e82a9096612ac75c8e9b062a332270ac3f71c29564673f8e771cf6372474455898b4a561cac4527b9d8e3a9478385a52b0d255e35e91f51b5925461c3927a90871af4421494792ae251c3408950ab1f563c6d68ec706de3a92ac7d58f1b420de474d558f86d60e146d2558bab163a941bf8ee6ab1b1af42db558b87060e24750558987ea3a82104cc1718be082468555878dd61ba40a883130b02155aac2cf29252a3ab2706ce811cde3832ac1cecb1d520dbc6d855818abe157475a51f983a247e2abfc58d0b7555f643083f125f9555e16f84c92aad55ee24684c51c1d55e627a84c911e508ee179823aaaef1b542e9538d859a13749c655758f7e1f0cab9c77922621eec427913aa36b0eb48da5571806215941964163807215ac0b1479183a206a43c85479847a51e2ab7d56f2ae23ed290ed21d21ae42cc1be90e0aae342cc1c290e0aadf55bc7e6836f218955be1b583791f49487690e90c506d243da90ec34b06e255b224ac45f092920ce2cc921c8fa70f1401b88330fa555b685f836b21ad55ae0e88046aad3443c220903aaacf11fc6ff556589ea14648eb8e36895312dc254844caac713f49b85561895e14a2aafc417082a346aaaec4f31b9d556e8c2851489bf137c095555989b244ca91ad3e90c0a1bac91a5557856a5556707902ba056205a429c853267d4a9e39092a6966b1cbc59a471985f61c62aa9c51b2aa30f3499a554f8c461424202554d8b820e6a999c5f72665552e2fe86670e0d55261749372aa8f0abc180519989e2121c28b4195857204820c9c195032511b627c846c8e9b0be48cc405180a21d32753c1a51d4d52b616894ac825f0b84097523d8d9648f20cbc039032d515e05f9456a64718849915545854a00ac2f4829303c9515601780669cbb13ac72e4db7a8aa36da9e2c4fb278904d618581349b6713246d952f585964bd411f554385c630baa12c2b3284942760d5819d213908a608c8228aa3313cca8c8516986b0b7c16d82d9186955067ce837f1f8554fe15f86f0932b131c2628994857b0af4091553d89e613d455c553b95da38c45845539aa7225f423f8976aa73121424589b8aa6f54742025425a84a048aa9ac86b269954162b99504aa6713cc27a84f1165d54c62598406a98702dca615167a2ce126a8fec2dd23f9375e27a82e91bad4a8e05b92a29e8f034406680d51e8d54be4068518aa5b140c23a4f4181ba036c7a054a7895e529aa95c019001e02923c1c7830a3154a62d68556aa4f13d43bb8779225a2034a92c13301aa1462336c451089e19b4a8fc04306893f96a8f8f5d01ae3f928cec3e323392b3e567952301ba3d72a91cacf203953f6a6394fc996f4d3465b54fd9f3a53f47e150a1a1423f0c0d28f90aa4314ec1b2551f819a03447a4551d896e12a4228551b859a1c1a6e7cdcf0a3154669bc880aaa2f13cc9c54193a54a064aa8ac021002602a2a89c19d03523e3aa80c1512a0149e616481e124f20792a88c4eb0e0d543e16f8ec4aa1b12cc25e8404974b13242638ba4a6db0b2c9b6550b85d22d92a84c3872169541e3ac8e24aa0b010c1a355038566048aa63d4c721820dbc86c550182aa0782a7fd4c71f3a53f61b68fa8a98f0dec1c390ae99c7131c2628ce2954f531c10b8aa6a9f717a40154221886208823afc75f021153e626384c5042e2e7aa7bc1d100cd347620b84151a2e123468e54f5898a4f6a850c1a3035e4282a79c573068d53c626484c519f133fe341868d19fd53be537809119dd417e342905e94fb132c26384c514f953b63418a569aef35dc243848d163d35de591847f165535a626384c51331356e6b48487091a356a6b4cd7708fe35a2a75cf471f760f147cd54e9859a4f74383506b89e6375a66cccd91f2206747c14cd98352068c8354c37868a00542ab4a8599b2124467f42218442039a064c4c90996131c54240118022003c0644b819702085c1078c3697032d6c1088b80a9cf10bc35184769517132426584c51515539686890ed06f63edaa71c579068146762bc919ca9830a5c146823ea32713d48c947838f0604c29e3d1870371422e27a93c7026108ee352871e847308ec11c4abf957e422c0d081ad1f21422e7c181a720d52afe8458fc3033e428255dcabb157d0a4614f8291047d05be164816f0ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba437386b10d66116412788331d0900162af862d0d7e16d44129189108a377c19683270c9a00146da452f9e2a0ca637286e70612149c39c41f99a4215d40bf81f9145e36ec1948ea51e1638d42b487c923f6201c725432983f22f440bf845d241e1f543eb9189235a0ca43608e7924da38aa194cbd103f2348433d8a2f0aea36ec90787d5231205fc75a8329087a3902194c0312ae20ca46ac83b70a5d28be2ba86eb0dd205442e0855709660d2c25c867b08e6275c22e84671c9507e66908bd10aea012437586e902a207e42e085570732005ca4a86d5145e3a440d188e483f32f440bf81f906961ba425986e709723ae42ce884d1bfa39da0fcc575009207e46f64dfd834656726f6c4b9095615d46dd844d17a201247878f3b087617342d08ba703463a426acc4b909561134259834b08e63cb47568f051ab214b26ddc6e90dca50ac3374d21809215d493e817f054e0a748e181ff172e083c6224bd18aea2f442978419009236ec2e94bd19b6a15d41a58049096612ac25c8da10aca2f446de8d210b9a16742268dad08e637046acc43b0d8211746ac4d219a42565c6e04d219b7a36842ba834b02fe1bac37484b3095612e40a8867b089a36b4239843b08ba34844dc8dc98b82155a6ddc6dd1b892f466d0857502fe1ba43728d93285636b433786bd0d9a370422e91788a5f1bac372860482ff14bc1b3817f2006563a4a8c049097a12ac1f3834f07c905fe0bf83670092174c297804912a21e1cac74951895612e46dd417f82fe14bcad48db082ff14bc0bf837b12a105fe0bf8da492af48246d4837b1d851d263a489571d8e0da4773495786fa0dac76147499d363a841b88ea48a5f14bc3a4476d834a07bc5b0452f92ae316c2978ea90beb316cad1452f92ae0d9c1c6838f0eda14bc0d785f48a5f1af47528bd10d7e14bc7854bd189660c540a884ab0dd612f4154858119923c3a40ac6bd0d7e14bc75a45f5869601240a88ea51cd61604ac39155039206c42c285a5076e17d478395870b0a16dc0279155076e012473581c9104a208c41788191d46041c1a587d11b9238522fad5911d1a175c2fa90728edb255c1a58ea500921e1c11e876c8e93255c6d0836718b636c43a48da9009239ac2c082a7052a372440a81e492af255c62d8bd09bab0df47804c5b82a215d4a524bd19b620e147804957870e0e0c6d64951871e3b1a421c04d12a109a61fb8e1a83631bac37483152a5101260d880488413113421d8d22836f1bac372944f0c0a076c1db8d8b006e37b2002c5eb000a4baa0bfc3771b5903de37486e70b561ac2024c19b1e3a01246ce80f71cee05fc73d80511d0105fe7408315070e1bac25e82a9096612ac0a8817f1d2233242bf8e8f1cf21b14958417f8b121b0c7c08e2681ef01246ce8f1d0dd60a9c25e82a9052a12cc14e84ab02a20c4c2c0958701ee39ec66485a51d2207fc06e8e7f1b92432c0f28e63047a09c41348e8f0d7e082207bc0491b3a03dc06e8e7e81ef01246ce80f7005a389a07bc04903363c746ce8045036e1ba425586e50972035c0688dd51bfa0f5c91c910b2366076c2288e892976156c421404984f6066c78e858d009203dc41188191cde363c0bf824112ae47ec412852f1b7a15746d68c5b1b4a2f441b383831c0236825e8cdbd048238146e0862d062a36b48c4814b0dd61ba425586e5097205445e895870aae3684226857b061610ec6da92eb1ace17ac1934bd1848238146e082a7053a16940ff8db917a207bc1ad8c469c0b1ba4373943298b71b9c02e8377257220cc9348dc097a30a9c14e86e703fe36e40f78c670d1a316a0bfc17f242207bcaca8da492af01244ab8f1c81ef012478e80f712af1af42978dbd0f3f1b146d6452f8dd21b9429740f79e3a066c2de804901ee368478e858d03360d9c2db855b1b6a2f446d48749871236b207bc0491e3a163407b8dbd033636b41f7c6c523e903de0248f1d0b1a066c37486e5047a255ca5d40499e3a012407b837b009e402a07bc0491032208c3cf92710f36462478e858d03361ba437280f71c0a0c6c3a4823d29761af436c83ef1dce49ec1c691ce87df0fbc72147498b020c4c37584bd055212cc25581510e9215743b68ed71e160e3466485bd0d863cea07bc0f71c0b3814ac0804f1c122544706ceb50d8a3a92704c58d0b6d381637486e5047a15fc33b94bb086e1b6475f8ddf8abe0e1c96c40f788221ba437280f70ab61db411e94bb0d7a16f41b3838f17a23c1207bc58d0dd21b9407b823d2b1a52ea07bc58d1bbe37245e88ed71d8e0d9c07b4ddf9c020d9c1c98ddf1d9d380625584b908a2400a3a4c749071a16e23a4c6eb097a0aa425984ab1d863bd466491f31ded01260278f1d033601241c7838706f61d223e8ce6f25423bcc76184031c111db62ad855d1e5a3bd46e48ed68e934a8493d40499e3a066c37486e500921d2411e94bb0db23afc01885ae8e93066c0278f1d00921d24414927112a2013c0cd8f1d0092208c9508e6f1d62380420192bf1d351d26ac0819b0fa116be2af86e90dca08f42bf8677297610dc35e832d22ea55fa024c04f03364a8402485af01ba3bca2d7c0491e3a561c0cd86e90dca168c06b87490b5e377c0f98e0523721db47068deea3731ba43728f2d1c1b4d14a5d4e058b021bac372823d02ca3cb46f783e30c19) (ReplayFast.packedGroup 6 0x4dc2106c20d156509a6227937d08a108362d98b3882e315840d58eaa809300f419640318b52204a002c269006205c47738049000a1e1c73584ab097208f477a84511c66442c21f8ef1052a1b946b0826d04ba2e9c6b18a8919ea32f410682c129062ac462a4269806205c477380052b0e01243c3823d1dea1b143608ef70b3a3baa104c69f08e507e622f8e5282e301240b8800502ff08f43c34171800a160425584b908a201148db414b808a16048db4051858245446ee403181ba01240188db5069e036c6c5403188220014ac385850b0205fc02484bd0966054401880511b62156c0a58da5080a169c6ce81a52591052e6d882a7053a06c42d28d9d1b7207fc3b64051800a1044ac38c5b0ced00de20a8d4a806317a420880052b0e01442fa8031074200da018c59b006101462f48411000a561c2d8803706ae0e8201bc005009212f425584b922aa400c1f59479250d00c6208950c800b00c406e800480630014208895100a20544018857518b63a6c01b8ecf077e543437586e90b3626a42ab403180a23694002841112a200c43ba8db4806f001420889510ee900c60188005009236c46dc8da1006e367475384031b1d00de84080d51b1d00c60028da1077e36c42ad8611062a10444a8817f00920a9c14e82a309720fbc3e98c4f1b1601040738db6800b014400280311b62316c6d24031800a0c9c018805102fe012401b8e9b1d960c2c2b2857503f238bc76b85690f92052c76c8ee2829716142cd859d0b423b4c76d8e7b0bae18b40a5873e806f316c002832702fe0124153829d006e12547088e84806f316c0d1852f1d0900160288005006e3a6cac48eb0806f16c4028817f006e07e476b84ab09723b1c1cf8208806f001419383f506523ce2002c3270656161c018855b02fe0124153829d000a36840d785b91046206401b84951ced00de0f7861a800b0c9c19585870062156c2f4817f00921f4c0b88d8b28f236f40029189104a4a542da80370d7a1afc4038dc0800b0c2c2c3817f009236b421d9293000a00046e0883d253636720b8c17f0ab61f4c2f48049035e4a54412918902e251e4068826902fe15a41fb8df682e305fc02482a7052a07940b88def0ad2372a1f7c1eb03de36246ce432b80a205fc74d832b252a20a49388da51086391a195c051035e3692018c05100623b3c024834f1bb6035c6d240318092316c0188f19069e378c06b8db080630fd401841b7a52645d41f7403180920a9c14e8031092a00de0d2884c806300c4028817f02a23ab4758857b0362564c73b88151042013c6d04031862a05fc02486eb097a0aa425984ab02a200c4ac29295069e15ec6f581b1199200dc7468f370b5e07cc79a4031904a46242af817f0f8e15ec3ba81b7076e00c419547c79e0a1f1c71e452f80920a9c14e8495a3463622193c0511d86316c77581f91dea05d4750855f02fe01241938e7f0ec209041278e491dee18b42c485b51046212434984611dcd0c9e0288ec303f23bd47508c5b1dd616340ba855f02fe28bc71941758d8a3b9a028c49500a205d47758327035e36a20bac051069654342ba80490dd61ba40a88174892b012437586e902a214bc24a857502eb166c2ab801702ea09cc42f4495892a012446d83bf07821f3478c834f1bc51f363e6852e91b701444a8834b02fe0e6c68d47cd80a20d2c25e84b3080e0c9c02490810f9a21360d78d9c8f9b06941934495892a14be1a580512a19125624a8049210239dc19381a31b411256028834b097a54c2193c52f064e01440bf80490dd61ba40a885750f9a125475c859d11ca155a3e6c34b0dd61ba446d85570cef166ca8644958aea012437586e902a21254024817f064e15d437386bd176e4bdc34186810f9e39da24ac8e51b922ed2193c05112a2012419386770a5e15d424a805100921f34a1586e90dca1b6c33747cd895612e422a8ef508822e9a33bc3bf174514be028834b02fe01241cd8b96864f01444a886eb0dca0c9c50c8eee864f12540288951069605fc02486eb0dd20544a15852f0afe356433b843d1726237c19346778dd61b943028f048a5f1254a158051069605fc024852f0b620e6c5c9843d08823c2a297c495285601444a8834b02fe012429787cd08822e4c1cd87750ced14be02482950956020c1e0812b173e289c22080f11e5a14bc78f8de116d51f360248f2d069e37ba3bac6eb0dca286233bc57502fe012437586e902a23cb433b85570b42166c74493091e5119de46f843b1e0914be1a5950c892b01444a8834b02fe01247198b4b00920efc1e08e3d069e372a193d54d0aad014602881f98afe1ba4372867680a31f342c583270a5e05fcac080511c1a16ec41191fb0eea3912028c52f097212ac22687cd064e07e41a5817f0092014424a843b1b791f360fc8ea9064e14bc1a5817f009250ac71c843d092b0e7c5c943278dd21b94690832703f221347548db10a5e05fc78f843b1cf21f348d684951c990c9e0fc884d0a5e05fc35e8d591e3e1b041938f20909b14bc1a586e909661b9c25c8bd10d7a1b143618d591b7a3cec0d3884d1d1d35662bf8dba97a32f440d78da097a31ba43728bd11a4315fc33bc23d285619da5e8c58b0abe05fc0d78dbd1b2628be96f8568900f1ba437385ab049e1aca193cea91c7215a43e491fb064e16ac8f28e84864f)) (q (ReplayFast.packedGroup 6 0x254615794a9266924fe39d810a8497086c342824a830b165c0c249358a0e11d2498c4530ce224be189831909c6113a493c6e5022a13ac8a54915a29e0482485c91504222572472c2df20d51e463c8896900e6050444e4887910e2294718889291b725a4136893490870c5400f8317004a1044284919124011e4642182b500e61e44a418267110d236640688bba2623a0a421c791056a4fec09c88c88f2309cc3d1831306321efc89888430f2224c4a0b8e8313791e4642187c30f761efc89882730f220c64264933f0c7a496c44a84f113723a0c49748958cee145a421c07311391e4615083150a661e4449f8397042e23623c8c439056a01cc18983190f22210c4529417139e520c3df91311d0609cc49d4791856a01cc3d1831306322254a0b89bd29061efc8988e830f21210e27982b51085213620a8518864f0c9c4e5848d04e62802421d4830f7a21ac9c5883d8cf6147a193c313064e28043328452864f0c541898487064e277a410d1d70a25205603988a48f471e8c20e86f48fab137428087230a511f364da849b12111f1e712912b0e1d1e8e15089808f27262c039888a8f07232405b891c8eeb26a42f889008e93086c8b646d789fa11d22ecc315063254b22e4c2ed240d16d6176916a8acf159c8fc45afa8fa219a0cac93b114a03c40ca42a186260c54150859506ce15042a485b50b951656a638379071e0e1485845698a0a130224ac36b06ee3e7a226c65f0b5d0a861b38549062a0c4c150844d29fe15a47e1444d862a0c4c150854906ce12541b583830ad23eaa150c2a10a9e15242a08553089a1654242923e8b6b1b74ab745958b2a270c18984528b5f0c4c18c8c128b2b3f2424a84411ed511364eb844d06260c54a7f8fc30a8215241b385cb062a0c6428185ae889b275c2a0854906ce0c5424a836b07063eac2e58fb106260c642ca844d094a16be36a84728b2b125421d89c28ad31b5cab7451f862a0c643c9449586263e741b383150a8215247cc83771f3e172c36a8fa308ba118e23c89d68873142423143ef87063eaa1f5c4f505c21e0a039c07307d60a861f783150626125421c82a10822149c2ec836b1dbd12561f7831506261d2420885270b920dac7714439862a0c5c18983190eea4874291851f09810fbe18a831706260c6424a8411243a14942908749054213021f5c07307de10e41f583150626165221cc56900e610e41b48381062a3ea221cc56907de1f1c189851b101a1de489885af0b6a367c6ee80830bd20fa421c456986260fbc85a8315062642bc03983750ad116562ca8f9906e23e6a2cac37d06d63e9a2b4c3131f390fae1c283ea87df0fbc3e3450ba2ce02521f7c41107de1654285880d0ef2367c04191311bba17a4189913b0c7a15a2285c07309ae146c28c8491090a13bc279850b138e26e423189ce8b2b01cc1b384208ad351ac4e1452f829a053c3a343ef90ea0fbc135893487df01cc43a811d028e385c1f7890b0422249a1f7c6ed062a0c4c139873d2add01ce1f7856900e626f443a879080e715a403987cd0b2a1e8c29789c28f47148c29290f68b2b01cc3e685950a5e17242ec84ff2295176677285271e211726acc8f148b2b270c2b4c56907de1f1a285c31306324652231c315063216521f7c0730f9a260426b850b08c6172428d85190a5e13bc27885d908320fba2ecc315063211d44dc45c98a16118c4c08313101a1de48988d9f1bba020c2f490868a1701cc285880d0b6b1de48988d9f078a3772285c7cd09ae208428c44eda7d6278a231c7cd09ae13b440a851909de118a276c073062620342d784398b6a2662039c7cd1302125403984190f8e10e44d44463862a0c6428c84f109e6267c2ca89b48873135ca0a80910efa1de43f3880d078e127c28c43bd81224d2a1cbc315062617241cf4199862a0c4c36e839e80e70e5c3e6849513020c541898319217e42b403990b507361b4485e845d24be274a039c3150f9a0c4c8568e9d1d42125426b811d02221bb437088210a32202c406912d10d61de4898940f1b3e44ec6ee80830bd20fa42da84ed2296142428184390a16118c3db83bd00e617643d188b7136a1f5471281992739118e2128463117638dc4e74439933e26e41de84390f6d208627784f127d6275a1cbc7cd06260e5c85f84950fa71bb4184873c872f0e5c3e684950fa6260426b8d9f0efa1de43f3880d0a32127c1e38419102b1464277882113590e5e0418397012220521cbc9810dda153c2a08396902b260420c87cd092a1f4c40a84a5023a1bb418984ed135a20842da880c90430c5418c936708ea267a40ac31706260fb44d683130632205443387bb0a3612342278998902b0b04189831922764d5c31e84551331125640a85270a46125240ac313217e3a8474e87748fa71bb42a0855306261e4498588750ce2114c4de47cd8e7e26023b6c76d0a2d1f1e2a785490a82154c91f4791a61624c23bac5210a4a452a3b6c4f113ad1cfe20886f586260c541ce467793ae11fc4e145f5aace12344ed45b99372121c4e345b5a262403a2d7c7792262503c220913a8ad30c4c18c92cc8ab7020c6ca452f887610f4948449586263aec75f851f22950fbe18b831306321384226943507ce18f42f480830de90fae18a831307160de4856432d8ace1e42195c53b0a8a1822193c429285a) (q (ReplayFast.packedGroup 6 0x1db610a891c8e8b20e43a243cd8b1e12842ee844508861864071862d106e4bac3a0856300660f221cbc3970f4627a21cbc91d110601cc3b683970a1e1eac1e6887b1411220e3b683970a1e1eac09c8117123a229444388a12aae228c37284e32296141c449895112ba220a443c13911c20e5a3b6c139072e1db444388a111c31e4446fc44d1145221e3b68139062a0c64243893511251db603989f7079b0e5c08b86e509c6507a1cbc91d027e27a44e383cd2a7216e41cb821711c211fc46f43cd923a04e409f876d138e27f44f4890b111e383c405886b079a224c443892704ce22821e6c139027e1db44fe89e9111e0f3448e476d862a0c6428684750ed9244615994828edb005c09f801f13d210e4057873d1396139c09c888f123a16e43b6880d0ef2385c44e8211123a0acc4748910924f1a049c5491d803e25a2484c7bd27f5240639d880290f7132c1e6ce0f079a15023d5c9e9003e005c05789cb0872138c39e47838a021c5a2a7c017062a0c5c20893ee8a830acc99a440f802e0c5418b840e88c709fc091443d8e5e086200fc13d003e240448e85490a9e154c2a087ab08c6104421e446382821e8c4f4801f0872232417288d10f0604cc896880b1786227200fc9f10282007a207c509081d007e00f867b10f619ec18a89fd0d02118a43dc01705e24bc200fc87b04ea152400f826125c921ee09e801710f616d448e87a313d222744648783099613d41728133225a202c3d189e9119213d41a88519169627f2480c87b04c6005c2a482ed037e09dc90c48d789e62132410c821269922de39291d0914f1904a9f487da682067c0d690a890f71e8c4f482750282229c265887b042621f2453c8d7114d22aea20880c914f1e8c4f488b7082209d40a0813d114e084c45548d7828222dc20887a313d213d428c880d0ef2242448048a7914e235c27a93ce91af235c9df887a921b15042a98313126116e62dc848d08fe276a485c4f309e2278a484d3bf1139235658091a4911b13d49ea48778e9e1bca40ac00529ed0656153819487f30fe44a38a050d1a276a3e6d51300cd1dd616f93788e7f06a40ce81ab1f25009626384c5004a223235bcfa50d6e3ed238ac55f007a06ac99446b786da3f4a2fad2bf0f1e55aa276c725043110f618a8317080e13fc4f4873f145d0fe64a386830d0a278a0cac00503c104a623389d6824f4ee49db4025a82e266200bc54f0a92049c00b80250c561e8c96140258f4627a421c8127004a005c39e88b707f627a421c814705fa4a946df91d30d6d00963d189e90872005c09388b708220fec0a389cb05fa4a94271896923a622741598025102e1f14a41894e804b146c2fa85b8802f049c45b82a1002e009420c888a804b005c45b82a100e6009420c898a804b1e8c4f484cb002e22dc15086e509ce009439289cb07f20fec31484192296243445880b71c39009627386e5116e10443d189e9054218441fc84192296264408b8ec505d222c200bc127116e10443d189e90c22223400b802507f20654094843d0a32202c406886b0ef213b449788e9133113b613f82b90e1e24ec4ae89ce887b1e8c4f484f309e213b2094c073111a104409489b109e63b1428c827f182506560128127116e184438a88a4802f005c012c8b70f46108413a87a313d210e42a485410b9a39d200bc1270f4627a444688b7082218442a78549003e005c012862b07f20fec3ba86e5027a10f446a88a5014e13d428c880b101a1de40ca93d7121217240df8035229a4ce23bac8b7024e18440948715827a10f63d189e9082221da094c8151411049e0a08115116e1c541fc87cd229613943d189e9124e1844150854f1216274c2a0860508220c4c39c896f12d20ad40938775221a410c866843d139e13cc6d94127916e1c541fc89270542153c2a4862b121604543e6914b0252049c2a0860522b51f363d189e9116e1c541fc89270c220a842a7890b13a615043028411052a0a9c00287cd0e723ccc4b781e10ee925be4b7950f14111f364e9813b13521f3428c88d189e613d446a47cd90162034435913111a24e743e68a0893530014153829503c1242618a831712124f14455490b8832260238ac1410f4627a421c86e7022a22dc2a0855306261c541fc86292296249c272866f13524314ab4890a935327c424689c28e2b27a421c8715124e1cf246dc317062613a405183e6916f0a8437a898090ef22342798ec50a3209fc174880d10ee3cbc45b4843893237e221cc4390f2226e44eb889d13ee13c4265844d138611fc42189690566236c4e584e713522f4428a8c139e5e20325e8c4151351236e21c89d70f2227dc22689c308fe26e444e84cb09e20a844c083150626232446d8515173f10441ce48db8872275c405912d1e2e099c4a748438872275c3c889f7089a270c23f87211372227426584f105fe04f446d94870ef2210c95e4b4b88222d2a5c9d55b290d26e63c889b913ed2dae3909252911f132c262888e9697142418a801f062e00949018404945f105c4c04a278a2a28663f3881094030b448c549cb822e272a4efc2fd0409274e26484c71361223626584c71119272e3739426938f0c5418c8934937b13443229148888f521c9ba84469373142449349b5a27a4fea4a8c2df12a126b61898319282d267e169812a92bb0c4c18c866b1825) (ReplayFast.packedGroup 6 0x1b942c392950e2a20941db8797008e072430685771b7a06dc6d6434d86fe00140dc834d1cae06ac5cb434d86fe06945cb42a381ba3682024c38d17f100ee0fc803b1d52562c0028e5b1d5a0744153829503c22fe201dc4ab097a0f940fc8183000a01242b2803b0b060a8c1a6839700ce3bd440a803d035620143cb817528750e5e1a683bf06fe346a1a6c005054e0a540f08e651dd607441df8c008547005c25584bd07ca0014153829503c21bac37485850aae0a8c7328eeb03a20efc47742a382a61634ac58e7f077e25ca01dc18303f2012425584bd07ca0014153829503c21b64151803b0b121634ac58327077e2fdc0e88e6d100e395a193cef7100e39fa151c005054e0a540f081f91cca3bac0e883bf1baa2fda01dd58b0aca00141518067077e00ec0d78d9880770014994803b1c450a8e2b2803d03a24fc2024c0050dca3bbc7348f19007a15b40d5837f05461b641939231104a46243cb804902c210dc116860e864f16242c6852d100e3a22151c0171e32001437586e90b063cb415185850b1a155c0a98e8885470014734803d036e3c120e9c1d31ba107e60c186dd0dca1b9c18487348307060c77181f91e4a0c9c78a8e43000a39cc1a68ebf0ada0dac74b87c923f637140028e73033e483c74982a31e7d0d3600b81831dc607e47928327033615cc94b8f3f000a39cc37586e9096612e478a847308ba0d344bc85570b4206747494327864e0d360c18ee31e2a0de46e2432783f23c940c18ee30dce0c9c22c83c5069a3a4c0da80f7173a566c5cc434d802e060c77181f91e4a0c9c1e286eb0dd21b9c1a68f390b360e5c2ab83c113190f1636a8f3f08ba3c521e0c4590dd21b9c358959b13050e5e0028e730ae615bc75f85f51e650d360c193091dc50c9e0c18d29096612e423a42a38daa201a14ec03d23121e5c024864b02c107e60c18ee3000a39cc2b08f1506ee07e479f845d0d860d3400281ab1ce507e60028e730546060c7718f1506ee1b9c19388071d260a7435a824103f21f3a14ec1831dc63c541bb858b08b20a74419432786ee162c0028e730ac21af436785bb1e7a20943cb81971c850a760028e730fb220a49094183800a39cc0c1829d1e4a0a8e0d68dc4853b060c721819b000a39cc14a84ab054612e42cf926f1e7a08fc119829d1d7e11542208c94853b005c72180051ce63cf411982a3052a08fc37586e9095612e42b985571e2a114421f892a83073c540c18f3f09660a7415184b9064e3afc729847708c221847498255048a32cc1c28dc4864f060c19385ad0b3e3cfc7928e931ca61184122879d1c850c9e0c18f3f000a39cc25984b9064e3c942b083971cc2208c40c8e5308ee49ac4308e92872f0c9c792838f1b890c9e0c186eb0dd212cc25c8573073211dc1b241838dd21b9c2d48e5303063c9436a8807064e1ac4749845900b20e5c1e0826525c50f061208f15000a39cc75f856d026a390a1cbc1831e4a1b5478a85a91b8a0e141c58ebf24b23bf20c1cdc51ca63c540028e73005e06b4026838f00da1d6c40c83970d7a201c7028e930482060a1cbcf151ca60014739802f071e06b402690e500d90c9e37486e727c90c669d48c81190d0c5616e82b30996549c0914313802e07940f0807723510a8601281e08333182c2bc83e6815b4674527870680e7005c2bd8eae804b005c0568034803f007c0128ff3077e3fb2012c3c3078a42d200fd0ef1ff60f048614017872e232400f87a313d2005c1cb891d05ba13d45a5851b101644b409980b1081e005a00fc7a313d2005c21c85d90b7200944d6801e804b1e8c4f48017087217642dc80730f4627a400b8439121a24bc193401f8f4627a400b84391126121c45040178f4627a40cc801f002e0a844c3848d062625da00bc025107a005a189c025003e0c4c9ef82a1125e1e4a00bc31513fa0d440588016862b007c1cb8314862f0abcaa94025803e0e5c0128315854222c2012c9fd004a0d440588317002e007c0cc87a313d212142438986802f27f43d189e9123a0e5c468938b10e61eec00b83150a361044204431793fa1e8c4f4891d072e23449c588730f76007c0cc897d13b61244094c4170a3500964eb819907f215242a986b1003e1e8c4f489fd0d02261c242801f0332261c48e89fd0f4627a400b84170a36202c8968e25244602c449094a3042e239a00fc01f004a106437a40258f4627a418983190049007e3d189e9123a27f41cb88d10dea104428c880b10d6545c33d851f123a1e8c4f489fd072e234437a84110a32202c4359517102e1f14896819906260c6418b851d003e16e423094170a82224a00fc91d13fa0e5c3d189e911a21bd42088519101644b44359517062e147400f81990e760c5409490e0862f06644fe8397119a1a0446041998f4627a41cb88d1062a0c4c0cc880b089a0c5c2658b9f0a310c5e22687a313d20c5c262854f1ad2223c3b688f70832236a2a7c79106260c64a0b88de862f11340cc880b0f4627a41cb88d1002e0c5c28b8519082222744d693f30ced11360cc880b05421e8c4f4839711a2113444589ad12ee131428c854f112911360cc880b05421e8c4f4839711a2132c03985170a32262c226854f2a7106661508981062a24743d189e913fa21aca8b867b225a1eac28e847913ae11842338315033243823d5c3971191)))) (q (q (ReplayFast.packedGroup 6 0x227626482b5136a200244ad1832331224ea1b83008eb704143ad488f9c4a51849ce488b891a161a443d131274d220e27e852890ef132428b486d89e61c3a42bc16b0869137e16584de907b00042c848338dce1642404c01d01491b26275899e860f0c0442b86c8839f50e42a040a59012259200ec303003a23fc0a085430dca154400a8023014a181c0e7419d82a60544749819d1ce50076183815502ae0aac00a801d004604540528034905305540ab82c52a0253ec15548258c060b44a80481589fa43fa404c21511fd201e27e84d9085244cc36784768fb31ec4a4245618ef244c42b047d1883e14a23e7c0150046029410c94768f930b440ef47af8cbe44ca3d5c72d09ba3fa2377c5050ddd1e9e08a86e505a645723d1c6d10b991e7e356907e8f3b1aa4358407385e606fc1018115059e0aac112822700e6025c04e80268f2719ac89947919e8e3d047ad80d71fc507e610181f903f91db63b085b48ebf121c54d475d892a3e6200cc019001e029a0b5c50306aa05aa3adc48328451d3e6ec813089671354048942485170acc43788730ef21e2c1458122864b071c9994129890a04a2046c08d0286331c0a08cab0992131c66884b3197102360a08cab011a08545f2408d828232ac09c8af305ba050c6638ef11972084420a8c33299602340588cd3064a1844762474d8c52465a3a2c1b70e351d0e27885868e2f1aa435181b08e2b13fc23c847707ea129c294470589ea4a8a30ec2d309d64f2a28fc3ad05a613ac301908901463c9c710917c8967084410a8c3317ca0f263018f1a875313cc262874f1d0502fe34d86530c361ac2039c1bf03fa456c03981de810306fc04b80bf010102360df862905f61b9c10180c5017e0ea437382fb037e18a410180c5017e0f243a68af3232231b42598ef1226232e40468cc70e461c9c6688b6f199d12ce3df93fa87930abc1598c6d14b60ea69c484b2864b30cc8cb8cab037e080c17c8af30402252c06a8217019a2dec18a818b0312296c19282af056a31b46688165229a4e2489380970bf2076428f432589f6131caa88518811b13d417f8415098e143c1db85192996202c05880b7042a21ac6198be5270e334c9ce8e37011a184433d94491989023620a84f9098e1464405912d19560b740988101299602dc05a80b3101a1fa43f2877910d6143c089894d12921b8c384939d1c6e1ce439d858f0d0e118423292e9074e0ea430c8cbd106e07a497587410c3a02341928a5b07920b4c2f491e68deb0acc48a85408d63141438b43cd89d64e3c73385bd1c9d0ea61d483a70d160f3430c83230e891a9620e8fe88d3b197caac467fa262450c3784677883a1f5232ac50109ba1c6c0db871c8c3b0acc9df88e917ca422465c444789a203c4223461b8c4618740d8460da342497a2fac1a3254117666f486d5233d16f61688b33295a462c2fc81b0836f168c8c585df036d16ee34e8e2c8b7306fc6f8916a8b5b166c93a458b8bbe16940d84587898a145a2c2d40f10da367a2b6c4fb0aad15963bb885d0ac1157e26b94250abe01422b0cd9f1bba157e04185e91b2d155e174912d10d6389438780b10c2238a22a9c50907661874205454f808646741a4823b8afa1c1a00bc0170475152600b8c368a3f005c97a451d802e53a225ec017244912ce00b94d28957005c9224455802e4a9a226c0170ca9110600b87a68873005c5c3440f802e1c121fcc01728990f9e00b9116878b005ca0c43c1802e4dba1dfc017169d0e5e00b93fe869b005ca0d4329802e4a7205ec017017902ee00b80ba864f005c8f142a3802e494214ec0170d490a5600b880883f3005c75741f3802e39720ecc01727b9074e00b922683a3005c8f541b7802e1d0a0d8c0170aad009e00b802683070134071875f030506ae282869b0e2d065626484f310ed060e01792fe83032eec55a930716f905d637484ab0dca12e4338860f0afa113a0b8c6cb0c1e492c22740499a6e29ec64488751a4d011e5898a1515be21d4586400183060ca4000403b89ae5092000c03b030207e4002804902ea000403380dd1b31000600286e7008e255c0d58bfb169206e40b8882510461e5c8fd8805000200bc0ec8da482e306ac0b88ec30b16484a0b8c1ab02e216f490986bd0cfe201c76d417583021bac372819502ea03740e84049807607e40c181b7009206c40e8c0051b3207446da41b1830607e401d81b7009203740bac8151ddd01261a58005008e01240338da90356158401788050f1e1e5c40c882503e639fc0a981b10afa3bd40ba85b70b120a72024c0470302012498f8dac839f00140e781d31cd1073e0e881cf1bcd07ce02787d0836f060437586e5032b15e43034181800a0a9c14a81df024a065201dc1f90076011e77580dd1b6100ee01d8183000a1bac372804700ce3a8401e81ab03023bcc2c381f32b161c541db860d0aee3bd40db8ee683e7001403381ab1d4200f40e488050f2e2094ac5929483033a8400280670dd61b943738da9070e06040e4860b0f5e51741db81eb1dea3a1c3e491891032209430d81f3053b3bdc369832683030e1c0028067007a1bac3728181100a0edc3ca8605235e15dc77a8e791dcd011e00b81f900760a8c1bf855f000a1ba4372834d01ba36640d580471b721d746978dbd053a1e7c9574047800a36640d5803d0dd6) (ReplayFast.packedGroup 6 0x264634d925e8beb17d4a6691910422247a2fac5f52322084448944ef8e4e269416e84ef138253344f744ef89f213bc4c84909a25a24223e8c4db0fa126960a28966933f0ad4370811306220c3c4cdc7b7121126663568478932b044c188830f09461e343c08133019e048a4c8c99113a9224e15a889293230d549b844cf86160c4432084cf240a368a3fac5010e4e14a2235c311061a041423587f50f1a3c5a4c6c68505c204146fc498b84b624924c3c9f509ae1fce0a1889a892f125c3f995488d570ad49fd41378a0e4dc2002c1d7000902ee05d813683cf51b433586aa830f061c0f34983930643241b790e293070e1c1bd90b28c3b0eb416982a30c3a045427186e50982239c1fc8325085a06c4194946727fa0d8c0134981929225de8c2860c802b0824272811506aa000497e83b300291f1e18783110f49155e268897705660b7427e84fb09ba1b9420d83ad0aae1ddc09180831b2e382c2f485f70056130421781b106be468420280b10c221f1a4bbc97d09f6155c3bb87bd290e24444bb497d89f6120c21286812a920d4443880b10fe211a41a589798836411a1ccc723073225e46b243998a420acc16e872312f2084463193fb0f7a44b409980b11c5219cc310862703a23b542299287245e0cec215839892f30acc2ab8908892f126424b868108d125de662825b193525ce270913b10ce4eb4940496f8bee06c24b4c06110b5259626e870692bb0f54a71495785be0ad4180494f89e613d4593494b8a36146427984f5168212345934949898e235a2aac2f1058e139c2aa4947834606a48374941852e457a420c7270f0507b627f841b108105f60f6805502f905861198160927718b436092f282c3486c0b046d18b3a1b442e549158aee17840d84015802a24522aac0150aa91e9e00a87a68f5f00543d747cf802a1f3a3ecc0150fb1162e00a858a8c37005430d4717802a1c5a0dbc015036d16f600a85bc879b00541e640bf802a02fa00ec015003901ce00a8072862700541894031802a00c200bc015002d24c600a94a48a3b005428e44ab802a12aa22ac01508a9113600a844c888300542204239802a08e2207c015081d0fe600a83f887cf00541f343c5802a0f121e0c01507810efe00a83be872f00541cb42a7802a0a9a194c015065102f600a80bc8177005405d429d802a0a72414c01510510a5600a829483e700540f941d9802a0762409c0151025074600a81d0836300540d84027802a009a404c059258118ce319870283f707ec0d181a920111dae21f80390ed5005640481c90029068683681a1214e067c7e741a1835a06847ca492f853612d438e4127a76e049c87e83871f8124ae7a681d51fb121f643e934120e2069c849492789ea4f42490c4c926d23a0a48ec2f902a524660b48ecc922b113495a490d9cd6114a104c4290a060d7c104490b9aaa23a455248ff89ce1c1a47bc22527491dae071876a91df448c29448e7885646d2471c1150a0a10a41e993de91c30b4ca88423d847a4c9a413c2df09e6209a46ec0b126a123162828b788eb70b843ad48b789e6249a459c0f1137912561bc84949107136444145f589b21a92027c04f0be9228e28392ac913313649ac42a389ce552a0b1c23302c50a6614c82a290f3023452d45bb8e4e16ea41ec5fb215520a63729318904b0bcca5744398a0652d21e0c50307810d3617d940882df15bc0b7423985ee10e2002c00504710a9e17b834c85470a9c15147d98a0a475419287168f9f141438b871a8f5f14143d3c2c705e215523a2c2270c75195620b8b968aab1c943a288b68aa31b9499e44ed898e13b45d1454b8e42015a2a4d36723ae55222a1c21516a513b626584ed028228aa276c4cb060a3bc45154305971208545a842058cbe0b4c8f38ed508a6049436441f189922e942658a2d02822e34778821516a906761788729040905569e1883c82a340ac28b401d8e46195200ac8ff002a00740a089f302aa054416281df010654042f48d951131005600a882482a71b9454b40238122365200ac01512ca07ac47f81530b6a008c2e48403061200041b38153033a3a4c0f88ee2802b005447f40a385f60aaa00ac21705fe0544051801511320acc4f987d911c609944a540a382aa054416781df014654042a88543003a18120f3c8a327f5055e26a942480470bb4414401d80461b9440482d1003a45744148dd2803b055c182801d02821f3a0abc15705f220920abc0230aa2152c2a18555104a0bcc91f8023028e231440481e711c2055c276880903ce055c2a8854b0a861554263899511664f7c2a4842909d6055c2a585550f5e1acc92f44ed89ea054c28c880b225a21ac44789f8895b02dca65415790120b44372815705e213b439287a704ea4574a3b84ad1be62374048887882af202416880230dca05540ab8dd305560bec412c965042224620f3c2d102aa054430180a303cd1f2626880f10de9183615c88e8814b0d5430640238286008c3e787c880471cc400ac01500461f240528825014d22ce4a089b311664c1c4cd47c982aa054400e87c9014900760aa8151058e077c00e48e1882a269246fc47f2115236e2428dfe91a30bf434d91d3119b50148b848c9810646aa460c63d2ab122c69d08528914b109422348a38f7a44b4435888e91430ad482086f090a7133c320848310a5)) (q (ReplayFast.packedGroup 6 0x4c05486c8899f241c267851113ea0b4c2a589fa8a23133c483813b09e6144410286c9134e020c4e34511924613cc38486e307320c2c00a89dd090a26240a08877098e14444d7833108321ce485f401588520054a9644cf920e04ec47d84cf13fe12449e18988899f04ec48388fb1206245c37284f3022a1b2404189c7099d245e09d890711f61b94481811509221b2404189170b224f0c4ba491789e6271a481c9bb11f7270c09c86c9010623ec46589d909ea12144c28903138e26aa481d45f1de212bc481820b0c3a247a47dc6c9010604e4248848712f622fc27a89c7133a517c77884af11f6082c30e8916938f0c2c18784c7082a0f1c50c85189387277424389fe93774f0c9ef92b50afa270c24889ff1376280a4e1d3df256a15f44c4898f13771b24471951e9237464448d49078282241c4b384f50dc2132408987c70f0a0c3c18887b7101626de27a84c913230b74a92492d891a232a469c9e108fe2732456c8ad13b212344db48ad890e11fc4e2487786220c3c089935305d22642269c95f08fe256a143c7b7234904ee44d813b137a0a1c26486e312e2241a143c287027626f444d84d30dc604540a0813912be22b44b884c7098a25640aa895a850f26f409d86e31136134c09c828710ee234a494c2150a3e23d2469c8bf12e2131c4ce8ef1042a23ea43bc6e3022a21dc46988cf12e2131c0aa89ae91a721dc27981150dca268414084c711a613cc14084c7085224a415793fb26fe1ef243bc6e3117225c447e8ef1042a23d2143c4f30dc6131414388c690670d8472f4551a33a238209dc13b1379133e2c889aa827724b426289c1125a131c4d38877113624b409d84d3099e154441948e38dca238c3644833898a131c08a8a07135e20cc4e4492d913605044968966934313ac3c949618cd61142496c28109ea231c09c889a90ef134c4ea47df89d62302267c9d5137a21dc4de87df099d234e2c888b4899f133c09c81411159133e4de81150dce1bb446987c30f76146c20a84cf0b22269a494c92d0b2224a2469c2b505fe1414376948306020b5c46986ad1299234e1cc87f38e7a1c6a09dc89b09a60e643f988d3134226ec09d89d1033a258209dc6e10992270c4af89710275270e0ce8966937727740ce896c9343275434d907f132f084448d48d389a6226c3f988d3140d25c6188830f022613d497448d3873227b443bc7df0272234a3f9c87713f6275473387f3271d2416397872112e121de39089fa8fe715dc05f47df89ea21da2adc2fd23a5134e44d89bd0ab6269c2ad84f109a61054263830b061e1f7c36444d38fe605044de84f109a61b844828959082a0c4418781390a2a22b440581130f6d241627882808fe726bc1cc89eb098e13c420a830b06220c3418789970a2a202c40687ef0fca518c1e3867b01262414167812b09ca04e44e487f3119d265e1cc89eb098e13c420a830b061e1f7a269c3990992134c4d048fd873222a44dd84cd134122a626284c7132d156e2ad88fd09e222a443b8ef1120a050410a896c91533bc40a08139115a085445449238272233a3f9c4c5022613c43f986e3140e145c405912d0e0a41fc49147f3898a1fca43bc113061e0c4437084c90f4a203443b48fd873205047788961042a23f22adc1410ab626f61cc89e68ab7259c2ad89b91381241e09c88c68ab73bc410289070ab6085448149079de226f410a8906937b1424108861d123526e627884c505011fce27887f2850f0c44187811325d10a06188830f0a2e0a1c405828305021eda44ac4c9112a2002143c311061e0544143828925d126d627187a692e714242aa48c18a121e9a442c7390215153e16984eb0a9e1b223f9c311061e4ba23efc083144e0f1a2abc723232104ee09d88be873305141cc896689df44c4460913a873313bc4bf839911090ef627e928487330ef44d384ef000237ec20d84db09fe25cc3f98557086e26cc4ea848909f20e644fa84d70fbd26ce1d692fd0852046c08c844f06c24dc2227c027067a113a2abc9730d7a270424784cf0faa155c4fd49b18ada15924d6c66b2111267e02191389323267c4bec4611c6d1f7e08882b50dc20c2c188830d061e0b7427c89950fbe1edc3d287dd0eee1e141c88d9f019604ca4b9c9ef12e627ec37183bd134e0c44187897d0e5a27d409f87f3118e044426b84fb0f6e15924bec3bd1bf6269a4b9c3bd134e1c9c6fd43bd828613bc4bf889b08260ef244fc3430682003ca9048918682538c2be86fe899f27bc4e084cf13e90a6e14d82930039222617d801c8ab70b7c2ad44478c8a111a2adc311061a13dc340943f26e512a619889730c7a30f425485e90ab647ba277c4ef110b04fc463488186aa24d233bc63d0de617a461e44ef89de19dc44043bd86160c3c98684d5077922064fd8881083a13bc442872d0e6213ec4c889d512ce27bc3f9897d0731220644089a6910b13bc26e86a4910313bc26e841d0d4a1cc4396899102261b8c27d89ad02862244444889f260e2544442825b110126b6188830f09aa1edc3bb930d12cd269699085730741267e0898311061e128c3c68130932313ec1748987a8ca02c409983510f1619ec4399413083a0d540fac1f527e517d61d685e9233513be4fa84ef134a261c4cf44ef89f627ec27c89a505ba13bc2fa86a52322129c4c88211122d) (q (ReplayFast.packedGroup 6 0x444188830f0616128c3e3878d101a1464208800b061a09fc46e8132861b26f427a809f099604443e3880d0a320c3c18884a30f02036c091400b937a13d404f84cb02220c2c3e3880d00161462185c9bd09ea027c265830b061a0a0c75e8ee109a6146477d880d07261de44ae900302463cc473881d50a620b4410c87010a6f15f41a04531937a23d424588ec89a70c340058ee088d71e9c4de897f1405002e003812d137a027c08e8399028e002c3d7819d09ce0d5468e400b8f4e26f44e6848b06aa263a003c9bd061a001c00588ad08d61c842988ee10a6e134ca5c84551df610544d34537825a027c08e83990a6b0bfc0a34531937a13d404f84cb02221f1c40685190a62001c00588ad08d61c844ca82e1129914c600389bd001622b4235872109ea027c265811106220c3c14184a30f1a1c1448d446b8f4e234c4de400b801622bc4f742818a1226d2005c12d166a027c08e8399028d001e45789bd0f4e027c2658971116a001c21b809f137a132c4b884f50a2e202c3f788af0dda1e9c29b83110a6a14c4186846b28c61a4442588450c9a002c5018877050225aa005c65f1e11001e04f89bd099625c414184f50a2e20343bc81210fd2202c3f788af0dda1e9c29b83110a6a0c3445f846b28c61a444258769108a001ca4389cd138a2dac4a14007813e26f426585370616002c00383110a6203ec3278442917f1e9c45ac9e113b21c8478948af937a13d404f84cb0d7a22bc45688b5117e0a044af48bf813e26f426584f508d622fc140895a917f26f44dc8923131624f245ac9bd09ea1af4457809f099622b44b888bf0f4e1c944f0846b116922fe4de88ad1e2522d63d389cd12aa248c12b8938915f26f427a809f099622bc45a895f05660b7418094250f7a1f0c89687bb0266033c28c48b5915e26f4243809f099625c414482832332205c3e2830112cd22be27189bd09ea1e9c04f84cb115e121c235897110ee09844aa48af8f4e23044f048778e4a3c4a3d3c09f137a132c0888311061e1b8c27993e125d221bc4c289ab115e21dc3d389d9269a09844a247a786220c3c4de809f27c221bc4578e370cf61e149ce84f30996203428c8e25016218443d348af925a233c27189ab130a027c4de84cb06220c3c371811109e64ba49f0880d117e04f44658491115e49cc4a488b4917f26ac4c288bf027a232a45fc985137a027c2658311061e4f844069199027a22fa467c98512a604f44674953935626f4279809f09960c4418793e1101a146420886e302224ba43da88670f0a21bc9ce8e251c6e1844058867b096221dc4e189b313b1233e49689ab137a13cc04f84cb06220c3c9f0880d0a32044437187b510ce254c3c092e91196233c24882c11b3e44ec9b288af0c7a3b5445a49b38d8244ea496c9ab130a26f4279809f09960c4418793e1101a146420886e302224ba43c2886f115a04f44968989a73a389471b8611131126ae13c8984933b21bc0fa4989816219ec258498592ce26f4279809f09960c4418793e1101a14644a9878101b6540a4bfc48d1399254e04f89bd09960444188830f0dc613cc251494da4a62532497c69f0d2e06c2494c42926fd248e04f8311088d244e159810509f21d3a483c3ad1e55240e217924890531b9c38e892f051a20a426085e1231523f62ff8706903b0ecc2fc881c919b0cf41cb48b98d821bc244dc4e113651fce1aa83ad08324fba332c73d0215027e04f89bc8aa314243f944cf89ee4b521e6c41923350b8e46687a0813f027c44d413b8cca3b5204fc13b099e027c4e0847f13a9027e09d8907099e027c1e682e3098a23f40a0892912b50b8e09d84cf013e13cc37182e30272240c45c81130aa122e645c848b115d240e20b897e8f4f1044258c4b11da10b8e09d84cf013e0b8c09c892d06aa13cc37181130f8e21bc99b847885c70d5409d84cf013e241c1e687a7027214cc04f84f30dc60c441878879118e0b8c089935303e91e9e27986e306160c3420883550832153c74a8550879b2724262848b091a11fc4c489ff13ba0f3420884f30e121b8c1aa855107320c340898edd119e04f439c43cd89e61b8c188830f06aa14cc4a982e303ea21bc1e687a483eb0d54387870d0c2219ec0fa43cd8226248a04fc9fb0276241c267809f13e906ae39081ab271e169416987210356103c2ef83cc8aa314643e3880c850f0b4c71085510d91027e16984eb0a1202fc4568287075a22a404f8419130a4fca04fc509017e22b414388a90dca045427583ad098210c43d382d312ea04e449682dd09ea1b2404f84790d5225ec0f994a71c420ca44ce8211098a244a454c6e5022a13ac1d684c108620d8436480998132027c0134287817e22b409c892d022613ac28487a712ea0b7427a82d3073222a42a78903096e26741aa82871a3a51d4a65428786160c4418783f52abe3a7c143499d86160c44186830f1d2a3a643d28785026602c4a53898588f225ee38881b6925b24b445c497592d612344ad49038a9e02fc456850909d61b9408a84c10766240c1aa925f123f1c5c1cf89178ae215bc4704903817e1424481491586c254b2481c6e5022a13ac26088ad29ae153c27586e5022a0c2c186955f215a100447dd01301a23e6a05fc50909d61b9408a872108aa399c9c78d9b0b7a194c32e8915017e130421a85118042) (ReplayFast.packedGroup 6 0x18341378c768fdf036c16888891a061374396938d0b7a31dc313818b040202c471287850ef218340a18a668f4f0ecc0e84295a95a0a5238cc48d180d19e614a8718861f0c3c6b646378a120bf408b86e508d646d4050842d072d144604e8026861f0c3c67e85110a6b385c43b430f81fe21dc08a830f018e1b9409c83c919fa35d45948d430f4e2524405886b1c6e18dc10f82730a6918de6a18949102e1f1467e954719350c3e187887719fa144491b884e8a232a3c2658636861f0c3c3f780fe864f22b417d82d3022a1b94a2287211142399c9c786530cba0cac1f383270cf2144411548a185a61c847339161081e194c450430f81fe33f4063813910ee0f245948d43098e0c3a456c721295a16f459988a187ce1a6438c400d821a498400642898e420a22440c61b1059213e10a8c0e908f132c2638a7e906f17fc2fc81b08fdf3bc42f647b585d2549a063c0c71ae517d6a1c89108abf340c67f8ca881ff220460740c7818e051407f45359aea4d74662420389ae0a2c71b40ff818e04fc67e8b2902862a3c16e855f151e0b742598d4281b71ed467e40c79ada031c06d82030a6a050454787ef01fe35c42fa8641106d1fbe0a08a8f293a2ca44138d748a6b04f4063420398b2082c60740db9ada080c06387ef027a09ac162884704f214d406d8a8f193635c4a458d9e8fdf080c063813d151e1a4c13b8c591652132417287ef2a4e50546a1482789ea132417495271b3e036c06695068d2731641078bac84070504063c0c70406051a31bca8f062a2ca2128c2510c6e516a101c11d018e213c43b8881181e33f415a82171ada2ca45d684c905ba13d41018d7528b221e4450830102a23b0434987bc8407464483f86d30e79031e43b82f91102303c0df813919fa35b45479237018e35d41018611104d220610a8cfc90ef3164427c21119f9213615c812290971c14896880b09ea20ee263884c906f49fc60747ff8a7e48823c4c5e925f51a4e43585632a2e1c3c360862d0b1e175c30c883710761e243ff814d117a090c34948318b0a041a12bc45302071b9c28691b5085a0bf446640ff827a03fc27a8b2881ff13245948519151e20341608d7127a21de48988311100223e45ea825717c60b841f580ff0206001cabc4535899214d48b2880d0a32146c27a8d77165610dc2488b0f083220c229ac4c9142e464c29a4847858a13242f68a8f22ca2ca440694d08a731d4c29c48458e8214e241cc4c90a32460c24d4831963e12a45874829952253b4549481b882e4f423f7c4c918b235c459482e5016e1ecc24684911aae34a40a0841909522a3a3f1c61b22e11f86a1494148eb313d43ac87048f9f163c31687c78c3220e43c647b5842e2eb23a5c33325a519462b18651108e1d2a3d7c6e923811e9e16f82dd165d1616418878c87870f0c1a34007800e16123cec00727990036003800c8f1b001c3f04539800e14e23c4c00725d51d2e00387e28e83001c3a546ff800e1d02358c0db27d91a566cb87ed23551a46712878901bd19de97c842d0651193e29390c48beb104420a8417181e355c6a18d290bea3642326c411095114d629a8a908bdb10546a145e58cee1bc215fc007057e0ba426485191d8a202c406886b226238dca9f86f30c5a163c2b185ed10350c5618a80cd01b6532a29ac801149914c68b2880c89a7202c4a4401d85a200721dfc509077d128e39094ad077d11ae2739089075a180c260863125f641a4225857d236e0f0e0098434877f1c6c34a83be873305943d841e9843207a48444311a6ae460c445430fa926532a144cd9b0b79090e17486e3022644b443582430ee10a0e99d890c80170ad49a7877f2905001e003800b1c2e265a04fc09f22e1002e0058966836f10a4440409f88061e82003c007118d002e003813d118d001e4de84f5013e132c0888311061e001c0db86e10582128c3da87c70f02219c406913b109e2702003c0070dc206da003c007013e04441878311137a132c27a87b510ce002c31e913b13e9002e04f800700160acc15c82c112da09ac49b400b8016027c088830f062226f426584f50f6a219c2f48ddd036f001c4fa400b813e26f426584f5061e0c4408884a30f02048c041951d0f8e203428c84110f6a219c00391bf001637744fa400b813e26f426584f5061e0c4408884a30f02048c04187c7101a146400383c3135e002c4ac81b705ca243c8bd8eed11e106de04f89bd099613d408887c7101a265428c400b813e04441878311137a132c27a899a800f001c005842909c60a0c144850506164fa41c987030cae06dc358879d105106de0db858b08e50e4e282828d05261c749f187ce8617141421484e30dca1bfc8c58667051a0a4c3e785e50e390a0e3d389fb06160b74003800b050637644de84f5013e132c18685190822001c28282dd001604cc05892850e221a8c21484e308a2199c1e0430d85ba40aa185c0070016138c14487af12cd0a263d389fa8507138c3d3809f05660ae414187250f2624e2141c4e30f262492005c09f137a132c005828906160a0c159830c8513002c04f89bd09960a2416e830d861a25c2185c09f07320474096800b061614d4186c7a7137a24144ba872508d50c2e04f89bd099613d428b880d0ef2048c06687b2801726f404f84cb00163c4c4b8400b800e26f427a809f0996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c40b87c50602084415a8c6091eb04e4a05800b04b61414287873d1c0e23b428d880b225a09bc4f28fcd214a068c554870516b123c64788c7b1a22192c67b48f1a4aa31f43208c7491db105467442f989d61a7c17c85bc91a70b7caaa48bd917a4f7a466c2cf0442246a465c4a7264922f69be92b4911f14ec2ce8349073d211e30085fb03610e461c880268cc3198484448338d9e08fa3eec42f22c51f0e17395428d6f02f421884012a5917062e085c303610be634b86cb01f102ee17c80ba8cd310bc23b417f9ade05fc8f3465b93061ada269d3e310790e460e9927682ff17fc2fc892e81f320dc47040818d3e51fa032c42f0c75002e005940b0722019426484c7116a26846aa40658272002c287940b0722134c110808108524f7c2728d39256a2fc44d0936d0cda196c39b8097004e09bc1ae80f904b605fc35994310b3a01941d0887d01621044a658b8e81030e44687808100160e441378211042e2d92040c00b04e6002c09c940b0722134c27a80811296145c20a8d41091a354a040c00b04de04e4287839109a60b7427a880b102e44b43e281330162020410b86ab17791966a53952c81030204281822111961b2432c8669013a0fe401393b306c212dc23a44d3961209bc10b8ab88723002ca0582cf0722130c09584d30f86338a269c42909a51f0e005940b072209bca7c43918016502c1c8842909ca4db4269d3c10cd90e46005940b072223c43e187dd101625242698c388fbb143c896886b1c4a38dca40939c8f87002c3e1839111e2502c13787dd101623d23eec25d0d2744b44358e370cf61a4c23c47c380160e4447882e909e6249428b87b320d6546440580b1016e19ec308912d10d61f0c620934d04b630ba3e1c26f0f850e460058273072112861088c4e87230e440058139281612844a58e0f12463472250c2cf1016128409584a7094a3962250c0970442027401384a110151f0e12d8e5f0d271d8444744a1a25a21ac7128e37273a02c433d861110650e46005813904de0c3610b8ab28017002c18684a1098a132445a8d6b19f608441e48c56861b12840058d0f00160c341088c62861b0e44005830d0792328c6b28d850a3f12b4741430d8722002c186800b194512b642e8867225a1eec4db430d89ea0abc6a78415061a14621c8c00b002b04e459e400b8942002c26284c9002a24141c8851f1ac50e4626384c50a1e34f46458d3f021e08443de8c4d10d6243c65b400b89423bc43498905002a143c00588470f8612b42468391279218f405b88cb2aae30aa256cc25095a322a1c8c2df09e6123444593c911ca54644068811016202dc33d86110fca1fa43ee8c231cbe10541a5835507223082423c847191e30a4256c4150959211e16f8211108e3142005c693120a00540df88bd0f86233416f84f311a60ad4005925706222c041798c6a91a7324464c88d7091a202c9ed8b0105e631ba466c7c30a1e243c39d8e67271e17fc33a842f11da4f6c63647c385be13cc157810f02a21f0c24684910f76234c4a483551a2d22f648280150d2624b46a546939de2241400a8139119a24dc45e8692926f084456a48cd8a1e24dc45e8ae3091a23349ed890f15b522f616f84f3055e043c0a887c3091a1eec45e493785be2c645738847908e235a083c2af2905005600a81071de220a626384c51a75041e48288291de2041a467c21118c1041e083892d1919041e0e48107126e153c46784112642557a467c50309e6143ca8794cb119e1462496c5030a1e24b249bc5030a1e3534496c41511ae543ca6588cf901618440588e59096e2d7a083c8cf082a041a414cef1120a04e44148b1689434f7c7788d39256a15f49e1834487230c741c8844301961282492ccd712470d54469491b8256144604b8510894312841e3490f859e04540df82f30f5e1cec733938f121b17fc33a49059de223c4281850f11ea202c896886b1cb238949ce84b711f302c43088b5e91eb252467448f182722c0a45ac4c5116923b6281812d2a5a39641aa880b1a3a252a46ec22502a5234e281812d08f254b433d84b706a24f14058880b26a210444a545858992131c6aa410781aa38941a887850f1644c443994db1abe3a0c9ce862d0c92175c08389930b1e1612467c4f50a32205c3e286aa89a713d49518ce9225a134a466d55716362ba418bc415062d232e39d8e66918f2bf42468b04917f13142638b14917b252458a48b5898e3502423c8170f8a551a414c8d7102e1f140878ae48d270844565453584222b4a124c355073d06ae34d81ab08f105e645781bb018e086406d882904921a4c29a82ed04d609840bc4535908e143c29a95330a32202c8968b290e0a3162349c1bb2322036c13a8692905309e406d4249827a036a0ddc30901b505e60bc8b291aea326c6b881bb198905e650b8a9114ae2a4c4148a4d05c24d3410d939110e205e412448af8282036a450d45f095e187243bd32303a10c9e27583268bdb105c69445358bda35b2187d24f25a5036e67e85351652036c18780c710ee35d42b687bd02861504547487788361f52427c3572a9d03fe3968dfa81b7036c18780c710ee155c6ba8d4305be213c2598a8e81b714d457f8877061e031c06d80fe909f050c18747ef80360d9206dcce505a2222468180db0fde51646548cff1c6e21bc0a1877914ce) (ReplayFast.packedGroup 6 0x4dc417a842924ba19ec70b806d019205a60b48491065b23d468542f5815e100c2ad41d18a1e1cec39e86b902fe051a0dbc4e3076607442284193a3da20da09ac2d109c610a428186a30d521c4441b881d026905fe16884e30852140c08b855b09820ecc1ff91710d461aa441b813583a21c1a073c0290016143c0738135036e051a09ac00b0a1e051c00082090852002c287811713be1644aaf842100da497470b867b026a05a426185bd019105a6aaf890e826b1b5487e838f1f81039e28780290016471c377873905a205fa04bc4790e22487a036c50f012d016e05782fd25c100a6005850f028e140c0368475085e12ec25c84a708f2039c01481350d6e049c02d85a30fe504d6281855b27fa4a948b1405b9c2e140c0368475085e11e433d80e7001600a402d8219024e1aa42d1859d0326487c09a83d50cb504d605084a7265e078a036c00b0a1e051c1b0802900da0cfc451930500520d84036833f114619ec1aa8e1706be016c10c80e7001604d41fb8403015e064c20b88f121ed04d62ad92a50d6501b670b811706aa00041af802900b60eb4050806d08e204d435192ab02d20fdc89f4193951601248b988f120d505a605082f507b2420a09ac0a106be211c0c982f481cf016c014800b0a1e039c0a3850308ea10c425d84b9094e11e434d8d490102002c10c8a8b1c2e049c35b839702d64ff49a882d70c22491c20891b71d8a55bc0244127894e211c05082f525f62a1c09a40e78016143c0a3850f001600a402d832d06aa00041b08081075a140c70b833f1146060c34b83e907b60f840738847080620f40d886d50d9e160c0b481271701039e21891d3052e039a1f4c08106c20cfc4518697108e0d541f283e907ee0bd21f2d00303c50cfe05e8390865b0204050806d0d2e211c0c9814705eb027c8e94193908e02841fb840307d204d641e833f0361027e146930e80db028428188cb08ee04d4217833f108e06c483483f51079016e01483ad0a06002c287806d0d721cec39e86032112139c84a8183013e016c23c8713072e051a04fc3ad06aa0d8404f913907220fdc1f24183823250f204fc0a107da00c404f814680db01b40a34135919611dc9dd842f108d01b646887390db2422202dd089212a4f6430180a122fa0cfc40986750c6211ca02cc3ad080a382c30d40298016143c02c865d0306051c1aa84790d5e4f042188533231e09041b38459025a385c17a839700521be490f826503263dcc03692590b9a15d42b78559026a016c7be9067065a412a09ad0e12062415409a90b280b7002402d847a8df30bd492392e1074209942e641838cba0164005850f0306051c34fd3c1085e12ec25c84a706aa11e41b3812d0d3e50c48b186b3294e167403686b68d3f4f0421784b7015e0bf4970854e8307002c28781471c2e197402c850f0102060c764869b06aa1a7a0c1c12d278212ec25c84a71d920d541b394a71b1a1adc36a806d9ee600a422c88cd221621f437c818325121f5c3ed92610ec6042403680e31edd060e818907b03063ed237cd06120aa413c9058f7c8d3f491c31581c30daa0e841cf92e1051a507232ec05906aa143c32e8533239211e232ec05906aa143c32e873b0e7a0b449e08479094e12ec21784310d521c4ca488711256e20dc38b87070ae2204c466465d80b2143c764869f0d361ce22f9c2d10cba23f202cc00b0a1e557c210877300b243dc0a38cd71c2e241202cc7730a1e002c39d80590d5a0b8c0a340598a1e1dcc39e86ed0e761084aaf80010016072422c81471ba604b470b855b05c6207c38886a90d46487c41b83fd08e21be4478905721e243bc84d90f30ac601642eb903301c604243b7882f0be523c64828cd68ee7099c005955f0a1e1084479814713be385c478877321ed23c687b8a7d08f2487c33d9247121e0d04ab647738a1e1084aaf814720ba385c0968459230e427c3b988f120711dce02c8597048a1dcc004491b8cba06c2479c00b0a1e23cc0a3490f921e33841088c4a91e7143c46887390da60b4423c88cb24ba0d7c21788370db21c1a478ca7d11e6122c4788cfb0422315a479c8f3121f13cc8b98dce91e7322453d80f11a4d1a7e16883550a0635249e08479094e1b2c34f88370e0d23c62798519101621ac386938b0f850e461c8809b004d028e37381bf0145188e16e95468a9f0d542a793f28aff0b3c48d454f934a186a288c837245614721e2c50f0e7a025e210955f21ed002e00580970d360b3c5d7847911960d8448d433789ea23ca04bc00b0a0a025c2148d391de211d41aa88bc812f0cdc00585050d921444287800b066e0f1431186c9013a025c778854f09d60b3c35186a912f61c5c41b891711c223342bf8361004e4d6c9d2451188ee11e421883610a21233690f839f08410f16005833709d6143c466940b0a9e0f141b0921f08f21084137839f122e37a2463c83703c5188e2fc909511c10f1627582cf078a188c470883712f6240a19bc00b0a0a231c2728d391de24f7c95a88bd066e4a149b8924d06ba2332463c8f10016143c09c8e071de234fc4638905842223d42468c54918f231c47684f50a32202c89687051882123461d48f58422317a478c8f100163bc4287873d231e2412478c8f50c1e143c478873d221d23d6005940b04b623d4482c50f1c0e023416c84a1082a)) (q (ReplayFast.packedGroup 6 0x10840d7807f082202c409b8261268e050435b93c30aa106be004813d084202c436781d303824e6c35b81ae88431b3c0e0850f16be12dc28782292782108236ccfcd01ae3ff2002c00510f901fe1aa850327e601fc25b8914835f143c210955f0ba604dc7e081af21f918ae3ed847887d30fa49e045d586b6173209bc1370db1127631988368383002435b86cf038209d409e801108060fec0a088a3245a557c7fb43398bbe166c31541c18382002436786b704ea4b745d082c504c209d49a38503027a0bc438d81410ba64b5c19c93c30e02104424e855191e2154424688f28383002413081c0873f11e43ee952c83831adc0e092ab22c61b3c11483f508f1074e13a80088383140c00486cf0d6e0b14287814104ea09ac47e81d307ea1084a969371073e0fa40e041d38d9e140c00482f10e361a8c373891d0d6e0b1419c93510f22557c1b08ce7103e548c11582ab03ae074c3e68043172e0e0c47d400586060012175c2eb0f5d08a681080dd01aa3d9a0c5c0b501661d020b3c1bf0baa059c0c58229065101ce2e4818d00e524760158087121f17a489749058dca138c97e48fd9b1226649a345698dce15a2479c20f18bd23c60648c550eb22c8246bca2316c64d545ae449d89da1272468c56f29190d6e1ad859d08f12336282930291470e841ce857310bd215621783de86730d5428183a126424fe494541c1a2160ce496881c08db313b436c482f814247fc1c8481f9f72034480f481d96b61d64557420d841a1d645b047d983ea1f623edc42f0d651f662818477122a5244a0047d78a06226a3a2c42f0e891f0e1aa88548e8b1a9c3a241e5a93207923d8c2ab03ea524423b47938dd2211c4d4477386be166c9f7476d8832211c8cd4507908e141a3b4cddd0de61d8e15d8a50845308a40d8469f827a002219cc04306721a7a39cc53b25cd1be6201876c8db32acc3ac950b066d1b3e18480088d6f09e40044169a48e49f207dca8b02d21adc2798b11143603ec57246b7a2ee2bac43a8b428d3f4bbc0f145918b223d9c06b8fe68cbb3f3406890268b2303442adc0cd1e9915467e681a3214906967c781a51f7114469f1862a89734dac91d449d96c21d64559447b83ca15ec0ef43c5a13e068c7e043978f5e211a0fac4b914520aaa0b6c415189d05a64a78519101644b43828b20826f10545d1412785760ae453640fb8996122c5c9400b871e0e0c7cd4009801204dc005850f028e002470b816880130e5c00440bd987e1c1458140299a16123467a4009801605b41e282191516143c014814701f602f412d800903ea11ec3e18ec50c22049c3f98cd6824f00a4110906b0cf6049a23dccfb14de344c23d8d14878b143c005814701f605b400480290d3e335c036419f8582067a0fac411082e29a461f8cf51a1a343c66e82e7058213cc0cf81f4872f002c177416d801605b4177c50f2585067e437957310e505fe271879282db002c2878147005203ec39d80bd0a1e03ec39d800b001200a4476817f093a0f14287800b00521cec0bf849d028e096c40f82ef0012335c110839702da019c1378fb705c6426c0cf8711299e2d62283c2c9228d0cfe0c1832885eb129c7814127a4ba11e4217836106be049c19f41698052143c005814704e605a4005850f005205fe0a38507085211d413986e705ea05fc39e44d38b5216741d0449d828e108434f835527821cf439d82ef08f2129c21792e10d5214421e2c1470e760b8c388839986aa487a057c7110b21002600480af026f002c287814709c210a408b850709a610a492e9195250e00c409b40af8a1e002c961800b0a1e02bc0a343158422085c5b040af8016002401480fb0a1e02bc0b4c73b10060324214925d278219ec0b483c4815f0024373817f0a1e03ec39e80af0ab60024201813681f709cc01440098016143c004814681870b7c16c8af8812f127444540099c2e002404b80c30cba0acc014825b186a40ac014825b186a197415983010a1e1cec10c865d00521ef4435831504b603ea18ac7bf22620acc18a8da32af6361218acd831b0213ccaba40fb997a35949a68d608187025c00480290a1e02f62ad80c3017a0284110833e817b156c11080bd04de379417e873d0aa202bc35486a30c360fec4238a58812f002432e80290cc2025c4068211042e2d841cc8c60812f00a412e88d1186a0024330865d0996084410b8c5518c62d8463084f31c1e059428c848b0f6210444ce8c448113167c23c40098cba132c18a82b30a1e1b3c04b873b0d6e203440b87790f8a540c89288f50112520c014822d08b2143c34f84212abe417407180090ede1da407d848d00d9025e32e82b30052096c04b880d102e1de43e2930d290632e204bc6cf0a1e00a436c84112abe0d5404b869e8db3241428d46cf8cba1b3c4068779261a1282367c8d10d6f19742658211189e235c631469f84b61a7a32ec00b0a1e051c0058e170b5d196e273851c8c63105454045af842229122c8c83d0e2d160e1f387d888f74d5424685ae87ff132c18a43ed8992132c53643e985a2129c2178703121a462a1ecc1bf12390f561088c54876721d469941d1842229220dbc28f27cd039e20a87588053002c28780290852039c0e881b706aa24d40a341b78852140c28780011ba64dc41af83b309c606dc26043b38a1e140c000889b028e) (q (ReplayFast.packedGroup 6 0x24962878e02838b071493b4923820a417a48cc53f0a761aea489cd6b260e3302206c6e70a121032421c8432115243e1058ac4891712342458d2c9207001c09846f984d61be247ec083120d23ee606848d183923ce03b802691e313242658a1e91cf13242628d6291cb09bc51548dd8996131454442a982aa0aa43eb48b399ea222c68548ad8eda309a235c48b08d51f8e0828420824304cc003c053000e04823b6c26b0ed91f7626584c514811db661f821704de2d8231cc10507d508a631c8229027a30fa31cc76d045204f463c422b8c7208aa227c487089d1e2620a8c8c8edb04f4114826f041e2e223abc80d0aa11c7e6cf8ddd01061e2238dc5110b451c065428487090a337a2afc76d0abd1bf67188caa8df305e4181465b890e1be209dc13b19b914561739373153511ae20b8514889f11fc64b4229842208a422782110cb608a46148215177e05e424386fd000a1c04616850d0dca045c26582b31bfe20343bc88e92a06308c041846a8e03084432d8229185208545df8179090e1a0447284cb098e28fc7788c228dfb084432d8229185230ac26482b50e8630b410a8bbf02f213c48cc8311101a30943bc91310fba536c2f4863d027228fc47495031846020c081946a8453084437e8139148a08a40bc84871bfe205c3e2891104b630ca37ec65b11e91be6340906a8cf3132c2638a828ccf1b2c3f1465b842209cc613444f827228fa123c4e1089d05ee10d817b1e2e041412346538bd24aca2ffc00b0bfd0a3e147929e8017194c00588448ca70df41c4838b1f3d187e7dc94e506ee3e9a2ffd5411f6d160e7e29105034e428a2a2c5ff0cce2382234c425090611a2112c22526ed0c9619285df264508de4598757046d0f9e17d872122c21514207828f0b060f9c19281b08b071c8432991da8a8b15143128678854f1c0c8c58577054d0aae17d85050df2160c38f41f7855607dc12a45838c4a187c32d81d90bfa240c2c146f985a613ac35186a912f6160c19285e78bfa196a0bbc2d309d64e540bb446d88da478409744a58e7612922e4c5d50ba50a56390829485131c841444237857208da11cc4e30e0e08e40e185e6894b4e3c9a18e6680af1c8402b429585f622b425293ab0e36187c14a44a388521be2144d4ad05a2366c2518289052e1bf48ee85c90e011bf625385f9106e1bf414a863a829f10942418446829b05340a78770899b0e941e3429d899a0a7234cc6992431235e4b4840a91734b1c951444d89f6044c371844d1cb122ae26c845091372ac4355467f858219fa006d3b500190a76371842526a64dca05fd4b1021d015e1698057017d02e614e871e801b51bc7128e3701c602e4341800c90cb0fc423845f58d0617d23d3c6e50f4e112a428c2d10bfe15c43834845a16e43b41c28fb890830b442ff891890730fdc100482f837e0bcc46e475da9fa16543ae400781c6001a38ac643112515ae393869b0e2a15aa410c115059e028a40ec727275d15ae34d884082c315ac0b047dd8992357a11cc6570cce08e2328c5d70ca11f6e0e280268fb3464461347cd967648dc630409d813a1b223e1c34b08d106a60d4908e888317fc37b85f9088247b411c47b785620abc5ef4793992a2cd464f476d99fe1a0465647639c6228423a7ce3115e91d0e15a82df2aae255c92b87bf10d644c445c95168e3b22ac28d46f989c64fa4185444d88461eda11fc1d9047d0826104844c8d9f105441c46b78c224e4a07ed18501f91a7e6929487190d0f1626383c489372cec24d8ac488fb0d5423e465585821d8a2e4c653036111f64358503278a38dc25b847c8b470eb43b6459185c2244a0f3c2cd03cd0c0e114830283eb4aac0fa4569822a33ca14ac7210529040e08b810289471424251455188fe1d0a288c6e911cd049e157812681870b740614179800a05e224ec1bf1b8d10e628194d888430b743a740fd89961452052c2db05b230c2004c0fd0012168c05243e985b60b7456943db89920ad40a8432390de1e144c4432186460c8442243c59072126c2f8849f10c90e7e2798820860730fc1058bf28453084410a8bc882ef05dc02086c8841b140c482935e83eb491c2c541d783ea15a20e9c02b121e55120e0c59f08e506be6c4885108f1064684e806683071baca29400986aa4bb400440fba2aa39540f0407f922e172a004c3550a0603f43e191a10a21001600486cf000a1adc03f81d301f6098437c826108f247642da8137a3220e7a07dc2ed037e0b148cb85c90b4e1e4c1358261288e1d8423c801b2922501c155407f83a6001403f8009123a0bb40df82c504d609840fa86f92a5901fe36780052322002435b91970b92074c1308761073d0126372938f09d61272002c1d300fe1adc00287f308320d5445140058d3e060c281807f0002226c35b81d30ba6002416286cf04c206440a094bd043201242088655227e500c43e8dcd000a075c18187d88093174c0c8850301620bfc09b83c528060fec135806b273603ec5688048826f2a2c2e9881d026e0834178871d07f643f20c1c1d30d9e01fc00485910452387c1e783db04c2140c9a38183105d04de545894b101a44c45598bb50eb2235a07dca8b066e03ec4a5833710162b5456c9535159901fe3678421035e247435b813700fe10e41f4413784d6002203fc6cf038200249cd813d03a6) (ReplayFast.packedGroup 6 0xeb414880db09323c5c15788de91f7205c3e2800323964fea473c2150006239c0838bd891cf085400188df055e099c5e648df842e0c0c5a88c1b11b3061c5f248bd822a143c0aa80db1e2e22f4242848711b233448268c6491b31424151861d0832311a45ec50f0a36023420882a31153413463046598a0a13a416988a908f225ec32c458789d204542c3851b0822315431492f908190a8e08a85090a220eb416986c90c3a0a8c44048a1917a121c2428d8718ce228469a48bd8a1e146c069873b1f991b4e83f86d3232122de8968f17114f19ac447c2670119210e46c85508fb72c8c44a8ae28f1b055406d477f8dca0eb427481150a06020426081f3085e246a3b3d3df07c61b2239bccf9012e344238cc2dd026644b43de91fc8dfb551c165469394be3a0c52a466d882a126a335c2c3238d199e42e949e8763046c1d8403180621142312cd1b0a1634ba2f3c7d7181d12461708d71092234a2170c48705c1157e896886b12fa51ba12ac2f704a90efe041884c84af045c286851105fa095c3318667077d095e08b82568a874bec8ca40bb89c21144229842d067a02ea1d8c4e109820ec4123453d882a301229cc4cb000630145ef849b92ee146224ccbdf179e22dc5ed4447800629421edd05b21ea117c86a42c3827a0b0a170c4851a59025ea438779101a123404b84468597000c5ec42c39c2e0c0a155ce310efe041a148c73b0e06462c2bb820c846f086c11b420b823210b420641f98dfa29ba001c273045a000c11481f9041608b4001822903f2286c1168003045207e437c829103f20aaa105c141157507e6001876d041609ac12d80030df211643b6821103f10aae116800304522b12148cb3909e2121c9ea423f9aa2121c6a2400790ba219c8968755000d088e6808d11025632ba110cd81233235ca003c131225a1b840898133029a001a0fccbf517c204ac5f741f1a332305a095c4870255079e57b8b431c622cb20ecc49b162d071e0a08b02837b0b84983810511be33ea0b9c4c9098a3032070c0e10e3205ca0d4cb2108fe2ca20c5ce3115e506169838ca68303385c59d400384e6000a0bfc53927c1000e137800282e703846084137a8e22a7a084c8dd0a2d03d623f84871ac1038623f84871815030e3eb80c6809b062c0de400384b609ac70b850f0586051c001804d044205fc08480c301c2254c66b825b04d6143c39d80f481c3030c001804d02fe085c07082151699038624685428187385c135825b0a1e0b0c0a38003009a088408480e102fe030c0c082e1030a04dc0e38cf727b6338c29e944302e61cec0d441c789ea161c349880a826f143c67d84c5026d06165c78b8529ea2e2a0c0c50f194e32c426282e9026f1ecc39d88a68187385c135825b0a1e0b0c0a38003009a088408480e10186085c27a84ed0a2e054440582b10d262d5a084c6c905f60aaca3982cb02120ca4314907f008207fc35481d90521042617d94470fb6080414f81c70082189411f40e184d6385c553404d84d6143c70b81470006096c06d804d0d6a04242f38aa701c2085c09b93071246344a09bcca7196213142af8dd68213143c480404d84d6036c364825b1c2e01345538109129e085c678410981b60384084907f0cf653241708105108504ae1708105131a1264845410981b6085c070c0e116ee2e2c3ad8b8481c313c427682dd21160544082894a809b0beca36866b03ce114c14f822300860f8c2bc923903f1000e135850f1c2e051c6e9825b03020f6c070936d09ca000c084804d090e085c65693071a2504261358aa6809b031c21493c302aa19b2001c22d04d6143c70b814701c210dc1ed87370302047412d81eb1f9a40ec830804d00061d9c40c8aa702124f7c73581a882131ad40639111020a119c8708761030a4292070c26b03021e3407040f58a064f041aa84a7085e04dc23c862b025650c43f9835b111e010443e40e19c2e08b4135825b07b607c422c850f0e6e051c08e8fcd2076418402680e3005a03d43b380e102122d1447382e10a1e1cdc3d988a781a23f320f8c0c70bce07c455384c9098a244a1edc26b124907c62788aa70a2e202c406912d22623c5c0f88ca7195e32b44538be083e30b741ed893c830309ac2878e17028e374c12d8955232225340f8936d0302031c9ef80432786055445e4181890e06020f8c953042a07c447d8b530e862d5a4a6d53d03e204741168fcd2076418428b804d01c600b4405881701ea44b43e28767129a03840848b4505c203443d9495584d6143c39e4953971612345c2494f88fe121c5d4494d929a2ddc78b8aac929b2a9c9fd8f1712970ac45a345a18ec24b942d083a08bcf356c6bb847f090e4c1c65f42cb8ec2179c97242c385960b0a4a2ccc11c6235aa4a1c4c909962a823feccef1c6232923dcc4c50aa210943fe478d8426085c5f6848d17e90eaea8c906b0f721eca03ac1130a2e202c896880d05d254648358e2528de14bc2eb858f0d0e11943c692e900ea0eaa49ecbe704262dfa08fc4cb27a6047a49cc3f50401179e2d584788a7b14ec29e85e6926f0eb41e6475d867e05aa2cac419074107660e381d8867f140c1d6833e892b4c4440641c5838a009a1f7d4fd0eba165424a83ee926b0dd486c492f9f963de42338fa8835306a47e647db8fb6511a496d05708ce4342315c62b08e9)))) (q (q (ReplayFast.packedGroup 6 0x21acaa4847d151d03b627a82b7098a2a6c9df806927a21de423f8411006e35c419184e71182360a045cb39012e286a036ca51193e2b94246888c808f13d43ac93d1148900fe0148141040a122c10282c3000600fc03681f32732011c27a93d5062229e2036c03f098a105c38e82c300060f1427a8a5112422a7201fc205007e000c1618c83056e29d404b8b3900d3131407881ca807f00a403684c5082e1c7410280290586000c1e5811309ea144c405880d102244b43f483dd056e103c22c84050dc60ba4712946f0a5e02cc05a8a9b01da0e7c08688790ede097c37f8a2b02ba03cc034831f011600fa207c417098a13d4289880b10d61c742028a8f2a922a6a202c417098a1c7454f43dd882e1c7452843cb898a0f1620b871d143501b6392897300d90ece53985ed124e2c3a15fd1770ec6285a073ca0f01ce292a102c279005107ce64283b314ed017e02f85a0839713d424a851682eb2c04980409996821d3c595402983e62fcc001866b03e6072c0148099057e081426384f51a16121c06d92b527be05d418d8093082a146440687e5078e0e942b440998052081420a851b101a1f9404983c5098e19ac0f981151a1a02649ef831b099a241204cc1f301320afc06d812b1956084c1328b888133072c0f98d0a8053072c0f9802903e602640e5850f040a0f2c001866b03e6026467181cb0586143c2528d0b160633d400181f309ea145c63c880f0ea2202c89682c30c8a02f45c8907e81db191421380ed1d650f2e305873d048644320e5c1f317e608140e5841501260f120e5c1cb03e63432192c4f109ea2bfa148c29119e9090e2f88d0c8397000c16181f3040a19ac02b8b03277a0b4c27584c7082a1464405880d0f520c942f4870718f2343c453863d056e086c0e58242864b0b0c0f9866b0132015c9de8205098e0c9406d80931606105428c880d0fca202c435912d0a1e0f2c1d28d0f1c4a23e49ce43258cd607cc16180571606343c98388a6857f07cc1618b02854713d43ac82be840b07cc04c8ce883e707cc24c821509ea131c20a851f0a3107ce10a80991801038627880e083570844629417385a6152a0aacb3b1642210c57240e1890e054204cc66b022a02640aa82c30cd603840b98099035607cc2748115075a103421782050832153a102d4f1160613d467a846b19b906ae0b9809903e6038433582c311c606ac58184f5116502660f9817301c219ac274800301b61544102812919ea14241058cdd1daa24dc5fe83ad120e3b5449b84190132198c8b78359080908160f980db0aa205cc070866b0586115467a82a308221064380851a83e7202c896817301c20b0c287820503e6381c05e41f3840a203c3a8880b225a05cc070866b0586000c47181ab18f202f467a8d0b005207ca102c80b225a05cc07082c30a1e036c1028b031e2e02f48268caa8523210c6864205901644b40b980e10cd60b0c0018509040a187405e420588aa202c896880f0ea233c463c80bd19ea342c0f9d07f0c8a2e420b9c0e102e62fca0dec5dd0c321d4c41f4173858603849de866b022a000c0de81731a1631e468682b7062222543c68cf482e7143c0de873b05220b0c07093bd0cd64e3c0b988b31a1e342c3b386c901b60f8c1ee9199090e1a0424b8351069602c48d0941682e719ac28781bd0e764e3c2fe8e670522038427481150006202c4358d0f02e6342a0dec291058603849de866b022a000c0de81f318f2343468784c90a32104410280db02aa0c8c45d8cf4840b03849838267195507ce0de8291058603849de80031016203489691312546343c63c89631a1a0afc15b84c91d06104420b8cf50bca33720dec2c301c24ef433582d3040a06f467a84c508d6154466e80db06aa140c04083ad0fe614cc23c840f247a07ca0dec66b040a0a4416180e1277a202c89692a3187e33d413384c5195606f406d83250efd0a4616180e1160505ceaa488fa81c308540b982910932143c070873d04220b2c32c919117950386335821501c205cc14884990a3e0b7416186ed04221bf43de912d1179147e16e88170f8a1bf224cc21509310a460b98211042a1b4c5e441738cd6038410a81150586147c2c3829100062f6460d81730cb3227460b417382e63072148c6ed058619ac08a821501c20a4428f858705ba13d4287873b271e1d9c06d82110dfa1ef4896886b02662284aa48c168b0f000c55e8ac902e62b1a28fc66b042a038410284990a3e1ef4335821501c2126408a88b70f19147e00191cb17b2041c46f449985862b120b9c9510f19038610a866b058605cc3db8ac50a3e13d410882dd12121ef43df912d226204cc05884990b0e1964070451f958a11541658c090a3e30623dbc8170f8a2424562449980062f6460c8e83181105ce10a82c300060a4456288e70f6e05cc10a829111ce19ac27481150a1e1cec9c78e670bfa12623dbc2af0f6e2f4cabd8bda92130b7437e44998006126447dc0db075a0832473c2c3042a0a44562800311ce472c0b9c90909ea05cc4c848e785860854562800311ce44b43de93fb055e2f62473c66b058608541488ac505ba13d495181330162239c24c80da91cf13a40b5877f050e17dc969932308222f048f48bc4893315446044291842a0b0c40588170f8a2b1447d912d10d6085433584e9022a0b4c47380030a1e) (ReplayFast.packedGroup 6 0x212c50d421982f608641ecc2890051086610c839f82f200a210cc137043109de27884cb02da126c1cf421989e2132c0bd88c109c603d428b880d0ef22134a4380911a7504de0bd8725043204da136c3ad0a22106442785a282f704f40a0802907b205ec13c8005018e22b444a8c5e82f70f640148005018e1014207872924a609dc136817a881f00140638a1b09921d7ca61440587b200a400280c704f20f7459c889504d62b921eec4f1099200fc3ac94c30822121c17080f50952352a1eccc61005200140638a9d1676132ca61848704f236021e5c08b128103f607e9486878b28c45f541a7957e11847b89049034e41121d9c50f00ae051a1d8c415162d0e7e628814f18990d9e2fe85f70e2d05ee5228a51145621e40bd8a1a8353116459081a9114a2b920bdc2e502f50c8e67a847f19f90c7e78b8caa86234c1c65242cb915a21d462a42c3854e146215bc2b7193d0af66518c790bea31b215bcd4b1b0212a443a8d60854f0ae481542a385b60382141c2b909960382140c4f505ba5312128cc79122231b211cc4f3099623520bac4f3099605d2115c7e310f1088616884e3054e1104168823884170ec412340f788fe1ee2024c2cf0091022e07b808a840b136447741f389c2082a0b0c119105d057608b83d8808f072402340c381ca08aa024c11500910166284805881170a7c128406d8dd218ca01cc03902c100fe20a93cf282900a616180470052050401f8003158a13d4045883b101a1de40369415146d022e02380c3180101b651d860d17b900fe0238029007e050406182c3166a138c460820509ea01b40f982e902ba000caaf80372786196c04541f3808e00a401f84e31182030c0a082c3040a13d40368b3502ba000c28c880b125207cc045c08b17a907ce0ae84f50a3220343bc806d000607cc2a48a390c1a2f6a102c003157a28345618981159107ce60285491805057626584c71465030e09b815d018600fc0238bf9083212a460c41f18662213404181f31daa15dc2a141cb8822146440687792262072a09bc03f008e1b943eb8c0f008e00fc01480c309c2230459a84cb058607c4405886b101a000c0ae8779026e2af456088fd109905760ae8367000200fc02385e682bb081406184cb008e000c46d880d2262057460c9349182d057606188db101621ac102803f09c20b0c014804711822b1409bcc172a92306a061c0470052050451b4047807e057409b80c3040a011c27a93d127aa00dc20a84872786350a0f9ced528be10ac338415d8186132c102803f008e05749e18419120e12a404182bd0ef22034110415d807e138409b80c30996081402384f5005223049e1890701060af43bb8779101a145c0ae91990f6a35d20aecd830abe35c2061c13709ea00a40a0815d050207cc373815d0dda0814014803f0282000c52880c315350a063678a8082bb00a40a081f302ba2a720f9c205008e04dc014803f028207cc54f8a9b0c624f0c2a48a8e83e700a4102803f008e04dc0a083312786106454f82e915362a3c32d8487092e0d2c1ce41cb8e3e19fa0adc4190951011e09b84f5007e0004023815b27a24f540ced55f0fae1242061c8950185056e0ad8137008e00a401f82c327ae1ddc896870509ea4f5459a80010282189462287d7293a0ecc2af8d3082b704dc27a881b008f00a413a8029028229d400180290282056c52884c9026e13d444b84170546011c28c8a9f101a52744438a9a82b700a40a08a75005200fc0a08003033a072c2e98283153628ac0ad85b30612424a0e5c029007e050459a8a9c833b00a40a08446826f00a401f8141058604dc0ce8a1b1676364428585e9126e2c5a0cec137005200fc0a082c3166a286c59c84cb27ae1de4406919927862ca209bc029007e05041618001026e23c450d8b111676105c38e850b090a030c58b4137826e05760148281007d04de014814105862c4450d8b3d082e13cc9e8403f807e01a4604404da25a044c1748e25009a1dc2086c415279d022e51a898117fd01b651e853d0a7101a60868069007e01b401f82ca80db28dc04b8c1680d30434036803f00520b2c045819d146e0ae4034847f181d03b615c8068811700fc03682cb183628dc26282e909ea0ae4a4380690eee1de423f912d10d62034099870d10da1464058867b0c2210442588c0e80db0b0c562803f80520504001803f01da32540368a8b15124f5c3c08d631ac221a4400406d807e0b0c0148b2109ea01b454493d1082a14242aa8d3a80db0b0c01f8b2109ea359454493d727aa01b4045877681db00a40a080ec821b050401440ed807e00a41618b2109ea2a249eb93d500da1ddc896808b0e0a3594a4e8c548117157c23e8d5680db4f4420b8d22807f00a40a0806d011613d401f80ed021a21d404b8d80821b01b404584f5007e03b415b8a9d06222a6a076c00314a24f542468c9e807f022c036803f005203b415b810d033a031c23f884300d22a72086c029007e01b404580ed056e131408693bf10ea01a43bb8d8508fe04da086c029007e01b404580ed153e0434741884310ba04de23e80c6821b01b454e40ed89ea13140018a51277e4f543bb847f018e067423e8ca28117000c161806d15ca0b0c50d8875167501b60148141040a00a401f84c50586000c036808b09ea03b424680971116530c4058a45026e)) (q (ReplayFast.packedGroup 6 0x5045244101855e234a079c4c705d2196c456898101e62cd409340f3808e044c26384f51292202c2af86e325d20e9c896946f020220343f488ad13020504520887f01e5049e0a08a4681ef131c174865b260e31041338c2e81e70c8422280f701e608bc118804c81fb005c63140a38206028a060c6870d16184c05ec6f10de602963248830814702dc42580a306a2350c34686811972099c6a540a39096005c6a7409d90f232ac9868cb880b721e457983ff1955015e31482fb262d005e02b805b000648dc00b850f028e015c001805b0dce0454137821f013a000c0df82fb002e249483f86290d31027602b800300b61b9c08a82fb2282208400282c904e6027419480bc80af00a402d80570146294405283ff246e2b92051c17900b6015c0518ca10992005c2879237209a2b9463681051de21e241f540a3805203f405184e700b60f9c0528057002e05e464f8a51090e0ffc6ff8ae5102e1f14060825081fb016c05183c90051028e052805b00ae005c08180db09e2323426384150052146414a880d0ef24c340518a50817b41fc31483ca814b015c00b8c7880b7015c4568211002e029402b82290052039c58180bd073e116402d8057115a005ca618c79090a04ec19140bd80ae08a4052801729aa03f2052c05b00ae08a400b83b280b7015c11480170a1e4b3c02d8017035629a202dc1e100ae08a40148179002e23b405e936680af0294093802902f213c402d923702a205cc02b823504ae00fc250423580ae00a40b9923704220b2a02bc029246e015c2d741738052016c144812d04221f320a8c02900b60a2402b8a8b04ae0322093c0a5002e00a40bc805b0512049c12b8290824f005c014817902a2015c278812682a3005c014805b05123432076c47f01d9049e2648a69007e33a2052c12700af04e402b4097842a2b1202bc029002e001406d84f10a1e015c778805b02e6025c157822d014a13240a883b10a32203489886f1042218f4569925b209a030c4104151802e001406d84f1012e0abc3f1888f00b5029600b800501b6015c02d8173167613c404b82af002e143c3f182111152023202bc103002e036c2788097055e016c00b850f00ae02944218b210fc632f482683d4814b016c02b84f1012e0abc11680170a1e233c82681550fc6023204bc139012e016c0b9822d002e143c0148ef101ce029407ecb03187e23b43ac40a5a0fe4644410904d0d96030c92d40978206016c02b801701b6005c148405b8052054407e805b046a029407e81510052005c04b82230206036c33c805b09c608b40bd88170f8a041c47a80c1199d088e08180db09e219e4535866d19d503f605280fd0052016c04b8179211218f46b08a9b01ea229207ec0a5012e005c08180db09e2358401b8a9b01ea03f2110ca6b19ee00a4a43817904331de43ab41e1802e342a0a8c127014b005c081809700b600a4051832c812f025c0a8805b04ee00a400b810301b6088c10c805b012e138c0a881e1082a18c41109237014a0a0a0f0c0170206036c11693670422203440b87790f8a041c0f080c119724c3443c41e1948a4c3462740c1837e4c4c16882fd022e1e840b087af01820782111c09702a2016c1118277805208d600286368447005c08180db043223b49b3880d0ef229a43068ce883c320dc383831328f50566529860d1949025e1cf848709e20864084880d102e1de43d487c5012e0864014954705b60a14157805b05a2088c30190890c7a08d40ac81e103c606fc04187dd2a062912111d54705b6054491b82771489025e10c801719ea025c5344219827205420e8c2fb0dce1ab40fb88cc82a3049c0d580290432005c08180db090e13c40e882af00b6049c1118b17098e054410b82d91566099404642238256088404642198052005c08180db090e13c40e882af00b6049c414815101460fa20e8c0290432016c09381d10446005c5814223802e040c06d88ed26ce202c095912d064a4a8c0518017044230ba10cc02903a2016c09380170206036c10c80a385a6045405181bf05f6022e83f8629011607fa10cc01719c6466405ec80b225a02f20e8c12703573bc40144127802e471a081c0050051016e02d80171249016e081805b002e00a400280db112a23d2081c01700b600a400280db112a342a02dc02900b6040c0938211246e3192093c103246e040c09c805b024e005c00280db00b60abc1518c608207360402d82af002e001406d81030356086477881d129b9086615788f103a3524c14041ab802e001406d82af01c20b7459d41038206131c0938ef10355049e26581d082070abc07082a305ba2b5a02dc01700b6310c91b8017000a2c1c111805b1886143c826405b802e039c00280db1a22121ca618b070272005c688848729862c1c8cc880d0ef2143c0938a6d02461cdc306808319da1384081873d00b616fa073d4d51de20fb200bc02901ce48dc0738029000a0b14a4e907f0c52005c2da81d30116028a0bdc4f1233200dc28c4167953a225454d4137837e0b148bd9545072d005e0df82c505e21b9c284874d20fe18a406285b5107a059c1a680172362180415040e787b205ec3ef8219045205ec4568137005205e446084c309c609ac22780e71bfe202c896821904522b9410c87051159086609e821887b30f640bd4219826e050410c8a81148a) (q (ReplayFast.packedGroup 6 0xa416881bf0c06016c894884c81db0b1c01481bf2112180c132947a816704f40f34073802a29f40398101073e005453e807309e6145c4068779101621ac71880a302b2000c01481bf002a29f4279851710160bb4580886b1c62040c00b813d057e260457740a384c2023600a82ef000501ce0398017002a0e7c53e84f10a2e20343bc80f10146023470b80028147005c1ff8a9e80e7005453e839f09e2145c4068779002e01cc09e808d81462c72039c01514fa0e7c2788517101a1de402d839f002e03b43068d4080b700540b640498c0645ea00ac073002a06ac0598139073e012404694dd05be0bfc1d8955d0d1a016a046c08d01660b7c001802902720124a6e825b15c2105410b8ec515322aaa046c0b3073e00a409c804929ba0aac04680e78762039a024c04901fa02cc16f82ff0272005c28783b10276131c45f8ae104e6240209dc139073e557432d868d15ea09cc56d40fd81660bfc1cf81390556012402d40e785be000c7628611042e50bc55940e1802e2beca9d91d7129102ce09c81c6802b005c00a8073835601ca052c217174d01ce059839f014a4c1c03984c7197102ce0598073014a00a40019459042e13b2059c0030052050403980e719c6151402340a580e6131c014839f0006005c2c288b50282151467780a519763c5c095912d1aa61ef4139810719250296023802880e70e7c0399307011a0294039839f05d2196c05980e1006e09743c440e180060bcc01481bf01c102ce0398049073e099c05940e1aa1e469ca6540b385d2196c00181eb02f602cc6c040498092000a052c39f00e64c1c046807305d205041cf865b04ce342a039c07305ba0e7c07080c101fa04ec78b81050f0a422c1f58779226211fc2428415014904ee00b8cd281c301cc00b80e104b6328a070c01705ba0e7c15780e104ce360a07ec0170f1218e463840c189e2005c15787e319a501262758029008e17cc0244073802e05046874049805213ac37281bf002e143c1798161008e15fc29d80c5009201cc39d404789d606fc167811505e605843d781530afe0fe40c680c51281000e0a880c10006011c08180db045203f415589511866099c62f40fd808e30fa060c0fd008f0544108813b033a000c0bf82290316067c1db84c9005205e402384f314d2258c06081290a32193466e419f827606740018229005205e4376829081830aec173880b101a21ac898870f01821c320cec211033a000c114802902f2067c68681a9802e143c0f4419f94d2055467a419d8422062e0bf8003045229a44c08ce882ff000c09e8211002e343a0b9c0170dda040c06384f10992354c01f8aa282db005c54f41558432521a0a8c13d0005047e00b8a6f29de33bc265810d109903c6278801714de33eca7780f108fe047a09dc139000502d605a825d15d902f62648b19007e287205acadd10862bf2059c2bb0dc613d4089880b101a21ac2af814d22621c3c38681950de21a2c34385d70c921f1a042c01709961314546400380062b4c05980bd016a2cec0d58a1b099213841db8017167a0b9c461802902f2196c59c81272aba02143468ae504ba2bca093c411082e03de2548b10810b0b0426482e709e61464762955d101a185430986870ef244c433f81232276108c042864902fd02d605e8003002e2cf456980b305ce02d450d84cb121e005c59e81792966196c59c40bd8166000c00b8b3d15a60b9c2798b21098a02f459d802901ee05e450d865b02aa067c59c825d031503de01481792816055205ec0030166005c59e8ad305ce02d450d80291642131400b8b3d02f2422432d863d167219840d440b5835602ce0018103002e2cf456982e716522c5c263865b16720ec4aae868d04ce2bca051c60d1441000e05180030eda1be4172870510961e14896878b0ef244c440588730aa204a40529373016602d44d68ef904e636041ee8a9a816b212c382878b10e644b440585510f0a1de48988129014a4c1c1729373197a09746b040b384e6352a052c003002e353c6b28d31135a3be4198945f1b0a1c7c54f40a38146029405a839f076e02cc62a80bd18c206ac4138a44817b02f426581ab148902f6174865b18be52cc01440b385d21b8c27a8113098a11fc212906b0f665464974868b016606f205ac0fd014b028c382878b10e602d405284cb099202f401481ab02f21454a598a9c817b06ac46e40a58e0a1e2c43980b5273a02dc1a887850146530c3ac8417017a104430986150dc613d40898047005206ac0bc868708b61e941d280a50dca180ca59919b033902962089131014a328464186550bc9029620891310ef20b941db811301ee0aec37887690a5e029207bcd2f153a0efc8f740bda9861c143c58873273a184c30a80b706a244b4405878522620edc023802902f200142a880f50d0e32544df80f71ac60aec05e40f79de210f454483ff064502d60518017194603dc26580b481ef1c143c28779002e530c3ac84171a6201a44838083109a02d60d58a9e80d3005c6b2806908fe05e2051c4f50226028c456816d016a1b8426482bb0a32203489886f10de6192431f80fd05d25574762852f0b1e03ce2eb87c6816b03f462788ad0206260405a88af148502d64a4880b225a51bc0b682e9098e0cdc762955d0b1e1a1c23289491016157c05980b5115a260418b80f701e6) (ReplayFast.packedGroup 6 0x5c6aa810d1215016e024839f090a00a40028073006e0054001808d00b6026403a82bb013a0bfc176813d14ea13240018029037e10642f2885d04ce040204ec075002a29d415d809d0992005400184191c2e17942568a1a813b00545344099873e11fc00a8a88811b01241cf84f1006e0054064805b011a04f431885191016157c50d408d873e016c00a80c909e218c428c880b101a21ac2af8779011a00a400a80031c2e039c5094073813200dc0248015000600a41cf8005058a13c42438485128601cc04e80a3016602d48b2880d0a3210442548490816b34cc0f887770abe04f459f40b3800600a41628073013a0e7c24384f1000a0054059948f027a02f2059c981047d028e024839f08fe121c0148003006e359ca47813d0fb5027600a839f090e250c24284f10052001400180171ab634d404e8d8709524594208952e813301241cf848709e20264265803701460edc0598d0b05c20adc16f84110585028e265817b1a16027416f82a6813b005400b81731b0d026601b8073802a059c1cf403780e609e404e8049073e121c03980030052001400b80b30146132c01b860322f604f4041884d0eee21ac2af8098806f01cc024839f090e027401480030166028c0df82ed027a00da051c39f002a2974983813d143902761308072806f00dc11c8981163101ce04e80730092028c014839f090e11fc15580b501da32f4a598981197102d61558cce8147028c0248073013a02d40018029073e001419184e30cbe52cc060815d01861142060c9810622038205ac0b5002a005c014839f08fe07e4532887329661eec4a48a62816b00545358487073d02761338049073e121c014809d00e6028c07a81a909c60b7c00181bf05a2132c17980170a1e1cec01b870323163b1432b86b7106d028e024839f090e00a400a82210352088a04ec39f04ce012424380b480e70e7c024807300b6121c23f809d009211fc2438073000600a405980a302ba030c06084e311d5030600b8d648167005c6c1409d89e2005404e8029016652cc1ff811e8167005c0608cfa80e701cc0018e170147005c59e4073809201cc27a8029073e11fc1ff8015002e047c0d48cfa813b005c1ff8d1280e7005400b839f090e099c5514049809201cc0518003002e00a41cf8005037e040c6ff880b10d6042409482ed013a2c040594129873e040c6ff880b10d60424718880d0ef244c400a80030a1e04a489d887b0c7a04ac0ac4129873e040c6ff880b10d604247188cd08213040c1cf8dff101621ac8968029000a005c084809d19aa3c5c059410982060e7c6ff880d0ef2205c3e29131057213c400a80030a1e042489d863d11d204a4095d287095e02ec0a34129802a005c08f81071975042600b8d15020e3352081c39f09e2000c01481bf002a040c08482ed00ea132428b880b10d62c04718813d14210426081839f09e2005408484c90a2e202c4358e3110f1042653682ab14bd040e1cf84f1002a005c5308aa50992145c4058817225a1f1478b810722ed02760018179058a14c46ff4075802a2a72039c04900e601d404e800305da00a41cf81bf0206132c6ff81751016203443587791c622134041917b0c06260409e8aee820700a40028003037e0e7c17682ff002a04f4080880b0a3604a43188a750c0624da080c0150006005c4358b01057d0276024807300ea00a41cf809d1bfe2604405886b1c6206a465c409d873e00a400a81a90c62146c405880d10d61de4046ce31013901d60018073009200a41cf82d1037e02342658dff101a1de4426808300ea132c1cf8dff1016005c28789810202099c39d4101805206a400181bf05a20bcc27187032316195c41b818f040e03f670b80e715f502361308029009206a41cf8073009202344a88267016b005454d408d80520b441cf80150006298c26384151292202c4358e1714260ba4aa49565075629ac33d8085831e197c0c991e680e7012402d80730996000c00b8029073e13c46ff880d102e1de43e2884d0106021459a917b0c0618346a98cbb025645fa042c015002e06a408f8107261a32ea039c00300b6132c0248029073e0b440df8dff101a1de4426808300e601d68bd954508f617e417581b1031e189c2da407380520e7c6ff880d0ef2005c0d4860d1a9d012600a8003002e01245458073010a13cc28b880b101a205c43587790f8a01d415c839f109a521c7188083128a00a40ca85e90a8245ec6534075802a0124545808509e6145c4069131101621ac03986931c620e7a039c01500922a2c04284f30a2e20343bc808d290e0ae403a88d300e501d60018029037e005454584f30a2e203417982c502ea459409e8b2480e700540248a8b010a13cc28b880d0ef202341cf9487057244c43718003048201cc1db8cf9032a454c89d8563044201d470b80b4811b021402480151516040400a808d04c22992046c0150752098453640858092005c042839f02aa3592042c015002e2a345528843073d01260398085011a0e7c02482ab01da055465e40ed855621e2024c00301da132c0aa8dff1016203443587791c6221346538083009200a2076c4f301fa03b440540fd802a0422076c003005206fc22c8015002e21ac0fc82ed160204f415f408d800601cc076808c81e300548e34085873e005404284f10a2e20343bc80730006))))) (q (q (q (ReplayFast.packedGroup 6 0x4260018d1881fb000c0a28c9c8117022c89940f389de21bc71b867b077903c60018c9d09fa294463c8073193e1cb43938ca11946028c64a84d90852396433340a394a2135c159893304060844145939d0b1e03c463692db0d1244ec6ee864701e5001e0018437193a24cc0818ae501fa06ec27c806914a2042463c807305ba0acc64f872d0e4e32840518ca309ae080c003828b0d161a1c89d8651273904260018a5109f2327449987310e561ccc6508ca3193e195426b82e90d024dcc1a8886f10e61de43c5890281fb000c0818ae5193a136421b893309fa10a407e8c790e621cac0a08ca11946294432a84d709f60ba433f8e590f0a1ddc090813081fb000c64e810315ca136421b82ff05ba00fc0398a51193e0acc39687271942328c26b84fb01f9040e001813f193903f6003949e81ef000c0a18c9c80e7000c63c8c9d01ee328c3918ca10d7a01cc528821716e2099407e41018422309a07ec00318f20b7464e8c6d04a216443df8c9b299a13bc64a40f9842a2f6207bc0f701e231e207bc0030e12327415e814314a103d663c8ca3193e01cc52882bd01e3084410a8c2717b25164076c21716e1001663c800514a2134414540e789f6261a032c60f00c900ee16f803a81c3034480b40c98d524cc2061c56f20f9030685a911d1fe502f626e872d0a5102d637486eb0361005e26e80168167000c59840a385662b9465084d7000e377204ec003152902660018c9c8117060c104403f8006050c6828143011600fa039c14300e501fe0248d0a80e70214039873c80f30f5c88e40738e761b2416986b9011601a445781150a0a01cc9ef88e3118a4a14021871300f101ce03488af013a01cc48b807f0da20222039c069115e022c039827d0f3e0c0a039c09d0d9201cc470919d00d222bc045817704ca02cc1b38e3b0132002e2ff800b014621141c090c081470e34a84409d8d9201cc470919d05a613ac03488af022a092448b85d504ca027438987170bc617840eb407381160b4c35c8069115e0454039827d119a1ab423c84030606074414f882480e74f6435c86c900e601fc143863d00d222bc045817709d604e408a8265016619ec05a84710132028c1e78e3a8147000c005803701462bc418087c10ea21b1c6bc40b587de0262059c47920fe4f1a039d09527b201a4457809d102601ca054c003178d01e6a8a80a900f21ec2051c00317ad0266001915919b5022e0a0808a811b02345d5864316d90236320864516e9022e001808b011a050c442408b80d222bc04585050d36026403488af01161a6c9b5409d80d23b24457409988ee232c218857e811b01a4457808b09d60be423c8361175e15fa045c14300b6000c042893f00ea01a4457879f20fe04d435486a301f219d4420827c810b000c0854075806e000c933407386aa247c23c4069800600140a1930a80b7000c332400582860012024c215182d00a627f84c0800b000c64e8141000a00dc014813900062cc400182bb00d10016001800500521bb48268884808f0b7c9b94029800601243848885000604e45988003009200dc01482af09ee016a014c037007e00142758047005101260018029000a01240398d7f263a000c15784f9209a1f8c66540738272000c0028327055e2cdc27c80730fc63332039c003064e305427580478be6011a024c0031a0e0c9c684402980520122034c4f900b71f8c6634049806e00fe0019180806f000c6824029800624fc002882105f606fc1678459022a022a00bc72d0b790056001930a800b00140a1800318b9001610880030286050468240038006385c002826b01e1001601f8037000a000c0148017027a0054a478ae4807f00dc2648005002e31e43a18c9f042e09ec5b84037800a328401b8015007e005c0018029058a06fc1cf82ed086e001459a813d0092180c8ad808300b6121c3c9405b899600140018dff02ea2034573877908c6196a024c005007e0e7c0148003002e04f400a84cb037e0bb43c4817b0472012201fc015000a005c650839f09e200a42658037000a06a43c48519101621ac01f8e3118d900fe1cf8029000600fc70b800515c900fe168800305e621ac0df80051c6e55241ff82070cf6021463d4037800a00fc01b8c948093202c4358e31101a1de45708adb11d2098c13f937315cd00fe0028017002a132c2798517101621ac1cf8e3118da00a40018e1715ca000c17981bf02e900de23f839e802b00540028a50802f001400b8ca2800b00dc024800300520e7c278847f090a016c265803f00d20014162813d00e6523c8b2880d0a32104407b808c80e72cec00182ed09964c1c2af93910eee33440c7884d010604da002c049006e016c01f80690052001403984cb073e11fc278800300ea0b7c1ff82a70a32023470b8126811b385c5904075873e1214191807519b901ce0018d0d07fe0602034c03f00b6132c1cf84f1005200dc001806900e60b14a479165027a20341d8851880e7012402d803f1302132c1cf8029000601cc15583ff1972385c07340739302132c1cf84f10052000c00b88ed0a32202c435855f01fa1ff2034c9811a9900fe039803f00b601241cf8485002e01a4698807589c2132c1cf84f100e901a6034804880eb0cc40e584a880e700dc00b8d84807f016c15c84cb073e13c401b801700e600fc6a74073802a) (ReplayFast.packedGroup 6 0x34b40018b110bea32d42b687bd042e043c5cb8259000903ce07f800281df106c07e906901f238a2075c3ad0dca422430182d120d24b4c050844b00a102ce07591190166447a075c0eb0d7e1b1488840eba2361b0488340b38d86443a04ac0030e12025465a930701b613f421483bd08ea16a4a559558812b34b40018095016e0d4433d8681016502566228d2d0006025405d877701d603bc12d8c7281df000410b930d000a29d412c8115043e2d22075c0031a5a02ec3bb860d00c902ee27d82e910d61c34aa4867b01670ef406d40958006025443784fb05d234b4aa4870d0cf61a0c1de8cb501b6084c12f8b94812b1de404a8a75011f050c001406f84b632d2029cd291a4613bc697404da61a2c2c986813f0211003653a80851a5a17d427d82b302220b7c17f86e309a21f242a09425039e1bd421092d50f7a023c340867d01de03ac896886b029a036c71284fd089a014c03785dd0e82003410e804c8153129cab0409d89fa22c2042c21704f62e5a032c14314e9016e0df8056807f24dc20c8331265617a4015871a806f00140bb8d810c96358200ac6a7044e4a140324003800600540024003800604c40798121007e047c13c812b006e0aac086403f800604c4034809d010a03cc0908685046e049c01f813700b600dc09482d909661f040198751015218f437b86c7091224dc08540a9800604c4034809d01e6048402d80370b2202cc35e813b0a1a0b642598033007e04dc11b8127211202ec054405b8612021201fc6bd0fa60212001c085061203cc090803705b2000c3728015000a00fc1578301013a1efc25987790066521c3eb81268007000c02d812b802a04ac05980850e4204dc0798121006e0b64002803f043602748b684b3024e095c019412b810a1c8409b80f3024200dc00a8005007e086c04e916d0b22049c37780da825303cc0908037002a041c00240f381e6098401b40f384ca085c09540e980ea051a05cc0b901e603a40948fa8811b02340ba8bb882ef190c3228d6282eb1bb40468ba90c962dca014c4db075a00a2047c1c90126023c53841738b261a3a0b6c033012229a20b3c093078a023c53141618682538c11d415989b24bf2036c703231601b448640938122024c51b413d8bfa25ba03ac13f027a385c03a41398b9a4cac2e9412981e60dcc7e140f3817203a41c483711f5503a61c6838b126902e630f94e5071e0de486940a385ee02e2038c4dd10a101463f68343227223fa019c16d025233a40198d4b00e2353c0b0812900a200140a18a810bea096c65c40719a9604a40288005028633a412d8cb901460b6469d94cd1a9a0b3444484a080a308b402881590251014600280331a9604a40a18a81042a084410b8c01189e2e8c0288d4f05f604fc00e8b171a9a0b7438a405195020abc17f8129021e1efc3bc94871a76028c09f8187162d00ce0948139000a00cc6a6816d19d2014434e81431a762a040b3807080a30144038c2671971014609481431502350c0b6813f162e04e400280f326f634ea019c129028a04e4002812919d200cc2dd814319722a0407981671a7500ce094803302862a02019cce91a9e04e400282df05760c043df91311d0634ec3de912d0dc2268c094811109ae00ec37a889300a213bc01980e9045e350c3a3813f09ee01c40e685db162e4a8c02641398252050c540816d027233a20b6c1450251059e09487490ef6353431e938302c70854600413982524e346a682150422300462782c9027e226c58b40f399d22a0409c8b1701e616446a140f382521a746a680f31a9e20742504139827e04a2051cce919722a046a58163000a0b640948715014604e46a780bf02c1028e16c87151a9a04a409f8b170bea092c6a780a31a85058e65c8ce905b22a040948163027e200c58b8d4d1126164431e955901b5058e6a5812902c233a415994830f7e04a42fa85911a9e036c277813882c304fc58b415d82ba00dc09b872f023d05760ae8d0b0e5a34320aec7330e6236020acc14519d10556622821119b905461fb87a08283010c94c4103a9c60f92073c41d01cd040649b885681fb106c26d830f1b2d03e6a95922f12f103de29d944a81eb136c96940f1971a2d9c5c288751449009601a8025054a0a4c01585e91ee903b608c84b50976046c013806108e9026639c92748103173442f940c80e70fc42604007887e058c3fc8134800b00140818ae4800b03dc04c80fd18f2020407880731936327c3938ca3260e31b40038c95000a084410a939d184e2f64308942f01d9001e0038080814710a426e86e509fa0a6c18584a3098217841c9871709561e0c2d29084810303f463c810101fa020405191911945028e38480f48103026407c8c9b01fa31e407b8a5102822f640a88ca30102005c65080f3014632520a8c0f9193615ac04c414181fa085463c40f981fa31e416e8141194605449118fd71e2e02c463680f9184e1274076415181fa31e407b8a510f0a1de49868c8d1bf602620a0c4f901fa31e407b8a51013214040a087850ef24c34646815109b614a20a8c0f714a21e143bc930d191a106c04c4141a5461f62001c003110904ee001893e8273000c8c64137800635ea09ac003092504c60018d6c8257000c5d841298006351a093c0031ab904860018cc6823f000c6bc410d800635f2085c0031a55)) (q (ReplayFast.packedGroup 6 0x1b6403d808b019901ee0e3819500f503367cc81f71f5502661fb82348107084c001957711a2173c2cf8083039e0322045c0d7001a072c7f540838a4e1b6203dcf9f01ae3fba03bc41b00ee084c1038579037e03ec14682d10e7241f490c40779b2e45540f1821280af00ec0298057040e08d403b80d11fca01dc0e580d71fc101de7f28077019a3d640ca8f5680ef3d0c7a281951e91015e01d80032356014c1098207037e02c42088003028601d402b92cd0852036c0b7821702da069201dc00300a6050c03a808300f602c403b891d01560064a10807d00ae026420881a501e2148c01d808b02de036a01dc07500f6000c029814300ee026405280b1284202ac00c807d00ae020c20881a501e203cc0ee852700764e0431e817b000a2dec3bd8a2a81e303c45568b77171e4fd45c540f1976e2dec5158ab30bea2ed201dc0030132014c0a18077015603cc0ee8075010601ec05884112842006403e8057034a0fec1fb83f3245a010427f891d02de1ce400080db24321304217829708f219ec359883301e200ec1a88bb681e701d4029808300f602c404c84110006050c03b94210156006403e8057034a0fec1fb922d008216e48de816f0b56032623c80da813301ec0018053028601d403b94210156006403e8057245a010c02084ff00164fdc06480a9259a02642dc84032aee029423980db02de073c66c4099800601ec0a1807709fe48b4021800b0ade03cc05e80988193002c36e80c880ef014c03b80a1042501de03d800300ea01dc00d8061026d069610b806b16061a44687416f976e2dec9838ab28077282c55c803b156d04de194841b1bf607b40a6809480ef136c03b923b004e106c000833f026e10cc216816f12d20d94005853b078505be6fd841b2552025203dc00300a6050c11780d10426081c0df807b08360064a23828d046a05bcabb81a501b608b449781cf014908b62e9938504e60264a4d41a5aaee11e20b7c053000608bc103807b046a034429380a79f9a3f4c0e38fb480f7014c0018143045e084c103938709fe03540688da71b524e7c03d84db12f237ec07587610e6a3e3c35e80a7103e002c0d28e6f0b1a049440c8fbb104641ca053ce7d0b5a4b4a03dd39f0c4e06fc27f801900f6511c064800b051a02f404c85cf02de526a03dc01900864474053822d00f60562117c00300a6050c11780dd0426081c118901d001a072c0c79013203239f480f4231846208dc80a819f046a406a11bc00d039608d4808422f8006014c0a18f5d0426081c1178f5b04623d5c0ca8f59046b1d8449c4231837e0f5c07d8019051a511a117c1a902d2062c7ac8f571cfa3d7a034c069115d08b627f8229245e4a3a114c4ff0ce64a3490a4207862a081a109c305042e084c5f940a5814a33d210cce291bf61b7410c422789fa46ea111c809048a115a110c0110781087673592bb069e1eb210dc745027908662b99314841f2ed402982171a15082626c8268840f03e45c4420386aa2662006c385001907e61c3800c83ef0e0c006406b80d600320f8c413001907a6247800c83cf0e0400641e186fe00320edc38b00190746244800c839f120400641cd86f600320e5c3790019071e1bb800c837b0dd400641ab86e600320d4c3710019067e1b7800c833b0db4006419586d600320c9c3690019063e1c7800c831b0e34006418b871200320c3c5b30019060e284826c82074474081417389c6258202ac05502e5060605c851c82ff02e4a8d417ba71a000a0bcc2f303ed05de27b829c82eb15ac001416986fa00320aad41d001505360b487270ba504fe0dd80db2746031a09dc26704f64b9209cc59d0f4504de08c8028826316bc534412b88660fe2094c433023d049e26d800282431364001411f8052000a088ce290005043627f80028217076c304410981aa3d4207fcf6901aa3d3a07cc217041e30fa079c1390017002c1d1800c819300342e9800a817313740014095874202e40064085863a0032037c4e109ae0b043bc91310cfe048c6ee84b70ca5019624184d7058219049ab842510c6219c3f587550886048c18d88c8801b003466e8053828a000a026c3ad083613fc314907f03da102c0628e12803b10a491a400d801a0bfc0aa400d842a2fe4001806500ea2c44001800d05f6007417f82dd009a036c03780530f7a44b478b8cb50b7634b46978715190501be164806f0f0a4594697406f9e2e01ba026c00305f60074000804d23fa1efc04a877909de4c34042409580060bec00e804d103a34b400087bf0ef244c498680851b46348a042c50101920bec00e81bf1a3e136c314907f1c521a8c283833e809b000c40e8d2d00a61efc3bc9131009a0c6489d869e80a7188c002404d80060b743cf8cb5122212cc3df84ef0552347a006cd31042a2fe40068d2f0006019404a8085196a0134696805304e20012026c0030bea24443df87790ac20132042c25b010a014c10b8b68810b096402980030422308409f945915bd014e001814314ea021403a8053196a2c441088c4528b2025610b8b9680a721d400680030556041c02987be810b00340428075162502160068003028629d41088c49010a32d4a2c821717350216006800305fe164408387c901b61ef440a8d24801b0bfc03a80f3010a346c58880951a46000c0a1800c81e701d40478a7501e6) (q (ReplayFast.packedGroup 6 0x1a8490f819f821602520b8c26702f600d40b88431004e000c0cf8695013605140d9c2650425067e01a8343001505c648a819f02e2069608d8119004d067e0018503006a05146fd8529068605fa0c8d119221e062c881417f8116002a0b8c0030a0611dc36b89150a4a000423883b511ee009a01ac003006a220c12d94890d5e1364ab184290a06556496681710f4e09941ca80f0806b52240018429122a1364ab183f1000211c49669145006905f6914821a82f709942e9416fa21e43a40e3911882db01dc0aa864f03f2441a0aac18f001a432203bc0771f9905460ed81a902d23e620a3c76b00cd050e0c88abf0e7e076c0c58f84827f174c00f916881e303c409f8ee9031e369a09fc1db031636ba078c0f11b5504de09e817e825f415423090ea82570b64a66410b8ba6007c98a40e18af6042a06acfdd001a433a068c0d10396003485940d19f6a06547d2405d833e438201ec9650e69007e2b785c5003e00f407080d501a201747ec40ff8b2e088a06ac03d003e171402e80ff01c2035400f803d036a15d40cd8f971f1655ac3c7881900aa0fd47ed40ff81a2038606a801f007a0fdc2e385c501c2003402e902681c3035400f803d07ee06d42ba856f03363d547a98f612ad61e3c41a83f501fe3d8a06ac01f007a0fdc2e2805d0ae603847d2405d8612149c39e873b122e05440a3403d807a007c027c527000500f6001803d0ae63e9485985c7039615cc00f864f007b171c01e819f001a007c0da85750ade171429f819b01aa426483c956b0f1e206402790dd21c20fec80d817d1d1609042cb923321bd00f600f81b50aea15bc2e2853f033600f47bf8f8d1f5a04acab5403d836a171c0ca805d007a3e4202ec5750f1e3e0c2b7819b2ad63f1201ec19b0b8e007c0ca859900ba20649508e8b007a3d72095c78f103220d407f8faf07f63d640be8e8b0482165c7d992331f6903fe2eb81ef0b26186201ec3fb1f8d007e2ba80ff0ae600f403381b50ade15c42e385c50a7e15640cd812b027e04bc7dd8fb70ace10ec3ca91af065e007c001412f825601c4006909b21de159c3c78819009e43c4201901d02fa3a2c120859721ea48cc041412b80e242e47cd90970ace1e3c40c804f2176100c068901280e304ac85a8f9b039642b200fc5c701fe04bc1db85730ade245c03880ab29d6003400f412f8b8e15cc0978525010504be2e3812f04ea06d42e28143036604da0a1c1430b8e04bc13a84ff076e06d407f85730ae21714294873527620c0c468801910b609bc44c8037027f3ef400690f2826f000427f840312d2537c04e873523aa0b8c18184b911a104be2e380ff025704ac7d381951f6d04ae006819f21a1035606a8fad032a3f1207fc5c701fe04260f8803281ff15bc2b9841101eb03d400140fb82d2079c7e240f3831a03348e2910481e33b940c68efe81d331a43ad8c7481af035c861818f218d035e0fc800d22090356006819f21b503360f381db218500f60339455007a3e6a054c2b3056228da04fd107031a43da045c08b238a020a045c4d909ca03a2041c083218a43dc0f38fcc8107020c85f81db1f49020e0b4800d1f81016e04a8527014e016c0e581cd220d017e38887f280b73ed4871818f21c100ee45c93be80530f6c496846108ba414a00bc207002e016c10940178152022c00b80830006050c01d84ff018a009426980cd00be1aec3748635005248b436a91f080bf022c00b80c5004a02a400184ff017a020c01d805f09a6033435d89190a9a1ba431a802901aa100c1098605013e45aa06ac08b0076020c2ec83a0819b1a5c1aa94b70b82188489040a98116020c001803b0d6a0d5427e84d30c55022e001841d0075005e001803b083a005a041c0030076107400b803b1d92036c04180b100ea081c016820f282241fc001814300ea03c410b8d0e8107000c27f803b083a3b2406d80b1017a000c01d841d040e41fc03a802d0006050c0b782171956343c6868a69020a04bc34687850d62416a02bc329005204ac0f6402d861a2c0a00bc791040e015c10080a9002e14ac0fd859b0aea4cb4a4b4017805a020c07f80e30152081c02b8213037e07f417d808b0006050c01d8075040203c400b80951eb21b543e58f648153015c10382010c4e000c27f80d5042606fc0fe82fb051a2b3c01d802d0106519406d84611f7e499483b89190bb208143e8815481173d5406a8f8e810704247bb40578006050c01d80570b4e503202bc0030ec24b943c8800f0451005e10985a5002e05bc1aa80c6805b014c10381eb042606fc5678003028600ec03a80d101ba401c802802d00ae403410081fd03460d4c90b8297051a0bec80c901f01e21b7413985c30db61b5405481e50c76162a02bc003028600ec3c887610b420e7400c83e101a2037480c8791159e02540e59007073a117c1f18333027e37a423c403b80ae00ec3c880830ec24fdc04a40838076015c02982130f22020c10381bf03fe0a3417d809f03be033400580fb0116180c39a913e819b014c1038213037e00ec02b8791010607fc04f80030ba649d406687ab0e7103360298207042606fc01d80570f22020c0ff828d03be174c0458099a356000a045c2730f0d020e201809511a249f203dc00d031e3fba03bcfd303ee3e9202bc00300a600ec03b8057040e029404180990a4e) (ReplayFast.packedGroup 6 0x4332049c0730126033485c409380e600bc0af809301ae05648e290f903b603ca06bc16d019d015684890292226429c88a903d00aa44dc0cb409387fa01cc0178093019f061487c4093835e4a62039c02f02be3e847e78db50ae601cc1a083450242003c021885b1e964bf4214840107e23d840678fba80e715cc6da815f075a07d40218347044e00e64b48218805f057c0178fa11b6a3f140c58fbb00723f540ee80698a6e04341f8844a80733f140c58fbb1b6a16c40af80390a5a3dec0ee91551f0e05f443081a10ed63db201ccfc503163eec31681dd1f8a1b140c58fbb1b6a16c40af91551f0e01a421b81212afa068401c8f6c80d345547c38fc50d8a062c7dd8db50b62057c03c834306823d2c0078f6d0a7610fc119803903360684019800526720884049402f81ae06340c785b121de01cc430858321460fdc0ee83f5204a45548848069211a3a8c3cd8797005e201406581c901563fea039c18f031a43bc782815f03e20674090842900e5067603c8ffb07ee032c812419383ea047c02183470a7e14ec3f7843481af16c406b41918b3e07740fd83ad0dba1e64971823e82d305a40c88fb503523f020c8c1db0396435a0b4d0f71f9a06f48704155823210b41e940d182b24712061d0c301f643ba03bc07702aa441c0fc90c480bb0344862805d1f9901f608681ce803f013c03e819100b6030c085807129c6007c39c86f72a6d030e03e804f00b615bc0c881d3205a181203ec07d0dee030c0c881b7009e03c400594e3089248d20a8c9470e7e3e2203ec0c30322013c005915529c6473409281fd2a3a003c1b2922f0e720cac20586fb00ea01f40ef4147828e43d2061c191009e167c2b7801f03a6181406185e10012235a081c169020501c6038815100e206747ce81931f51067603881bd03ce42ba0cac09b042505f60cc886482d305a40c5817c82d306540d481692161065685b819521a505f608181c703ee42b20b0c59f003d046e08d853b0ae60e7400f411b88f2167413785cc802310a49e0842904820aa4090800100220824a9680f1036902be093811b22ad00f6008801f096e1dca00ac2dd096500460f8801f027e0702004c1f1003a0044100803d001202240f083550c5500260f8800900221b940058095015e03c41ef842f002902be04a800b0dca07c40f0833506ba04f471f8854807b07c40048127039e004437b81fd0c06007401e81e102f900561af813c8023004415480088023014c00e81f10012049c0e7873502c21b9c008826f002a002c04a94b707a215e42c5900301e211c4337819c802b15bc2e4401180a600740f88009024e073c39a816100ea17a4047801504ca00442b7802b03561c4c057871705aa0ebc2f181d6835711e42cf8355003d05860f894e68023002c2bc83d1012a07c409381cf0e6a162ca5b87ed01e23adc0088ed0802b014c0f8827d007a266400a88cd25ba162c199800a803b014c00e400980a6002400ec26704f6005a004c075003a06ac0f880b9039e1bec37b81fd02c215e400486090bbe0e62004c5790692003c0f880b9039e1bec100941d037e01f400441e186b651a20d5c01d03e202e40e786fb0dee07f49908161817205840058089803e04fc044401d83e21ce40d5801f01e2002ca718121003906aea5b80c307310676a6094508207040c85a90af03564302081c10321a2067487641038326078486c40038206000a036c06d00050926ab18002843b087400142198432000a104c209000509069668002844f089c001405780ae000a026c04d000501960328002829b053400140bb8176000a077c0ef000508fe95d8002847722ac0014239a42a000a0acc159000503f607e800281cf039c00140bd817a000a11bc9b1000508d62ab800284631a54001422f8ac2000a116c965000508a63fa800283db07b4001422392f2000a110c4df0005087e44180028437201c001420f8b76000a102c5650005080e2b6800284031f5400141fdaab2000a0fdcdfb000507d66cb800283e313f400141ef8e46000a0f2c7310005078e20f800283bb106c00141d38e5a000a0e7c529000506de29280028333148c00141918a42000a0c2c1db2209051e82d9037028e4402082c18519f502a627c80a905ba133c18084210f7e04143bc8cc317d23864530417f8006106c26d85fd0e9505ee1fa883882e30beca50416f8d4a000a02dc05b0005028e28480a2803f174c00f85ca82db216c0079298828b47dc1ac8e3e8207365c206841b075a46ac34a87ff0332013492082210785027613082670e690236101803481171074001406d85a24e048c588370c5e19a201ac003007a099c0bd81450002148c20d8e3b006a022c17981b303a6087c0df806d0c1e00dc8d1816e80db0bcc0e9821f037e0b44036408b800600f4133817b006a106c0a28303020638ec0b6403d84ce00d400181450a0600f46fd8529013a137412d808b02fe492c8018265049e064443e808c807b05c40018525000200f436b817b01e2002c0dac401035f010c3c841799f923f440c58fbc807b05ec217800302e200d40a280950016096c1af90030086099401e88cd02f100f604a842f0016293c021900308de0d7c01e828f035e1e7c0bcc735118e084a01ec043200611bc25d8001007a06dc109403d82f2362412a81f5007905c60b8936b06c2)))) (q (q (ReplayFast.packedGroup 6 0x21ac434870f0e1a1f3c89d40b5802a2ce2039c6ed0e6a41fc47a4043846a0cb2020c1e30362211c19982f4803706fc0c481fe802752fc92080b48007010409381dd0452000c0cf81ec8007077410081270452058400580f1024a1fb40598013003610bc1af82e3108e000a020c1dd0dce00e40fa9505008603c402d80b300e60134218836100820e4418140dd821a07741d680b30a22013444040d583f624dc19886f708a5034608681dd075a049c9658407028a0fe2010c10d03c60eb40fa811f007203f4416931b255600840804031824200c2056c0b90159020604580808197049c3ae405983ba0162009c3350025006e237801a816b0e6c08140b3824e1032053c08b2819027e04593f2813b0774705409383ba41a200cc1190031020e05c8a0080f302e4106404b80962a7203bc603079901ae0b28004805b00b404b942f0a6900c6018824080d343b4027910680c7022ca5b4057970a12a45c1404b801a23a2009c013001e0cf4a704045a1e6063c7de4041808623ca01bc2e901cd00be093816e80331ba4094400d8566015a003c00702d2020c0068019005e43f40ed8fd2805f063c0c58fc0803305a4041800d013e3f32006c00d03e2087c0e78127238900360fd816c800f003403b80071f9a441c00c81dd2222441c0e690e11e2200040349155021a1b7c059910f211e15740d6802f01ea4a144658bb5112209bc01b402f816a024c85240199f9a07348708f1100020fdc2d481dd02fa409c00c8364800f003405a8007005e029c0c781cb21c500be0178077000207740be806922aa218443e8041031e3e2c7ee876b1edd010688c90930ed640fa017cdc3031e3c8a003c00d00ee02d4020846101ae07c4942814b12ba01e4017800703ba14da003c04108c202cc00340419fbe063c88d40078082063c7ee8f8b1ede24ac0034041a232424c800903f03aa001a006c00d06960174020804501ae027488886d5027d0116124804a808300341a580b508be035c04486d508f1003605a80dd00c6003402e8045206241ec035805301b603cc020813e80d702d40448479008355dc366819b0ed643a2006c0dd001e0fc40ee87fb02c20fdc031800d01a2038c80b80b500d6032c7f8804120ea40bc36d876b01a9038e10d91c481a300046e180d11f4900360b0806306360032031c0dd001e02d487081610ff61b6c03140dd81ba038c8704019811e00640658ffc81c70fdc32e406388b2058403186d52221018e88781610d7a167c7e6862d00c642940d180fe80c7018c09d40dd81c6037402e8161001b1b6c00680f900ba058422c86bd0002035421d81350fee21246e1859f016a0fc41fa83611fb606642388fdf0b1e04ec49d82451f2d03e602e83f71ece216c0ee808f0032156a071c1dd2531037602e80b51f4a058481780e304f61b6ca4a80d500d61dac83a40b5816a41740ee80b520ba022c83080dd20ca063c7be40dd816a41740458f7d1ca2394c830800d0396414482a91c502da033e0908438816b03747be409d88ce1174830407198360854687405785823432013c19b03f6015c0388e7d004e003c0308359022202d4067805700e2009c0308111033639f40078359016a02f41b1812f06c2027419d85810ba2064a067c3f9061203e205ec5790b1502d60ee810d0a7e0d1c0788510804f07ec02b819b00e239f405a835503760ccc1ab812f03ba009408f8027086606c404e8309075a1cfc07c829902e20fe40ff883d05e6087435d81a702a1009e038819b016a07ec1848335004e065403881fb016a0cd4013830928ae03e205ac1fb0002066c02b8071013a077409380531cfa03c408f80b520d2382c0048365245e06ec2a383c3067a19dc0a1878704e642840e8832c816b077408680710336015c73e8001013a010c0a180cf2006026c0aa802680e30774005819b0322015e05e81ed044607ec0ee8127033601c48348e0b0132025496e85ad0b3608a419a80b500ae0ce2038c1dd00e2077404a822303ba023c9278043024e01d40f6810d0ae6166c09c885f0b9e02d438d8229023e015c95594bd097210d205ec1ed044607ec0ee81270336045c08a811910b217a4834803900860ca402980ed012a06ec0a680bd114502760ee810d024e066c07d8063004a02740e7412f816a0ccc000409d833603ec6c48063105641fc3b0824d05e604bc0df8153013904be0cd821303ba04340938309039d03ee111908103d901c61ce80708037384c00d939681eb022c43040f3825e4382071c27304de174a06bc05301b5033ead28e6a819b01c40a08094818700641b2885b0a76547c00540bd824e08a4086822303da02f40588611019a13dc9b18a1b1606030c59d40cd967a361454f8d0f05ba3f5c896820481871dd410240938b1216dc906880880e7064c44f4055933e07d2017c02f00aa013c87381cb2219012e2b981dd068100be025802f00ab013c7ec402f805e013c025402f805e0034886404b805e0c6c07d80c3001a3eea01cc12703ba4b4a017c15f005e01cc02a804b024e07741d681f501ea010c06794f325fa00e2025c02f0096015678c8ead0ae624c2025c073005e024c066804b02be01a48aa83f707ea21840b681a100a9012e0af806922aa0fdc1f8815900f247148828fff207a4244814911520c6038c0a4804b04661e72066c093009e) (q (ReplayFast.packedGroup 6 0x359200cc01700ce051c00c86bf0089006681a905921f61dac034401583b6034c0c69022800f014c00a800705ba00fc003c11d02ce0424055800703de007c71d807f1fe90056003801d002e1cd4181821300e2005415982150bea236200ac017023a059c67484d50032552471b80db0d06005200cc86f0ef2048c1568e3b00c5005601a8caa8023003404580110402014c00a803700e1005608e800d0022005402980ab01160804038801701b63d1ca08401580a60c0c00e8011004205fc045820100320354004802302220204132861101ae09bc00a4023802e022c00480d7004e02c4a088bb704ca005c06b941109f21c64082875b19610066008802102fe022c01181ed02220d5c09e801906520cd4005402387f20064045859500160d64201833507c60712010c12d023a07ec008808b04021b9407e84bf126e088c088816b00420d5c3088621037606040d98015802e04740548105029e03a2008c01d023a014c00880ab03f61cd400a80fd022218a41814015803a00442f48053023a02ac0fd87350056084c00e808b24860e741d68127025a002ca5f802504ca00ea008c08b0022002402981f5002a0b7425981628023014c04580c709f2004448380228023031c029808b023a04b400881f509f2008e00a8f470e3100560198d0d00fe008a008c01d0ffe182c09383ad03f6026404e873524820cd4303805902220d640d280b3086a0394a5e913500764b1412d82d4801b014c00b8039009e004404580151a1a003401994150eee1e04896886922a64d5c0028cf50082031c12d831e8023005c01c804f002a014c000804b03a207a4063801d19ea004448e80ce8097007401c80530212013c00a811d025a00cc26a80911a1a50543bb877d0f0244b43b287e710d2012c61f80b725464a0c06f849f018e0f1c044831b03f201eca1090228097005c6868033023a07ac071802322a617a400281bf0095013e029805105a200540318033012201b402780830bf201cc070812500ba00740b0806b01ea05ec0dc820680e7013c7fe406d802e013c04185f905a207440f480d719ea12ac1af824880c7007405c811d006601f4048801f045a015c01e80410a6e002a02bc0170212035c0e88ff301860332028c0b9002a022c100816f03ca00cc0288d0f002e02e40b781e50116080406b805719ea13e404884d502261b8c05d8681282255243bb80b1016e21bc426806306ae029c2cd809480c700741688063084610ac97c87a526c220dc296822d07720eec22490bc80c700740f281730476307c129887680af005c27c81130906109468782e90d025044aa48177016221c41d287f10f8608e2028c0b902de07940458201006e343a025d279270d010600e8010807f12cc019403983f6014c00b801d024e0774028803f008207bc3019089009600e4049899f01e606ec0e88ee51a1e02d40698daa8083007439a803f00e6000c0f980410c520134088804980da03141234041803a005c01f80730e6a000c07981bb03a213e40f98127025a01040fa809d0bf6015c0f68111014602c403080491c26248c97882d702661c643c2822f195d015e0018127013a186c0438042808300741d681dd004a042c078800b0676037201fc01d075a07740398127025a018c39a8079007e002404f816b0196024c38884b8807f007400b80630e6a015c0dd803f0b22010403280a504ca32f2020c21100f201dc0598c610c5241fc0f6883d0c6a0d5c020407981420cd404c4077823208440d2835904460ca46304057830653ec49b403f804e015c5c6803f002e33e40a7826f18f9015e00b84f9004e07741db820502b60194896805725463c5c61d8bb3194d018e00e860300720cd41d6807702fe42240f78051004e0774039809b016202b41aa80ed00c6046c03c40ad83762edc05680b589f21c62056c01719f611b40a78cb104b231fa04dc01d024e180c049809b00720cd41d6807702fe42241688223022203441ab8359255606c40d280ad038609bc25e823d1be9014600b801d075a009c093870909f61cd430182d1211200e4049857d014201441e6803703761a04aa4941110e202c405b87f104460444068834b255611a4056826f16b9014600e8017024e1c2439a86030126028401c908905a20774028804b01e606ec340941103a23c340588617022102be0b0810b03d901ae1af806a80f701ec0fc8ff880d702e4035401780ea005a03fc03304862fca039c6e70dca1cd2014c029019101b608680ae80d70434036404b821a03aa01fc10d007d0126086820a80870434288403b821a3ada012c10d1059006e086840a802f00ec00d827b05fe099c00b401b8036023c54d401b80762ce400d821118be01240128015802a00ca012cd8305fe009c0fd8203176a1cd43de945905a2180c6678ecd020e01aa00dc03b05fe01fc01d82ff0036010c6c0401b8076006c05a80328037043417f812703ba009c1d681fb176a01cc10887130e22317c0f6801b285e009475b403b80a6023c6858b0314d203e401984d501ce343c0ba820f0da6036c6558c3f09f23c5c01d878517e61de414494150095039e38480e70172074c0b7800681f3023c5348b03024e342c0ee81fb0452057411b8d0e81e7077400840e79a1a29a46878b030fc2038e011941512c6343c58185eb0bde1ddc3c084fb05d2) (ReplayFast.packedGroup 4 0x2bcc12d8004800300740298007024e01f40478075000203cc06b8b03143600341008b3b00de1efc488821115e62b4c11283ad009a18a4024801a801b00740298017000e2c0c39a8b3d12a2025c4d6800480130074057400380a60aa40014007800e014c0478a690b5e005c029800901b6023c534800d153e4c1c4a88879000a096410b8a2a801b014c00480db09f2023c5348235153a0ad41158017011e014c5348235153a0ad483f867b0012036c16e800d03a20c1c0c3826514550036314808f046a2a7483f8017011619ec029800901b6023c53482dd10a61aac54487bd225a3f5c05892f90812154c0184009811e00340078879006a1e7c004400f802e0034047805314d2003c54f80bf000a085c472400f802e023c0298a6905ba1b9c11a9191153a533454487d70082022c71d400d811e014c0984009806e2a7a003c00d0022005c08e800700a6002406d800f0162504409380ef03ba00640f680150025006600b811d000e014c00480db001e02c4a08812701de0774030836501ee00561008070801f049c07781dd04460444917800f2a56026411880d9008602f2004c01d002e07ec00083ad004e07740938041000600f439a80f1006a0024005805b023e07d407e900306be11c4217899f026e006400a800502f2191467a8cbd017e))) (q (ReplayFast.packedGroup 3 0x433d8ec88013005c0038009000b001c0298b030016023c00b8007000a184450d82b3001a1ef43df886b0ef2011c4748b29006607743f98000801b014c0038911005a2bca002c007001a085c005810f156609bc002400d801a0b7c005400d800e1ef4435870b1679002e0038b3c80131a0459e40018002002400e8053000204fc0b08109005100060038075011e00040058041143600cc04880568017005c00380010212023c03a8b2103d2286c0198091010a0302000c01d00a6001c03a812700fa0004581800d0e6a0854562860321120154005400d80a6005c003808f00ea00045908a1b1606080459d812b10ea) (q (ReplayFast.packedGroup 2 0xc06d80050012077400082011676056c0328b208013001c0028033261a1de43c087bf10d224445798211042e2b4c5598629046a50bc0ec4003800e0014046800300662bcc04882d902ad000e0028003005e017c7644005800e014c00b80050012022c00586830d02036c01a8af28013014c002800901b6) (ReplayFast.packedGroup 0 0x75000e014c581808f000e286c0298017000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34593 : (runProg 6 (evenMask 217) (s34593,get4 s34593 0) p34593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h56 h64 h76 h80 h92 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R Z7026 u64 64),(R u1 Z3 1)⟩,⟨(R Z1197 u88 88),Z4724,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z5477 u56 56) u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2779,Z6132,Z2779,Z2779⟩⟩,⟨⟨Z244,Z4139,Z7541,Z244⟩,⟨(R u29 Z1471 29),(R (R Z5161 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2244,Z5610,Z2244,Z2244⟩,⟨Z3005,(R Z6424 u108 108),Z3005,Z3005⟩⟩,⟨⟨Z525,(R (R Z4356 u56 56) u120 120),Z7815,Z525⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5263,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2411 109),Z5741,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3206,(R Z6632 u108 108),Z3206,Z3206⟩⟩,⟨⟨Z959,(R (R Z4576 u56 56) u120 120),Z959,Z959⟩,⟨Z1831,Z5363,Z1831,Z1831⟩,⟨(R u113 Z2558 113),(R (R Z5869 u56 56) u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,(R Z6798 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3773,(R Z7151 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),Z5072,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5511,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u103 Z2829 103),(R Z6178 u74 74),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z292,Z4180,(R Z7612 u108 108),Z292⟩,⟨(R u93 Z1494 93),Z5190,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),(R (R Z5648 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3035,Z6540,Z3035,Z3035⟩⟩,⟨⟨(R Z694 u16 16),Z4412,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1729,(R (R Z5294 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u80 Z2471 80),Z5768,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3291,Z6668,Z3291,Z3291⟩⟩,⟨⟨Z993,Z4603,Z993,Z993⟩,⟨(R (R Z1869 u68 68) u108 108),Z5385,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2605 113),(R Z5992 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3506,(R Z6843 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R Z7285 u74 74),(R u65 Z67 65)⟩,⟨Z1360,Z5108,Z1360,Z1360⟩,⟨Z2156,Z5539,Z2156,Z2156⟩,⟨Z2958,(R Z6224 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z343,Z4232,(R Z7748 u108 108),Z343⟩,⟨(R u29 Z1510 29),Z5212,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),Z5691,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3055,Z6570,Z3055,Z3055⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4478,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1759,Z5311,Z1759,Z1759⟩,⟨(R u113 Z2509 113),Z5801,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,(R Z6713 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4659 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z5421,Z1937,Z1937⟩,⟨Z2662,(R Z6024 u68 68),Z2662,Z2662⟩,⟨Z3616,(R (R Z6862 u64 64) u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R (R (R Z7382 u64 64) u75 75) u108 108),(R u65 Z127 65)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5137,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨Z2199,(R (R Z5582 u56 56) u120 120),Z2199,Z2199⟩,⟨Z2985,Z6372,Z2985,Z2985⟩⟩,⟨⟨Z406,Z4292,(R (R Z7781 u64 64) u108 108),Z406⟩,⟨(R u29 Z1565 29),Z5238,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),Z5716,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6599 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z907,Z4535,Z907,Z907⟩,⟨(R u103 Z1809 103),(R (R Z5336 u56 56) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2526 49),(R (R Z5847 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,(R Z6743 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R Z1143 u88 88),Z4691,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,Z5443,Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z6078,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3665,Z6892,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7082,(R u1 Z9 1)⟩,⟨(R u24 Z1203 24),Z4732,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2026 103),(R (R Z5490 u56 56) u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2783 u120 120),Z6140,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z258 8),Z4147,(R Z7545 u64 64),(R u8 Z258 8)⟩,⟨(R u29 Z1476 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2250,Z5616,Z2250,Z2250⟩,⟨Z3012,Z6432,Z3012,Z3012⟩⟩,⟨⟨(R Z534 u12 12),Z4368,(R Z7823 u108 108),(R Z534 u12 12)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5267,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5746,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3211,(R Z6643 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z968,Z4583,Z968,Z968⟩,⟨Z1835,(R (R Z5369 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u49 Z2577 49),(R Z5954 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3464,(R Z6804 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z7158,Z35⟩,⟨(R u93 Z1299 93),Z5083,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),Z5518,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2833 103),(R Z6194 u74 74),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z296 u72 72),Z4195,(R Z7622 u64 64),(R Z296 u72 72)⟩,⟨(R u93 Z1498 93),Z5194,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z5657,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,Z6548,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z713 80),Z4435,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1734,(R (R Z5299 u56 56) u120 120),Z1734,Z1734⟩,⟨(R Z2482 u108 108),(R (R Z5775 u56 56) u120 120),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3297,Z6676,Z3297,Z3297⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z4608 u56 56) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u45 Z1880 45),Z5400,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2615 113),(R Z6000 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3564,(R (R Z6849 u68 68) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3850,(R Z7314 u75 75),Z88⟩,⟨(R Z1382 u28 28),Z5113,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2170,Z5549,Z2170,Z2170⟩,⟨Z2964,(R Z6264 u75 75),Z2964,Z2964⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4240 u56 56) u120 120),(R Z7758 u64 64),(R Z347 u72 72)⟩,⟨(R u93 Z1531 93),Z5221,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z5699,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6578,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4497 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1763,Z5317,Z1763,Z1763⟩,⟨(R u113 Z2513 113),Z5809,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3324,(R (R Z6724 u68 68) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z1095,Z4667,Z1095,Z1095⟩,⟨Z1947,(R (R Z5427 u56 56) u120 120),Z1947,Z1947⟩,⟨Z2674,(R Z6034 u74 74),Z2674,Z2674⟩,⟨Z3632,(R (R Z6866 u68 68) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3879,Z7493,(R u8 Z153 8)⟩,⟨(R u92 Z1450 92),(R (R Z5144 u56 56) u120 120),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2210,Z5587,Z2210,Z2210⟩,⟨Z2990,Z6384,Z2990,Z2990⟩⟩,⟨⟨Z465,Z4314,(R Z7795 u64 64),Z465⟩,⟨(R u29 Z1569 29),Z5245,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2364 109),(R (R Z5721 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6606,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z922,(R (R Z4540 u56 56) u120 120),Z922,Z922⟩,⟨Z1819,Z5342,Z1819,Z1819⟩,⟨(R u49 Z2530 49),Z5851,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3413,(R (R Z6756 u68 68) u74 74),Z3413,Z3413⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z4696 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1973,Z5453,Z1973,Z1973⟩,⟨Z2734,Z6086,Z2734,Z2734⟩,⟨Z3708,Z6951,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z7128,(R u65 Z20 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5061,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2030,Z5496,Z2030,Z2030⟩,⟨Z2787,Z6148,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z262 8),Z4167,Z7552,(R u8 Z262 8)⟩,⟨(R u93 Z1486 93),Z5180,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2259,Z5623,Z2259,Z2259⟩,⟨Z3021,Z6444,Z3021,Z3021⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4388,(R (R Z7832 u64 64) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5273 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2446,Z5750,Z2446,Z2446⟩,⟨Z3242,(R (R Z6650 u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z983,Z4588,Z983,Z983⟩,⟨Z1840,Z5373,Z1840,Z1840⟩,⟨(R u49 Z2587 49),(R (R Z5962 u68 68) u74 74),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3489,(R (R Z6811 u68 68) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R (R Z7264 u64 64) u74 74),(R u1 Z39 1)⟩,⟨Z1326,Z5091,Z1326,Z1326⟩,⟨(R u109 Z2122 109),Z5523,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),(R Z6202 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z300,Z4216,Z7735,Z300⟩,⟨(R u29 Z1502 29),Z5203,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z5662,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3046,Z6556,Z3046,Z3046⟩⟩,⟨⟨(R Z747 u16 16),Z4452,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,(R (R Z5303 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2493 49),(R (R Z5785 u56 56) u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3306,(R Z6687 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u92 Z1017 92),Z4616,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 Z1906 109),(R (R Z5408 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R Z6008 u68 68),Z2628,Z2628⟩,⟨Z3575,(R Z6853 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3857,(R (R Z7361 u64 64) u75 75),(R u1 Z92 1)⟩,⟨Z1401,(R (R Z5123 u56 56) u120 120),Z1401,Z1401⟩,⟨(R (R Z2185 u74 74) u108 108),Z5556,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2970,(R (R Z6290 u64 64) u75 75),Z2970,Z2970⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4248,(R Z7769 u108 108),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1535 93),Z5225,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),(R (R Z5703 u56 56) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3083,Z6586,Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4504,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z5323 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),Z5814,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3333,(R (R Z6732 u68 68) u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u24 Z1108 24),Z4675,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1956,Z5434,Z1956,Z1956⟩,⟨Z2678,Z6048,Z2678,Z2678⟩,⟨Z3641,(R Z6871 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3883,(R Z7500 u64 64),(R u1 Z200 1)⟩,⟨(R u92 Z1454 92),Z5148,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨Z2232,Z5597,Z2232,Z2232⟩,⟨Z2994,(R Z6399 u64 64),Z2994,Z2994⟩⟩,⟨⟨Z478,Z4335,(R Z7799 u108 108),Z478⟩,⟨(R u93 Z1583 93),Z5253,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z5732,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3181 u64 64),Z6614,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z931,Z4551,Z931,Z931⟩,⟨Z1823,(R (R Z5348 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u113 Z2550 113),(R (R Z5857 u56 56) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3427,(R (R Z6765 u68 68) u75 75),Z3427,Z3427⟩⟩,⟨⟨(R u24 Z1158 24),(R (R Z4712 u56 56) u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2004 103),Z5459,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2754,Z6094,Z2754,Z2754⟩,⟨Z3719,(R Z7000 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,Z7137,(R u65 Z24 65)⟩,⟨Z1254,Z5068,Z1254,Z1254⟩,⟨(R u103 Z2057 103),(R (R Z5504 u56 56) u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6156,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z282,(R (R Z4174 u56 56) u120 120),(R Z7598 u108 108),Z282⟩,⟨(R u93 Z1490 93),Z5185,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z5636,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3030,Z6535,Z3030,Z3030⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4406 u56 56) u120 120),(R Z7841 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5282,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5756,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3259,Z6656,Z3259,Z3259⟩⟩,⟨⟨Z988,Z4596,Z988,Z988⟩,⟨Z1856,Z5379,Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R Z5976 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3498,(R Z6839 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R (R Z7271 u64 64) u74 74),(R u1 Z43 1)⟩,⟨(R u92 Z1335 92),Z5099,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2146,Z5533,Z2146,Z2146⟩,⟨(R u113 Z2939 113),(R Z6212 u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z317,Z4227,Z7743,Z317⟩,⟨(R u29 Z1506 29),Z5207,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),(R (R Z5676 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3050,Z6564,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4467,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1754,(R (R Z5307 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z5797,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3314 u120 120),(R Z6700 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4652,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1927,Z5415,Z1927,Z1927⟩,⟨(R Z2651 u56 56),(R Z6016 u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3596,(R Z6857 u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R Z7371 u75 75),(R u1 Z102 1)⟩,⟨(R u92 Z1441 92),Z5133,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2189,(R (R Z5573 u56 56) u120 120),Z2189,Z2189⟩,⟨Z2979,Z6362,Z2979,Z2979⟩⟩,⟨⟨(R u8 Z366 8),Z4268,(R Z7776 u108 108),(R u8 Z366 8)⟩,⟨(R u29 Z1554 29),Z5234,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z5711,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u92 Z3091 92),Z6594,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z883,Z4519,Z883,Z883⟩,⟨(R u103 Z1798 103),Z5329,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2522,Z5840,Z2522,Z2522⟩,⟨Z3341,(R Z6739 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z1131,Z4683,Z1131,Z1131⟩,⟨Z1964,(R (R Z5439 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u49 Z2687 49),Z6066,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3649,(R (R Z6877 u64 64) u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4126,(R Z7532 u108 108),(R u65 Z226 65)⟩,⟨(R u92 (R u76 Z1458 76) 92),Z5155,(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z5604 u56 56) u120 120),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2998,Z6414,Z2998,Z2998⟩⟩,⟨⟨(R Z482 u12 12),Z4345,Z7803,(R Z482 u12 12)⟩,⟨(R u93 Z1593 93),Z5257,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z5736,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3196,(R Z6626 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z936,Z4566,Z936,Z936⟩,⟨Z1827,Z5358,Z1827,Z1827⟩,⟨(R u113 Z2554 113),(R (R Z5863 u56 56) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,(R (R (R Z6772 u68 68) u75 75) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1191,(R (R Z4718 u56 56) u120 120),Z1191,Z1191⟩,⟨(R u103 Z2011 103),(R (R Z5469 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2769,Z6114,Z2769,Z2769⟩,⟨Z3726,(R Z7016 u108 108),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z7029,(R u1 Z5 1)⟩,⟨(R Z1198 u88 88),Z4727,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2022 103),Z5478,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2780,Z6134,Z2780,Z2780⟩⟩,⟨⟨Z247,Z4140,Z7542,Z247⟩,⟨(R u29 Z1472 29),Z5162,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2245,(R (R Z5613 u56 56) u120 120),Z2245,Z2245⟩,⟨Z3006,Z6426,Z3006,Z3006⟩⟩,⟨⟨Z529,Z4359,(R Z7816 u64 64),Z529⟩,⟨(R u92 (R u80 Z1638 80) 92),(R (R Z5264 u56 56) u120 120),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5742,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3207,(R Z6634 u108 108),Z3207,Z3207⟩⟩,⟨⟨Z960,Z4578,Z960,Z960⟩,⟨Z1832,Z5364,Z1832,Z1832⟩,⟨Z2574,(R (R Z5870 u56 56) u120 120),Z2574,Z2574⟩,⟨Z3460,(R (R Z6799 u68 68) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R Z7152 u108 108),(R u65 Z29 65)⟩,⟨(R u93 Z1287 93),Z5074,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z5512,Z2083,Z2083⟩,⟨(R u103 Z2830 103),(R Z6180 u74 74),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z293,Z4184,(R Z7613 u108 108),Z293⟩,⟨(R u93 Z1495 93),Z5191,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),(R (R Z5649 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3037,(R Z6542 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R Z695 u16 16),Z4415,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1730,Z5295,Z1730,Z1730⟩,⟨(R u80 Z2476 80),(R (R Z5770 u56 56) u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3293,(R Z6670 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4605 u56 56) u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5386 u56 56) u120 120),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2612 113),(R Z5994 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3524,(R Z6846 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R (R Z7286 u64 64) u74 74),(R u65 Z68 65)⟩,⟨Z1376,Z5109,Z1376,Z1376⟩,⟨Z2157,Z5540,Z2157,Z2157⟩,⟨Z2959,(R (R Z6232 u64 64) u74 74),Z2959,Z2959⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4237 u56 56) u120 120),(R Z7749 u108 108),(R u103 Z344 103)⟩,⟨(R u93 Z1527 93),Z5213,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z5692,Z2329,Z2329⟩,⟨Z3060,Z6572,Z3060,Z3060⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4487,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1760,Z5312,Z1760,Z1760⟩,⟨(R u113 Z2510 113),(R (R Z5803 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,(R Z6721 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4660 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z5422,Z1940,Z1940⟩,⟨Z2668,(R (R Z6026 u64 64) u68 68),Z2668,Z2668⟩,⟨Z3618,(R (R Z6863 u68 68) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R Z7383 u75 75),(R u65 Z130 65)⟩,⟨(R u92 Z1446 92),Z5139,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2203,(R (R Z5583 u56 56) u120 120),Z2203,Z2203⟩,⟨Z2986,Z6378,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4298 u56 56) u120 120),(R Z7786 u64 64),(R u1 Z408 1)⟩,⟨(R u29 Z1566 29),Z5240,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),Z5718,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6600 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z908,(R (R Z4537 u56 56) u120 120),Z908,Z908⟩,⟨(R u103 Z1810 103),Z5338,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2527 49),(R (R Z5848 u56 56) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3359,(R Z6744 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R Z1144 u88 88),Z4692,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,Z5448,Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z6080,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3668,Z6893,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,Z7087,(R u1 Z16 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5057,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u103 Z2027 103),Z5491,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2784 u120 120),(R Z6142 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u8 Z259 8),Z4152,(R Z7546 u108 108),(R u8 Z259 8)⟩,⟨(R u29 Z1483 29),Z5176,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2253,Z5618,Z2253,Z2253⟩,⟨Z3016,Z6434,Z3016,Z3016⟩⟩,⟨⟨(R Z535 u12 12),Z4372,(R Z7825 u108 108),(R Z535 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5268,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5747 u56 56) u120 120),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3233 u64 64),(R Z6644 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z969,Z4584,Z969,Z969⟩,⟨Z1836,Z5370,Z1836,Z1836⟩,⟨(R u49 Z2578 49),(R Z5956 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3465,(R (R Z6805 u64 64) u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,Z7165,(R u1 Z36 1)⟩,⟨Z1304,(R (R Z5084 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z5519,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2835 u120 120),(R Z6196 u74 74),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4196,Z7625,(R Z297 u72 72)⟩,⟨(R u93 Z1499 93),Z5195,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),(R (R Z5659 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,Z6550,Z3043,Z3043⟩⟩,⟨⟨(R Z722 u74 74),Z4442,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1735,Z5300,Z1735,Z1735⟩,⟨(R u49 Z2490 49),(R (R Z5779 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3300,Z6678,Z3300,Z3300⟩⟩,⟨⟨(R u24 Z1002 24),Z4611,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1894 u39 39),Z5401,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z6002 u68 68) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3566,(R Z6850 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3852,(R (R Z7319 u64 64) u75 75),(R u1 Z89 1)⟩,⟨(R Z1383 u28 28),Z5118,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2179,Z5550,Z2179,Z2179⟩,⟨Z2965,(R (R Z6268 u75 75) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u8 Z354 8),Z4243,Z7761,(R u8 Z354 8)⟩,⟨(R u93 Z1532 93),Z5222,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z5700,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3079,Z6580,Z3079,Z3079⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4498 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z5318,Z1765,Z1765⟩,⟨(R u113 Z2514 113),(R (R Z5811 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,(R Z6726 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z1102,Z4668,Z1102,Z1102⟩,⟨Z1948,Z5429,Z1948,Z1948⟩,⟨(R Z2675 u120 120),(R Z6036 u74 74),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3633,(R (R Z6867 u68 68) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3880,(R Z7494 u108 108),(R u8 Z160 8)⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5145,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨Z2211,Z5591,Z2211,Z2211⟩,⟨Z2991,Z6386,Z2991,Z2991⟩⟩,⟨⟨Z466,Z4316,(R Z7796 u64 64),Z466⟩,⟨(R u93 Z1580 93),Z5246,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2365 109),Z5722,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6608,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z923,Z4543,Z923,Z923⟩,⟨Z1820,Z5343,Z1820,Z1820⟩,⟨(R u49 Z2531 49),Z5852,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3417,(R (R (R Z6757 u68 68) u74 74) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z1148,Z4703,Z1148,Z1148⟩,⟨Z1974,Z5455,Z1974,Z1974⟩,⟨Z2742,Z6088,Z2742,Z2742⟩,⟨Z3710,Z6992,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7129,(R u65 Z21 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5062,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2043 8),(R (R Z5499 u56 56) u120 120),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2802,Z6150,Z2802,Z2802⟩⟩,⟨⟨(R u8 Z263 8),Z4168,(R Z7556 u64 64),(R u8 Z263 8)⟩,⟨(R u93 Z1487 93),Z5182,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2265 u12 12),Z5624,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3023,(R Z6448 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4395,Z7833,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5275,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2456 u64 64),Z5751,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3244,(R (R Z6651 u64 64) u108 108),Z3244,Z3244⟩⟩,⟨⟨Z984,Z4593,Z984,Z984⟩,⟨Z1845,Z5375,Z1845,Z1845⟩,⟨(R u49 Z2588 49),(R (R Z5964 u68 68) u74 74),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3493,(R Z6812 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R (R Z7265 u74 74) u108 108),(R u1 Z40 1)⟩,⟨Z1327,Z5093,Z1327,Z1327⟩,⟨(R u109 Z2128 109),(R (R Z5528 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),(R Z6204 u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4218,(R Z7740 u64 64),(R u8 Z302 8)⟩,⟨(R u29 Z1503 29),(R (R Z5204 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z5666,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3047,Z6558,Z3047,Z3047⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4453 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1750,Z5304,Z1750,Z1750⟩,⟨(R u49 Z2494 49),Z5786,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3309,(R Z6688 u64 64),Z3309,Z3309⟩⟩,⟨⟨Z1019,Z4618,Z1019,Z1019⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5410,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2648,(R Z6010 u68 68),Z2648,Z2648⟩,⟨Z3589,(R Z6854 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R Z7362 u75 75),(R u1 Z99 1)⟩,⟨Z1404,Z5127,Z1404,Z1404⟩,⟨(R (R Z2186 u74 74) u108 108),Z5557,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2973,(R (R Z6292 u64 64) u75 75),Z2973,Z2973⟩⟩,⟨⟨(R u8 Z360 8),Z4251,Z7770,(R u8 Z360 8)⟩,⟨(R u93 Z1536 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),(R (R Z5704 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u92 Z3085 92),Z6588,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4507,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,Z5324,Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z5815,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3334,(R Z6734 u68 68),Z3334,Z3334⟩⟩,⟨⟨(R u24 Z1111 24),Z4676,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1957,Z5436,Z1957,Z1957⟩,⟨(R Z2679 u120 120),Z6050,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3642,(R (R Z6873 u64 64) u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3885,Z7523,(R u1 Z201 1)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5151,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R Z2236 u108 108),Z5598,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2995,(R Z6400 u64 64),Z2995,Z2995⟩⟩,⟨⟨Z479,Z4336,(R Z7800 u108 108),Z479⟩,⟨(R u93 Z1590 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),Z5733,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3182 u64 64),Z6616,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z932,Z4554,Z932,Z932⟩,⟨Z1824,Z5349,Z1824,Z1824⟩,⟨(R u113 Z2551 113),(R (R Z5858 u56 56) u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3428,(R (R Z6766 u68 68) u75 75),Z3428,Z3428⟩⟩,⟨⟨Z1167,(R (R Z4714 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u103 Z2007 103),(R (R Z5460 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2756 u56 56),(R Z6098 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3722,(R Z7009 u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R Z7138 u108 108),(R u65 Z25 65)⟩,⟨(R u29 Z1255 29),(R (R Z5069 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2058 103),(R (R Z5505 u56 56) u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6160,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z283,(R (R Z4175 u56 56) u120 120),(R Z7605 u108 108),Z283⟩,⟨(R u93 Z1491 93),(R (R Z5187 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),(R (R Z5639 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3031,Z6536,Z3031,Z3031⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4407 u56 56) u120 120),(R Z7842 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5757 u56 56) u120 120),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3260,Z6658,Z3260,Z3260⟩⟩,⟨⟨Z989,Z4598,Z989,Z989⟩,⟨(R Z1865 u108 108),Z5380,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2602 113),(R Z5978 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3500,(R Z6840 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3822,(R (R (R Z7277 u64 64) u74 74) u108 108),(R u1 Z44 1)⟩,⟨(R u92 Z1344 92),Z5100,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2150,Z5535,Z2150,Z2150⟩,⟨Z2942,(R Z6214 u74 74),Z2942,Z2942⟩⟩,⟨⟨Z340,Z4228,Z7744,Z340⟩,⟨(R u29 Z1507 29),Z5208,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z5679,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,(R Z6566 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z806 80),Z4468,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1755,(R (R Z5308 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R (R Z5798 u56 56) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3315 u120 120),Z6704,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z1042,Z4655,Z1042,Z1042⟩,⟨Z1930,Z5416,Z1930,Z1930⟩,⟨Z2652,(R Z6018 u68 68),Z2652,Z2652⟩,⟨Z3613,(R Z6858 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R Z7375 u75 75),(R u1 Z103 1)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R (R Z5134 u56 56) u120 120),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨Z2192,Z5574,Z2192,Z2192⟩,⟨Z2982,Z6364,Z2982,Z2982⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4276,(R Z7777 u108 108),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u29 Z1555 29),Z5235,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z5712,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u92 Z3093 92),Z6596,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z894,Z4527,Z894,Z894⟩,⟨Z1799,Z5330,Z1799,Z1799⟩,⟨(R u49 Z2523 49),Z5842,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3351,(R Z6740 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z1140,Z4684,Z1140,Z1140⟩,⟨Z1965,Z5440,Z1965,Z1965⟩,⟨(R u49 Z2688 49),Z6068,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3651,(R (R Z6880 u64 64) u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4128,(R Z7538 u64 64),(R u65 Z227 65)⟩,⟨(R u92 (R u76 Z1459 76) 92),Z5156,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5605,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2999,Z6416,Z2999,Z2999⟩⟩,⟨⟨(R Z483 u12 12),Z4347,Z7805,(R Z483 u12 12)⟩,⟨(R u93 Z1594 93),Z5259,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2398 45),Z5737,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3199,(R Z6627 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z941,Z4567,Z941,Z941⟩,⟨Z1828,(R (R Z5359 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2555 113),(R (R Z5864 u56 56) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3454,(R (R Z6774 u68 68) u75 75),Z3454,Z3454⟩⟩,⟨⟨Z1193,(R (R Z4719 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u103 Z2013 103),Z5472,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2770,Z6118,Z2770,Z2770⟩,⟨Z3729,(R Z7017 u108 108),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R Z7045 u74 74),(R u1 Z6 1)⟩,⟨(R Z1199 u88 88),Z4728,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2024 103),Z5480,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2781 u120 120),Z6136,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u8 Z249 8),Z4143,Z7543,(R u8 Z249 8)⟩,⟨(R u29 Z1473 29),Z5163,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,Z5614,Z2247,Z2247⟩,⟨Z3009,Z6428,Z3009,Z3009⟩⟩,⟨⟨Z531,Z4363,(R Z7818 u108 108),Z531⟩,⟨(R u80 Z1642 80),Z5265,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2420 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3208,(R Z6636 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z962,Z4579,Z962,Z962⟩,⟨Z1833,Z5366,Z1833,Z1833⟩,⟨Z2575,(R (R Z5871 u56 56) u120 120),Z2575,Z2575⟩,⟨Z3462,(R Z6800 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R Z7153 u108 108),(R u65 Z30 65)⟩,⟨(R u93 Z1292 93),Z5077,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z5514,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,(R Z6182 u74 74),Z2831,Z2831⟩⟩,⟨⟨(R Z294 u72 72),Z4188,(R (R Z7617 u64 64) u108 108),(R Z294 u72 72)⟩,⟨(R u93 Z1496 93),Z5192,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z5654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,(R Z6544 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z711 80),Z4427,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1731,Z5296,Z1731,Z1731⟩,⟨(R u80 Z2477 80),Z5772,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3294,(R Z6672 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4606 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1871,Z5388,Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R Z5996 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3560,(R (R Z6847 u64 64) u68 68),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3843,(R Z7307 u75 75),(R u65 Z71 65)⟩,⟨Z1380,(R (R Z5111 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2158,(R (R Z5547 u56 56) u120 120),Z2158,Z2158⟩,⟨Z2962,(R Z6256 u75 75),Z2962,Z2962⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4238 u56 56) u120 120),(R (R Z7753 u64 64) u108 108),(R u103 Z345 103)⟩,⟨(R u93 Z1528 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),(R (R Z5694 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3066,(R Z6574 u108 108),Z3066,Z3066⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4491,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1761,Z5313,Z1761,Z1761⟩,⟨(R u113 Z2511 113),Z5805,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,(R Z6722 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z1082 93),Z4663,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,Z5424,Z1943,Z1943⟩,⟨Z2669,(R (R Z6028 u64 64) u68 68),Z2669,Z2669⟩,⟨Z3619,(R (R Z6864 u68 68) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3877,(R (R Z7387 u64 64) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5141,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨Z2205,Z5584,Z2205,Z2205⟩,⟨Z2988,Z6380,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4300 u56 56) u120 120),Z7789,(R u65 Z452 65)⟩,⟨(R u29 Z1567 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z5719,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6602 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z920,(R (R Z4538 u56 56) u120 120),Z920,Z920⟩,⟨Z1815,Z5339,Z1815,Z1815⟩,⟨(R u49 Z2528 49),(R (R Z5849 u56 56) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3395,(R Z6746 u68 68),Z3395,Z3395⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z4694 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1971,(R (R Z5450 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u113 Z2719 113),Z6082,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3672,(R Z6894 u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7099,(R u1 Z18 1)⟩,⟨(R u24 Z1206 24),Z5058,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2028 103),Z5492,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2785,(R Z6144 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z260 8),Z4156,(R Z7547 u108 108),(R u8 Z260 8)⟩,⟨(R u93 Z1484 93),Z5177,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2254,(R (R Z5621 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3018,Z6436,Z3018,Z3018⟩⟩,⟨⟨(R Z536 u12 12),Z4384,(R (R Z7826 u64 64) u108 108),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5270,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2424 109),(R (R Z5748 u56 56) u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3234 u64 64),(R Z6646 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z979,Z4586,Z979,Z979⟩,⟨Z1837,Z5371,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z5958 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3467,(R Z6809 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R Z7207 u74 74),(R u1 Z37 1)⟩,⟨Z1307,Z5086,Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z5520,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),(R Z6198 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z298,Z4211,Z7733,Z298⟩,⟨Z1500,Z5197,Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z5660,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,Z6552,Z3044,Z3044⟩⟩,⟨⟨Z724,Z4443,Z724,Z724⟩,⟨Z1736,Z5301,Z1736,Z1736⟩,⟨(R u49 Z2491 49),(R (R Z5783 u56 56) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3302,Z6680,Z3302,Z3302⟩⟩,⟨⟨Z1005,Z4612,Z1005,Z1005⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5404 u56 56) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),(R (R Z6004 u68 68) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3570,(R Z6851 u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R Z7323 u75 75),(R u1 Z90 1)⟩,⟨(R u92 Z1388 92),Z5121,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2183 u108 108),Z5552,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2967,(R Z6272 u75 75),Z2967,Z2967⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4244,(R Z7762 u64 64),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1533 93),Z5223,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z5701,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3080,Z6582,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4499 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1786 u39 39),Z5320,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2515 113),(R (R Z5812 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,(R (R Z6730 u64 64) u68 68),Z3328,Z3328⟩⟩,⟨⟨Z1105,Z4671,Z1105,Z1105⟩,⟨Z1950,Z5431,Z1950,Z1950⟩,⟨(R Z2676 u120 120),(R Z6038 u75 75),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3637,(R (R (R Z6868 u64 64) u68 68) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3881,Z7496,(R Z165 u12 12)⟩,⟨(R u92 Z1452 92),Z5146,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨Z2212,(R (R Z5594 u56 56) u120 120),Z2212,Z2212⟩,⟨Z2992,Z6396,Z2992,Z2992⟩⟩,⟨⟨Z469,Z4331,(R Z7797 u108 108),Z469⟩,⟨(R u93 Z1581 93),Z5247,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2381,Z5723,Z2381,Z2381⟩,⟨Z3158,Z6610,Z3158,Z3158⟩⟩,⟨⟨Z926,Z4547,Z926,Z926⟩,⟨Z1821,Z5345,Z1821,Z1821⟩,⟨(R u49 Z2532 49),(R (R Z5853 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3422,(R (R Z6759 u68 68) u74 74),Z3422,Z3422⟩⟩,⟨⟨(R u24 Z1154 24),Z4707,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1975,Z5457,Z1975,Z1975⟩,⟨Z2743,Z6090,Z2743,Z2743⟩,⟨Z3715,(R Z6994 u108 108),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7130 u108 108),(R u65 Z22 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5063,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2045 8),Z5502,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2805,Z6152,Z2805,Z2805⟩⟩,⟨⟨Z267,Z4172,Z7559,Z267⟩,⟨(R u93 Z1488 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2266 u12 12),(R (R Z5634 u56 56) u120 120),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3026,Z6533,Z3026,Z3026⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4396,Z7834,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5278,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2457 u16 16),Z5752,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3245,(R (R Z6652 u64 64) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z985,Z4594,Z985,Z985⟩,⟨Z1847,Z5376,Z1847,Z1847⟩,⟨(R u49 Z2589 49),(R (R Z5966 u68 68) u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3495,(R Z6813 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R Z7266 u74 74),(R u1 Z41 1)⟩,⟨(R Z1329 u28 28),Z5096,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2133,Z5531,Z2133,Z2133⟩,⟨(R u113 Z2933 113),(R (R Z6208 u74 74) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z305 8),Z4219,(R Z7741 u108 108),(R u8 Z305 8)⟩,⟨(R u29 Z1504 29),Z5205,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),(R (R Z5668 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3048,Z6560,Z3048,Z3048⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4456 u56 56) u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1751,Z5305,Z1751,Z1751⟩,⟨(R u49 Z2497 49),Z5787,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3312 u120 120),Z6692,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u92 Z1024 92),Z4620,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5412 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2649 u56 56),(R Z6012 u68 68),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3591,(R (R Z6855 u64 64) u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R (R Z7369 u64 64) u75 75),(R u1 Z100 1)⟩,⟨(R Z1412 u75 75),Z5131,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2187 u74 74),(R (R Z5568 u56 56) u120 120),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2975,Z6350,Z2975,Z2975⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4252,Z7774,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1552,Z5232,Z1552,Z1552⟩,⟨(R u45 Z2338 45),Z5707,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u92 Z3087 92),Z6590,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4511,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1796 103),Z5325,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),Z5816,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,(R Z6735 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z1114,(R (R Z4679 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1962,Z5437,Z1962,Z1962⟩,⟨(R Z2680 u120 120),Z6052,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3644,(R Z6875 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3886,(R Z7530 u64 64),(R u1 Z207 1)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R (R Z5153 u56 56) u120 120),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5601,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2996,Z6410,Z2996,Z2996⟩⟩,⟨⟨(R Z480 u12 12),Z4343,(R Z7801 u108 108),(R Z480 u12 12)⟩,⟨(R u93 Z1591 93),Z5255,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R (R Z5734 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3183,Z6620,Z3183,Z3183⟩⟩,⟨⟨Z933,Z4555,Z933,Z933⟩,⟨Z1825,Z5350,Z1825,Z1825⟩,⟨(R u113 Z2552 113),(R (R Z5859 u56 56) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3430,(R (R Z6770 u68 68) u75 75),Z3430,Z3430⟩⟩,⟨⟨Z1186,(R (R Z4715 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u103 Z2009 103),Z5461,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2757 u56 56),(R Z6102 u74 74),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3724,Z7011,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R Z7145 u108 108),(R u65 Z26 65)⟩,⟨Z1278,Z5070,Z1278,Z1278⟩,⟨(R u103 Z2061 103),Z5506,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2827 103),(R Z6166 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z290,(R (R Z4176 u56 56) u120 120),Z7606,Z290⟩,⟨(R u93 Z1492 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),(R (R Z5643 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3032,Z6538,Z3032,Z3032⟩⟩,⟨⟨Z671,(R (R Z4408 u56 56) u120 120),Z7844,Z671⟩,⟨Z1723,Z5284,Z1723,Z1723⟩,⟨(R (R Z2461 u16 16) u64 64),Z5758,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3261,Z6660,Z3261,Z3261⟩⟩,⟨⟨(R u24 Z990 24),Z4599,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5381,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2603 113),(R Z5980 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3503,(R (R Z6841 u68 68) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R Z7278 u74 74),(R u1 Z45 1)⟩,⟨(R u92 Z1348 92),Z5101,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2151,Z5537,Z2151,Z2151⟩,⟨Z2946,(R Z6216 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z341 103),Z4229,Z7746,(R u103 Z341 103)⟩,⟨(R u29 Z1508 29),Z5209,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R Z6567 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4471,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1756,(R (R Z5309 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z5799,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3316 u120 120),(R Z6708 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z1065,Z4656,Z1065,Z1065⟩,⟨Z1934,Z5417,Z1934,Z1934⟩,⟨(R Z2653 u56 56),(R Z6020 u68 68),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3614,(R Z6860 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R (R Z7376 u64 64) u75 75),(R u1 Z104 1)⟩,⟨(R u92 Z1443 92),Z5135,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2197,(R (R Z5577 u56 56) u120 120),Z2197,Z2197⟩,⟨Z2983,Z6366,Z2983,Z2983⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4278,(R Z7778 u108 108),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1556 29),Z5236,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u92 Z3096 92),(R Z6597 u64 64),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z900,Z4528,Z900,Z900⟩,⟨Z1800,Z5333,Z1800,Z1800⟩,⟨(R u49 Z2524 49),(R (R Z5843 u56 56) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R (R Z6741 u68 68) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z1141,Z4687,Z1141,Z1141⟩,⟨Z1966,Z5441,Z1966,Z1966⟩,⟨(R u49 Z2693 49),Z6070,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3656,(R (R Z6882 u64 64) u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4132,(R Z7539 u108 108),(R u65 Z232 65)⟩,⟨(R u92 Z1461 92),Z5158,(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R Z2241 u75 75),Z5606,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3000,Z6418,Z3000,Z3000⟩⟩,⟨⟨(R Z485 u12 12),Z4351,(R Z7807 u64 64),(R Z485 u12 12)⟩,⟨(R u93 Z1595 93),Z5261,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2409 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3201,(R Z6628 u64 64),Z3201,Z3201⟩⟩,⟨⟨Z957,Z4568,Z957,Z957⟩,⟨Z1829,Z5360,Z1829,Z1829⟩,⟨(R u113 Z2556 113),(R (R Z5865 u56 56) u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,(R (R (R Z6778 u64 64) u68 68) u75 75),Z3455,Z3455⟩⟩,⟨⟨(R Z1195 u88 88),(R (R Z4720 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2016 103),Z5474,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2777,Z6120,Z2777,Z2777⟩,⟨Z3732,(R (R Z7021 u64 64) u108 108),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R Z7060 u75 75),(R u1 Z7 1)⟩,⟨Z1200,Z4731,Z1200,Z1200⟩,⟨(R u103 Z2025 103),Z5488,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2782 u120 120),Z6138,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u8 Z250 8),Z4144,Z7544,(R u8 Z250 8)⟩,⟨(R u29 Z1475 29),Z5173,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2248,Z5615,Z2248,Z2248⟩,⟨Z3011,Z6430,Z3011,Z3011⟩⟩,⟨⟨(R Z533 u12 12),Z4367,(R (R Z7822 u64 64) u108 108),(R Z533 u12 12)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5266,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u109 Z2421 109),Z5745,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3209,(R Z6640 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z967,Z4580,Z967,Z967⟩,⟨Z1834,Z5368,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z5872,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3463,(R Z6801 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R (R Z7157 u64 64) u108 108),(R u65 Z34 65)⟩,⟨(R u93 Z1293 93),Z5079,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2090 45),(R (R Z5517 u56 56) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u103 Z2832 103),(R Z6184 u74 74),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z295 u72 72),Z4192,Z7618,(R Z295 u72 72)⟩,⟨(R u93 Z1497 93),Z5193,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z5656,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,Z6546,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z712 80),Z4428,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1733,Z5297,Z1733,Z1733⟩,⟨(R u80 Z2481 80),Z5773,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3296,Z6674,Z3296,Z3296⟩⟩,⟨⟨Z999,(R (R Z4607 u56 56) u120 120),Z999,Z999⟩,⟨(R u45 Z1879 45),(R (R Z5399 u56 56) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2614 113),(R Z5998 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3563,(R Z6848 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3847,(R Z7312 u75 75),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1381 u28 28),Z5112,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2159,Z5548,Z2159,Z2159⟩,⟨Z2963,(R Z6260 u75 75),Z2963,Z2963⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4239 u56 56) u120 120),Z7754,(R u103 Z346 103)⟩,⟨(R u93 Z1530 93),Z5219,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),(R (R Z5698 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6576 u108 108),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4492,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1762,Z5315,Z1762,Z1762⟩,⟨(R u113 Z2512 113),(R (R Z5807 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3323,(R Z6723 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u93 Z1083 93),Z4664,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,Z5426,Z1946,Z1946⟩,⟨Z2670,Z6030,Z2670,Z2670⟩,⟨Z3620,(R (R Z6865 u68 68) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3878,(R (R Z7391 u64 64) u75 75),(R u8 Z147 8)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z5142,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨Z2209,Z5585,Z2209,Z2209⟩,⟨Z2989,Z6382,Z2989,Z2989⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4304,(R Z7790 u64 64),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1568 29),Z5244,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),Z5720,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6604 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z921,(R (R Z4539 u56 56) u120 120),Z921,Z921⟩,⟨Z1818,Z5341,Z1818,Z1818⟩,⟨(R u49 Z2529 49),Z5850,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3412,(R (R Z6747 u64 64) u68 68),Z3412,Z3412⟩⟩,⟨⟨Z1146,(R (R Z4695 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1972,Z5452,Z1972,Z1972⟩,⟨Z2731,Z6084,Z2731,Z2731⟩,⟨Z3675,(R Z6900 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7101,(R u65 Z19 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5060,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u103 Z2029 103),(R (R Z5495 u56 56) u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2786 u120 120),Z6146,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u8 Z261 8),Z4164,(R (R Z7551 u64 64) u108 108),(R u8 Z261 8)⟩,⟨(R u93 Z1485 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2256,Z5622,Z2256,Z2256⟩,⟨Z3020,Z6440,Z3020,Z3020⟩⟩,⟨⟨(R Z537 u12 12),Z4387,(R (R Z7831 u64 64) u108 108),(R Z537 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5271,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,(R (R Z5749 u56 56) u120 120),Z2435,Z2435⟩,⟨(R Z3235 u64 64),(R Z6648 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z980,Z4587,Z980,Z980⟩,⟨Z1838,Z5372,Z1838,Z1838⟩,⟨(R u49 Z2586 49),(R Z5960 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3488,(R Z6810 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R (R Z7256 u64 64) u74 74),(R u1 Z38 1)⟩,⟨Z1317,Z5088,Z1317,Z1317⟩,⟨(R u109 Z2121 109),Z5521,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),(R Z6200 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4215,(R Z7734 u108 108),(R Z299 u72 72)⟩,⟨(R u29 Z1501 29),Z5198,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z5661,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,Z6554,Z3045,Z3045⟩⟩,⟨⟨(R Z745 u16 16),Z4448,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1737,Z5302,Z1737,Z1737⟩,⟨(R u49 Z2492 49),(R (R Z5784 u56 56) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3303,Z6682,Z3303,Z3303⟩⟩,⟨⟨(R u24 Z1008 24),Z4615,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1905 109),Z5405,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R Z6006 u68 68),Z2626,Z2626⟩,⟨Z3572,(R Z6852 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3855,(R (R Z7331 u64 64) u75 75),(R u1 Z91 1)⟩,⟨(R u92 Z1395 92),Z5122,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z5555 u56 56) u120 120),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2968,(R Z6274 u75 75),Z2968,Z2968⟩⟩,⟨⟨(R u8 Z357 8),Z4247,(R Z7767 u64 64),(R u8 Z357 8)⟩,⟨(R u93 Z1534 93),Z5224,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),(R (R Z5702 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u92 Z3082 92),Z6584,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4500 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1787 u39 39),Z5321,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2516 113),(R (R Z5813 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3331,(R (R Z6731 u68 68) u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u24 Z1107 24),Z4672,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1954,Z5432,Z1954,Z1954⟩,⟨(R Z2677 u120 120),Z6046,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3639,(R Z6869 u68 68),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3882,Z7499,(R u1 Z195 1)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5147,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨Z2229,Z5596,Z2229,Z2229⟩,⟨Z2993,(R Z6398 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z477,Z4334,(R Z7798 u108 108),Z477⟩,⟨(R u93 Z1582 93),Z5249,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z5724,Z2382,Z2382⟩,⟨(R Z3180 u64 64),Z6612,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z927,Z4548,Z927,Z927⟩,⟨Z1822,Z5347,Z1822,Z1822⟩,⟨(R u113 Z2549 113),Z5854,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3424,(R (R (R Z6763 u64 64) u68 68) u74 74),Z3424,Z3424⟩⟩,⟨⟨(R u24 Z1155 24),(R (R Z4711 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1976,Z5458,Z1976,Z1976⟩,⟨Z2751,Z6092,Z2751,Z2751⟩,⟨Z3716,Z6995,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R Z7136 u64 64),(R u65 Z23 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5067,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u8 Z2048 8),(R (R Z5503 u56 56) u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2809 u56 56),Z6154,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z281,(R (R Z4173 u56 56) u120 120),Z7589,Z281⟩,⟨(R u93 Z1489 93),Z5184,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z5635,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3028,Z6534,Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4399,Z7835,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5281 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5754,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3258,Z6654,Z3258,Z3258⟩⟩,⟨⟨Z986,Z4595,Z986,Z986⟩,⟨Z1850,(R (R Z5378 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R Z5974 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3496,(R (R Z6817 u64 64) u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R Z7270 u74 74),(R u1 Z42 1)⟩,⟨(R Z1330 u28 28),(R (R Z5098 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2136,Z5532,Z2136,Z2136⟩,⟨(R u113 Z2934 113),(R Z6210 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4220,Z7742,(R u8 Z308 8)⟩,⟨(R u29 Z1505 29),Z5206,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z5673,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,Z6562,Z3049,Z3049⟩⟩,⟨⟨(R Z776 u75 75),Z4463,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1752,Z5306,Z1752,Z1752⟩,⟨(R u49 Z2502 49),Z5788,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3313,Z6696,Z3313,Z3313⟩⟩,⟨⟨(R u92 Z1030 92),Z4651,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1924,(R (R Z5414 u56 56) u120 120),Z1924,Z1924⟩,⟨(R Z2650 u56 56),(R Z6014 u68 68),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3595,(R (R Z6856 u68 68) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R (R Z7370 u75 75) u108 108),(R u1 Z101 1)⟩,⟨(R u92 Z1440 92),Z5132,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R Z2188 u74 74) u108 108),Z5571,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2978,Z6352,Z2978,Z2978⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4256,(R Z7775 u64 64),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1553,Z5233,Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z5710,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3089,Z6592,Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4512,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1797 103),Z5326,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2521 113),(R (R Z5839 u56 56) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,(R Z6738 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z1127,(R (R Z4680 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1963,Z5438,Z1963,Z1963⟩,⟨(R u49 Z2682 49),Z6062,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3647,(R Z6876 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4124,Z7531,(R u65 Z221 65)⟩,⟨(R u92 Z1457 92),Z5154,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5602,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2997,Z6412,Z2997,Z2997⟩⟩,⟨⟨(R Z481 u12 12),Z4344,(R (R Z7802 u64 64) u108 108),(R Z481 u12 12)⟩,⟨(R u93 Z1592 93),Z5256,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z5735,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3195,Z6624,Z3195,Z3195⟩⟩,⟨⟨Z934,Z4564,Z934,Z934⟩,⟨Z1826,Z5352,Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z5861,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,(R (R Z6771 u68 68) u75 75),Z3451,Z3451⟩⟩,⟨⟨Z1187,(R (R Z4716 u56 56) u120 120),Z1187,Z1187⟩,⟨(R u103 Z2010 103),Z5464,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2768,(R Z6104 u74 74),Z2768,Z2768⟩,⟨Z3725,(R Z7015 u64 64),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3771,Z7146,(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),Z5071,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,Z5510,Z2067,Z2067⟩,⟨Z2828,(R Z6168 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z291,Z4179,(R Z7611 u64 64),Z291⟩,⟨(R u93 Z1493 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),(R (R Z5647 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3033,Z6539,Z3033,Z3033⟩⟩,⟨⟨(R Z693 u16 16),Z4411,(R Z7852 u64 64),(R Z693 u16 16)⟩,⟨Z1727,Z5292,Z1727,Z1727⟩,⟨(R u80 Z2470 80),Z5759,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3263,Z6664,Z3263,Z3263⟩⟩,⟨⟨Z992,Z4600,Z992,Z992⟩,⟨(R (R Z1868 u68 68) u108 108),Z5383,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2604 113),(R Z5990 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3505,(R Z6842 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z61,Z3824,(R (R Z7282 u64 64) u74 74),Z61⟩,⟨(R Z1358 u74 74),Z5102,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2152,(R (R Z5538 u56 56) u120 120),Z2152,Z2152⟩,⟨Z2953,(R Z6218 u74 74),Z2953,Z2953⟩⟩,⟨⟨(R u103 Z342 103),Z4231,(R Z7747 u64 64),(R u103 Z342 103)⟩,⟨(R u29 Z1509 29),Z5211,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z5690,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,(R Z6568 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4476,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1757,Z5310,Z1757,Z1757⟩,⟨(R u113 Z2508 113),Z5800,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,(R Z6712 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4657 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z5418,Z1936,Z1936⟩,⟨(R Z2654 u56 56),(R Z6022 u68 68),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3615,(R Z6861 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R (R Z7381 u75 75) u108 108),(R u65 Z126 65)⟩,⟨(R u92 Z1444 92),Z5136,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2198,(R (R Z5581 u56 56) u120 120),Z2198,Z2198⟩,⟨Z2984,Z6370,Z2984,Z2984⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4288,(R Z7780 u108 108),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1557 29),Z5237,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z5714,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3099 u108 108),(R Z6598 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z906,Z4531,Z906,Z906⟩,⟨(R u103 Z1808 103),Z5335,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2525 49),Z5844,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3355,(R Z6742 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R Z1142 u88 88),Z4688,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,Z5442,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z6074 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3663,(R (R Z6883 u64 64) u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4133,Z7540,(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),Z5159,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2243,Z5607,Z2243,Z2243⟩,⟨Z3004,Z6420,Z3004,Z3004⟩⟩,⟨⟨Z524,(R (R Z4354 u56 56) u120 120),Z7810,Z524⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5740,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3205,(R Z6630 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z958,(R (R Z4575 u56 56) u120 120),Z958,Z958⟩,⟨Z1830,Z5361,Z1830,Z1830⟩,⟨(R u113 Z2557 113),Z5868,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,(R Z6797 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R Z1196 u88 88),Z4723,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2019 103),Z5475,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2778,Z6130,Z2778,Z2778⟩,⟨Z3733,Z7022,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34593 ok34593)

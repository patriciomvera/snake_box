import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s34304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 7305793455477668479024) (lf 57349)) (node (lf 1044936279761125512) (lf 1008923970718318659) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933703852041) (lf 9298122879135705120814) (lf 48933703852041) (lf 48933703852041)) (node (lf 1089999767986520226) (lf 9002650696090946486284) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 4899086345) (lf 3482023) (lf 9003074071839315427408) (lf 4899086345)) (node (lf 62125695672337) (lf 1135007169977434128) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854107422429315212) (lf 8855401025763917086774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 8707836057283482812428) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 82814444134824463330082835) (lf 918820090991370268) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 7527091322972686172188) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 1135030259721961550) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990871) (lf 7674638249566820237332) (lf 1990871) (lf 1990871))) (node (node (lf 12684861589) (lf 900825483422752832) (lf 12684861589) (lf 12684861589)) (node (lf 4362543153) (lf 7822284272944942678060) (lf 4362543153) (lf 4362543153)) (node (lf 1007709) (lf 7305586267904576503816) (lf 1007709) (lf 1007709)) (node (lf 3522833) (lf 9002758795676143108132) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3490125) (lf 9003074054247129382960) (lf 1597587)) (node (lf 26941055082509) (lf 819740897712504848) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013061) (lf 8265006135112823734324) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443613413) (lf 8559964867118130970636) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 3691421747) (lf 954875276826345488) (lf 3691421747) (lf 3691421747)) (node (lf 44535523123217) (lf 9298077853035035983936) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974447) (lf 8560027918612425900046) (lf 1974447) (lf 1974447))) (node (node (lf 117108525670547) (lf 1135014318951071772) (lf 117108525670547) (lf 117108525670547)) (node (lf 466997) (lf 7896107269240841109532) (lf 466997) (lf 466997)) (node (lf 9003002017000365523092) (lf 936825696562053132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007731) (lf 7969885233938512265236) (lf 1007731) (lf 1007731))) (node (node (lf 1368227) (lf 1080969474624847936) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 1080958476085739564) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1810525) (lf 8707610875103090622472) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 7305793448880598712356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 8560262128882793775160) (lf 13221568645)) (node (lf 130304007577741) (lf 94563234840592) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 8265096207105371308084) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 7969741114352389636108) (lf 16175145161) (lf 16175145161))) (node (node (lf 918820095354028164) (lf 109955995164688) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 1080987063388209168) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 918844280381472840) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177905) (lf 7969876223440722624526) (lf 16175177905) (lf 16175177905))) (node (node (lf 47832446984211) (lf 1080971124496269356) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548467) (lf 9298113862040845713436) (lf 1548467) (lf 1548467)) (node (lf 14430134471) (lf 1098979471933243419) (lf 14430134471) (lf 14430134471)) (node (lf 8389533761) (lf 7305649325995941199894) (lf 8389533761) (lf 8389533761))) (node (node (lf 8412526040113556504708) (lf 1135017068199903304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 9297969756748374245422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353237) (lf 7305793433487435923464) (lf 16980353237) (lf 16980353237)) (node (lf 3457327) (lf 9002983975657512042532) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 9003074065242245660740) (lf 4764917767)) (node (lf 11142112670088899641358) (lf 864790088797028368) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912724082885) (lf 9298023804341949300790) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429645) (lf 8707691942095406694412) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 44531361898509) (lf 131948912074768) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460757) (lf 7084333436405832597532) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 1135019264605536332) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 6125057704176870785044) (lf 8389566549) (lf 8389566549))) (node (node (lf 5973155849) (lf 98961281540148) (lf 5973155849) (lf 5973155849)) (node (lf 12953559213) (lf 7084360466799689891884) (lf 12953559213) (lf 12953559213)) (node (lf 729173) (lf 6789041405042750504968) (lf 729173) (lf 729173)) (node (lf 3547567) (lf 7674737329858134196246) (lf 3547567) (lf 3547567))) (node (node (lf 15637815463) (lf 117653516173379) (lf 15637815463) (lf 15637815463)) (node (lf 48933166964805) (lf 7822320302841473335342) (lf 48933166964805) (lf 48933166964805)) (node (lf 843877) (lf 8707836055084459556872) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 7969885243834116915238) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 7674737344151785357360) (lf 1138821)) (node (lf 3154485291) (lf 1080987063388209219) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485877768) (lf 7084369478396991160372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258181) (lf 6493920523659648335884) (lf 7047258181) (lf 7047258181))) (node (node (lf 109960357789828) (lf 3375481) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702701) (lf 954868679756480528) (lf 11879702701) (lf 11879702701)) (node (lf 52232104501263) (lf 7527172407557188288576) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127590605) (lf 9003074034455920082956) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 954848888547205148) (lf 12013723795) (lf 12013723795)) (node (lf 12282388631) (lf 9297978754052024352796) (lf 12282388631) (lf 12282388631)) (node (lf 121510599237781) (lf 9298122900026426048596) (lf 121510599237781) (lf 121510599237781)) (node (lf 958569) (lf 9002803822876323872788) (lf 958569) (lf 958569))) (node (node (lf 121506572181645) (lf 105564055650368) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526449) (lf 9298023798844391161900) (lf 12953526449) (lf 12953526449)) (node (lf 1007711) (lf 9002686722688942260232) (lf 1007711) (lf 1007711)) (node (lf 3424537) (lf 7674638258362913259556) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 8560172056890246201400) (lf 1409359877)) (node (lf 59926403915789) (lf 85767141687312) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 8265042163909842763828) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 6789140486433576091660) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 3277185) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282405043) (lf 1135019264605519888) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 1080969471202017344) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194665) (lf 6789194530728616263694) (lf 7584194665) (lf 7584194665))) (node (node (lf 117110136348821) (lf 864785690951942188) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 918820091125661724) (lf 12953526455) (lf 12953526455)) (node (lf 47834326425623) (lf 1062926485121359884) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852565098911132447113276) (lf 8560226080294565445652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 29140078338053) (lf 1135012667535679552) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943859833552900) (lf 9298113870836938735660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510321693) (lf 7305703361494888349704) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 8707745998485074772004) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 7969885260326791331908) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 1080958476085461008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 8855401024664405458996) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 7231916387398939181068) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 112163272884240) (lf 1171471) (lf 1171471)) (node (lf 93091568007182266614972436) (lf 6641602571436743295004) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 131956429430988) (lf 1135017065582280776) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057856721) (lf 7969885230639977381902) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429642887) (lf 878307492130979886) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 8855446047466539712540) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 5239505895649074839560) (lf 1777753) (lf 1777753)) (node (lf 794689) (lf 7231871356900223533078) (lf 794689) (lf 794689))) (node (node (lf 10846928735012479320070) (lf 112163272900684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687948871) (lf 7822239238048180518958) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980353181) (lf 8707745983091911983112) (lf 16980353181) (lf 16980353181)) (node (lf 3211569) (lf 7231916401692590342182) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 9002947965552190685254) (lf 11208302727)) (node (lf 11745452175) (lf 954862082686615568) (lf 11745452175) (lf 11745452175)) (node (lf 130305886871693) (lf 9298059833138968330294) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 7969876222341210996748) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175837705) (lf 138551552344080) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857885867424759956) (lf 8855220867485170778140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 9298113888429124780108) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 7674584206371291693076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1261056277933637640) (lf 1008905283517022260) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12685058205) (lf 8855247897879028072492) (lf 12685058205) (lf 12685058205)) (node (lf 123709622509781) (lf 9002650693891923230728) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293449) (lf 8560226081394077073430) (lf 3293449) (lf 3293449))) (node (node (lf 12416589989) (lf 131954482479182) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874311) (lf 7822338317239982850094) (lf 57729796874311) (lf 57729796874311)) (node (lf 876647) (lf 9003074032256896827400) (lf 876647) (lf 876647)) (node (lf 3506491) (lf 8560226090190170095654) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 7969930285327948841008) (lf 1138823)) (node (lf 11745452171) (lf 1135030259721961539) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 8264961099116549947444) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 7674512144379207122956) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 16174686383) (lf 1135012667535654928) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720590862) (lf 8265042170506912530496) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9298240007368016167116) (lf 6051207674188580175886) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 1008895937198424092) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 7822284264148849655836) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206597) (lf 8855446079352376918102) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852597305) (lf 8707691946493453205524) (lf 7852597305) (lf 7852597305))) (node (node (lf 1581213) (lf 954868679756505152) (lf 1581213) (lf 1581213)) (node (lf 614467) (lf 9298059827641410191404) (lf 614467) (lf 614467)) (node (lf 679963) (lf 7674584199774221926408) (lf 679963) (lf 679963)) (node (lf 3375389) (lf 9002803831672416895012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 7969885253729721565240) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 1080949679992307728) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 7822338320538517733428) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 7969732107153134878732) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 94562496643088) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 138546787237904) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418129) (lf 8855392024062220468288) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194609) (lf 7969786151448175050766) (lf 7584194609) (lf 7584194609))) (node (node (lf 954862087519248530) (lf 918828892922937388) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 499763) (lf 8855355975473992138780) (lf 499763) (lf 499763)) (node (lf 12617996333166656897046) (lf 1098956382188822542) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 139104597409980) (lf 8707836061681529323540) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 10773348927598900822020) (lf 109956397858883) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111478853765) (lf 8855446056262632734764) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389369933) (lf 9002803816279254106120) (lf 8389369933) (lf 8389369933)) (node (lf 3326247) (lf 8707755005684329529380) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 7969930296323065118788) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 900815587817930768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 9298239976024551850036) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 8560081960708442816524) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 116553870237712) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702591025331) (lf 7527046286976412385308) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704933395) (lf 8265105225299742343240) (lf 5704933395) (lf 5704933395)) (node (lf 2007283) (lf 9002947934765865107470) (lf 2007283) (lf 2007283))) (node (node (lf 3825393685) (lf 1008901980485607470) (lf 3825393685) (lf 3825393685)) (node (lf 8389140541) (lf 7379481350381815316524) (lf 8389140541) (lf 8389140541)) (node (lf 6510288983) (lf 6789032397843495747592) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 8707655918795945803798) (lf 3187075) (lf 3187075))) (node (node (lf 12282355879) (lf 1008918473160097859) (lf 12282355879) (lf 12282355879)) (node (lf 118210990497927) (lf 7527136368864564609070) (lf 118210990497927) (lf 118210990497927)) (node (lf 6376054863) (lf 8560181037701221892104) (lf 6376054863) (lf 6376054863)) (node (lf 3424565) (lf 7674674288259443916838) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 8707908146763358076998) (lf 13355835527)) (node (lf 35737416622125) (lf 1135006070465789968) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 9298077847537477845046) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 7969885229540465754124) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035244958226898321416) (lf 810737553593761820) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 9298167931624653324364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 7674593213570546450452) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 221195) (lf 1080962874132160564) (lf 221195) (lf 221195)) (node (lf 16980091037) (lf 7527091331768779194412) (lf 16980091037) (lf 16980091037)) (node (lf 1008925627905638600) (lf 7231790284410349322248) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3162383) (lf 8707836062781040951318) (lf 3162383) (lf 3162383))) (node (node (lf 15637717129) (lf 963886874261880899) (lf 15637717129) (lf 15637717129)) (node (lf 57729259986953) (lf 9298077843139431333934) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 6493893502061884063756) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 9002983976757023670310) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 8560262124484747264048) (lf 1204363)) (node (lf 26941055131685) (lf 1135039060579942512) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 7527136372163099492404) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 9002677717688710758412) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607917) (lf 1008916274136809488) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412365) (lf 7822338327135587500096) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 7231862345302922264590) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704491029) (lf 1080949679992627228) (lf 5704491029) (lf 5704491029)) (node (lf 4362543159) (lf 9298023790048298139676) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406084) (lf 1098953083653939208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 729145) (lf 7969876226739257507860) (lf 729145) (lf 729145))) (node (node (lf 15033958556) (lf 1008911880586788928) (lf 15033958556) (lf 15033958556)) (node (lf 1663171) (lf 8265060173910305767468) (lf 1663171) (lf 1663171)) (node (lf 1810643) (lf 6789149491433807593480) (lf 1810643) (lf 1810643)) (node (lf 3490077) (lf 7969822192339821985828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 7969930289725995352120) (lf 4630814725)) (node (lf 95119232770189) (lf 819749693805658128) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 954862082686828596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 6494001588452941152268) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 105564055535632) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140480991253) (lf 1135023662652096528) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901283135817486237712) (lf 9298122889031309770816) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7583965233) (lf 7969822180245194080270) (lf 7583965233) (lf 7583965233))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 516123) (lf 1080949679992717340) (lf 516123) (lf 516123)) (node (lf 14564384979) (lf 792724802137096230) (lf 14564384979) (lf 14564384979)) (node (lf 1024113) (lf 6125057705276382412822) (lf 1024113) (lf 1024113))) (node (node (lf 15369347237) (lf 1008916274136809539) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167502018) (lf 7379508373079091216430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305037) (lf 7969822176946659196936) (lf 15101305037) (lf 15101305037)) (node (lf 3506477) (lf 8707800041680603316260) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 8560262135479863541828) (lf 1543626759)) (node (lf 25841409253391) (lf 963865983540641808) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 7822284278442500816950) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722662957) (lf 7305739392490930634764) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11745222791) (lf 123156241842192) (lf 11745222791) (lf 11745222791)) (node (lf 134702859493557) (lf 8264916049926136627228) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 9298239987019668127816) (lf 16309215443) (lf 16309215443)) (node (lf 1990835) (lf 6493929535256949604372) (lf 1990835) (lf 1990835))) (node (node (lf 5973155863) (lf 864790095440904244) (lf 5973155863) (lf 5973155863)) (node (lf 4094009373) (lf 7895990184446622285868) (lf 4094009373) (lf 4094009373)) (node (lf 729175) (lf 7969624018563054534664) (lf 729175) (lf 729175)) (node (lf 3350935) (lf 7674728322658879438870) (lf 3350935) (lf 3350935))) (node (node (lf 12416508069) (lf 1135019267223158860) (lf 12416508069) (lf 12416508069)) (node (lf 963880284776317062) (lf 8265006131814288850990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101305049) (lf 8560226073697495678984) (lf 15101305049) (lf 15101305049)) (node (lf 3424567) (lf 7969876236634862157862) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 8707836094666878156880) (lf 7305658333200028598407)) (node (lf 62126769446959) (lf 100060793061392) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132676) (lf 8265096208204882935862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 8560226075896518934540) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035389090457605734408) (lf 878307490923020316) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11437260579666835947558) (lf 8855247889082935050268) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 102762974726248130400518164) (lf 1008923970718318670) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513980596) (lf 9002758786880050085908) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478164998020038606868) (lf 1008913531129298998) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 9297978762848117375020) (lf 4228309039) (lf 4228309039)) (node (lf 123159866671304) (lf 8559955857719852957704) (lf 123159866671304) (lf 123159866671304)) (node (lf 3408145) (lf 7305658340891777351716) (lf 3408145) (lf 3408145))) (node (node (lf 15637880969) (lf 1080980471888609364) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745221) (lf 8855392014166615818286) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 7674485122781442850828) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 7969822198936891752496) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 7674728336952530599984) (lf 90117)) (node (lf 1044936280432230536) (lf 1135024764781297750) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874249) (lf 8855446057362144362542) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 5534689831825006821388) (lf 1876069) (lf 1876069))) (node (node (lf 9740205138888510980100) (lf 3424627) (lf 8707908156658962727000) (lf 9740205138888510980100)) (node (lf 62126769446929) (lf 900825483422728208) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898083468) (lf 8855446061760190873654) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 9002983962463372509196) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10134659219) (lf 918841536836894748) (lf 10134659219) (lf 10134659219)) (node (lf 12416639143) (lf 819740899323330588) (lf 12416639143) (lf 12416639143)) (node (lf 117112149942421) (lf 1135039055815114830) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990839) (lf 7969786154746709934100) (lf 1990839) (lf 1990839))) (node (node (lf 14832345237) (lf 918839888039215168) (lf 14832345237) (lf 14832345237)) (node (lf 11806208975238779568176) (lf 7896071249239915102252) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 761883) (lf 7674521149379438624776) (lf 761883) (lf 761883)) (node (lf 3358995) (lf 6789194542823244169252) (lf 3358995) (lf 3358995)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 7305793459875714990136) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 864776894657298448) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 8855301945472603127860) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 9002686724887965515788) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932939) (lf 3383707) (lf 42333143932939) (lf 42333143932939)) (node (lf 7717953587) (lf 963882476215304208) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192783) (lf 954868679756595264) (lf 62128917192783) (lf 62128917192783)) (node (lf 1925295) (lf 9002749776382260445198) (lf 1925295) (lf 1925295))) (node (node (lf 117110136283283) (lf 783720904101576748) (lf 117110136283283) (lf 117110136283283)) (node (lf 532537) (lf 8265042150715703230492) (lf 532537) (lf 532537)) (node (lf 9003002018649834291348) (lf 972854493581082636) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007723) (lf 8560181044298291658772) (lf 1007723) (lf 1007723))) (node (node (lf 1400995) (lf 1080969471201927232) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 1135001672419491884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321749) (lf 9002758780282980319240) (lf 6510321749) (lf 6510321749)) (node (lf 3260709) (lf 7674728330355460833316) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 8707836081472738623544) (lf 10000375941)) (node (lf 103915460010125) (lf 954857684640038928) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 8855392017465150701620) (lf 5302231115) (lf 5302231115)) (node (lf 131957033566408) (lf 8560036924712169029644) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 918828891447050372) (lf 109964249595920) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93089501971846011145191444) (lf 1135030259721961488) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353737) (lf 7822338331533634011208) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145169) (lf 8560172033800502018062) (lf 16175145169) (lf 16175145169))) (node (node (lf 12282159251) (lf 1135001675037114412) (lf 12282159251) (lf 12282159251)) (node (lf 1548459) (lf 8265105201110486532124) (lf 1548459) (lf 1548459)) (node (lf 14430134423) (lf 1098979472403497016) (lf 14430134423) (lf 14430134423)) (node (lf 8389402689) (lf 7674584207470803320854) (lf 8389402689) (lf 8389402689))) (node (node (lf 1368103) (lf 1135017065582231619) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 7379517380278345973806) (lf 1630279) (lf 1630279)) (node (lf 14832803997) (lf 7674728314962298044424) (lf 14832803997) (lf 14832803997)) (node (lf 3506479) (lf 8707908128071660404772) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 7969930297422576746566) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 900818886352863248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724082829) (lf 7527172402059630149686) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930162339885) (lf 9002839847275296391180) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 26939175854089) (lf 131954482479120) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 7379481341585722294300) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 7896161338824648720460) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566517) (lf 6493992585651732906004) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261038683465875464) (lf 954862087988478004) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953559197) (lf 7527082324569524437036) (lf 12953559197) (lf 12953559197)) (node (lf 6510288969) (lf 7674485120582419595272) (lf 6510288969) (lf 6510288969)) (node (lf 3383707) (lf 7969885235038023893014) (lf 3383707) (lf 3383707))) (node (node (lf 12416508041) (lf 123151745400899) (lf 12416508041) (lf 12416508041)) (node (lf 57729259987013) (lf 8265042160611307880494) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 9002983960264349253640) (lf 876645) (lf 876645)) (node (lf 3391803) (lf 8707755006783841157158) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 7969885249331675054128) (lf 1204357)) (node (lf 11745468587) (lf 1080987068958376032) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485861384) (lf 7379517383576880857140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258149) (lf 6789068428839538032652) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 963875879145439248) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322848423588720623686) (lf 900825483825446976) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104127590573) (lf 6051198666989325418510) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 954870333855924252) (lf 14161207443) (lf 14161207443)) (node (lf 12282290327) (lf 7379562406379015110684) (lf 12282290327) (lf 12282290327)) (node (lf 134704738771141) (lf 8855446078252865290324) (lf 134704738771141) (lf 134704738771141)) (node (lf 958553) (lf 7674674278363839266836) (lf 958553) (lf 958553))) (node (node (lf 990895282651824268) (lf 105558351306816) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115490054320) (lf 7527172396562072010796) (lf 106115490054320) (lf 106115490054320)) (node (lf 778267) (lf 6125057697579801018376) (lf 778267) (lf 778267)) (node (lf 3473689) (lf 7969786163542802956324) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 8707746009480191049784) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 954848888546885648) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595131529) (lf 8855337974269622157364) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 7231862344203410636812) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 89620666875920) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170899) (lf 116553870327824) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 1135012667535769664) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 7231916388498450808846) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136283269) (lf 878307491996762156) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 7822338307344378200092) (lf 12953526453) (lf 12953526453)) (node (lf 52232641372183) (lf 738668406630473742) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664527069) (lf 8707800032884510294036) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528894341157) (lf 1135014321366990912) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 8265105209906579554348) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820749) (lf 7674638242969750470664) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 7674737337554715590692) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 8560181070686570725444) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1135001672419213328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053954476615417994) (lf 9298122882434240004148) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925323) (lf 7305703363693911605260) (lf 1925323) (lf 1925323))) (node (node (lf 43431850270731) (lf 5235040272) (lf 43431850270731) (lf 43431850270731)) (node (lf 93091568025198314593222676) (lf 6715389547731715719196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131956429430984) (lf 8265096218100487585864) (lf 131956429430984) (lf 131956429430984)) (node (lf 132506789224625) (lf 8560181040999756775438) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429905047) (lf 900815587818102830) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 9298167905236374257692) (lf 4362575925) (lf 4362575925)) (node (lf 48934106603593) (lf 5460866824533992112136) (lf 48934106603593) (lf 48934106603593)) (node (lf 7584096321) (lf 8560036930209727168534) (lf 7584096321) (lf 7584096321))) (node (node (lf 10847144912193109418018) (lf 954875276826345539) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821735768226848834) (lf 8264961095818015064110) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9298167940976408625308) (lf 9002893888271801679880) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3309873) (lf 7969786164642314584102) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 8560262136579375169606) (lf 13355786375)) (node (lf 11745419407) (lf 963869282075574288) (lf 11745419407) (lf 11745419407)) (node (lf 121510062301381) (lf 918834384776822838) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630434348) (lf 8560172032700990390284) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 44531361882121) (lf 774708756574732316) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 9297942725255005323292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51132995510293) (lf 8265105227498765598796) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576181) (lf 7969732111551181389844) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1261056277933621256) (lf 1008905279020490804) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 16980091061) (lf 9297969755648862617644) (lf 16980091061) (lf 16980091061)) (node (lf 119311441764553) (lf 6051198663690790535176) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326217) (lf 8707800033984021921814) (lf 3326217) (lf 3326217))) (node (node (lf 11879620745) (lf 138549404860494) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 7896125293534955274286) (lf 44535120453641) (lf 44535120453641)) (node (lf 843843) (lf 5534662810227242549260) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 9002947947960004640806) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 8560226095687728234544) (lf 1204359)) (node (lf 15772016811) (lf 1135030264486920288) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 8855256909476329340980) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 7969660049559096819724) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607919) (lf 918844280247222288) (lf 132504104607919) (lf 132504104607919)) (node (lf 12322848423038629232654) (lf 8855337980866691924032) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167084) (lf 6125057700878335901710) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1946329107) (lf 1008892084880957468) (lf 1946329107) (lf 1946329107)) (node (lf 3825655861) (lf 7896071240443822080028) (lf 3825655861) (lf 3825655861)) (node (lf 121510330671253) (lf 9298167937122211463254) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852466233) (lf 9002839851673342902292) (lf 7852466233) (lf 7852466233))) (node (node (lf 1843357) (lf 954870336271843392) (lf 1843357) (lf 1843357)) (node (lf 680003) (lf 918828887218683948) (lf 680003) (lf 680003)) (node (lf 1007691) (lf 7969732104954111623176) (lf 1007691) (lf 1007691)) (node (lf 3391773) (lf 7231952429390097743908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 8560181064089500958776) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 1134992876326060048) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906121) (lf 8265060178308352278580) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 8560027917512914272268) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093899) (lf 95668450738192) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 963886874261880848) (lf 16308920467) (lf 16308920467)) (node (lf 53331750363153) (lf 9298113881832055013440) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584161873) (lf 8560081961807954444302) (lf 7584161873) (lf 7584161873))) (node (node (lf 954862087049461892) (lf 94563235029036) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499755) (lf 9298077833243826683932) (lf 499755) (lf 499755)) (node (lf 12617969311018801217558) (lf 738671711003901972) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 139104597278908) (lf 9002983966861419020308) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 88255274414894044026257412) (lf 109964249645128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907571875973) (lf 9298167914032467279916) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241755165) (lf 7231952413996934955016) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 9002902910864219226148) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3473755) (lf 8560226106682844512324) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 918829986595848208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 7379562420672666271798) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 8707655913298387664908) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81605370723237347941498886) (lf 116561319460880) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 99517816152213) (lf 774704903049543708) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 8855401035659521736776) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 8560262105793049591822) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972877333) (lf 1008913530592428078) (lf 5972877333) (lf 5972877333)) (node (lf 4094074925) (lf 7527055302971760164908) (lf 4094074925) (lf 4094074925)) (node (lf 6510288983) (lf 7231754255613330292744) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 9002803823975835500566) (lf 3195139) (lf 3195139))) (node (node (lf 11745419399) (lf 1008918479804039244) (lf 11745419399) (lf 11745419399)) (node (lf 117661167575234) (lf 864786791201767470) (lf 117661167575234) (lf 117661167575234)) (node (lf 1843297) (lf 8707754990291166740488) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 7969822193439333613606) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 9003056051943247773766) (lf 11208417415)) (node (lf 26941189365777) (lf 864791188308672528) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629957) (lf 954863182198456374) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 8560181039900245147660) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10035389073414974177288) (lf 810733699330375708) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772698647) (lf 810733700068573212) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 9298239989218691383372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 7969741118750436147220) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 1135006073083625524) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 7822239236948668891180) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123159866687700) (lf 7305577260705321746440) (lf 123159866687700) (lf 123159866687700)) (node (lf 3211535) (lf 6494001601647080685604) (lf 3211535) (lf 3211535))) (node (node (lf 12416589961) (lf 1008922871206674499) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852101) (lf 1008901980485697582) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876163) (lf 6789041407241773760524) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 7231952435987167510576) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 8707836077074692112432) (lf 1335435)) (node (lf 59926672416811) (lf 774704900767711248) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906183) (lf 864790089736650804) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443580645) (lf 6493929530858903093260) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 16174817457) (lf 1080973869248479248) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434573) (lf 7896125303430559924288) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007367613317292) (lf 7305649321597894688782) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704687637) (lf 1080971123422527516) (lf 5704687637) (lf 5704687637)) (node (lf 466999) (lf 7527172387765978988572) (lf 466999) (lf 466999)) (node (lf 8117540287063797563540) (lf 666609712476880908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7047159865) (lf 8560172037099036901396) (lf 7047159865) (lf 7047159865))) (node (node (lf 303139) (lf 1008911876090257472) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 8855355984270085161004) (lf 1728707) (lf 1728707)) (node (lf 1810635) (lf 7231871349203642138632) (lf 1810635) (lf 1810635)) (node (lf 3522845) (lf 8560118002699601379364) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 8560226100085774745656) (lf 9463472261)) (node (lf 130303739125925) (lf 864785690750451728) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 1008905279020580916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 6789149493632830849036) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835717) (lf 105557613084688) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 1008923970718318608) (lf 64324987412517) (lf 64324987412517)) (node (lf 101553901350691461298454544) (lf 8855446067257749012544) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312604388730732592) (lf 8560117990604973473806) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3691175955) (lf 1008900880973979692) (lf 3691175955) (lf 3691175955)) (node (lf 1007679) (lf 1134992876326469660) (lf 1007679) (lf 1007679)) (node (lf 14564384967) (lf 828759092217905179) (lf 14564384967) (lf 14564384967)) (node (lf 1024097) (lf 6493992586751244533782) (lf 1024097) (lf 1024097))) (node (node (lf 12148056197) (lf 1008916280780783688) (lf 12148056197) (lf 12148056197)) (node (lf 7822338331541218279556) (lf 7527082325669036064814) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980386013) (lf 8560117987306438590472) (lf 16980386013) (lf 16980386013)) (node (lf 3359023) (lf 9002947946860493013028) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 8707836088069808390212) (lf 2617368583)) (node (lf 34637770711055) (lf 1008901980485435408) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 7896071254737473241142) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 7674674273965792755724) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95667109314694) (lf 123151745310736) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 8855211860285916020764) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 963882476215320652) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 7674521155976508391444) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825377289) (lf 864790088998453300) (lf 3825377289) (lf 3825377289)) (node (lf 8389107757) (lf 8264925065921484406828) (lf 8389107757) (lf 8389107757)) (node (lf 6510288981) (lf 8559919828922833928200) (lf 6510288981) (lf 6510288981)) (node (lf 3449251) (lf 7969876227838769135638) (lf 3449251) (lf 3449251))) (node (node (lf 11208532105) (lf 1135019264605519939) (lf 11208532105) (lf 11208532105)) (node (lf 117661100425350) (lf 8855301942174068244526) (lf 117661100425350) (lf 117661100425350)) (node (lf 15101305041) (lf 8707800026287440527368) (lf 15101305041) (lf 15101305041)) (node (lf 3473719) (lf 8560172046994641551398) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3244397) (lf 9002983999846767853648) (lf 1122313)) (node (lf 62125695688721) (lf 954863182198259728) (lf 62125695688721) (lf 62125695688721)) (node (lf 8117504253868195217548) (lf 8855392018564662329398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 8707800028486463782924) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 900805692213452828) (lf 1204243) (lf 1204243)) (node (lf 11437260579666835947542) (lf 9297969746852769595420) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 119311307530437) (lf 1080981565829988430) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513849524) (lf 6789194534027151147028) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10478164998020038606860) (lf 1080963977066709046) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 778333) (lf 8707529810309797806088) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 7674593222366639472676) (lf 3440913) (lf 3440913))) (node (node (lf 828759099600830600) (lf 1135023665269669972) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 9298113871936450363438) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 7969633027961332547596) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 8560118009296671146032) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 7969876242132420296752) (lf 77978150488493595035746308)) (node (lf 1044936280432214152) (lf 1135024762163740739) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57730333745161) (lf 9298167915131978907694) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 6051198665889813790732) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 3473779) (lf 9003056061838852423768) (lf 13490004103)) (node (lf 11216124826914795126800) (lf 918839882200645648) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535523106831) (lf 9298167919530025418806) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091565) (lf 8707908114877520871436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 85767142006812) (lf 12013707411) (lf 12013707411)) (node (lf 12416639127) (lf 8264961085922410414108) (lf 12416639127) (lf 12416639127)) (node (lf 134704470319253) (lf 8265105231896812109908) (lf 134704470319253) (lf 134704470319253)) (node (lf 1761463) (lf 8560081965106489327636) (lf 1761463) (lf 1761463))) (node (node (lf 12684861581) (lf 918839882200670272) (lf 12684861581) (lf 12684861581)) (node (lf 12953559225) (lf 8265006130714777223212) (lf 12953559225) (lf 12953559225)) (node (lf 778323) (lf 8559964864919107715080) (lf 778323) (lf 778323)) (node (lf 3375385) (lf 7231916400593078714404) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3359055) (lf 7674728341350577111096) (lf 1089541)) (node (lf 59927477755949) (lf 900805692213133328) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455598217) (lf 9298023803242437673012) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 6125057699778824273932) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944059559941) (lf 3178881) (lf 15944059559941) (lf 15944059559941)) (node (lf 3691405331) (lf 1008918473160097808) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412305) (lf 963875879145553984) (lf 53331750412305) (lf 53331750412305)) (node (lf 16108044462) (lf 7231871352502177021966) (lf 16108044462) (lf 16108044462))) (node (node (lf 99516339626117) (lf 810742501865848876) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 8855337961075482624028) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 1044912086343442444) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 8707754996888236507156) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 1080971125838446656) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 8265096202707324796972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321741) (lf 6789194527430081380360) (lf 6510321741) (lf 6510321741)) (node (lf 3309861) (lf 7969876235535350530084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 9002983986652628320312) (lf 11074117765)) (node (lf 130304812884133) (lf 963864884028997648) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181295691) (lf 9298113875234985246772) (lf 7181295691) (lf 7181295691)) (node (lf 1941739) (lf 8707610877302113878028) (lf 1941739) (lf 1941739))) (node (node (lf 918828892453707914) (lf 112161125400592) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025198314593337380) (lf 1135039055815114768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 9298077857433082495048) (lf 123159329734856) (lf 123159329734856)) (node (lf 16175145137) (lf 9002893891570336563214) (lf 16175145137) (lf 16175145137))) (node (node (lf 14429642899) (lf 819750800632234030) (lf 14429642899) (lf 14429642899)) (node (lf 1466539) (lf 8855401011470265925660) (lf 1466539) (lf 1466539)) (node (lf 14430036119) (lf 1044942873944719428) (lf 14430036119) (lf 14430036119)) (node (lf 925793) (lf 7969732112650693017622) (lf 925793) (lf 925793))) (node (node (lf 30239724199943) (lf 1135017070347386952) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834058006599) (lf 7527091332868290822190) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353229) (lf 7969876220142187741192) (lf 16980353229) (lf 16980353229)) (node (lf 3522863) (lf 9003056033251550101540) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 8560226107782356140102) (lf 9597689991)) (node (lf 11879702695) (lf 918833285130780688) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871749) (lf 8265042165009354391606) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 7305793435686459179020) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 138549404860432) (lf 44531361898505) (lf 44531361898505)) (node (lf 6936804533563976614036) (lf 7527055294175667142684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 8265096220299510841420) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 6789140490831622602772) (lf 7852564533) (lf 7852564533))) (node (node (lf 1261056275651919880) (lf 954862082686738484) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980123837) (lf 7822230229749414133804) (lf 16980123837) (lf 16980123837)) (node (lf 794713) (lf 7969633025762309292040) (lf 794713) (lf 794713)) (node (lf 3178761) (lf 8560181045397803286550) (lf 3178761) (lf 3178761))) (node (node (lf 15637880999) (lf 123158389325902) (lf 15637880999) (lf 15637880999)) (node (lf 40136939708425) (lf 8855337970971087274030) (lf 40136939708425) (lf 40136939708425)) (node (lf 827459) (lf 8707908112678497615880) (lf 827459) (lf 827459)) (node (lf 3440955) (lf 9002902911963730853926) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 8560181059691454447664) (lf 1335429)) (node (lf 11611234443) (lf 1135030259721961507) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 7527091336166825705524) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 7231790286609372577804) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849709) (lf 1008911876090232848) (lf 132503030849709) (lf 132503030849709)) (node (lf 100948774286038799349235726) (lf 7822320312737077985344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 8559955861018387841038) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161436819) (lf 963856087936163868) (lf 14161436819) (lf 14161436819)) (node (lf 828762948696850582) (lf 7527136358968959959068) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 119311307415701) (lf 9298167936022699835476) (lf 119311307415701) (lf 119311307415701)) (node (lf 958521) (lf 7969822183543728963604) (lf 958521) (lf 958521))) (node (node (lf 1237135) (lf 107215269249088) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 900814488709169196) (lf 565315) (lf 565315)) (node (lf 680011) (lf 6493992579054663139336) (lf 680011) (lf 680011)) (node (lf 3490073) (lf 8560081973902582349860) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 9002893914660080746552) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 963856087935844368) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668971721) (lf 9298059832039456702516) (lf 128107668971721) (lf 128107668971721)) (node (lf 9003074085041038983332) (lf 7305649320498383061004) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217805837) (lf 85766403489808) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308936883) (lf 117653516173328) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 7896161332227578953792) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 7305703364793423233038) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 810733704834072708) (lf 900814488306286627) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 7896125283639350624284) (lf 105565532897460) (lf 105565532897460)) (node (lf 12617996333166656897094) (lf 738668412469018638) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 139104664527037) (lf 9002947938064399990804) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10773348927599370608674) (lf 918844280247222339) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907840344261) (lf 8855401020266358947884) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369941) (lf 7969786148149640167432) (lf 8389369941) (lf 8389369941)) (node (lf 3227943) (lf 7969885242734605287460) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 8707755023276515573828) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 819750793317302288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 8855446060660679245876) (lf 1679437) (lf 1679437)) (node (lf 1925291) (lf 7674638245168773726220) (lf 1925291) (lf 1925291))) (node (node (lf 43433863553039) (lf 13086867472) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973740197) (lf 7084324429206577840156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 8855392028460266979400) (lf 1728595) (lf 1728595)) (node (lf 1085497268139327664) (lf 7969930266636251168782) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963870385950048390) (lf 918829986596020270) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 9298239962830412316700) (lf 4362575917) (lf 4362575917)) (node (lf 5973401685) (lf 5534653800828964536328) (lf 5973401685) (lf 5973401685)) (node (lf 1729450434148171840) (lf 6789194535126662774806) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 10847144907794593103878) (lf 963882481382768716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 9297978763947629002798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338135) (lf 7674737322161552801800) (lf 6510338135) (lf 6510338135)) (node (lf 3375413) (lf 7231952430489609371686) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 8707836089169320017990) (lf 10134610055)) (node (lf 792729753094504590) (lf 1008905279020367888) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 130306155323589) (lf 8265060179407863906358) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824868412175078228012) (lf 8707745985290935238668) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44533509398541) (lf 774704902311346204) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857884217955877012) (lf 7084360458003596869660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 8855401037858544992332) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 8560027921910960783380) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 237595) (lf 1008913530995081268) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 7084369473998944649260) (lf 12684992669) (lf 12684992669)) (node (lf 123709622509769) (lf 6124985639985762959368) (lf 123709622509769) (lf 123709622509769)) (node (lf 3358987) (lf 9002947939163911618582) (lf 3358987) (lf 3358987))) (node (node (lf 12416491657) (lf 138546787237955) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745223) (lf 8265060175009817395246) (lf 57730333745223) (lf 57730333745223)) (node (lf 106994141370981130044981282) (lf 6051171644292049518604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 8560262118987189125158) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 8707800048277673082928) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1135039058432458864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013063) (lf 9297978767246163886132) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564517) (lf 8559955859918876213260) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 109956397858832) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 9298059838636526469184) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 6493992582353198022670) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5704425491) (lf 1008913529384468508) (lf 5704425491) (lf 5704425491)) (node (lf 3825655861) (lf 8265006121918684200988) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206549) (lf 9298239994716249522262) (lf 134705007206549) (lf 134705007206549)) (node (lf 860249) (lf 7305793440084505690132) (lf 860249) (lf 860249))) (node (node (lf 1843393) (lf 963875884313002048) (lf 1843393) (lf 1843393)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 614427) (lf 8707601867903835865096) (lf 614427) (lf 614427)) (node (lf 3440925) (lf 7305739405685070168100) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 8707755016679445807160) (lf 2483200005)) (node (lf 97318390292621) (lf 783720896249823248) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 8855355988668131672116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 8707601870102859120652) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 95662008287248) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 1008922871206674448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843385361) (lf 8265105220901695832128) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584161841) (lf 9002803819577788989454) (lf 7584161841) (lf 7584161841))) (node (node (lf 7822230220957683957892) (lf 954857684640227372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 954848888547295260) (lf 516147) (lf 516147)) (node (lf 12617996333166656798742) (lf 792714906532446228) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 139104060407996) (lf 9003056024455457079316) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 12148121765) (lf 954873077803057219) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 9298239971626505338924) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389369885) (lf 7305739390291907379208) (lf 8389369885) (lf 8389369885)) (node (lf 3391789) (lf 7969930278730879074340) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 8707800059272789360708) (lf 2617319431)) (node (lf 1433647) (lf 95662746484752) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 7527136373262611120182) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 9002803818478277361676) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593105863934074886) (lf 117658683621392) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 134702322573461) (lf 7822194192156302082076) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 9298122893429356281928) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 8707836058382994440206) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825393673) (lf 1135002774548742190) (lf 3825393673) (lf 3825393673)) (node (lf 4094074909) (lf 783720898397323308) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 7305541231908302716936) (lf 5973401673) (lf 5973401673)) (node (lf 3219847) (lf 7674674279463350894614) (lf 3219847) (lf 3219847))) (node (node (lf 12282290311) (lf 1080976068271767619) (lf 12282290311) (lf 12282290311)) (node (lf 963880284776317062) (lf 7822284274044454305838) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 12986944728738600517712) (lf 9002902895471056437256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522869) (lf 7305793449980110340134) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 9003074066341757288518) (lf 13355901063)) (node (lf 62125695688749) (lf 900819985864507408) (lf 62125695688749) (lf 62125695688749)) (node (lf 121509793800333) (lf 1008906378532208694) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 8707754992490189996044) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10035389090457605750796) (lf 864780749122306076) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 30239992635415) (lf 7822230220953321111580) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974708232082422267924) (lf 1080980466318344270) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134705544077493) (lf 8560036929110215540756) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478020865789331144716) (lf 864791194952532022) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 8264961094718503436332) (lf 4362592311) (lf 4362592311)) (node (lf 119311374647496) (lf 7674512142180183867400) (lf 119311374647496) (lf 119311374647496)) (node (lf 3244303) (lf 6789149506826970382372) (lf 3244303) (lf 3244303))) (node (node (lf 15637881009) (lf 1008922877850550356) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874309) (lf 1135002771931119662) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 7231763265011608305676) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 7305739412282139934768) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597579) (lf 3440973) (lf 9002983982254581809200) (lf 1597579)) (node (lf 24741897609229) (lf 783712100156669968) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125705) (lf 7822284277342989189172) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241477) (lf 6789077436038792790028) (lf 15638241477) (lf 15638241477))) (node (node (lf 909820592747806859) (lf 3473789) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1080969475564880044) (lf 1135017065582231568) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535523155985) (lf 8265060184905422045248) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974507) (lf 7674584203072756809742) (lf 1974507) (lf 1974507))) (node (node (lf 46732801187861) (lf 1134996726765027356) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 900805692616146972) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834406036) (lf 666609718919331852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693417238545760312) (lf 8707745989688981749780) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 319523) (lf 1008913531800387648) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 9298077842039919706156) (lf 1613893) (lf 1613893)) (node (lf 1728715) (lf 7674593206973476683784) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 8707691955289546227748) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 8707800052675719594040) (lf 10000343173)) (node (lf 130303739125901) (lf 900814488306286608) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 1080962874132250676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145189) (lf 7231871351402665394188) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552966797) (lf 107215269134352) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638464533) (lf 1080981565829988368) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 9298167925027583557696) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177961) (lf 9002839848374808018958) (lf 16175177961) (lf 16175177961))) (node (node (lf 5838659603) (lf 1008913530458210348) (lf 5838659603) (lf 5838659603)) (node (lf 417835) (lf 8265096193911231774748) (lf 417835) (lf 417835)) (node (lf 119311441649815) (lf 1062946277337956400) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024065) (lf 6789140491931134230550) (lf 1024065) (lf 1024065))) (node (node (lf 15369412773) (lf 1080973869248479299) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 8264952088618760306734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101304989) (lf 8707691939896383438856) (lf 15101304989) (lf 15101304989)) (node (lf 3408175) (lf 8560262117887677497380) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 9002983993249698086980) (lf 4764852231)) (node (lf 11142049619144025096206) (lf 1080959575597105168) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 100344827939109294114947084) (lf 8265006136212335362102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 7969822179145682452492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9346855575561) (lf 123158389325840) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 9297933718055750565916) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 1008918473160114252) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 8559964871516177481748) (lf 2007157) (lf 2007157))) (node (node (lf 5972860937) (lf 900818886352986164) (lf 5972860937) (lf 5972860937)) (node (lf 8389107741) (lf 8855220876281263800364) (lf 8389107741) (lf 8389107741)) (node (lf 6510288981) (lf 8707493781512778776584) (lf 6510288981) (lf 6510288981)) (node (lf 3482023) (lf 8560172038198548529174) (lf 3482023) (lf 3482023))) (node (node (lf 12416589991) (lf 1135019269370642508) (lf 12416589991) (lf 12416589991)) (node (lf 1646665) (lf 9298023799943902789678) (lf 1646665) (lf 1646665)) (node (lf 15101272273) (lf 9002947931467330224136) (lf 15101272273) (lf 15101272273)) (node (lf 3506487) (lf 8707745999584586399782) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1140924423) (lf 3285391) (lf 8707908152260916215888) (lf 1140924423)) (node (lf 35737416605713) (lf 1008906378532012048) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707800064226900869260) (lf 9298113876334496874550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091621) (lf 9002947933666353479692) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422724115) (lf 900827138327379996) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 7084369465202851627036) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771155) (lf 1135024762163740750) (lf 134704738771155) (lf 134704738771155)) (node (lf 1103514964915290292) (lf 7231916391796985692180) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 85837127663780156267462668) (lf 1135007172595253302) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592305) (lf 7527136367765052981292) (lf 4362592305) (lf 4362592305)) (node (lf 761939) (lf 9002677715489687502856) (lf 761939) (lf 761939)) (node (lf 3457297) (lf 7969741127546529169444) (lf 3457297) (lf 3457297))) (node (node (lf 1044936280432230564) (lf 1135023662652096579) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259970569) (lf 8265105211006091182126) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 8559928838321111941132) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 8707691961886615994416) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 1106053) (lf 3211591) (lf 8560172052492199690288) (lf 1106053)) (node (lf 1400875) (lf 1080987066810892384) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 9298239972726016966702) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 6124985642184786214924) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004101) (lf 3252619) (lf 9003074076237361938520) (lf 13490004101)) (node (lf 11216124835161333678096) (lf 105558351282192) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 43435743043599) (lf 9298239977124063477814) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057627309) (lf 9003056020057410568204) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161191059) (lf 954852741669879836) (lf 14161191059) (lf 14161191059)) (node (lf 12282388647) (lf 8855256896282189807644) (lf 12282388647) (lf 12282388647)) (node (lf 134705007239381) (lf 8855401042256591503444) (lf 134705007239381) (lf 134705007239381)) (node (lf 16242098358) (lf 8707655917696434176020) (lf 16242098358) (lf 16242098358))) (node (node (lf 14832345229) (lf 918841539252813888) (lf 14832345229) (lf 14832345229)) (node (lf 12953559217) (lf 8855301941074556616748) (lf 12953559217) (lf 12953559217)) (node (lf 778315) (lf 8707538817509052563464) (lf 778315) (lf 778315)) (node (lf 3408153) (lf 7305703376888051138596) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3408207) (lf 7969876246530466807864) (lf 872488965)) (node (lf 59926672416781) (lf 918820090991050768) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 7822320306140008218676) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 6493992581253686394892) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 3244417) (lf 24740957921293) (lf 24740957921293)) (node (lf 7717969971) (lf 1080976068271767568) (lf 7717969971) (lf 7717969971)) (node (lf 62127843434513) (lf 1008911876090347584) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 8707610878401625505806) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 864785697394393132) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 9298059818845317169180) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 1044912087619141644) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566573) (lf 7969930269934786052116) (lf 8389566573) (lf 8389566573))) (node (node (lf 1351717) (lf 1135012670153392192) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 8855392013067104190508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389402717) (lf 7231916385199915925512) (lf 8389402717) (lf 8389402717)) (node (lf 3326245) (lf 8560172045895129923620) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 7674737355146901635140) (lf 13221601413)) (node (lf 130303739076749) (lf 1008900880973791248) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 8265105214304626065460) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 6789194529629104635916) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828892453707908) (lf 112155286855696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593337364) (lf 6420241642551826022428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131955422757064) (lf 1008916274136858696) (lf 131955422757064) (lf 131955422757064)) (node (lf 16174948529) (lf 7674737325460087685134) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282159239) (lf 864786796906020910) (lf 12282159239) (lf 12282159239)) (node (lf 12617924778) (lf 9298122869240100470812) (lf 12617924778) (lf 12617924778)) (node (lf 972895731106496662) (lf 972886379418288198) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 925761) (lf 8560027923010472411158) (lf 925761) (lf 925761))) (node (node (lf 56628540203047) (lf 112155421147203) (lf 56628540203047) (lf 56628540203047)) (node (lf 47833655336967) (lf 819750794927980590) (lf 47833655336967) (lf 47833655336967)) (node (lf 14832738461) (lf 8560172030501967134728) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 6789194543922755797030) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 8707800060372300988486) (lf 10134560903)) (node (lf 11879702671) (lf 98961281417232) (lf 11879702671) (lf 11879702671)) (node (lf 112713566560397) (lf 8855337975369133785142) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 7674728317161321299980) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 44533509398543) (lf 138546787147792) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424759972) (lf 8264925057125391384604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 8855392030659290234956) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 7305649324896429572116) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261056277933637652) (lf 1008905279020367907) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12685058221) (lf 8264952087519248678956) (lf 12685058221) (lf 12685058221)) (node (lf 729161) (lf 8707502788712033533960) (lf 729161) (lf 729161)) (node (lf 3211529) (lf 7969930271034297679894) (lf 3211529) (lf 3211529))) (node (node (lf 15637733513) (lf 131948912164931) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852103) (lf 9298059828740921819182) (lf 48933703852103) (lf 48933703852103)) (node (lf 827427) (lf 9003056017858387312648) (lf 827427) (lf 827427)) (node (lf 3473723) (lf 7969930279830390702118) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 8707755012281399296048) (lf 1597573)) (node (lf 15772000427) (lf 1135030262339436640) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 7822239241346715402292) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693637) (lf 7305577262904345001996) (lf 7315693637) (lf 7315693637))) (node (node (lf 80396297311661228071944203) (lf 3539321) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12953460911) (lf 1080969471201902608) (lf 12953460911) (lf 12953460911)) (node (lf 12322848423588720623630) (lf 7896107289032050409536) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104127393965) (lf 9002677718788222386190) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 945853788350218387) (lf 1008892084880695324) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1515577) (lf 864776895597117468) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 9298239993616737894484) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852597337) (lf 8560117993903508357140) (lf 7852597337) (lf 7852597337))) (node (node (lf 1228942) (lf 954868685058244672) (lf 1228942) (lf 1228942)) (node (lf 581699) (lf 8855337969871575646252) (lf 581699) (lf 581699)) (node (lf 1007699) (lf 7305649318299359805448) (lf 1007699) (lf 1007699)) (node (lf 3522841) (lf 8707655926492527198244) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 7674737348549831868472) (lf 1409392645)) (node (lf 90673421184014633310388236) (lf 1008892084880637968) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311039013001) (lf 918833285265195060) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274567) (lf 7674584201973245181964) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000833945388945089052676) (lf 94568939094032) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 131948912164880) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 8265096213702441074752) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194641) (lf 7674638246268285353998) (lf 7584194641) (lf 7584194641))) (node (node (lf 954848892909928580) (lf 900814488306475052) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516157) (lf 8265060165114212745244) (lf 516157) (lf 516157)) (node (lf 103366625961301253300994070) (lf 828740400520060942) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104597410012) (lf 8560262109091584475156) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10773348923200854310916) (lf 918844288233209928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 9298122878036193493036) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820701) (lf 8707655911099364409352) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 8560181053094384680996) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3391835) (lf 9002902928456405270596) (lf 1105927)) (node (lf 8707709976289488486540) (lf 864786790262095888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 9298167918430513791028) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 7969786150348663422988) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961448974183116652550) (lf 116559171977232) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 7379472334386467536924) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 9298113886230101524552) (lf 5839167571) (lf 5839167571)) (node (lf 13651140117478999998514) (lf 8707800029585975410702) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 1543675913) (lf 1008901984982138926) (lf 1543675913) (lf 1543675913)) (node (lf 4362575901) (lf 7084333445201925619756) (lf 4362575901) (lf 4362575901)) (node (lf 5973401685) (lf 6493884492663606050824) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 7969786155846221561878) (lf 3162371) (lf 3162371))) (node (node (lf 10847144912192639614982) (lf 963882476215304259) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 7379562416274619760686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338127) (lf 7969885227341442498568) (lf 6510338127) (lf 6510338127)) (node (lf 3391797) (lf 7305739406784581795878) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 9002983994349209714758) (lf 11208351879)) (node (lf 1450033) (lf 1080962874132037648) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 8855355989767643299894) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623227781164) (lf 7674737324360576057356) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 44533509398537) (lf 783712101566103580) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857885867424645268) (lf 7379508363183486566428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632900) (lf 8855446073854818779212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 8707601874500905631764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 221203) (lf 1080962877555081268) (lf 221203) (lf 221203)) (node (lf 16980091053) (lf 7379517379178834346028) (lf 16980091053) (lf 16980091053)) (node (lf 123709622493385) (lf 6493920521460625080328) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 8560262110191096102934) (lf 3244301) (lf 3244301))) (node (node (lf 15637880997) (lf 138551552344142) (lf 15637880997) (lf 15637880997)) (node (lf 48933166964745) (lf 8855355985369596788782) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 6124958620587021942796) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 8707836071577133973542) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3539273) (lf 9002947953457562779696) (lf 1597575)) (node (lf 1417261) (lf 1135039055815114819) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 7379562419573154644020) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 8707529812508821061644) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 16174686381) (lf 954873077803057168) (lf 16174686381) (lf 16174686381)) (node (lf 44535523156041) (lf 918839882334961728) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368015970476) (lf 6789140487533087719438) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3557007381) (lf 1080953531236483100) (lf 3557007381) (lf 3557007381)) (node (lf 4362543159) (lf 8855301932278463594524) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 9298240000213807661152) (lf 134704470204565) (lf 134704470204565)) (node (lf 860217) (lf 7674728321559367811092) (lf 860217) (lf 860217))) (node (node (lf 15101075613) (lf 963875879145463872) (lf 15101075613) (lf 15101075613)) (node (lf 1630403) (lf 7896125292435443646508) (lf 1630403) (lf 1630403)) (node (lf 104576584825608356753915930) (lf 9002749773083725561864) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473693) (lf 7674674287159932289060) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 9002902921859335503928) (lf 4630683653)) (node (lf 130304007577771) (lf 810742494416699408) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 9298077846437966217268) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584161865) (lf 9002749775282748817420) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049477) (lf 98966985670672) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 1080980466318344208) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 8855401031261475225664) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 7674674275065304383502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087519248516) (lf 963864889196724268) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516139) (lf 1008892084881047580) (lf 516139) (lf 516139)) (node (lf 119311441748167) (lf 1098959680723705876) (lf 119311441748167) (lf 119311441748167)) (node (lf 1139544861982818492) (lf 9003074038853966594068) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 11611185285) (lf 963880277192015939) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 7084360467899201519662) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305045) (lf 7674674271766769500168) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 8560226089090658467876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 9002947964452679057476) (lf 4764803079)) (node (lf 26941189316623) (lf 954858784151683088) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 864791189248278582) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930564993069) (lf 7231952416195958210572) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11745222795) (lf 117653516083216) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447573) (lf 7895981168451274506268) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 9298167929425630068808) (lf 14295916691) (lf 14295916691)) (node (lf 1990867) (lf 9002983963562884136974) (lf 1990867) (lf 1990867))) (node (node (lf 5972877321) (lf 819754099167117364) (lf 5972877321) (lf 5972877321)) (node (lf 8389107765) (lf 7822203208151649861676) (lf 8389107765) (lf 8389107765)) (node (lf 5973401673) (lf 7674476113383164837896) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 7305793441184017317910) (lf 3293443) (lf 3293443))) (node (node (lf 819750800901554310) (lf 1080976073842098252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 109964519030918) (lf 7896071250339426730030) (lf 109964519030918) (lf 109964519030918)) (node (lf 123709890961617) (lf 7969930263337716285448) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359031) (lf 7674728331454972461094) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 8560262142076933308496) (lf 13356032135)) (node (lf 35737416622097) (lf 918834384642424848) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886822541) (lf 1135007169977630774) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 7969930265536739541004) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10035389090457605750792) (lf 864776894858919964) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638307581975) (lf 8264952078723155656732) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 1135023662652096590) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135041812513980628) (lf 8707610881700160389140) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10478164980977407000588) (lf 1008906378532118582) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 8855256905078282829868) (lf 4362592303) (lf 4362592303)) (node (lf 123159866687688) (lf 7969660047360073564168) (lf 123159866687688) (lf 123159866687688)) (node (lf 3375377) (lf 7231871364596804927524) (lf 3375377) (lf 3375377))) (node (node (lf 15637815433) (lf 1080980466318344259) (lf 15637815433) (lf 15637815433)) (node (lf 44535120437257) (lf 8265096203806836424750) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 7305550241306580729868) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 7674674293757002055728) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335443) (lf 3457357) (lf 8707908134668730171440) (lf 1335443)) (node (lf 59926403964965) (lf 810733698323546128) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 7896071253637961613364) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 7969669056758351577100) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 112155421147152) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 8855355995265201438784) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175161519) (lf 7969732108252646506510) (lf 16175161519) (lf 16175161519))) (node (node (lf 99516339626131) (lf 1134992876326379548) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 7822320292945868685340) (lf 4362543157) (lf 4362543157)) (node (lf 9002984002601856041108) (lf 792710508485935116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1024123) (lf 7674737328758622568468) (lf 1024123) (lf 1024123))) (node (node (lf 1351843) (lf 1080969471201902627) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 1008900880974069804) (lf 46734412161093) (lf 46734412161093)) (node (lf 14765670602) (lf 7969741112153366380552) (lf 14765670602) (lf 14765670602)) (node (lf 3195173) (lf 9002839860469435924516) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 9002947957855609290808) (lf 11074084997)) (node (lf 103915728511117) (lf 918828887084204048) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443753096) (lf 1135006070466002996) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241481) (lf 7305658327697637818380) (lf 15638241481) (lf 15638241481))) (node (node (lf 774704907278172292) (lf 109962102112272) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864357) (lf 1135024762163740688) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 9298239982621621616704) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 7305793436785970806798) (lf 16175177937) (lf 16175177937))) (node (node (lf 5838921751) (lf 1080958479508570156) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558540946620442) (lf 8855392004271011168284) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564384919) (lf 972878682836893752) (lf 14564384919) (lf 14564384919)) (node (lf 8389533793) (lf 7231862349700968775702) (lf 8389533793) (lf 8389533793))) (node (node (lf 125906229436549) (lf 1080973874818842696) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 8855247898978539700270) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832804045) (lf 9002839845076273135624) (lf 14832804045) (lf 14832804045)) (node (lf 3440943) (lf 8707836070477622345764) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 8707908145663846449220) (lf 2617434119)) (node (lf 11142112670088899674126) (lf 1135002771930857488) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 100344827939107644646129676) (lf 8855301946572114755638) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 8560117989505461846028) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175854093) (lf 131952334995472) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 6715398554930970476572) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 1080976068271784012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679221) (lf 9002686729286012026900) (lf 7852679221) (lf 7852679221))) (node (node (lf 5973155861) (lf 918833285130903604) (lf 5973155861) (lf 5973155861)) (node (lf 12953559221) (lf 9297942734051098345516) (lf 12953559221) (lf 12953559221)) (node (lf 5973385289) (lf 6493893499862860808200) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 8707745990788493377558) (lf 3514795) (lf 3514795))) (node (node (lf 11879637129) (lf 116553870327875) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453701) (lf 7527172397661583638574) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709823844560) (lf 8560262102494514708488) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522871) (lf 7674737338654227218470) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1140924421) (lf 3457393) (lf 9003056057440805912656) (lf 1140924421)) (node (lf 62126769446957) (lf 1080963973643681808) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132620) (lf 8265105215404137693238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 8560262104693537964044) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5570207763) (lf 918823944650850332) (lf 5570207763) (lf 5570207763)) (node (lf 12416639155) (lf 7379517370382741323804) (lf 12416639155) (lf 12416639155)) (node (lf 119311307530389) (lf 1080987063388209230) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041811574325428) (lf 7305703368091958116372) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10537312397) (lf 900825489529700416) (lf 10537312397) (lf 10537312397)) (node (lf 4362575921) (lf 864785691690139692) (lf 4362575921) (lf 4362575921)) (node (lf 761931) (lf 6493929528659879837704) (lf 761931) (lf 761931)) (node (lf 3490065) (lf 8560036937906308562980) (lf 3490065) (lf 3490065))) (node (node (lf 1044931881714614408) (lf 1135023667417153620) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333810761) (lf 8855401021365870575662) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990819) (lf 8707502790911056789516) (lf 1990819) (lf 1990819)) (node (lf 3227973) (lf 9002839867066505691184) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p34304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc3a982f1227e3dec3e591d4a27f067431981ce8ea7015c8e880830ed2215c3e587af0ed61fac406876711261d4c1c791e31e86474c7bd819d0c6647140e783cf039a3e240a0825504ae001489f8e9ca3c71da442b87cb0f5e47547bd819d0c6647140e68f8904ae46728f0c6d123bf1c347dd51dd89c214348edc3a71f45476644c91d790b617528e9c1a103ae07840f282551f12474c7cb51d5834207941858f9703ae078412a8f8923a71ac4143c381050d4746012802d00523ba47d1850d072a18748e5c427077d470e7da87191f2e470c0f28f7aa3873ed47d591c30e323e5c8e591cf83ea3e228e2c6c5238947363858fbaa39718cc0ce8057071e15641e7880b031a215c74e87af2393095c0e651c7871e067431981cf079e0bc42928706a38b18cc0ce838f0ed61da43f58857101a1ebc1e781cd0a4a095438385f70d4947060f291c0a387055c7a151c19f6a46fe0b08f96a37b05fc02180c6a2e706748b951bb800e005c313850b077d46e60ae8ee8a36f05fc00380130a1a04ba8d5d1ab047f1c247dd4235847e08d41a351b5860a14fc8d9c7090f4e3eea8d8d0d1100d46be7dd84ed1dd146b60aa8f42a357001c00991a98a1e0b7c09951a790ae1eba8d2c24108ee030a8d1c0731ef601d47d5863300da3a740018001230d140e0148ee9020600b47d18027004a05fc09785030a260eac06080950b3d46862fb86f6a33f0e3430984e7074d46760c68e9ca3371a8c300519980ee43aa8cbc6d10c4e18028cac6270a16449a84ec3952139464e029802d074a020c226814f01c603a47748e9d231e38ba8c8c043231f05fc8a5518d8e361c3c7cb82df1f75009e01580271c5d462e42b8768a31301ac1ec515580764552888c19b222146060ce9180a30f067412b81cd019e46163d68775910e1dd28c1c53d07b14606318805f039d0f4e1cb83d2a2ff01c41eb42ef837604ac175c2ef06820baa8bec53b07a5108e211917b8c3a190a37fc6ff184a0d6c5b046ff86a20d2c1a68b6a8df7040c096469b8dfe17c437d46978d3617bc34b5179897a16e42415177913a1ede44087b6a2eb1b8c3738cb2a2e71ea440281cd019a450a8b8c20904bd45be31581c0a2db0c2c18281fca2d7140c2cf5169812202fa8b3c6d10df1459636886270df1458e0a1810905da0cb28b0c65f096202ac73d47118e22397472f870f1cc5457e25384b7096233728aec0ab165d456e3f588748e23456c74187111cfd456e38d87131d0d456631786311fbd455e3228698a2ab024406151538da21bf28a8c0db041a0244128514f872a16dc2dc83c08fb322343ec514d8496094c10680c0a2970244060514983460834011512b80ae44aa8a3c2550d49451600a8600a28718cc8a0c38f079944fe04580daa27b0e3c03183ce9e1f0cb4787513b85520d1a89cc04b025d44de0d08600a26b04140965133a26629c43708a68a2671b8c3738ab8a263219c437512f91221f1a896d11d105d44ae1c783cd010620144488764a253082c1364839911a20e2893c395085201041df5125884e190a891c31b0646314a445c19b219606ca3adc75b111544861c683a4a23f00c401c8e0c87970e3c1e5511d912220120d7c19b035d446e0338088a2330e3430483f50749445e352911584160d1a889c6d30b3d444615e860b006a06c2887c6f30e65031e081812e818b031400480c6a21b16fc1d5847aa2171bbc3748600a2130d942dd87350c8a440a883c739169144162e28734a2071ccc39a86d10c421802098c131001604da880c04b07751d5600287550ea543fe325844aa1fb150c2cf43db80ea0f6a3c4c88d0f110f6e1cb854507b543ee30e83b88a23143c2b945018a0214442cf42b185620d1a87cc5bf08fd43de081814ca1eb134c2cf50f38c4611cc1e050f18c5601341de50ef90ae20023cfc8930f3d1e9e36887068eb31d643d350ed815202ac56d43d5872e0f52875c39707ad43a60db8022a1cf0d7c1c550e582e60662412c82511462162871c1270242008a870c5bf0a35437e1cb83daa1bb06840eb476f910e1dba86dc8a3104921ee443887aa1b31b4437b50d7a1ae345c3438bb2a1af1a0c3478bb08fab16e423d47618ec21f52453c887114d43562dd90d386d61cd2868c8930ff92106451884090571dfc42d475d8eba20aa3dac8990f6921264318848a19f1d6c42250cd851e0e2a865c80110ae1e92864c3612181431e3e8888d0f29424e3fe889310e121de2f6909310ed4316105868d0372092a44fd091113d21fe3ae887ea187068c0d28346a183082c12750a3a1462a6c13e8b8ea17f11242cf50bd86de1a3c39b509f86ea427a85dc0c90eba1df407a47938fde1dfe44c87928ebf1d7c3bf50b986ce082c14481b5216e11c412550b7836a0d9c12450b58ac213ca3e7c8990f9d42ce1cc839b0b3d42c615082c6a15f133c29850ad80ea0f5a855c65d046142a61058367068d429e0b685b502f142960888166a14709fc1418a3ca12f15ec84b47638ec6210429850a186ee0dd45e1509f85420bea84ec627077d426e3ce886791221ea23fbc7610fed1f163b087c48ea31d4443385ec8f8322043e047bb91461eea84cc4d30a39225e44c8896a12f15fc247509586ce092a849c89110cd42463af8798a11f05b4053817b211b03d4845c79311321de2844c44708f1) (ReplayFast.packedGroup 6 0x7e403c45e78bce449c7d140799f6e140c7d591731ef618cc6c8876700f2464c8e751a386ce0bb28c9c06d1d3a013c07187690f5222443b291a301051da60ce91c880f336447a181571f6a47440a78ee922e601e47d58f7b0c6606743b3804f000e004c0fa8f890ed2020c0748e2f232605fc8db812d025e3e8c193832b235e066489f81cd0ad215bc09f8277191d1da6319838f0ed61da43f58857101a1ebc1e7813f227d46f630e861b23d23e8a8b9c1e50ecf3eac3b38f9700ce3d0c90780691ef618cc0328e9d00ce3d0c7cb838f009e001c00980110866054477481f7237a45cc7c4889101be1fec71791e702fe3e8c09780c109c2179c22683a0a37b01a47bd8f9700ce3d0c1798a750642298c8d6c2a906191d9e7cb8fab1b22474c7cb804f000e46b4039806d1ef63a7431991d1071e056c774876701ba45cc7178891237a1fec8ee4767a3a20e3c0418767112614fc3fe91dd018e064c2b952158c32191435e8694a3bb179c8ee520186d60b928cec2f3227d140e7db85031b22148c90085031b223edc0fc8fab1f2e48547a181f71f12467404484330e323ed28cec03b1c5e037c8ce521580c20e3c0f38f7b0c660bcc89f87b10fd620341e785271f6a10cc909c089007a054477452018a0636447db92010a470e5c20f83d68a3f147c2cc8522a42300f4044520f82b23ed2906c361049148062818d911f6e07e4900520b844e3ee2904c395077d48067d58f9703ce3dec90084331f6a18cc031838f0636156489f87cb079d48067cb808906360c8c190803d240229d2903c5ef0d4948160469186a403298c54182a906be0b92897d12f0f5147f61a1826c8bcb00ec04445039f6e1794281460d85e6073a23bc395008e11da2f2c5e51f6a058430645e58bca18367cb860d239d17962f2815502b63d0c77485e7237a48022f3c50d0a1e179c7d151938c0647f2306c0e31d3a464c0748e2f01c63a742f286030c1a3e5c8fed1e71f46184c7dd86d1240a3ba40a791fca40b0b7c28786fc859f0b5c1678346a407038c8ce5183872e460a8d3c5d90a1215e28c1c41b23051f2e8d3880a88ef11dc1de460d82aa47f22f2c60d1f5617943e551d588ea470a2f2d1d50bc947b62a0859e8f973e240718e9d0c1a3eac3e591939f6a055c8fe460d8c1a464c7c481f51f2e474c3068f7b23263e240fa8f9702aa3d0c8f692019c5e063406e8e9ca3db47441c78055240244fc17882f323d948063d588930ffa05540ad8f431dd2040c021817f23ba04ba8c9cf7b00f609bc07180e903f63a7471791931f6a18cc1c78055033a47d412a81cd0f621fac40683cf0a4e47f60c68f42a32703a471780e31d3a02443198055033a47448f38fa3232646bc0e691f384aa036a8d7c0e91c5e0e3c3d587b111261fac3fe880d074a0e9c1e7844d0a4a463c3d391aea3d313b47dd5193871e01541788305227e3d0c3d587a9112622443fe87652326053c0218ee8a3cf0e5430e8427008e0ef41df91e588ea119c8f1c4fb0b3d46b68d68f96a31f010c071918f1d3918360f08f8901c603a474e860d1c5d47060bf804301811d4e1b287308c1b0684306826b03ad183604881d101b5140e7db85030ea5179e3098fba8a07178430685030f963ed42f391c11ef601548f291e6a383478c8ea8502a24b0c1c1a345e583ea3e5a281cfab0c1a17947da91c11ef644947d1839500ae180c8f4808302ae00940138f4308ee140c1de51e98bce17848f2c76910ae1ebc8f981cca3b71af48e6512580ae00b4309808323ca3eea2f2c0570c1a180c2f285e123a2020c3b587690fd6215c40687af079e14948ed8f7b238e1b447dd86131f461af489251dba3c647a48ef460d9f72183c7d1839523b63eac02b8fb90c1e3e8c3068fbb0bca17848fe8fb523fe479636891e4a3ff020c0b0815702ba00940138f971e863ba40bf82df0df547962f285e10ed61da43f58857101a1ebc1e791c70a4a149c8f28f7aa3fb015c8e884270a16020c3b587eb101a0f3c8fdc5250ae921a644988690bd947e60a78f42a3ef145c16f86fca3eb024406d519f82ae3ed23a9cfb7233e1d4a8f9c6bd04aa47328f8c6450d2947ae1c6802d074d473632286a48ea73edc8e68752850f1a9c14351cb872a472a8e2c6d1238947367d5861923d63e5c0f28f7b23e200940168029004e47447d18ee91f6a0e5423b83c10a2e47328f8c633033a015c8f881cd04aa020c3b587eb101a471c2fb86bd0d4947c602b838f0f621ea43f58891101a1d941e780830ab247447da51eb80ae1c647da91d101061dac3b487eb10ae20343d791eb1ef647848e351eb8e3247ac7da51efa3421a428f5d1eb02aa47b60ad8f431dd214fc87b51eb861646b28f4c6d102aa4796383830b1e851d4e7db8753233f1f2c7da91e51ef601548ea8f9723ce1d9c44987fd21d610447d1838d233d479e1cb808302ba009401680271dd23e8c208861d077e0ef41ec84d30a26470e233859ea33f00b41d3919f09d2470c7dd82df1dd147968ea91e383ca3e5a109c213068d476e20883d6a3ab1f2c8e9c1611f69470e01683a7233e13847dd861b22a51f2e1cb841b07ad1d4e7dc8fb71f56015c8e191d101061da442b87af0ea60bc489f8f7b0f960c0c7cb47cb9f6e1f2c8d651cb8096472a8e2c6fd09c2142c8ed47cb80ae4744041876910ae)) (q (ReplayFast.packedGroup 6 0xf6c0134253860a1e9a013c0271e860f3403485031f2e054477492110a063e5c7a181591f6a009c20e85e700c23eaa126c24d0686094a281c02703c60f367a18f7b0a06009c02f83cc8f6301ac044460782fe04b400c80be8bcf009c1e6c07900d90a1e03590ea80f310741cb853b231101b6036807910e908fe322869080f3467c7cb807900da3eac0138f43047e3ba40a98fb5108a3d0c11f8ee902a23e5c1438f8903e6009a143cf43047e3ba40a98fb5112605447cb8027050e078c7bd423f847e467c7c48e2f004d08fe0138fab00da0f341f683e3047e3ed21e6cf4300da36447bd82870c06181c30485e71f763e8c7da85170da2463437e42879f5601b4317838f050e1fac3d8913f027e0f326c8d19f1b223e5a717c1f31f2d11de31184768f331e6419f88630fd136460f18026900b040c4024893804e01b430386091f7646547d148758e2a3ed2422c3e3047f08fc7d148378fd61ec2402c30b0299200601e911a8ffb112423f45e7804e01b430186090bcd08fe8ca823e8f53019404444eb8012036a143c06d0c5e21d414344e5a26218e21e6c3cf1016215c43986b50c710e9e3228600874b00dc1c7887110de224c44887fd100a0e941d383cf079a13ac27285d10886165c4228530850f456c31c40279b2201b401383fd1f460e542028fb507e20a1c7d54765913220da289c7930705009e01385039c5e3ed21ecc38f23690776289916a804f009c29d81dd1e8642b43b24265871a0e9a0eec2651ef636443b28027029e3ba4036863107b2103c7d1838d0c1200b40ee863910de22443d4850283bb01b40ee880110ae1ebc281d18105e2140a0eec06d0e123eec16f81dc87b30e5c03691ab07b11d968cf8f96839f06740e7460d833a18c4306426580a6009a0eec06d238a18843548fb8804f1d9429f8f431b223eac02b826500da18bc1c787650a4a0f3c40588570f5e009c7c481dd1ef606740e782f1029e3ba41c4832d05be08fa8c1c36b068d077601381dd1f111d961328765215b0c14281476584ca3d0c6c8806d0c6a053c77490ad230610e2281d1b300d9099603686350402009c7c4850304ca075e03981a10616075a013cd91004e46bc29287651f56055c2a28f429c5f1c54036476580da10141c7862f00ae0f3c402889102c2055c0ae87651f2e3d0c77481030e1e3eec16f91ff01d238bc021817f025946be0368d91004e09bc31a91af237207fa8dec5b70bbd46e68dc81571e860c06039830121ed46d629383cea35f36448df8027804e3ed2428c597108b21144468850a34f18c43b4519f8e2e01b28c9c07121bd463e8ec8836a30708fc368862723ed456e35a806ca25f191c2cf402784de01b431a8205004e01e47a14137847a0d1a03cd1b500d9009e137806d0c6a07fc013853b00a701dc86f40279b22053c774805304de01b431a820503fe3eac1c7862f07e201e421c912f0a4a15b41e7880511221d94025850d0a72456c041802702fe04dc8b9c32b0331456e0748e2f23aa463a897c06d060646ca03ccfab215a469c29c90b30b3e01e401680271f461434233910080f301b4317838f07e242b429283cf100a22443b2880b10ae21cc04180e91c5e463c2348078a15b01b42ba850f047d0f5e3b5915b0c710efe8ad876a80f33ee430286ad0c7101b6036839700f20f741eb83bf1b2121b63d885ed0fd621b27dbc075230513fe27f859e87af01e41ee806d0f8e3d0c1eb919e8f8f0e5c85643d780da0e5c1438078877f01ac1eb428787ba45f2036cfb700da36440fc8f971f6e0a1c30d91de850f0a1c00a801700f20f747db864323c21a74300406d9f5601e41f28fa307de3ed41438017000e3edc30e83dd077e13ec1de85bf0fc23ba402786430d4e44bc8b981e51f123dec319814f1e8601b474e825701c61da43d488910f8e0a142cf846708ca482c7174879912621e2897c2871f5601e41f28fa307ba0fbc7da91bb1f761c347cb42879f5601e47db8287225e3ed41f781f91b2144be8b9912e8ee322443b8517383ea3eda897cfb703f236447c4917324063e246c891731f6e01e41ee83e51f4618740f28f7b0c66190c3538057225e011c717818d240a3a72897c633072a015c1de83bf0b7e13ec2cf846708ca38bc7dc8227031a3a7412b8769225e0a128b9cfb700f20f947d187e123f23ba2143cfab050e45ca8c3c3dd011145ce03c83dd1f6a0f847d183ef236e3642143cfab1f6e0a1c8b981f71b2145ce7d58f9700f23edc1f28fa30fc245ca893c50b0ae91f8630e87e0850f449c7bd863300c606741c7807907ba3edc7c491931b2246bc14385f30bea187430c8fa31f72473c74e8257239607343d588930ffa47248de8ee9020600f4011808b230d46f630e8fa30c0646f401b83a8a393115c8e44287a24e464c6c88f7b1f2e3e243198063033a01e41ee8fb7239e3a7412b81cd0f5222443e391cb050e190a8e7c18d235d472e06f91c98bca38ba8dbc041011146be7a18f97224e464c6c8807907ba484a8c9c07b03f545ce0ad8ee8a24f45cc8938fb4a2e701e47db83ef22e5449e03c8fb7224e18747d183e522e7079c6c851279f6e3e5c03c81e71b220f947d1815b1dd21f8628691ca8ecf228c3f0833e8a073d0c7cb81551b2101e67db850300f201ac6c880751e86005c8cf841b22f901e62818fb70ece) (q (ReplayFast.packedGroup 6 0x39c35b848500ba18bc8a08899223a21bc2f5c88d1eee10a42b285ea81ab0f7401386310e2a0354242887d1f0e3eb4451842910ce3e84437888c81ab009c1ee87150c6203543bacf871f163e5c214911d1dca3e12306c3dd083a104c30682f31d223a7c38782531d45183679c8f7d0e1e094c7c042f38c621c547c58fa511461adc7dc4103805e0f7401381f3020618347508f7f1f360bcc3ba8fae85e71214179477583e610747de81591f3518360f98775020600bc013860d03e61c5c7ba460d83e60f74318860d0e2e3e4c84f8f95218a3e5a306c1f307ba104c214860d1f2a3e64242888505e21c3c3d38f9e8c1b016430687af10163e5c38d8fac820707cc0818f3d9d421dd638b8e96820707cc01783dd004e040c7a38f391e7a18c484f8f411f2e44744378775217a3cfa3bac4290e363d12081c1f3005e021404383dd004e1dd41ed90ad02063ebc7bf8f9b090a0c6c4424103804e040c7bc8f77090a01743179141218b4474772c86f2179040e01387b10e2e3e547c984851f2e18244428807223a0bc4868886f029a223400c81030d563b947ce80370482448422680c2a17b1acc44650ad87b61dd40178085010e0f7401390bd1f5e3dfc242888505e242b40a650bd83e6021404383dd004e43147ca8f75090a18bc7cb8885223a0bc4437814d0032469485e8f9ca18b10a4862871b1ef943162148085010e0f7401387b10e363eb42428f97110a4474178886f029a00648d28fbf217b18143558638a15b0064084810b046a02fc0618187238542ae2dc84788eeb07cc01783dd004e42ac85687171f2a3dd43ba8e28a15b3ebc7bf8e330eeb016c04680e1090a3e5c3ba8808a15700bc84fc08521bd048e091810e8ee700cc3b9508f8c2609927dac13f079d3b9e3598638805f00bc0c748918082220e30e83bc8f6318c43198fae81ab039c06a47ad80821ec2179c2f311091dbe8d883ce8bc3167423d45178a2e427204ec44901390e8e3ab87ae81a7114c89040afa24217848a0402f80ce446c005814d05e2034c05783d5007a00ec0208025004e07dc0f381f9005e1dbc24288831bda3a647498e971d2a03b42298f890f56057c8688e9f0746138408c8571032628923b7ce9b1c5a3e1c7bc80e70f5900be05781e703ee446c033800b029a0bc406983d5007a00ec013802f110a1dbc749402f9d3638b4070802e81a7019c05783d5223600ec020800b004e0534178889100ce07dc0f380d3094212147168f791f0e1eb6046805b04ae1eb2448ce9b07be3a62069c0d301ce038471340d381a60f7c7c288911eed02be88d803b008200940058067004e05341788fb5211e02bc7508e9b1bda3a6431787730ff6434443388711f12223474986b703be3a52057d08f004e019c88d80410076002c0a682f11f6a00f40578485110a1dbe54a80e701c2389c0ef8e24815f00947d78e2d1f423b9c070808d08a61dcc3ff876f015e045c531832705520b947ca835f06462a0a847c06707a93eee849888c9f7344c44464fb587aa1d563aa8faf07ea3e823bac77501a13eae04a84671b213e8e4468609006e21c48688264913322647508e9b1d261adc4438e9c9133226425d882f10ce44747d18faf1d3a3dfa7d1c8a31ef201b4454c62f2281228e02d91a6913321f435b8f7f112318cc06a488d8c1218e2443d12d0975035602d8257039a461406a48859d3a1f2e3e58f88906f186432147ad819e46140e440d39d3638b40468f791f0e095c02d802f01a6040c3ba814d0f5a0bc40e4477388a644623aac3e907be3e9a2f5c06d1d3e3e2c7be863304ae20dc74e40fb8c460ef2017cf871d363de47738e2d033a095c02d802f011a034c3b987750f5a07240e682f10bd6053407d8754910701b47718e8b1dc222067cb863304ae20de4068837039921f67c386b71f5d21ae03191c690c7040c8b1486186b2423a303c0430c0d215e1ad90aa900b01cc4024855872a465a429c063233905e60b681788e531c7c39441ad833606b20d9c19b036506c60cd81b082f705b40bd417d82da05f20bac16d02e905de0b6817687430e341d043a3871a0e8a1d4c38d0751213e188909e839306740e443cf871e0f3a0e6c19d0399072e0ce81ca8ff30a2486247df8ff21f7a3cdc7f90f351e3e3fc878e8f031fe43c0483d90c62182410c86310791fae43188208f1b218c3c6476b8fd61daa3abc8570ead202e42b880a903f220440f4815910220523bec8810ef91fa644687e89027223440947d1911a1f423f1c8990fc51d3e44c874e9037226440d47e591461f92080c8a30201023e451808e8faf228c3eb484d90fa22a2419c8871065001644880048d9f221436747e991061b3a2f6c86b0bd9165e42a85968fcf214c2cb47e5909a165a3f1c84f0b2d0cfe3f4833e8f071f9419f476d8fce0cfa3a7c7e3067d04063c18100811f1db404740058e9e00123abc75700093e5e3198063090a45027c4c063227d3dee1cb91889e870e5c8bf4ee9833e45ba74ec063228538be01a911e9b230e6487f4893872a440243ac39521e521161ca90fa842b068c10a444b8732112a0e0c19f03810eee1ca83ba87830e541e042b5834a0ad226fc39b09bd0ef61ca83bc87730e541dc45e780ee4372281c39521e10f362e290bc80db01740318e92804f0f347d5806d00ba3a740c68026879b) (ReplayFast.packedGroup 6 0x496630286389f2b1fbc1c147c99f2a0a163e48284a497188c02084252495494e5498a25015a28f2527c42124a509d6527922f147609d4547522f84e209e45244a4f946a297413f8a4e8093012491752578e02180292ac0ad1469487e311921ea4a7142c1dc4f4780ae3d1a928c2711479487e236921ea49f015c1e7524d8bba15e2925c46d077949260538a56a48f28f456780a917151ab636184c687af015c356860507e218bc1eb47c98f3e1f22922c64108711046209841103fd490e04281d50405443e2e0836b221d4906056817aa47f19cc33f8600a47b12642d280ad02f64404916523b8c46188428c52398fb21fc291bc64b0b3d48d62d49182a46705140a48022a463134c2b5851aa45f0b8c905522d8b4a4722915c67d0ce21802914c6eb0de21802913c75d108d4896341848090cb16a491142338f022192117c233066608ba911c359014e05ea910d0531bb20f94832521f8d7e47c290ec3df07ee36d290dc22305954866323844aa42f0dc43995213899e153c279520f9eea167a44ec5b1113a47428e7c5c9239d480e1a682712405482e31481c0a40b163422784f0a407082411851ff86d647e63288734a3ef133c3f251f3863e0c646055125a24a08028f4c5bb0e69479e1b28734a3c31f4416247c584be1f142474fb98c423ee434a51df8dae137a8eec2190585227e8e8889f02f947663dd825e90430b1c3e687d30ece20842c884f2a3a7082413a8230a3a319942d88728a39f0dc439a51cb866a0b1a8e4c44308b917b63ab85eca38f1c0c8e2c6810cea18028dfc5bb06de1cd433c9102a34b0dbc8d251b9836a0b928dac623241146ce31a871ca3630b1c8d7c761107d46ae0ea830ca34f16ec39951a58b7646128cfd0db091d46763cd883ea32f06d4173518d89a6151a8c4c443091d46163428734a307045c0bc517f85da0d14125516f8cca2d328b5c5031cd9458e27e859ea2b704fc17d514385761d9a89fc2a10ecd44c6880845aa25b0d4c2d580ad225704740be511fa20205f23e2c7c51059058e87b8162a203207c3cb50ff8896167a44ec89d21f7207c22e50f78efe1e1a369c69b0c52070437c80490da6146a879c1d104d943c603a83d4a18b185c69541898c3618748304135808604d40c4859e9f8701bc7e150bd8c660732856c6fd0dee0aa48c1509f9e8a0d1a087c06f021d423e09f8f889f8709ac06d476d84be1f043b64fbb89da423a3f3c75d0fcd3ee62fb86fc9e7b12148954475808e11d41de462b8c563cf2211c6c308453e7e1a38f9b8daa0ad27ccc8430a593e5e02383ba9f2b182c6954f938c5601341e04f75812a36427a3c62f07e200ac30583d69e8b193410a4f3f8bee17bc37e4f3d809a48221ebc3d701053bb6004844a9dcb14dc2cf4ea388c2167a750c50d1125145e02585169d3716ac267845d103e1f9a74bc2bf1d2d3a6630b91209d2f18540d840d38c2e034a749c4171e853a462e9819889d713ac0444d2da242424c31c4d2b806208840d74899806e0af40d8487d8f3e21c431c486b8072185c41782bd1063200c3ac81b0905f13a4132480987ba17aa38dc03f0111192601f824c8bd7185c0d790cb04c9148e03585228a131e7c0d844ff889a131a26ec0190265120e13391f488fb11f42cd8482828318cc031819d071e219c88e84b91f120f3c0458141000912e6319806310ce0f668f981cc821f09ac86e40d19f761dca057c4dd0db2043a036c50909fd00ce03083d88007000c03681e703c63cf2001c06d03ce000a017c79b02f5000e03681e30e360174013848500da00bc1ee8d2d0bd610a44048f9b1f4e3e34073886b006638cc00184511f860c6c191832114f22a1c53381d105520d7c1a3823d0c9221f2001c02707ba121402e84b9015e20bc001877101a100ce0198453015f12e4418882f21a24474057486b804e34b401783dd0e3617ac21488090d723e32404c05d090a18bc8a0911d10de202444687171f25202635b8d2a8bd717ac7cd8fbd00da05647a3815f100a3bb22f5c7150bd51c6e03681e3005e1c6c20e8549113221aa38dc06d03c601b4034880921be1c6a745c7030c0134b60ef806c9a573e3438b8f8291331c5c7ca48818c9a21f6049821490d721ac7d784331f5921ae20e841f1f7920ce3848e3690133eb43bac06b21bd1c6e7d7871b1f29183622891188bd73ef438b8f98874b16e42ef42f38b761cba081c7e50f2101b601783dd00da10cc20f81f703f2040c7ba87191ef9040e0818e970e323a7a081c02700b6040c7d688811f15040e013810305e61c647ca41038e323e0a036c02f004e040c03683a4897716dc28d43a587ba3a847bf8f8d05e6427c7d742f380b6220206ac5b70b3d01b6081802f07ba009c0368e931d2a18c435b80d51d361c5474f84291d3222344378867223a21ac36887091d45035620e87151d3d01b6013802f020601b41ee805901aa0bcc7b98f7901ce1adc242862f2282202488e883310de17ac25d42f3805e0f7401386310e2a0bcc45186b70f5e219c405886f1f2e22347d684291f410bce31883dd0ee903561ee841d08260bcc38a8f7c80db040c0fe802f010a0f74013860d01aa34b46958e911d263a5474d86310d6e01b438a8e9f08523a64304888d10de219c7c482f121ee0e9474540d5804e00bc08181fd0c1a0f7406a8f731ef2)))) (q (q (ReplayFast.packedGroup 6 0x1ec04081ff0c82335a95ccc0506ce05ac08892bb19e24ae46805357a16e0d141725349817a4d2295fc5c3257d4d560669353894203da99ec73d26794d4618b8c84a69f0d14176534d86d64cea337c09f02e919ae28981748bc719bc2f1866aa69701ec1025337a66e08aa9a4c1b5052e0932431c6a310c547c6175862523e14c3e3dd930ea68f129c6805345893a33fa675c4b119d54d0e34291cea68342cc881533f83760b9299ec7471a2d4cee3419104a4eb2ecc987927525194ce61a7927aa61f30145d98d0104124aba980c3c50aaa402a97dc5990b3a120297cc1a705d54bc622b9024a5df083c1a352bb817a4bea953cb5b25522b9a921c29f0ecd34ee0668ca69a5f03649804b158e7a0b3495d9243162a1a845c28bd90fd6327425f82a9194e033434e819906d2171c1a392ef0cfe4be258ac73d25760b3492186a1170a2f643f58c9d097e31741bc820904e60d6c38f8ca7019a4cd458a83690b8e34ec34e825f0f7a0c6c6978ea90e9e1b0414f92f09a77317418d8b8517b23174653818d04e603341bc820906b61c7c986825f0f7a4a9c69d8f4d1f8e0bd43a752a78d3a19045ec8ca7019a2e143f58c9d097e1b0497c81bd254e189c100847d010a47d2921d30f05520d9c1a3899d0332190414b81b5248608141728087023d4c3e3508641052e4c3a99bc1a705c94cd6066933386f24c66104827326314cc603780daa407480c997c7b70f2d4cb6064818ea6572c1493d8c6ca6532b9c93d8beca2a345340039150a64f02dc0115325875648c2991c6650156394a990cffd0e4e3ffa907c14d031d061e0c380bd241d4c7e2e5859ea63b036c0c7531b84124c668ec92a8a62f1bdc1755315903e4ad2989c3ab08f94ade2d88665256d4c46322824aa61f06d40fe8205010a4372986c10f21ba01cc0c7530b819a33fa984c13f02cd4c1e1038346a60b0eb43ba5303868a0d0c173530181ae008a97fc939127a18023c6c78d0fe9281e5038a0b0c014bf62d885b5165d4b3e155802290c70d9c85490c3055a1802166d2bb259e218c39e86a117b22e1465380cd0d3a1fac64e84bf133a4be433f863b075a1b3423e888103d20b3416c92a6a5f32e145ec8273041226644ce92f91d162c5462e92a906f247668ec87908fd709cc104835b0b62199405592a30f721fac95a8ca6a5f7171c0c552f986d2171c86190b30c020ab436b92f7868e4bcc2cf52f58eea001c02090df08794bce223844904290b3686182cd068d4bc61a392ef9102085404d847e859b0b4416682ad254e1802976c27704fa2d6a975cc75019a2f2a971c37725c54b9e35092ce90c7218c14b873d13322674973818f05b7066416d92c1041a0c140da824d238202dc8bf92330f4d4b9e97392e98c821b32973c6a12582083406d806f00ca1b0c972c1b503fd218e3608862a5c70dd45e552d7a28a180400e80da90c71a8435f86bd06ce430c96b818f060a0f6c0eb81b503fe021497184350a7e1e9c431814ca5c70c1433a839510aa4714431870102994b5e35086bd0d024b5c08781b503fe021406d8097012242da970c2ad068d4b7e1ca839708694b7659e927b19c94b6e2f88706a5b30d1c861820f0c014b061b392c0a5af0d9c1548703068e0834107914501b54b5622180cd093a174424752d380ca4542968c01902994b3e39e92c8a59b426c0d852cb8dae1802964c73919751dd621f877508694b1e1d58478a58b426c0d652c3812e0852960c24b059a0d1a95fc12903154af6332849d20290b6e1b385c7017a062c16d824ca577313c39e8c20a573033424e80f6a56f02ac95ac49d23914a8e33292a2a567426c0e752b198764abe066825ea2ff0d9c0da829722fd4ab62ce8478a55706f410252a98b6a488a953c3ad0c594a961d5851e85a70b4c12852a3815608c2950c49500f603e294fc7eb0f714a7612f92758f761fb2416c781105949be34f86008da73ba4369525987c649d291ec63124b148162bf9204a45f0d6491e522d8c2a49ba912c277245d465e24c922ca3071714912482f86aa460a069c367232d00c601880d28bd700e42f54769806e20ba390c05b0ed104060b781008d9f1c8436747e98e421fa2047c171011d4a6e1ac9240a5070d749414e9980723a6285ec0632179062630c81889f7700dc7dd51d186b647428bec39722f9091e3128246a3d30d948f452178b92485a448c42b112101de03b83d49dd3013477452418b66490294cc5b30a26490294bc1d500ca07fa94ac12703154a4e2d6811906ba05e2948c1d106194a3e2dc84c10bbd4a361a6827d07054a2e2d79222a4f716cc93d528985022182943c4430b56165a942c345068206d412552838b6a05ea940c4b101e949fe03790dca4fb1a3c882527b815205ea93cc73b192949de172811f823e4522123c045048e0702239c46508e6167a93ac62f005a18242b085590ede09923a8c7210e461d42939c0390c2e0992938c5670aca156466851ef8c4247ba937c2c1036149b600390ea89cb13940e6526b8c2e00e47dd82c11061451e319806310ce451c0e652698072185c0d752678d0e03028a2c0172289226630b8898a4cb046c08c8a1e9f6b219c88e8fb51f11498e01e812ea4c30f74041525f946e02b45324a4f8c4e293a92ec50b0df9496e01d80be8ee300ec06040d187ea0342067c771019d) (ReplayFast.packedGroup 6 0x4a0293ac6dd0222484a0c1cbb304e6301203ec07d06d2060c67fc5c9239e430c19cc6452681060e19c933d25f20ce408f924300fa060c39e92e326a249d20c1c69d06d2430c15487050e060d1c4408215257e006400e809b09be18042cf818305d30b9431482e886734be419c8b15a59232f219cd2f9197a047c5c2835b17b2082438f924300fa0da415b8b151a761fac6488c9d0b8e4d8c65393550eee1de43dd87b504be097419c8379038633fc62e91ad25da4bdc38281430e064afc26f52ed86d2027c0bf9336a4874bb49218bd8a5f3064403e51f1894e2e7a8b0d2f3068d17b6104917680fb066408f85ed06d601f488787310e6617148b091f1242a191434a81bd05ce0aa4155930d24c60802921c27704e62e128b0c5ed06d601f439886c1071542b699782308bdb06642f68b4b273e441a6a1c37b033134fe18b83828bdb06640b6807d023e0d7c856939f272617b45d9938d06b2082497c9161053e0ab415487bb190a0de418d87671a861c2c69f825f0e0e14fc99645ed823e42b49cf939306be01f42f680a70412490c15492f88bdb4e7c08f91d0838b071c0e285eca61709cc1bc930ea2c30d643c887b302ea458411552f986b20b9c17481a702224be243bc1c710ed490e10480a706b2047c9c9816d0e3e4aa43c887970f6e08ac42b81a719060b9c1bc9242a5f34e440ba516182224be2856d39f05a933fe14f82a90ece0de462e46eb86f21d9a32cc5d121b62104298c48f0b1a14c216ad36f180901f60cc811f06be196437586f1218601f448a8ad9074e48a4882869d018a2cbc2649161169101f632c835f071609bc86186f10dd61bcc36e811f056e4c2c9cf82d504124e5c3dd8cff019a1a9412f825d0c9a0de40ce90ad12ee320c03e8c7899ff029c1af90c30de21bac3799347074e33fc88280c50992457c66e865f1cf54d1e00e800f14164b9c85989f5017e1714395811913a6197c70b42d586be430c37886eb0de624f45d292ff17620e9c08c864d173e44141a384a7018a13245cc82d501523842985c6f10dd61bcc1af811f12a62d6c5fb83a72452029c2d7928b17e6441434e879717da300c40f865f25694a9e18d8b048cb34e7c32c9097a20e2d2a32cc11f254e4e7c9c993a1014e4c2c68b8333268e436c68084a7212e4a22268c5bf08f101f605383590b5e046494585610f2e1e543be87b7107203c4118822b09e600ac03e865903621634268879d011e00129d1c4b501f14db63ca878902c94c2e953939f2742029c1ac8209023e4e4c1af92a90f221e5c3dd87b70da2215c11581a726164db412f825d00f60de40e182011906186c1548a070c9a0d1a9d0c11f1766474639c8bb0a2ef0d6c8e8917725454e7e14d90e6a73b052c0c7539b819a2e7a953c35f0dba047c9ca92a6a72f1ecc3c88359014e4e5c118865122094e6624e8860a72f0d6494592dca72b0a6c1c553478eee4d1c07a539384f609cc5d85391a65e08aa953cc0515ce2d6c60192a70b6a0d7432e92778f3649da9c7c0a726d94e365d980a716954e260758d60a70704e40b3411f823e4e0c2e48367271219e49c5d0c326814e2608f91cf27054e1e24e9385819a03d29c1d36503314e06105828904954dfe84580f8a1ef43dc0b553798b5e4de29bec0c901e94dee2d7834f26f304640bc537780ca01a4136537581ba36929b2c36726bf0a540ea535d8b5e05ac87b8176a6af0464909532785160e2a973c00f004204ba95dc3670de21a2c39851ef815205da8a2c35d24f50b6e1ae90a6823f0b6c08f92e726bd3d4e1f18dcc85b7047c145836703ab0cac1c5411f83aa047c193930c825302042b38168823f04a47a9936526be06d408f819926e607fc39c8cbb0d3a18f435e9145049a1b5c0c3411f82523d4c0ea81b5133226749b2935f06ce0adc0cc9327059a0d1c106811f03fe1ce465d931d0d7a0b6a08fc3670112047c01d92bb05da4afc12686d1238a47ba08fc03d023d4c9e1a282ab264d3d4e19581d482c716d41ae816d06f21c7c0bc81630f221eec3b382f504c53d467a987271ea149de45087289b6336c43938daea4cf499c12441d5a6ca04a41b3935d133a26649ab81b526ea0aa40ea82e50332049493b5375a61a4d5e9ae9365036a07ec9ab8129133226740cc927726e70194033818ea4ef06d41b39276a6bb4d941b3838aa4ef4d7485b834524ed37c60668b369abf357c6f880eb1d5d353e6af8d4f01c236aa9abc1b506ce00f401d9356a6e31df43c5536b8b6a4a4c08c936aa6df1ce4601536da506422c078536ba33a484a9b4c75f0f85058e1ae8163214d4d9e3eb8790a6cb04a414a829719761ce49af535d816e4d729b1c08119214d86033814ca6bf04a465e832b025232f41b3829507154d761b3817f01624b3c1725327a16e02c4993535b9c9e36b406e8eb0a57308140fe806921b946ae01e82ea82530dec094933ca15f051c8d541298d4204a2288c0b7049110462a790ae8667033468041298e7a301413b8367064606d414b812905520c9c38282e705ca344c28885591ff104a639e8323180a0ddc13b819908220e0c19992b90f7e1f0c3c4875f02514ae660292af1a0110463f987f10efa1e24094c297036a284c5078367261a4d6495c85490ab2159c2b08d1319ae34342e18129257e134c91880b1016e10449198546a6b3)) (q (ReplayFast.packedGroup 6 0x9cc3d9c0cd27311aee03e836521861a749a085c10d762b9c59e829b04e604c408d8e088d770d4c1b290c3059a1a749a085c1272a0c3c2d092230f221e5c3ca87bb103e1f4435d8bed17e62fdc19492b5023a1b9c9e746bb86ca01f49ca8273041237c2117c18306ca430c166811f00fa243c1a9822f061e1ecc5738c0326522fb419482810f2e1e5432f84b1179621fc3e8811705421aec38482c68f6701f40c1836521860b3408f890f045e0c3c1a98273041244945a48d5f0652474c58287b305420de43dd87d724360bea892c20904e601f41b2811f121e03146f8c38923f1243e57b8c4d177a243c619835910af474c9979240845f060c1b2838b04de430c166811f00fa0d4c6f88ae718064ca45f688570f2e197c2588bcb0efa1edc43f822f267a08c435d81a700f6081c31a91249be30d4c0c18365071609bc86182cd023e08248ee8b49165e357c11887b90ebe37c496451dd84120d941c5826f21860b34062811f00fa0d4c08b832102ea477470552a189624e6c07a51f9822e0d640ba8e0923bb1e5c09887b70b8247e411851778fa21e0a6afc6510cbe4414597485785420d94189811702ea1e543e882c70dba1ccc2e28856921f194432f91051865215e06285c10262382a15cc2b904550e8e03183a321791abe97687948cab16440c74183830606622c8c26705390b5626b84d5056906ae1ba928c835309a46af418383524e345a58183190a06ac16a45838fa247720d5c07d189e0d5408b81750f2206ac5d9825526150b560c18c8516964e345d9807d189e0d541508117062a05d43ca87d1058e1e243cb877d1a2e0a043858167027234040c784a726f9060e03e8b4b271a0b5414d8329189e160c0c1811706424eea16ac32916964e3468b8583180a2ecc140807d189e0d5408b832102ea1e5c3ca877d0f6e1e248e986af01ea1c14064818f1a2604e42ac816683571a8460241a9835201f416a8af70dc6244448a890f0356160c5738273041245dc597910705360c847ff87050d3a2d0c3818e8b0ab248fc31e86291ff21b34102842f0aed0b5648792a90f2a1f4405381ab00fa160c16a829b0caa2ef43718321022e16449dd4655a5521e5c3db877d014e0d6c03e82730caa190431e8857185202049aa8c3a90af082495487970f6e0d6c053827304621944115807d0e061be499082bf057a39543038f0885ab4aa43ca87d10f121e5c3db87910f76029c1ad82d504e6082442b93cd0dc61c146888321022e15641638167066a486e09c932d04bd195613982090456195411851d18a92059a487c1ab15b2474403e8b670dc60d5449c893d05364ed419081170f2a1e243e882cb034e1c1434e8bab1d16156431e934b02d5160e147838b06820d0c948818d21e506a690d858300fa4cd42c181a9160a0c849e841a98b064a84573890f12264a9c0d452a1862a4f422c1c583243701f45b38b75062a4f2244bc07b01e51fa69088e0e8cab19440d386cd2542081210cc219067d16461ad921b24ed160e2c186a12799160e19093c6835701f419493cb266a4f2c187832927924f44573890f12262c140d4c6e3166e09cc0668379054208241ad871f04be1ef43df87cf112e1d3c3ec82c50b22160c0b7817105f206a40d587e90e5219540e253d1a7924aa43ca87d10f221eec053835b0dc649dc08b93cf858e0b2c19e83350542088c5e592eb04bd4f3603e8260a7970c3c19493c7279301f456c8b7516ce0d549da811705421b8c9d353c780fa1a84130910725521e543e8835b022e1b8c16387390542320a9e2c1c303fd4f0e15086e32783045c16342618e72313212ec261066e09729dfc61f04994ef608b8174a62712fc98953bb9c8e4ee63038efa8c5b0ed43165239a472213a9dbc1a704994ed62da882ea47348e41c153b386aa16bc08e8178a763069c328824aa75f1e543e882c2a75b004c096429385260e2a99acc4f15ee30445de8b67266a30ea9d5c61b0df14ea604f847ca74f431c16353a580264c7293bc5b506ba49dc94153a180360034060539f808a010c17251f1a3e22ec29bace5b1b6e037475b4cbb9c8e4dd4754407d997601f41b58cfe80fb0664195807ca2bf13248af80c5023e39329cbce5d0e2a397a9c8c007025d01f603e8cbb06d643329b7cecd1cee03746eb5345899239348afd15f268a33ba9b4c011000e030a9b1c01d001e02fa99bc3dd1d31332e2b3856119951e4e3c9928c99774cdc65d533d896202ac07c5337a66e0a3c03e5337a66e32ee03e933d197632f299bc32b266d4d462fb8706a68f0eac870533780fa439c99b933d19794cde03e9337267b1a8499e5337a1ce32ec03e41bf837e0baa987cffd1f0608a47234cbb8e721a8465d52f9828e050c0115173808601141754b15a67a2c527a2c5bf21e9047e08f8ad901522e626afc0971e8901f603e836b19fe45ca6a7cd4f1abe03740728e4c9a0b1584682515d8b920ce48e742cd8b8a441433b9340823f029c8ae407d80fa0c9c8b98191059a047a69dc1392659047e03e811f24862ecc65e834d061e4b8c1c1930f0fd90b3639e91730322047c921807d056e0b3497c933704123174648936306f234ea99fd373011134ee69d8ca704be4da49aa5337823e1cf45c252f98e7a2f628b9d17300f94bde26d859e824b0da4092933ea5db1e240b352c98156) (q (ReplayFast.packedGroup 6 0x345c19986d51a02081c89a833f058e069c36f86e526b2058c04f80a9049a435c678416385420de408b835502da4c1c3c887970f2a1eec86d87d70ece1df43c4826305f6164c2c4872301e605ac0e3849310d212844038032811f04041b090c3261a0a540b6807d0e3e0d742da818312ce25ac5de8c1104f60de4626838b0daa1a7461d8207019a058c336932f18664ca4221849d0f221e5c04787bb0ece1df440f8263054e0a9407992b500fe194c33081c48cdb30ec4b68687049a06e40f781ed0c021b3438084bf188e0f4c2bb8c2924e20f140408dce82c70334103831b06f20d7438f816d00fa027c11c93290f221e5c3ca87bb0ece1df43c4826305ea0b540b180f302d2044408c849d1882478461942d580f602040ff86411851060e2da939506c20a5419085b506ba0b5433681830f2a1e6c3e888a10dc634e469ec729034e1944126466d86420d7438f816d0cda081c69e86e30d0e09340d38d390f9a1f4c84892ed1dbf0de489f4d39822e0b2a16ac10104f60d84861930d052a01f404f93070f2a1f449a2869d05aa1b54106823901821dc400788778016001c0ff931d0c7a495c0a646d58d3a0d848618295068e4d2c990868127310b561b08295020209ec04f93070f2a1f449a2869d0eb61e44190835d0e3e430c986816d00fa02ec05a86872696081c11c86e326aa1d9c15092eb022e0414130869b0b7e08f2130ce8f031a4b4c76f81ff1afa055c8d9423d8f4e1b4442a86f9246218f499f81fe820b04b437d93a4820301f40808105177a4cbc61993290f2e1df49c38c3a820b04040c187970efa04146028cf101524e1c680410586c20a5408081830f3622843ca87d106420d542da9393020a19b410386e30e5219449db930a820b04040c187950fa24e4c3c887bb21224e3404f8361052a01f4371887724ee194411e410186c20a5403e8101189e2ef4608835d020a0984103820f0daa4a4c8538c4102220b5414a83610e721c24393838b189a1a1c12681ef203d0b561bc8d3905aa22528f0c5bf0ab2159c6239325185134e62df85b506ba0d8414a896d21861ca439c86510716313412681ef0d9a06e430084bf0e021b5c36885770a391b561bc807d0f220b563dd92b084c3313c127868704c1041603e8c1106f2313c04f93290f221eec08282072561041604f835d0e3e0d841a3829f0daa1b743708c410b7e0b542cf84670a42044408246d586c20a5493b86510e72313411ec69d269504069868361052a085c03e8355064208f48f08a0d14223014642811706f20a8436a8207067e069c12690d7226a0b1c36f86e502021e44417857f0af6340406684a70f89163e2ac930882030de40b687670b1e1c8c68f8d39014202940e2813b020144d61aa816d0f9a1f4c3b390910b0220ba19fc11706aa05b419f82c30b0245da36acc8505420c841278249068e1a340d381b7067e16842d78d0d0daa0b5423991350a411b5636a86f8a7331b641d351e18b6a47849cad39326fb431c41751e18e3e0d84190866d040e1b8c1aa816d1a7a1a1c12681a726164bb41bc82a123c14c2e1aa87910f2a1eec3e89355058a4df412f4d3d90ee1ce498548778f2a1f4439c93448cdb16d41248347034e0a7c19fc355022e4ebc417423d86420d54226930d02da0d8410b807d013e4c1c3c887950f3642443dd87d111424e545068a11180a321408b837905420b0c16381a70c2a1b9c36f8d0d2732081c11e833f0e4634e469e88770cd94e662df8347049611a416a859ea72b4e4c9ca938d840e4e329cac5b506420d541b08347053e1b8c39493b105894e4e190835527862f2a9c6c71f06420d540b686e326aa097c19f937d85424baa9aac355066a4f029a5d0c3068e092c99086d9037218029a2c32106aa4f0c641533d808604b299ac0bb04911b6e36d84db05694cbe57b80a918654ca657b9283189d0ace1598346a64317f401082b4a62b006400580c083070d5493d818319e14c2e1aa81831a2d4c1e1aa93bca5db0d540c18c84a5bb0d841448c02a50309ec94052c986aa4ecc96e52a782362cf2950c36f24f947c60cf81a103f9440e221849d091d342e08e93a6976306dc05d824c859b047c14a822f86c2300a082c16d013e010c0ba812d0f22041498387668307045c853411f9a16060c117807d023e1a845d887471709047e49c893d16ce2b641b286a10d46440c16691f10b82047c06284c9022e04c470852418d061cba90dc36518050e8e1c783a2a3f3197c98a8796a3c347843c151dd8efe05d28e9c01b001a02fa8afc4bf25d1342e0cc822f03060d94685828f0d422d24140915f12220b32685c22f0d42342a892c5b32569342e1ac818306ca01f485a912504de0a04601838b189a33bc641830f24820a843ca81170fa20b1c36e86e70e6617046855125830608bc85a80c5014e0a3c9a250b586ca37c686182cc9abf0d943994c0386520e2a5f9c11d174b1b9c163490f80121bea43fc4cf09e11aee00380da845f06640c1807d06ca430c166822f15b22d9c5ad8b9906aa49ec2d987910f2a436c41c86bb0d3a2e7c9a080cd093a110c2e0848f174a161408e86e721691aee1178ad900fa2d9c1aa818306ca430c1668b9924f61e5c3be8b5b023e2ec49c992a0845f060c1b290c3059a031408f807d045e1a749a085a10d762bdc5de8c331876) (ReplayFast.packedGroup 6 0x139c82a53e78b7e1462445c88b07514f963939044a723004c9c850cb80723a5c86583a8a7c74174393905aa7c337843938de2a7bf05dc41585d4a31f168c2e6918f24254f7674085dd1cf54f6e2de818aa13316dc2b49098a25f48ec8978690a7b30d9499d53af8b524ebc9dbc74514614ebe2d493b7275e1a0c2d091e70e92288a9d8c35502f145761b8915ca3df16cc8f7525980ae496297ec34f27614a662d392fca45b00d4916523586aa48d2067c02b004d016602c80cea1e30d6494c453d8a7a43c29ebcdc507ea377a9eac35902f54ec61ac93b0a7a7189c1e053d19a9e038c06f80e71aad352607780ed1a914f3e0088007017d4f3602383bca7974f2c808535ba6b64f1e9e38d6501d237ea93ed27d279603bc6b253cba4fa3b329e4d38d272737149c98ddea6534ca429053c781be038c6ac53c38b3a166c28e53c18032002c06153bd820e04ba9cac19f27294eee21c8395075a18029dbc5a70b5228ca9d8c35d17114afe1b492be8247135c09153af8b52169451353a587fa41429cdc5a910c14e661a7817aa71b4e3482c83e520d54e560d1824aa7270f8c6e7538d87e20ff4824535984ee2d4a9aad355159a09dc563535584fa09cc570534b8446088473d51a18a060ee4449862705d51a6631091a10d314d1630e9208a683169c2d18cb2a66b35446d280ed1b6d4cbe2e38478a657067c0d08200a60f067c98353298a060baa491c3bd001a18022b1c563116609c4457456384fa09dc49142ab8ac6323a091c2ab02454c862fa85fb0d314c2e02083bca2c7169c2d485a51665141e2839162a5b30d9c96c53098b4e16a42d18b40a5e34bc481e5307834207ea976d06320ee0fc46eb52eb8c460ee296ec34f069a0d4456e52d7a5b64362969c6270ded4b461a2834305d94b3e31880d0995b15442ad8caca597294c1388a3ea59302a456652b184e62f5a953c5a70b4a328294ac36921864b3c1a352818ab62aca93ec0e301ce375a92bce4f04523e2a91ccf4f1b5a053c78151e18b9a14b28d9c31b14e544fe75c8db901ba397289ac01125a12276332835b113944ae2fe8706a20f17f42f986fc90af02b432f88569a3334640c750d78b82442c39942fb82ce1e143c387d70efe0bec1989378a14f1b9c11c42fd868e0bf4136509f86c6300a84bc5c92681407e18d81689a7b432c44c46df8c521be2080c6df0202313a36fc6e30dbd34e669c870d0e323b5a69cceb90e163af269bc32906560ad2698c6250381346643b83469a2f0064157909e811f023c5fb8191162914460db851099ff08243b64bf786e233fa442c3dd11092d2605d886c821b04344364a0d860a0cb243bc30910ed282e6ab8e7702ba3842131c37504c5259e01d914a8d77002435d4911a5de1a9244ad0b32596167a444cf8b0e2a3e3243bc10910db1b6415a47bd86aa16bc895474f8b860db405b92948e4702a49bf927a8dcb045c95346df8dc2310236ac34b058d19e60ce886d039519b69b485e48cc312ac07c46538236484a26ec56702d50e9e10483530e9d0aee00484dc845b1ed43a782bb04590cce0db933485ab0dbc1a342cd83720932152c4470d49098e188923884c306e40fe423d84921914312869084730d5468593b2838f0264225411fa186071c39a40bb8032004c06d408f8332047c047836104160d1c861828b00fa4b74990820b0d461b6430082b50ff206e400c800b01820922047c08f0176047a0e2c31305f504163739212817708e42e0836124fa01f414a8c03261a04c405d8b3d15ee2b9c08d81c50d0a1b54398820d0da21bf40dc8104838b2cbc5a4827b0962132478040bb86c20a541c5830f18064c3411c85c10b42430c93e807d01762ef4608932f186631042b0811902ee1e5c3ca877d0f12163c0b3816b188e04e4380818f01924a04626869d05aa06e496b40bb86c20a541c5830f18064c3411c85c124fa01f41aa92c9022e1e543e881c501762f2c5fb82a1174907161aa8361052a0e2c1878c030472170493e86850daa1cc410686dd0da234e437e81a7020b18f4126877103fd02ee11c85c106c20a5408b927d25920e2c1878c0301760de40e2810484730d8486191e7038f19e49a041c585420de41aa87910f2e1e543eb877d0fa20bec16381390dba1b9c0c787330192170467280a925010416150835506c20a541c5830f218649f45058cef022e49ec3c887950fae1f448ad82c71a221b7438087310d160e9a05dc355265631b46418797015212c413d877d25d603d2047c11f052a0b34047807d15ee2c1418a82a115ce0de45a583570e3e1b8c05d8105165e4bf488386d5166e081c06681c50f9a225469e82c4838b436c3b3858b2205058e12f87c50f7a162c3a74105852a01f457b831505422b9c1bc8b4b06ae1b8c4888915212e1a1c34e824d034e06e416286010f9a1c043eb915b168502ee9868295011e2d2c488891500fa02ec88386d50d3a083411c80c10ee221da05dc361052a4c3457b8b05062a0a84573837916960d5c38f86e3122202ec05a91070daa1a1c082869d166e081c11c80cd038a1a6c59e81630236222413041c58b7e08f40c184d309aa1c1a0c1c5bf0b3e119c29041638fae1d9c17d8d371a62053c9698d1882031b9c686408f852a085c03e930d0202023c6278a0d142230141908c8506aa09ec08b83790542))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1c3978727057e2e248738b6a835b06b4153c04103b639aa0d6c1ad03c6390a0d6ce510c661c843d5879f035a06bc93482b7006a39ac70a93ad236d050672884c10986140c735814103b70f849fd414183b6390c01f8dfd0c661c843d7880b0bba446c89e8e7f0a4e388203ac6c30066130406284c30052356c1438e730d8e394435f8e85092a019403a91b71cd6183c2ee8e7f0282088c38d8e3282830f840628e4300ca0a9c7198039060217ac3ce84e109d2050425c8e151c42002406342a780ca1c6a041c06309c900ce01493f70982031435f84c30d4e0a1c162803300ca46dc04183d71cea3914736862f0c1218e4153886e87af1814062808300ca46dc2ee84450c6218e4438886f21a20a9c7328e710ed21fa2153c06509720024044408380ca46dc0414049844606ba019c2c509860a1c26080c500921afc01983d7010601041de8627054e1c2474442a7850e020c02083bd0c4e140c15388328107020c1f183ed0bad020e73283f901050a9e1438223054e38fc45187ab0f3e49a47328715090d0a9e1f183ed054d175e2ee8e688a2f0044225448780820ef431385dd05450f5e6fb83e307da37d46fd8a4f0e123802019c4c1018a130c24a86a70066182c243863107ae18e46ff887104461e7c18044878c16391471f82230c5e21f418040338982130c35380331c8a37fc71a83d70a06182473640338d4e18140198e3f1bee0f5e02d83d68067181426186a70c5e121c6f6803f0c7221bc88e85dd223637ec0198dea890f1814353805d07ae11162ee87151c810f5e12b84e4858b130c14384c1018a012435f86a700ea076c162851707ae177438a8e3087af18bc1c780c5092a066c305863910e221bc868879f223a1d4418082231a5237fc02e88a9079e121c24483d70072099474d8e9887af01a48db8e6c86032e2c5678b8d035a06bc93484430b660d5401a911f08b50b1638a808307c60a9e2ee8e6900820ef431382a38e123a0a112c2231c61020e2ee8e7080931b1c024407580d209ac27540498bba1c5472740298982031436186bf0d8e130c35383010052394471c8e5300920fc41fe84051c96392472790eb07a615a400383ba8093012472590eb07a6004403a8d911c36175c0ab8e4e809318c402a923d10de219c0e7887323164474438860509ca067424a838f1d3a44f40248f470106389c01685031c9101262e8837910f21814066892d0412097c3e287c10b1a110c222866710d21c9c15386ce80530c0426080c50d861afc36384c3092a1a9c024870f044a177403d80c5054628f454a8a93144a110c1ac81ff0a0600a492c802d07ae3a02014c5b308b639b441183d70f3600a40be42a38e2a038c3178057071e4f747208605247a13944378273223a2e34496913c844b130c26086bf0d860314024870f060201ec3638e851c8617742ed8e7f044a0a8c1628273044642f471987ab0f5e140c868880b1cd644f4307854f23d50b167428b7b040607fc8f4832b17221b4c3938e86854709dc13e86a116a108960628e430c663a141c7807b147a2a4c5128223044a195c33286632536080c54e87910f2a0c3c39a91e90e5e1f5c3e8836b15061b74531827102ae213c16282a30cf11c3e1f893fc8093130406286c30986012438790eb07a600440038d911c56175c73f83fb152e39aa715c3fd080a38ac2ebc5d71dc938ae7348a9787760ef40ee88bf8c4e4262387ce730bba10147384049860201ec26080c50d861afc36384c3092a1a9c38788bf118628f454a8a93144a110c7158665153a16ec39a91e90e5e0d0c1b58a8314c609c452881ff0d3e09b4024910b1e86383c08e8a969c5716cc22e88230f364a6a387c0e30e1e39d47a18dfe8e1f038c03d870f1e8643ac03a85dd1bd6055c9e3470f9c7e39cc02a860509ca09cc13b819516f50c0626080c50d861afc36384c323324ffc18085178bba1c5473843018986130436386bf0d86031435393ff0c5e0fc428b8e530c0a18e4437911d0e1e4fe492785250066057470d83011c111c3e723816127f1145e26184c10d8e1afc36180c50d4e4ffc1f8862f00ae0e3c03d84950a2e038c3878e2b0c0a18e4437911d1152493c496827d044609cc8b585dd278e37b492c85031be945ae261826b032a2f3a715c07b27ba49648b582048e1f1c3c38a93dc8e1f038c1f8862f00ae0e3c302863910de4474454924f125a0764387492d8ba218e4437892d17162b3c3a884430b66440c0b688270efe206c3f191ef08b6133c7d1470f84fa088c1398ded021e09ac1948bce8a2f0fc43538f47147a2a5454984430e1e076471a83d70cca00b40148a9d1c5638142dd85170e5d1c3e1f88a9300f60814281870f150650041eb802d0702395aa00c3811cc11c3e1f891e9153a199444e870f27b94ffe8cc8e851ce64ff49ff81d91cbe17740b08e7ea7ff394403d82051c66088c51e80e31bfa043c135832916a209dc5bd53fd87de4fee2ee8e7ea7f3177472753f78982031436185dd1ab61c546ac53f5a7ea2b143328aa6a7eb197c32e8aa88bc316fc2f0852089cb18c427250a982321abc9bc488b8c2e222a488c367215224429f9c5db0b3d33fe1bc8cfea27b18cc89e4f6782aa3d9a9f8c2c11e154f9609f884ea0874f9482153ef8b6e14629f6c59d0b3614629f5cba70cca339a9f4d0792102) (ReplayFast.packedGroup 6 0x233646689a50e862862466c73f1279222e00b888b094612dc466493d8e9626aa485c5a90b46242a495c3f11b8523769bc811921ed22f640f885e802f1d2400b45c786de1cd2243c37b1d210a9e2ae85d510564de20edc75d10be175200bc8bd11ba174c00b826f05360a4414b898d129224ac2e790b30b42121c2a481990baa171c42f89870efa02ac9c34017802e174c0cc90b30b92254a00bc5f3002e003c00e81db06c20d7c0e0893d0d42036c1538641137745b40c742a783b60d942e982a70ba624f43828576854f0b14153493d802e1a8486e81db06be17cc1b0800f03820e1400b800f03fa07ec474c6410111076e01085fd0716300c69b83470d420cac2e988e9002e007406d819103b52486066910283b717cc2fe86f9072a2484859818f225614fc162851f054e172c32081da91d317e400e90b30d42170410a9107136522f62fc80210bfa007445e873b11d20d9414d838b065634dc1a386a1042a24f44d9499d8baa20ac91a496d8b7e1482496c29b11f1237646e892d27b225b439d89ee92db4f64252873b11d1254e39d89aa925b263425288bc922b04fc85448dd91ba272425288c891f30c9487348dd895e126446648a9822e059a33cc38b004217f469b834686ff1a0c8e741058b5e04120bec92d115223741bf892d0cf223e41cc8395122a05f41aa899d12da0c744a987ef0efe05d493d809f2306274a4d9c36f0d0a1cc24c9c36f230925b64b6867892f34ecc8ce84f292a724540be899d070609bc48a817d133a24b433c85f90be6003c2fe801d11ba09dc946895325fe082c950836f0d0a0304127492d942624b439e899c92db0ddc3508952925b05f40c8891491fb126c8e4417d8bf205f44c986a482fb23f40b98021001e04b449688fd12da0ca44bc82a102f924f62f985fd0df21bf444dc5c10fa71a148f3417d925a0c3c47e896d06aa23e40be89c5058d05f63e8889b0fa6424447e896d11f227140be82db105e284c2d091e682fb05f447e896d06aa19443428a130b6a1ca20bec9b3125a0c3c4c9895311fa25b41aa817302da23e42f98021001e24f40e08209065204b44bc82a106f226ec4e282c70f9a1f4c3b390910b0234d4110817c938b0e541cd86dd0dc61b9c50988c313e926ee6999177058526ce1c4892d8cf20a6c4968a13135f0d941c5492d8e4a264c4a988fd12da05cc2fc85f3002e17f400e86e30df21ce450389e5125a0a6446e936301b624f405380cd1c0124b62f985b511fa25b41aa817311f20084007838b06c20b6c49e81c10f36228446e9363025a029c49649938d4219e2496ce0b1c12381415f82230e512486010800f025923f615b837e91f323f449085c311f1248608885f30bfa0e541cd88dd06fe01f408d89f51242148247ec8fd1229248645486f891fb045c1bf48f993ea046c1bf48d386e2062a461c5c10a4122a62e490b291474a14069488da206436c3c8488b91c612944f4487d82324f7a43cc139029e063c06480f28c231a9c26444878282267424384e98e8a2692243c48711f217244d581410e762672243c1730282267400b800f003a1cec4d585c50b82261c4c9855b117a030405486a1131a252406d80cd1bf505062748487028113a685982c513660b142ed85b9135e16f447e85b7002e003c00e88c30182022497380a9093a282a271c4b1251105060a084898b7642ca0a0c6110bf217cc2ef85b90d2216dc27184890bfa0e5446688d31192050424d86f727d1138e0078869003a122430885df0b7203042db8021072a1ce44f7892113ba27fc25380a91cce39dc274812f1c21122643489e914321c7c48d835d0c22238c434891b02da0b144df8397001e0e5400e84370bbe01ec2db85b913f2275c06080a9093a49ec7338e771cde1e5c3cd84e30efa4a1c24480f290d316f4859484f851643223f4d00f1f0e08a472547c18b76177a387c36506be4eaa355c22324d112e684d9110858b0b141ee84b88c17088474042c587ba182c35582c48c17182c1ca83970d9e1b0c16246cfa71a0fbc20283fb2095195e1f083ed1b8d182e32b82c50d86159c36742c5858a182a369c03911151b3e1cb83952725195e32b83dd0d9e132c30546cf87ba0b14355c657099519e604788dc8ccf0fe46e846578cae184416246578c1618461cc839b27e5182e1cb83950c1637146e783df1bad182e1cb83950c160fac1fb90488c170e5c1ca905107ca418a162c2c5072e0e54305460d87fa3d4a305c60b1b820f9c6e1460b87e60f846e642c587f60b12302c367036a4d3c85b45d785520d9c8dc44b9802e003c0444487872e0e54261864108691116054913087af044416d43a38f2a20e4278437f91ba01f44b643018bb242ca162c397072a10041f79046854f271439d89ba83b712fc96f40498c2201220d6c03904c9067602e8485115105c630690930c5e1aac446416f82de05c4002414191d2196c46440ff833a0e8a065c60907fa47aa03ac7270bc500ce3198721213649a2014c4950986130436386bf0d86031401480331d0a39446938d251ab60a1c739838f00ea37f402e81411c66066c3088223035a28f45c58acf171a110c2d98489019606545bd818f06fe49ec88d83010f22009401e879d0fca001407f8e14835b03147428e511c66088c30881ad1cbe0e0415381db1cd60ef41dd86270b6e)) (q (ReplayFast.packedGroup 6 0x1dbc3a3893e8edf2e2c2fd85f5001a007c2ff801b0e8e1d244b78a07032602fc0968917014e1dba244c4a509112e2e1b185638ac61a8449c49eb8e7a27aa3b7c1171c11107e45790f10d42158a0d6d1f106c606840d181a51716107c4bf8641035a0c6c4ba8ded21e60634186441f86462e2c0d6d30723e20d8c0d0800d002a067c0448641086610ac20f89391fe63fd47c18fc71ff2185c31980630ac215643b781ac97174c1c0068015230d2a5e1c1874925c5255e29f857691a717244694939927237d4457827f11bd24e645c89a10502249a435cc8312ae0c744ba4385897e4b1a1b1c1a3034a0d8c1b2834686c70d8c0d181a5070a0d1a1b1d0c310d60d7c4a185f50bfe1be45c5835f124a0d8c39d89391bd62a5c1908f1290d7430c1b1835f10d6474c2fa85ff033e1be471b8e451c92088c3868e289c9319440cf870d261d39160cf8229044e1c347c14e379c6e08a41138f909c6f38dc1118e5491d323a44b986e713f523a637186e112c521ae861886b11d134b61fa8d2c9c6b3e747fe82211cc123a6725836306be17d42ff83850df222ac47291f1116e23a439d88d891d317ec2fa800d002a067c6f580890c82045c3498f111e6e0afc777486ba186392c435838523e121ae72288e906c60d7c0cf886b01da009c11085f5001a007c2ff812d152e1be45c58f2c90d707e4006801b017e17ec2fa8015003e067c044812d07ba1904219842b0d2639b471a8e611d0221ac70b4e45801a00541c28e4523e123a672488e91c970e1498348e9870a17ec2fa8693001a005447491f09c930d7c2fa85ff070a3ff437c870d2041391621880889c73068c0d28361068d1a3e347836f272938ae1b290c29c430d8400681a3033e006c14c8dfda4ce4e526fcc117120d1a4634893949beb09f4141893e9bdb17ec3524deb801a007c0cb812c928b0dd41bb89449ae34e9c16d4d638dba0b1a6a7c08903fd352635080da922b153c48a48f18232046c47848ff91fe34de69b8f1f07ee3c5269bc3e507d63c5a47fcd731ae20f7c6ba48eb91d602ac47f4d33897a177a08fc36f023d34be26185de9a530204693c55f11b93496006801b017e4a849d04c8386260c5c4ac4b8d86e2430a26ec08109b92e2e49286e312852a5e492811711d52a563a4873b134d071615081c4949f126c8c44a199a9e4f446a48d6301d237e2509d3f5147e292432d8a4a9417282c6c18f5502b63b6a505ca0b1aea05547854a0b82a2053c6db49ff80fa2a624fcc6571b8127d60088007018127be35782da8b1b16cc08c8177073e1e5c3ca881f1072116c2c684f0911b223493d49e98ba21284248c3c509210df61be8f031db2149c77f49e584ee4e124bdc193190606444bd8c5e93bb186c86c49d78dce13ca4e9c7010bf927269b0800b2235271605390ad10c925ee4bd874322ba321a4dfc561064642a24d5c36b0e6525e62dd83388a1316bc08e8978847708ec122834686730ce439a4035806a18e47d18871023614224d2c0f1211605ea4c6d13b0e0d248e32380950895003e007892292a7003c96c4941801e4a5248dc00f21ad242e00792f89207003c6974863801e218a471c00f1d15233600791c69193003c8e248c3801e49ba44fc00f2465222e007922a910f003c91f487d801e48a2434c00f21c5215e00791be8f93003c8cd4755801e4522387c00f226d19e6007910a8c03003c88445fd801e1802011c00f004506761f48887033917e60728f3c8be701041dd45cb89a615a428c44678316146c28e80470c4e119c1de4177823205da274c00f049e092c04890e888f70d74056889e873708843e443998eaa009a1cac00f0e06466a180c301072a39dc2288e68872b115422b9050860341e4740845320b50b1614d8c0282fb08a4110901482830fa42018dc0801f003c0be8301028100862678119240a1f9200bc55d10f9003e00b800e803b376c3938ddc801f003c1cc888b02f9003e162830109d2064400782c50bf217cc010801d23d20e6c34a401d872a0b140078191003a00841b285f90be637c434a92e70ae61d4c29f910709923dac795832b02a240f21cac2c5001e064400e802106ca1944882817d121615244c6847b072a197c3bf885b13d212262e785d488f71d144a04395872a219494d88c8872b246c32f890280430c04010401d858a0e5400e439b858a177423d401d803a05f42db90b2804305f400ec73b0e8a2862007c00f003a0db42fc86a50516082c33c401d801e21a4274400f8bf21a94007801d073603040108489073223340be4489891217e4352839b003a003c06084e90043082c2fc85f3004217f41b0828b049e0d1c3488d37135d13a6274817c87370e6c4d585b921650e6e16285490bf2246c1cc817d0b521cec50c836f0d4a27a42e785d510b61dfc40d92a10416238c48d800f003a03044eb80a924f64ad41a7865112a626921ccc30105890e561cc8395073601b428388c2872f0d6442b42c5872a0b141cb89bf086a10dc0a0817d0042003c2fe84e903ee07e41c5836106ca0d8c1af870f08f604b428f85cb216526fe0a0817d09d213244df873b216a28624dfc14113571d140be498d8e8a275a4c3c28b225111ee2fc85f307320e549b1847b08fa171434949538516093a274c74909d10b160a0817d058a1d144df49498b52267249ec34f2151) (q (ReplayFast.packedGroup 6 0x16ec3c9873506de249c05388d50cbe260c25e897f0c6e159c73f48d59d0a1c5474047938bba0b5c71588f51a4a107c3c9886b86de430a3c9c9a10bf617d400a8695124e12f423680a712fe43ac31b8e731cfe0f84735441f9a4a1e4c14d841e8f270b5c47a8d2510d619544c191a5124e4a6c3cb881f0efa16cc3c988e9131200a424e819f004e088c72693870522251a435d1a505ae34942dd81a5033e0dac8878735267619443c9886b05ca235449388f5130616cc94d8797103e23a695a898891ab0e2420f486b801a007c097479391aa23aa32ac5bb0bea17fc34184c1251e11f492e872e85af19543c982d7052200542ff801b01b61b1c383818f0a7e1f0216bc655234a0b5a3c9d0c30caa469416b8291140e0dac2dd85f5034200342ff819f0d821b14363872f04021f0437e856f267d1bde2fd800d002a007c2ff801b011215b42b784df21fd195637b879305121bdc3c982670caa0dec692800d2186063c1b586fb0ac60c8c3a3893f12de029c08b8e0a8f27430c1b782d68def0dec861836f053a0b5a32ac747122d158e19682d7060a1952238c1a3033e09bc20f893906de092220fc1a3033e0d94124836286fb0d3c2d9817885eb256400782f512d1003e1bd8471001e1c14435832d06f9003e2fa8471001e15a400f800d025e107c187856d241215246f5834f126e23c429d891d0e7a270408c8d3711b9107e2fa800d003e17fc0cf812f262d0df62fa800d003e17fc37c812d213223a43c9400f8e7a430c6f58471001e0c8c2b1841f06ce0df44a145638bea003400f85ff0df204b44b99099022e23a4789437d926e4a3c1be90f113b1107e1ba870512f9003e238837b126e1c14350832d128a11c43828937251e0c3c6f5800d003e1bdc007812f0ac6241c20f88c4923b06840068015033e130c04486c71bd9003e2fd85f50bfe16dc2e5800f13991bde94785fb0bea17fc37b82df0b6e134c4e6851b001f130c00748f18e7a27ea46ac0a7015224c2238c73d08e10676242819c8f2723c47894563834a067c8d144718ac611c44b985f50bfe1be45018deb001a007c0968941022e1e4c46a856f254923564b988e913f6233e26785088f27280c00a83d51382003400a88e5011202046b983c513d5158e6f585631bd6280c238897313b20c7c006801f0f2a1e2441c812d1282045c08289fb11ca4e8405484dd1c2615bc4e0456393b24ce4472447188e20d9c861447192860df46f5834f126e0c8c350895506ee08241c187ed0f7627ac95788e486fb09fc1388a150d42255217bc3750f264aa2176c271070506b60d6837d05ee0bb21bec2ed0bea17fc1be8b8d0df10df616b82ed1156003400d80bf116e22bc1b188b90bea068c00f85ff034a067c09681170df20d1c396856312c50bb616b81ad061e0d8c00681a3002a007c00d898f1c0a3914176891d11b202fc45588b7022e0cb40968e49066a0ddc85388b3119e1c1487988d521be1a840c6837d0ade11c2724c16d115e0d8c0cf8563070638247718d351e121fb410e914285db0b5c7028e45131e0bb439e910f11c90bb6006801f034a067c09782ed0e7a0dac4724e4583262362702c749131d37e62e292409beb09c48784c8386ee43c24e6c5690bbd263e16b8363117125d68ee8786924b1584854491d86960d3449242f58e8625ca16bc1ad19060b5c17a476f814e05d217ac2f519060dac86142f585ea08640d68c830ede0c3c1b1800d0bfe006c4838975128609f44c78199017e24740538e4f0ad21c1a4c7c21919061d240c9807c92eb1cf410c49078bea17fc0d2819f0dee0bb41b489070e7a250a483c9070efe1fbc0d5873d12f9241e483928b1bd5241e48392a913f50bd6641821912ea1524861836b126e4a3c17a89ea926f1cf43a38a1488e317d40d0800d002a067c4e642f59906152449b81ad043225d4861836b264211c400a8df50bbe1b342cc81f90c822864875818d0a8e0bd44a0898f04fa4af26facc83043225d40d0800d002a067c26180891bdb1b0c0ff4deb8e7a24724e6c0890c8607fa4cac36927b511c62fa800d0bfe06940cf801b017e030c0c282ed0dee441423887c092eb1d2403e493799060d8c0d2819f126e066403e836905da1bcc54a49378a920864641800d034a067c00d893705da147c84c836906d60bd44a080bf04fa25d41d593212646263e2ac89cc92eb17d40d0800d002a067c04483bd03fe4a3c32149418ab2280a49bc1ad19060bde16c90c285eb156449b4219835a320c3b78363001a006c4938941133208642a485610ab2159c4c7899512fe134c16b9099268e1b7437980c31306269c95f80ab0cca49dc47a42d78346069416b83468433068c167836312ea25044cc8927061e0684006819f003637ac4c78193017e23d40b68359014e0464854928b1c0a381c68e8e0905ee0bd484882189bd70d8c4a08999034617fc0d2834705b242643834941801a068c00a801b0ba625040cc4c838ede06b41b1832c941f1d2439e8a0e8edf06b4193876f19060d8c5c689a71bd61a845034deb86c61ce44d04c8386c62564493800d0346007c0d2819f003602fc47a812d014e045c7028e09068e088c49c83731c2e1cb470c86bd17171c2470a476f835a1dbc50349639dc638241148f0691e323c46fc8962940f005400d830526391dbe0d683270d42) (ReplayFast.packedGroup 6 0x4fc13144f591be13d446187c10326247a461c4f511be230c3e088e692370ec491848c389ea1f0427a88df0bbe16e42db89db118627f2485c1f503e610fa472c49d088913d646f85b10a9215b42b784f511ca238a481c6e70a1123962d8834f07260e3c47a89fd13e216ec348811f06d624d44b280a7022e05d43c8884111ca14b247ac38d07260e8a471c38d072623441d1c5af02320e8c9bd44f591be238c2b785490b620e340c98909123e0c8c2dd8691023e0d241b588ed11e609f4373811b09ea20fc3b0c7f70ec223a68e5838291cb17444ef48e3832622b246fc73d0b63065445d85b1032a064c47b88df0f8226a447191bd1321238e2b085b5071a0e4c08c83a32525237e0ca819311ee0e341c985490ade26442d7811909e220fc3cd929326f226a41a4869091ab46749bc45b1898612f424a819511aa0e341c889a9130a268c2d8865b08b2208c3cd914511b3064c47b48d5871a0e442dd80bd130a268c5fb811f11ee1a4449485b30692197c22c88230f3649ea222c38d07224ce42d98444919b130c47048c98b7a177a461c1190b420e341c880a923de1e5c40f845b093a27b245cc5b91a6513e61af913a89eb13d42be84f891570a5c0dc863d040904962fe818e824701f45614093a57e0aa41b48327024a44ec04988ab0bfe048a459c73b152122ae1548327024a42bc00f489f951a1cf45614895852e06d495c488b905e4d9c0e247e387220e4c3f148878e722c6243ec5bb0e6d05f69a5817c90d717040064869851243ca42bc26b01224cc242ac62722a5006e01c801a906316cc43047c984e6082495b929f06b51e4e4ff8c288def1bdc08b811b163d1bde5778119184d003600688e88d9300344e94339801a0ce2348c00d12f113a600684e8872b00341ca468f801a4eea33cc00d11291956006891a8c03003484b45ff801a242a2fec00d120517ee00688e28beb0034466441f801a23221b1c00d11850bd6006889e85b300344454219801a221a0d6c00d10f9069600688688347003442b41a1801a1f220cfc00d10a9057e0068678817b00343004023801a17f200fc00d0045006e9398617106100560a9815f1e99003e0a9815d1afd00360d082f5034a06b40d1819f001a08643c9836f0492107c0cb8d24801b06940d6800f001a065c710400d8bea17fc00d86f9002a22ac4d3895911be064c0d2800d003e0b6409681171e11006e0d281ad001e067c0d190950d0e42dc00d800d03260302007c1a5035a0d8c00781a50bf617d41b680bd0d210d8e1b188b2801f003c0ca88d8883f107c45c42f5834a06b43478198802b00540d0c1a511a900560d281ad10d606940d685f50bfe25bc45986a10caa269c0c986c906ce0bd437c88df11ea251c0d0800d002a007c00d812d022e3be412b80db1d1d1b260d281ad001a068c0cf801b1bf919560d281ad0346067c007836d0b7a19549ca82490d92177c37b81a50342067c35e81fe8d9306940d0800d034600540cf801b0986130404480c303fe1b2412548df8dc6256246cc8b9043222ca1b1c1a50346067c9068362918b0dac37e4387815a480c94d42d99bd623d20d2c2d905220b6414781a485b30e1c16c81a5834a22ce49b89a10e72269a16cc29705b122be1b681988cab02f4343865485b30e1c0d282d9134e22ac4b742d9834a0b644a387431156253a16cc29d115e0694137800d002a006c4b788b3218622ac0c98373131202fc47a80db0d8a1b0406680a7271e37fc03d872726560b6470048b78b6e24e2459c73d124d22be0d288e5070e22e43a188ab11b10e1e1c390c29157064c007468f86da430a32ac1a3033e0db4128441f8e8e237a0d2c219034a237c86183870e8e22e20d2cb8d043209bc148829b052e1a3c4578655061e09bc148829b171a1a3c10c8297115e1954006801f034a067c455841f06d60b9c379812e915722e418e88b68cab086445c88b306ee2e3445590f1118a430c1b586550e9223624b7ca95141e26624b4c1b92701255632286cc928b080c01f81fc850b012411182848bf30fac2fc4943812a118c6c8428d851a43024a0c5c1127f186c30c872e927315bc697493188d611848f1414d8016001c0a6417d82fa3932283c4a50a0d0e162df838482ef16bc0bb447b8b6611ea082c11d0209195e1f786568c1b0fd430649238b6e273248ec361264d172e2db85ca922f25ec583490788d2248a478c419050d08b61a9822c84c70d2c13148eb8636456a2c7c31b0b1d0d6e1ad92a291d30d9419c479386de1e4a46ace3906c50c4618882a10da91e4e34293948d1f003400d80bf27420a5c3474219843238ac2b1cbf70331141e13980cd273511c61aa927a883f06940cf920084332e3410c42d7a352062a10cc86b1c560b5c692841f134223d4474821908e2430c1b589590e5a067c4c484a7004e39f415f85631cb511c62dd872f0bea17fc39a836b0dfa17ec00d87c10a0e142c23e844a84330b5c71588f511d2349420f8471033e17743c988d5049a0862474c0a70152249c950898291ab068c0cf8e4f0e163954396824903591e4e24a82d71c5623d420f89a11a4a11c42dd85fb0bea1e4c32184bd1312260c22180a90b66235439a86510d2a11741448823128e1e049c348d58b6602a41a4836f24f6249c3cb865f21f51e4e2ee82d71c5623d420f89a11a4a)))) (q (q (ReplayFast.packedGroup 6 0x4a44128912907712943a145ab825220ec4f985ab13a120ee2d185a51395205e3a488168e870e3c1c881db0915155e2ab874310f22424456883b11ed22b63a4874290f31d0c0c8874917ee1cec4d4485d8baa216442091e090a31d2447b483b90d61cec48f48258b4a169c480891f27b21d1448c48178e8a268a3a1c1290e86236a408c5d113c51d0e0948811011d16b60c889a88aaf155c09489130b4617341c68393071e478442190cf0eca217427885d5023623cc2d6891f06d637c44808499120916b609489130b461cfc48c86a111de24143a188ac8aaf2fdc2d685568e870e3c1c884a5019a1754412848c8b5b16b41c9838f102e17343a191e1219e21742ea81911316129445d48178252204450487410322266a408c12907260e3c1c886a112a2278c2e8852d108e1d7424980cd11b51f9e4b587e382521eb603e88da8aaf04a450881910e9226a227ac08f11b5101e4f693d9138d04a60948195080e265c27a8981117620444c5454b87260e3c3f1452f822e23fa222c6e108f5101e0ca812909ea260420388bb0942262a203c445025215a44c88549025213d44c0838d0726064c47b88bb0b5e0464203894709e111160948195117611144c287e709ea260429789910abe1eb2297c5b70bbe06540948445130a13d42a584c6888b065409488d9032a04a494789a30b721f9c27a8981071a205c4c884d31176020431b8567088a155c478852e902f04a427a8981071a0e4c08c855f0b5e13c441d8815080e22ea3f3c195025213d44c087e7130a4a3c4d1849f13151f9e0ca812909ea260425588ba8f5b04a427a8981071a0e440c988f70b6602a420388df08b516c62238022871308041c481fe8a5f3a8c6e24445871a0e3c835917b209104a63a384f5088a04a44d685b907260e3c1c889bd0a5e15242d88569136e1a8446089b11296174429680cd0f03489c24945b1872626d44bc8683220a1cbc8e7836b0dba23ec284895c8a5f13d409489bd025213d422287ac8253159c464852f0252127c25088e0825314bc3a388e10a5e04a40c98323080e205c3c784dd0e8e1cf448c8a17022e25ea297c1290b6e23242d887810a5e134c22286a1251e167c2ef894d118e1a7422586c7019a09dc04c8eb08a5f1114947852f118d1e062db84950bbd16c6094819311920e4c1c785690b62128445688d7069e0c8c2e886a1116a14b41bb884b0fee0e0c39e827111ce469445845b1825217740c984450f02231c2d889728f0304a42b488c9088a1e04297c52f139d1e062b485dd032623242d8873d0a5e28122d8c5690b6e13d41c6838f234a1a0c397850b08fa411c9e783d48253064c464844509ea238c25088510b721f9c26085df0b621a0c397838f0646020420388170f021e3c094816b10f2027c23e91bb232a43ac6e645b18e7a16c23f3c1930e8e1f9a464c193120a159c47a89df11960c8c1a78445138e232439e89ec9193443c95089611266045c053897509b921464e588f512012046250852e901f011c84e47ada51e26b22abc38d071e1eb2297c5d107260e3c1c88557080e203c86d8841091a34ec297444589ea113446684451022131c46447ad9bae418c3d6905090231d1c22284f512fa26f23f3c9f70abe24da222c445119a13d40c987e71022152c49148118ace20422a5c69d0e02008c0c9844d09ea16dc269859f1b22002400c809b267e152c28d819f2131152e36186c7025a0b3c9554445888a1a8446684f503260f4c4768393071e0e443f388e511a2232c45685ab0a9617440b6852d1a8e2142472c38f12de12ac48488ef0a9609dc83186c720151f9e4d888c111ca23ea222c6a1119a13d42db85df092a064c1e986c711da1f9c460844511f51f9e1c9838f0722249c46588ad0ba2155c0b685b30916351c3f34927871e25bc477855704ee402a476c8d7136e25bc48648118e8e13d41c683930722064c493893711c616ac49a896f0956101c408881b0eca116422d84ef09e2194405586dd0222046c476917f11e5249e27a89b5032624244b788d0919b263c4bf8983234a1c94350892709ea15d488789990b661d1c27a896f125e252c4ae827106ee23324ccc8b51162265619183771be9263e4bf8983234a1a840c9892709ea0e4448688fb11de23b41bb82710412241445684970ba2262606687c49307064c4c1873d123d260e27a873d138625bc47347e38fc63e624bfc74709ea26f40c9897d923225bc470497ba21e25c24b7c4ab0889101e1c6838f0102101a49cd0db1069249e49c85690a9213d4350896f11c6249c22288f5095626d2493c4f511f623bc39e84ab04ee16c449391a5015623b24b7c549089a24e44a7897312de1c141bd84f5071a0e3c1918979010212ac20388170f1e137408889950bba0cb429d902e92f31cf44e149738e7a239a4b7c5bd1eea25624b2c5ef0895256629c859e929f485c8e786210ce21b2249cc5690a921d1c27a838d07260e3c4de89f71272238449b80810b56485c25586dd080e13bc4a3c765102124de49b891891c7238c45649398e7a285a49bc8f513ed24be27a89bd13864694497493591ea23ea493c081071a0e3c07c840710261dea46fc813103923361a7831d0a2620ba3fac8490fe916c648f88f513f913d627a84c311be16c424a88cd097a275422281931231237e3a385b09187) (ReplayFast.packedGroup 6 0x1d0e09c865586f207122e2c25d0e9232e222cc27706ee082494e928c84bb0e4422c8d13011e06443508cf916862ff406685b506ba01f4623882f022e1e543e8825d17560d8414c838b061e1b8c16382a1065231fa12ec5b500fa311c41787970f6e1e443dd835d014e09cc104938f04ba08ac03d80810386069c6688641053607fa22cc73b08b10eae1d585772785156e2a5855b053207522adc69d035208540c7892d2269152e970898c8a1312dc2578cec88b30e4422c87451a291166350819119fa11645a385cf094a0d8414c85a9071615944ce832b189513be13e92b088b32d1c6008baf0a0e33f2203c5c90fa50e462038abd0d420e4452c4407880e1ce43a38abf017a2a2a1c8c391148a11642778a8a88b3101c39e8747157e469455e4391880e0e44516819715161cf422c439186b213bc545873d0e8e0ddc1388abf157a14241b58a6b0d3a0c7c878838315461fbc341877f09ee0e42284c4070e7a2afc2dd8747157a4cec39a8aa30ca20e1a278c665070d13be0ca8407957614242038abf09e24a845518abb09de4ebc5168745157a1f4c4d98aad0b82173c24c8ab30d3a156c0d6899d14d513c655d8a4509e214263a48a8a89e32aec27793af145a101c55f8745157a4f645518aad253648bc24c85cf0efe194442d91e70baa170494044ef880e11665fb8abe880f1cec55d43d18016137a1c9d2bb10c61a9448882a926a10e469d98ab2871f134c2e0872f0dde0e3691b86c88253189c1dc402f805e1d141c681290a960e4c1c790b509de116427886c900461b444f091e110861dfc1e889d511c21734257839087a30e34392854b07a226cc499929b080d13c634e89e688b313bc1e8802f0b52173c22c874289df15940174459871a152c85a802f093212944634391805e1544278438d8fce1a74017873b0fee00bc1c684a511cd0e3601787f70b9e0f442d48743005e04a4364873b104904a601785650a1204a43fb802f0b9e0f442d487428253116428485ef0a960f4401785a906ca191c32a86dd035a04a44ef85cf0e8504a601783d10b520e341c9838f072213bc41a90db025221444b044598fce152c28483d1005e16a41c683910e8a171440887530ca2116440c90db10f120462f787e70a960d9432a802f0e8a27dc0d6812912e11f9e017873b0e8a285a284c7e70a1200bc3a289e68fcf142401787e7095e232a3fbc7f713d91f9e28487e70fef1cec01747e7880e152a284c02f0946126425285c50a121cec47347ad8c761b32284c5ef0a960f441c9836527b2191c32a86dd035a272c284895e8b8b152c01789d50e76285c1b285c50d121cd2323c67d0ea5152e2a5802f102e262c39d89a907a21a7432385c102be13dc4c98df90ca224a491789848c8f00bc40b854b13161cec4d48991107600bc2e783d10b5204a43a1895b09320dac99d89848a971d2401744f78b82057c39744f187a200bc2d48393071e21721bed0df07b601c40c74129805e0f449d9811d0f2a20e4278402f82520df44f9802f1402153c09487ad02520df44f9802f14020f444b593b313c613dc3c8437d8252152c50885c106fa1b74094854b1422357c4cd83d10e8e047c3978a091276194434186a113a20e1c4a845578b821cbc27ac6890cee17ea1bec1290a9628442e0837d133604a42a5800d14210df6094832313c613d44b583d1069e04a40178a010a9628442ac811709ee1e443e687ed0e8e0df41638a0913a20cd435092a107062544138893a89ef17441c9838f108214b227ac1290a96443c508445f8c8e1cd2017c1290e0a25dc2a58a1107a20e341c8855713e616bc27a86c909ee25ac1b592bb035a0ce449d87310b8a0d6432889d1015a117c017882289ef0f442d7835505421b9c18a811d236213da3f1c2a1062a429a27ac1290d3a13d22abc7010252152c50885c10aae0b64397869d02bd155e094854b142221ac3fb899a8a9704a438f83d10b6a155c500855902da20442a544f787a20e341c9811d09ed155e09485570dc61f9a2abc3d106ba04a42ab87d10fc61c144b589770b57045c19090b08aaf0f442da81290f2a20bc3f343d18252155c2d583d10ac227ca209c095003d0f462d581290aae0f442ac8a0087a316ac09485570ace26e448985c309a6167c0c8899b07a216b404a809901364afc209883f83023462209c5ab0252244c469873d14210f462ab85490b5604a438289130322159c4dc85c309a6167c8c6818f0fc6236c1e88099065a278c0d29325246227442068413093a282a17ac2f5031d02e6107820d21fd02ce05980b9003d20ee2ad8990904b154450245ad8b86052417a81a5123516ae2b285568b47170c26988b489e30e341c985a309e1155e4128557025222b42d68a11140204a42e4800d133616ac3fbc747141116ae09485c9001a266c1b8838d07264cec9a188bb0d4216ac49d92170e0a27cc4a8834d0dba25dc13884ef063220fc3fb8a968b5b20944568749107616b42e1800d1176205a41dc825115a22c44fe85a313da239c2e7883a9177473c90b867102bd22d62b5851c91632fdc41248ad8e7604a40c8873d133521e64f3838f072221462e7848a904b04a448988510252244c48285cf0aae24341c68393071e0e44412873b0e8a1c0448f891905b20d9485a886b0e62240448486dd093213bc49c848a904b)) (q (ReplayFast.packedGroup 6 0x6e40ff484f909e23bc125495b8032002c05d82f491e723cc80e4951886a10f402093d2929b01bc0328202929727d42f244eb80ca13aa4a3cf031ff205447a7493b852a0512484c24f0c4a09220a2c91f028a1c14459868526860e3c4848749144629cc54489298fc62982459c749116505162e9891f028a24a449781989253247c34e86a10e0a4c34364832d04c318f41304145923e0514484892892731cec65049298e92247c350893511be03342e788350aca1cec65085a503b7076c88148e18b9e0a9a0a2c91f1252247c3508749126624d446f8145019a238449bc35706aa2c62470c5cf0e7632844468b1891bf1cec655414591be134c2e1874f0b3e071c0a248df8ba61c1419688d1123e1d2441a869b1156159481f88e1098a1b1c46f842f1ffe398c0748dbe926b1cec5ee49338e763092497c687269124ae20283f91b8524a69a18e90854f16a415349278e921d1454749198e92246248fc7491232246e2e9856292331d1439d8cbe9227316462a839f18a524362cc92ac921326cc34e81ac920b0dd41bb8a4c920300ec8a6462d8dea18b247dc6f5119523de1ba8377178d117e22f938a91eb18ac12648f39e0613b480248f18c3e190a477c045229523b608b8c1891cf010407d48c9919202d400f48e5a4ca28ac08b8a68894723942518499154d239655784ad153d10de21e84370c3a0f02471c6a5239a083c12748e191a20cb482248df8a72061a46dc32323650ad638088db056a4bbc36448db8be217bc15a911691b33d0c0c748d7a706063a0e3c64b038d234619188d0828b05140c748d186360c8460448aba2ea30943708c1c8ceb19d434086c88b4748c48b285a285a70d14169468d9156008a33dc68d0cf6008a464c8c9003d233625b84a5095e337a0a4d2210c1a24ac823414586da05140a488770f65232e1da93e691931d5404e451184160a24288430d855e0c32288c36d0a2102de05880b6851b1a1414648c1855e0b52458c96906c520d625284af192d209639d874515891ece3aa8346846f08dc129c5c506720d9414c838b13661a1495088bb0d42094c34e87a7031e17ec3149150846f0ce411b82950f6520469b8816a8f670ce490d85c4846f171408f85c1067222ec3d983650e0e1b4436c8753068e08dc1c587451902341c3f188248f671d145a2450986563e7a099c013000e04ca23cc8350a1234421bfc5651a090ce62e288c110220ce42dd84c10bbe4694341837f0e5e1a741be86d102be008c0cf8575127e11e423e84390892021c05f44ef9cfa399c2768e1086730e442e288c11022469446488ad018a1a843d983910b8a23048d286a109de16ec1be869d00520ce43e0836b064622c439784f70da2067c098857500460f7449f86cd087207cc7058e5b1cc2395c72f8e59006e05c2458c69d0cfa1b042fd832d1c8d1ece2778c9b17062c4c5eb8ca50b661eca335c31d022e19aa408c8cd1022232c2e288c10b760e4408f8bf71be222c45d68b4506920dac0538c49063e234c683811702ea1e543c484dd19a612f446848d3863e4a2c853877f066a3e52468c56f0f8123363a38811919a2c4c65b88cb118217141c892a1116232942538df106d6307c9508b8306b2029c08b832102ea1e5c3ca877d0f1203d440880c9191e063c25e813923a21f02466c5c506e237c4465c8c10b8a0e4446588cd19da33ec221849d17ee2d1405493390b661e5c3bf877d103e1fbc4f2845d17fe19442dd86910e5e0dac1b786a318922eb40af831f251a341c19a90a6919b1d1c465c391196e326c46085c503262c4c2d980a90b761a4408f8349170632948fc927a9193064c46044df8b9e110c4c443a7819a223215cc7b506960ddc10482b9074d02de05b801e82171b5c08584de918f1b9c08d86d49183066445dcbf70b8922c645d88b089df13bc5ac8277170522ee13e8281196d22c65c18283175905ee1aa817a8edb152c1a289108b2b16543b64261852e0982456c8ad015602a456b48ad972e029c59648798e7e023a41ac4b719d517161c8825d106a17144588d15115a09dc43c48b1850621e60ca8cb88b8b20d443c85c50d4234522e2c8350b8a1d1c65c4879906a3004458837704ba0e4443c8193168e0d3c67e80cd11760f4466a88b71a124dec191851291770d3c3be87f3116b0c8c1c148b1906a171465c48ad8d42300243cc7471a2921761b3854a8fcf02a43f3485181021284079484384124aa406691d8907700143ce43d181024d4a0b7c3d1241100be017816e8ea300bc3a84005805e00123abc02f0ead20d639e801d8b8a0072412c32b1891208e1b082991805205e104827304611fde14c838a8b8b065412e401d8b8a09743fb8817193613042dc85df07222c4c2da86a117ae0df4652869d019a00745c192a904e608243c88861271e1eec250807b04be323c1bc864118b61c0c347401d8d422f5c1c88ca5019a1a742608687003a206614b92e8803b0e4464785750102128400e847d013e4a0c84580f2803b0edc0cf933f0039205e1c88b13102e1a845eb435b84e608241ad458d815212ac2af858c902f0df440b8ca48cc302043304817819a16d48a280a9093a110c3cb877d103e03cc22d807b01020e7464784c32489204604093a28fef1ce465b47e7a11a4a0a2e2c19304bb1714689825d0e7a32d22e2c73b0b89) (q (ReplayFast.packedGroup 6 0x3341bc831b06a60a8408d87c50b2620824fbd2230a0e1e546358c2f0fa216aa4e3c70516e22b445ca87450fc6271c5cd423384660ccc283819109bf1cec59943338e763382119c73b1739076e3828a770e8a1cec5538aa90d3a2324435860114ca2a843f18a26803705140c387050666137c435800d0b9203140ed89f70036159411985878e8a2ce200dc273015608241cb929b06b2269c3cb86510f6e1d4c11586dd25361dfc42d87950fa21e5c40f877d015612bc2b286610baa1d0c2c38c7b08b616ac00d49f7801a17244358705131a232432381310dba27dc2b280ab041208cc5818b3515e60c6c1bc83530542046c68e882093ef4a6c28387950aca1f444e68c730b5630e20edc00d0b9221ac38281870aca076c4f6c9b9139a1d1456d49cd895e02a43a149b98e8a2e9a3a1c11912e605dc2c385850f2e1e5440f88390e85076e0c38565001a17241b284af0d3a26344648647139a076c4dc49cda61a256c7cd83472586063c29f8e771c8237ec36382571c9d137e0a28333030e273426f89ed0322061c34b80ab095e174c06289f3099239ea4f9c65f22dd27b61398209072e141c4d386651a05137e13982090e0a27b40c884af13a60de426f89f18e762cea4f6c273015612bc0c3817325364e6c062879701921df40c780f90aca14fc03d829b26b52736257873b0aca2e8c0edc5cf019a076a199c705030e2424006886b0b9215944f58333276e128c056839725362adc3cb8795002e046440f88390b0e16143a1c45d139a13ca199c86b0aca00342e488c90666173c24c85d510b2216c86d87d70efe233494d80c91442287c3a1818e93d71c140c38a391486286c3a287e31492232451b490993c6279c0c889e5093224224f3c73b1561279639d8a32921302b494d87970efe207c42d89090aca1752484c5870b9e11744848ab093c71cec5254233895e173c11949e18e8a2cc24e6c6511399277e39d874519e5276e94d80ad2159276639d87451769275639d8adc93a71cec58449d18e762daa3ccc16d0f32488a4e7c5a1001a458a4e2c9c50b9233ca4e6c6dd0ea5272e3a28cde938f23245b149c5801a33ca4d6c86b19e506fe4d6844a82571bd409581be93870c8445449c194624a6c52449bd937a02a40558ac6937b495450e49b9815202ac56949ad8c9e0d1a46fc74911bd231e19188c6906309f441844678b3a119a4afc06113591bfe37f895e91c70a5c4c448cd8932238a2d5c3550b55128e46684a285a70d9c169401d8e4a00724dbc91916290a361b7828c90f31a9c43c4237830e08da434c20b10d126d6195869a806b182401a49b18c1234b2233c59b08cd26b63198fb49353154c8c749a786b227124d1c5a90ba905c61ef81708c030dc430048c98d3a0dac0d687310cfa1b2241ac351069e2cca0a2c749028a20d446449a186d606b4399499d8e76318200bc5a5002d05163a4814484671754119899a828b246c46f891b1272246c0a28935254e1cec2e78b890aca175442f877d1522266e0558273270d266639d8b88932f1cec65949918e762c624c7c20f0d91005e0568016930f0dac37887309307046460e497f8e8a32a24bec745193d257e4af8bdb05022d3a4afc27b04e62e1a49bcc9f05022df248ec37506ee2f32484ca9f0cca2902464ca8509322a1a38dc03b267d1bfe141922504fa2d7215ad2dd126e1bfa145c1fd0e36080a0c3c2b50d420a2c950818685171c140a282b503220a2c1b0898f07151fe639d8a808f671cec52f42b5828a0ad414c898d0d0206e4126863d26ca1c141b0838b0322260c4af898912fd0cce5558a7914521f8c5334187830e20920ecc86d0f65061e4848145030e2474145820b06c21fe419981d906c2082c2fe82b3034107661b0828b04160ccc3fc898711920764159897d004524260a28361030e082c1458c03123a06444848346931f4454484c32b0516082c1b086d910da4c5448481a0931b1a7436444b3894a12cc39d8cc893173ac40728dac896f129425b873b1a05260639d8c86830f061c0a2829513020ad44c4c68722bd0ad60a2836126be256c14a8c03056926160dc86c8930305140c3836126be25fe14a836112b6300c380930d10da0ad433d92ef17621b2499f863d071306e41c443af810e0ebc21c48e38b9e46220c3c145030e1aec05d8361052a06441c5914b11c601940f682498eaa0922471c1870d7605140c8914b06c20a5460188e30e02260c34e893b8c7a008a36dcf17029e3d620c3c93b028a0d8460186db23b624ec0a285d3030e240634e863d0d91061e1b086a512fe083c1c581872582260236dc93b028a0d84601893b028a0d8436d838b130a25fc33a8900930b05142e983610db64d7c49d898113071a744bd86c893030d842648a19262a0ad24bfc36107161a940f6897c8db706440a2418786c2132450c838b0d4a061c19586db25dd25f6107931092f74c34477495f8076257a4bcc73b0e8a301a4bbd09b009125d639d87451a1d1c3e15f93f083a7082c0e98969016e0acc387484f8516082c1b0884e9193261c0e988c892e716a400b49718c324efa28dceb71fee038c6db406b89a6146c03580888a37010401e851a80d7019c035918c92df075c2a348f1a332080c47881fa92d71d542744961a1ba07fa480c1ed120209324afc1ed229925761fd85ea91df) (ReplayFast.packedGroup 6 0x151632085448fff17448fb47f786d61a4228ec5b70a3914262e8888c85fb17d4381869d12761b32149d2eb108a1b32146c20b05320d842038685051a26cc149884f262a0bf4284476d8b66197c056929b220223f239bc54d10fd1cae85d818e8d174b94196464786de1a2c30d87368bab414c83b83fb1bb1172610588c089bf4f2436789f8895f17442e244798e8a2fba00dc01b06670ba448d43258b920dc44f6401b802e006c174c19105cb0034748401b8e9224e2006c017095e278419285530036005c17484af05ca00342d0836506664b6c9a88707027e1b44251875313ee4d7c34a43258036005c17484af10d6174c11b839108f2338c456890912e50b9600685a110d624b419289f7105e1e5441c874505ca339a257c01b002e1a84257837d05d221ac34e83650ba615cc2b288cd125a17ec26f8647144e2bc45948b2b0dba129439544df90d61a8434e86a706ca1c9449687030bf604c43b682d91042191c7908f311e32186c3148f2f0fee3bac1f180c51d32384c3ff822910f6178a257cb2d046e0e4466d8beb0a0e2e5a1ebc4a512910cce3a28c6e864b1d1467642e993720d7c2e9801b04ba154c2e69163002e137c4ef854b0d421a741a28333135a175442c885b0efe0ba44d4813f0cb203240c7913526be0852174c35f11f20c942fd829905d20f5c25749b98ba6006c12e85530b9a005c4dc49cd8baa271632c88589373137c4d689490e7630da4d6c333094a1cec55449a98e7631c2470c3130933126441744a3894620ba3b1c57d0ec50abe88a82af11c1261e38185fb05b2261a496c36b22760c9432685fb035a261c31293029213173c66d48a98eda2bc408d8b2a8edb045c08c8c30804300843c846af94ee029c5b844af973a488c55444a3822e0c843574393863a0d2c1c142ed869a0ddc17640178e92005a129c31d1151005e1c98bf704a6005c48c43939d22005e0c88745002d00864208410802f006c25182530726031443585d30aca15cc00b93b7095e43b42648e76802f174c2b985650eda173400b84af13d60d6448440178b9a169455b8a49138202b400b87910f2a348c010476d8b4a0e444e68d0687271d1411b85530b9a21ac1b285a507264edc59f84af0baa216c3b282e526be2be21c9c2370aa6173443583650b4a0e4c25789cd12924d7c621439390d608dc55b84cf12060e4c53744a383221d14129801b094617142e685530b4a2764256929b0efe216c2ea84af1049128e12984a30ba6006c12e85530b9a16942ea885b00360d84129876d135924262d285d510b61dfc48493792536443c4dc49098b4a175442d877f12924a6c5b444ad8e762d3224cc1170d5d094e24c82531235126612986a10b4a159449a88df0b9e12642ea885921b624844594253803612b41298365119b1c1c34e86a10da21b644d9892d068d094e256825303221a74350801b119a0d7c2a58909125b085496189c492131a840c89365119b154c2d285cd13ce175442d877f10b2436c4fe88cd12421cec5758471178123364d4881b8e7629c2256c1db09591fde0c882990fee453418286bb031d12b649682530aa616942e689e70baa216c40d877f10b2436c0c886a113fa2334064818f060a281448484ad1242275495b8aea921316944844a0586c21fda129c1910036174c12985c5072203141b2886b095e22b42b285731cee1afc3a982c50f4d280e2a9894893cf126425789e694031cec5fa49ff8e7631da4fec9f1129227ee39d8c3e804320e40b6802093e704fc445427984f209dc56242758dfe09d24f6c69d0bf619f439a49cb86ce44ea4e2d135031d195609f8654935b1dfc39d8c51246a2d324d4d23513c90b96373865281a70aa419381b505ca49d406948e18a2217f443441d585360752395c11b1351006e470872b00361a844bec74912f923864e5872b0e8a1cec0c38b9b138a26b44f08ce70946337c1ac88e08e571cac4e584a28e57272c2e9872b0ac626da4e7c749162d1d0e3a48b86871f170491d838e8e57272c2e9801b0992061c4e78191018a0034435870103421d0c4f580ab13da48543958e790e1239f24f6c7530c52009c147817c93d716942b289ec8e8716949db89eb0aca02b43a18745156d273e4ec88250156064434b85d3099216940628e7b13e6197c332929b1a061dfc2e7856523ad272e350801a87670ecc043863f0875271e32f8cbe913b0c6c1a982a102362e92256d1450959208631186270ea51bae1af832b219918065d1865b1741162e51080ab1595151621f8ee903fd12b6417929b16d508ce150858b0dd50516371889c8037051400d870504662f143a2873b17de2fc434e88c910d618045dd8be90fc62b92119c14500361694119800d10d617242a281870aca26f425688210e861d145fc48218e8a2ba2256c4ad095e29722a2c233028a00342e4886b06ca1c1400d86a70d3a26344648647030e0314098819f0c52186c4de930d12b63e6c1a392c3031e151429f85651ce2384c7188e411cfe39a431983e3006908ce0a2801b030e1ecc25781910e7615945fa8aeb16be173c94d882b1345076e1b282c48037051400d8191139d006e0a281870e0a006c0ed8233001a21ac2e489c71042278428389ca93ef1d1461a482184e6082400685c910d6263446486470dba27dc5948b2b16022bc42b285cf094a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c36684950aa113e615384f914010f5e41e856507ad162e00b819113ca162c4f1823706c2260c16287f88b171a843d98017032227949d7869d0412162c98687f905420de414d82e90626260c445833f0b8a04e40d386c9031e18f43d684eb03fd162e00b819113ca1a7438285fb0e0615941c882e90b9a08644a48495053618f436644f9894a280a1c2c73b16bd0aae06682731d623abc25f8576802f246c00b401b8d5e162a00bc2b711661a8400b88df094a03343a487c30e3e169c1ab801b003a08dc3828999133a082413982a106f2058a00dc8b3019a129400d85250aa61f741558489027e216442d899d21b61d9438184f90ca6086422083848f8722cc35080170e92159442f85c5046e1c143e1485f9166237c25285cf0d42005c3a4856512922644066869d0036149442f82ab0e0617ec25f87ad075a08644b9932f0eee11048cf4595819a082413981638b2a058a42fc5cd17ba32ac63081c5819a0de42528553027e0712414c27711850aae2e288b313a20aac1e289e910521d74867885f23c215f424447c3995631843e18b888b0f18f42c349db8f5a17ea33bc6890cee1b224e6d2a116c1265e3a48c228d6f1adc1d589838b52154c42441c58a620712499c98311c3045c08d8b10909304fc47047dd8b9a2732298c7db0fba1d7442485308ca724cc45593410ca6265a4e8c74924f1271e3d389b2938b1a8c36440558056015227cc5cf09f112462e8849093471a844db42af86da0aba410c5c1104126463a48990931716bc9ab47ad8cfe1eb2495c5491255234e2b28cca851b4f6414640b5801a2ef204ec0b50139168e2e185a28c170d3c469445f8b36117a0bec17d004d162e2c58b00844b182c92b82270449182e7df860b2035260682d8f3109da421a37cc6210df125e633289c6907700dc0cd883b113125d683e905308ae39e24b9c26f0d824ea407a496fa5f6438249ad03d04463fda497c0ad05420c543de410585420c54082486188964c7a415c2a92521206e3708b108d9f13ec23946af81521aba35bc7451301199e1ac90ad27a90e6e35b839a80ab015496681c88aa315444d146578cb623f226fd3c909be1b3c32b86668e870fac835473fa4fa262c9e54659a4c60baa0ddc1bb2355160615b800d0d42160216ec2dd03fd160615b800d0dd6174c4db8581066501ce03981fe8c771d143a145e784e621822c3c67f0d99156e139917088f3179c4b742e5a7b20ba2153c73b15d5005e3a48934801b003415382e50ab6005c23c455ba16a25e22a8c82b10c90b96153800d0e922edc172801717a10b965ed873f0b022f72153c00d0b0e064415382e5216a1cec5e042a786be23340c882e50ab61ecc0c881870aa21cec5fa8aeb16be2fec2e782a68b0f00343a48bb7119a24d2153c359094a0a9a1b4c0a9014e2d8a006c00d0e9218ec2c3836905ca4a8440d43698c7600343a48587046e0b949508e910cb20da4440c73b0e8a31421b4c5a92542154c34e82990d0e27ec066848910b2436c1b489e9027e1cec60a8c2d0f5a17ea326cc3f078a30b231dc00d0e9218ec3268a6105ca42d440d464d8c7600343a4864d05c91e663a28c228c9b193485a89fb0cb2141c4e846598e762bea326cb6115da141c60d463b8e9200342c3c19117ee24ca2aec6e115e914860fe89451a6112b631d930484bb167412e402180424de21d5c745095909762df83ab0a41003612e9365001913e625280cd091d00360c884f90019154634e86c90cfe0d7c440838b0d8e196227cd0b503aa13e4352864b26a23d14412819106be1a943268347053e13e498489d912ea12dc104855d0aa2141c053835913fe25cc1bc85890f3115464ec85510b0e1f0e1bc87c283ab0d7c0ea48818b7e3d1426986f5076a4bcc16785208f5b12fc3d6483d8e762e8a32ccf450e021b2422489ad0dea45cc05f44f98d4a193427c4369894a033432c425d8e92247c46685d303320da412e85250aa6237c45980cd0d3a152c41e892f003520f625292c31102063c95f81392682271212ec5d3119a097411b87050aca22cc46f899d06f226643e1c2730412173c06684a522e21f143e1857f107a12224e2c9c509111546584873f122d0aae2a882aa934f09cc4d3409d841a02724d3c209134d26e63818219135b11f487c83b50b61261e4c3892b935a24ac2ea49ad87e60ffc2008dc69353376497683ed1b99261e9eb8dd68097012c1de4939a5ea4f4a007d239001e3b640ab8d6e925b001c096437f8ab20dfa46bc5b3105e1e4486d85590ba2126469d8a4e8c5309343149152919b23041b588c91199232e341869d09ed1ba62e0872f0dde1ba41b148ad86b2276a3b1c19f08f9163e09f858e8aaf045c0b385570931163e08b85590b1e174447085578ec61e121a6c0c911ad05e61ba834d070605e43f742b98572155c34486e9034105e60b681788b030dac6f84179822e0a840bc4491893e1242082c105235e22b215cc6a309ed08b63bf93d502ea160415c421d8dde232a0bcc7cf0efe05e40ba82c3058e1604114821d045924262a790a88fff110c3ff48f98d3a13dc33e85fa91831a744c348ad86aa2fca3dec3550f7a1b9c68543118f7a4674082411d823a431c3de411d823a1b9c188438f89a60e3a43fc4cf0a9a240a249c5290925213e082919d2259208623b850b0e5d) (ReplayFast.packedGroup 6 0x340228917160a02f43a38afc808b2c0c02286a115bd01160068b05017a2bf41bb85bb0f7e264c5658a21019a156a01acb1901523282018c21703a221a414480450d42017c1ee81b7006203540e580af049a07fc2178425083208f411f86030c42191412a87050b8a0e541cc8035228e018c3ce87fb09ca15642d292691dd63eec7e040358c5e0e6c7798f7d1f963f6435a80348737149c2a78f490bd63ce21ccc5590e1241ba1cac3950732174c8254399a28e1e743fd839b0a4e0e6476e439ba0b249a47de43998a4e1da47ae43959dea3d2c0a98fec815f0a2402f80d510d2074402286a1036e06e411e80af0bf908f606b85fe83970a2402289710729035643481c70512011435081d100be06dc01885fd0992041c9f9403183a20a2402286a100be06dc11e836d06c2082c85b8869038e035c2fe85ff006214bc0dc80af0262041c041c0d5033100c602282890d4208f40e8805f036e21a406b85ff06824a441ee836d06c2082c85b821704aa0bc40fc81ed049a191411f86210c06188c382837d0eea06642b78131010600c4013905320fe49ac7944031839638bc0d7879d0f4a43bc1cc85d30062451c72143999eba3f6c4af904a83973f147198f8d01da44ca041c3990736020c24885a903961eac8688773106516a67708e251ee603b447244918f6218bc7bc439b9c5e06bc3d2879f21de21c477386310c5e0e6c3b98e3e8733009c8ac8e2f035e1e7443385a9039617ac7f584ed1de106de0db80870a5d017e14480450d42017c4b88642848b1ac482a405f808a1a84144823d00be21a40e88399048a4a5c6a7439985120114126850303721a8411e805f06da0d8410590b710d2071c0cc80d70bfa17fc8b380af0262041c03693ee80bf1244434804505121a8411e836d0692082c85b8217036e09340e8823f0c3207fc4a2830f007a01ec31186030c4219140128f4304aa0bc40c687050b8a173c11b83990baa181c04181af0f3a219c1cd81c9217a017c7ab439b9c7a3f247ed80ed0735020e7c28fa11f4e3ddc35c80828c0f17ac13287fb10ce181c8a38f810e123dfa303c5d31ef246047a045d58a9e23722e9cf2320e649ac7d743998732349c0d7879d0f4a219c87785d307be0fd41d484531ce5174e2e9904b1eae46047ea45d387d23e247ed45cf804e06bc3ce88670b9e17547c485d31fad17567b0906523023f7a2e9cf8907c63fa22e7c5a90bd613842a785750dee3c9a2d4cf591fae257c823452f8b520932248c6a1098d02be05781a0859b1cf45194237859a289411b8a26859b0b3458d84a116510b36255849d16390abe39e8afa84871a041664045855e1a840e8804504860a24434896703f607fc1b383610692032424887050b8a14bc2e6c73d0e8e2d32297c73d0e8e33cc56285091a0512462488b190e722c5a248c3952296010c0238967013e032431f8f43098e14bc18787050b8a4a0c3c890db0b9a23fc08b8c1b0922308a2e6cc93182e322c46b8c888a5f30942978c94846f12ac24b8a28808b21a404882890416173411b824b008a030211bc681046d1736144886903a2082c04889f5262a452c3b884e9036e16a611f861903fd08f6105823d2181169e19085568b4b401435a86b120b2416c30c823e8b271d046704513869e144c9bd458b852e1a1c5d845818d421aea2b8c26f1c6a088c1138e288acb30f43ff8c428aa700345c28cbd193a1fac5ec4551930e24ac2a885d507ee41622a8c4032749141e6d28ff701d6391a27cc0e51d5112ce259800d248512de28d80e701de3582259c00d151a291c1388a5a894b09e452f4489801a227a243c00d0e7a30121ebc00d0e7a2a32091c00d024501f6006807c870b0034546807d18410d8e9f5865d0cb62e52172c27316f9023e006808f14b50ac6006808e854f1b744c5423784160ac41b1421d864213720d6c91714fe317c99c8c6e830f0d9c0da867b2701005e2698f45043a111c364400d802e121c006801797ee0e1411b8918801b0e1411b80170ba6249c4db83d7054e0dac887800d1be21a8c4be81ad01521cc432884a5245e0b9424481871959129611b838512fd122611b863a87af265c3a58798846f160411b8385002e22021d5c50d0ae10e1600b86a100190cce18e876085d34b245be42e58b4a465c45e848885574f3c2f2417b969234620b1d08d02f5005e00b8163123d0a9e3a289ce82c7058c11bd0b50665058e0c88017104a12dc0b18237002e20940c883ab0b5221943bf885b0e761d142b284891a05058e0c8801707561c140b185c4846f276435b8236838b21fc55b41638b9a280a00bc01705ca1a8400b81910b16058c11b85cd09f2058c11b85cd002e162c0c882a7055627c40e289d2855708dc2e682e90aa6238c2598948854f005c41181638b161a8400b819102c60a9c5008385094a173c2b2855082c70aac2c5801703220f5c4ea89f113a60d4c1398209094a173c06682a106f21f142c9816287af0aac00b829b0b160f5c41e84a50b9e15944a443d786aa05b415b82730412141c43280a713fe1e4408b8edf1a3e181c69a42ab802e0a6c2c5869d0d42064438285fb0652171431e85cd05560a9c5008385094a154c2a842ab8b8a0adc2e983d713aa27c413982e90aa612943d682ab0aee1aec05d818d025a251a1ebc5c50b9a0f5c2e689a70ca2)) (q (ReplayFast.packedGroup 6 0x222c0c887650ba60a84189811706aa16cc9d887950fa20b1c36e89b30e661cc42e0889d104908b60b6834b04590c362ff830d003d08b6053822c88b70ac4083434184aa023c194845b06820e2a22dc18d06524a42229c443093a116a1c7c38f0a32114c3068dce93231b9c5a049878dc61b9c68745718ae24c3a4c1c983111602b42e949838156029c303497d842e25f492980a7163525fe14b8ee8928f397470e81571aa105764a3815d02a635324a3ce0302ae352a00ac947002a3b640ac8efa9267393c70481531c350ba634482e9014e2c32470c93311c22bb215cc2a7022e0ae24bec68924a525ce0ff8205060649fa324c5e50c91257e25886891c21239634d813111ca44cc7894949a04a40bc1f28db6928b0c8c18d801b14e524ae18b831d10bd249e06a86e30479247e2bc88d3208923d614c82b0918f02d413b874891871e6413b84e48e8704643b04689815202ac329466b836a092c942939f0ea9175e19385d68c8f3d546db81572071183628c83e91bbd14661c7845307fe0f9c6e84453880610043a1438f93524bb420283ef20c905262dd864682830e3c0a4860d0281113e815903d08a639821cac73900d90e3e0a4838f07ee0f7c6e8438f9b8e0fac825406d80da327c0ca839480db0e540368193166101b639e8cf300da0e543828c6f071a339c3f187f7054d0e362dd856909a60e3c1c6406d99da0e542ac832302e6041c39e8cf30b76047c3fb8b9b018a0a9c053827d022e21fc2ab83b319ce04e41bb818f17de099c0e38e4f00da38221d9c34f0cd5083e105820f0d490ae6153811b167d034e1b380d2838b04fc2ab4107918e2b144618bf714621fdc15382b9020e071215cc107156e230c4638ac50b760e440ca8193151e28c49bd87950fa2047c3fb870514920a9c44e8a7e820f113c46188c7158a16ec43587c1023e1fdc547819314920a9c518831d057229fc0bc82750d4613dc0af921f0b96147c28c93ed06fa041c33c812d0d120ecc26342b99186231c562886b151e113c3fb82a7063a064c51885bb023e1f0438283910ab2155c09c818f0b222abc1be88f5057212f413a9301153523d646188c7158a1c141c8844f032628c44358a8f0fee0a9c18e85590aae04e455785d1031e05b42dd811f14922a9c06281c70b662704056844301061e6c69184cd0b2d113e46188c7158a16ec2b785690722065447a8139027e29fc0c9818f146217740b6910f054e047c08b8f431492247c55380c5038e16cc4e080ad010601b43cd8d1d1c1e133427d8e110a56165c2278e0c923f1c0c15c84f50d7645a44d648f59186231c5628569032a2a3c19183910a92064c51887f7054e155e2ab857b0931231e46388f4923316ec4d548f58e7a2a3a463c195118520c608889ee90572a6c5f2827719251de674987778f8e063a3a2d2eb11e9111608c84448e470d3c4df46538ca6065456686530e8e1cf456d8add0d4223345638ad314362b241bb8277019a0e4c3f687ef0fe61eec3e7877d04be0f4419e8acf118e22dc56a46e5864e20aa1b1c3631751198e07c908b02e90a3e2588722811f0a3c14d8195011d19864de80a715c915f626086cc870b0c8c19083848acb1adc39e865a8a5b187431186cc88571cf445e433b8856010490442a78e8a246402ac74514de1b94628833b186a4a845b4827d00aa1774191819315f20a9c9bd8c430ad215bc61e917d189230ac2508081078a40bc80481f31b990a9e3728c51067630d49508b690e8a0c8c0c98af914de16ec3ca877f10721fbc0d582ed18262efc38284f50572312439782a718850cee02a87450646064c57c816d14de1b9462880a9267216cc3c887970efe1df43f781a316d209f40d5928d0cc2304c19d8c2b0e0a15bc2b28c4880ab1d14191819315f20d3c537837b0dca31442dd85df092a068c5b480a704fa14b461a80c5267220c4878879701920cdc1bb83750efa1edc0c782310456304c07c8a0d0cc60c2c02a8e3a8a5b1d1453786e518a2068c5b4827d03262be405385bb0bbe1254191834f097a30ac61e85670102237407c8c430eee1de400b88410efe312491185d1078a15f4296491b807a4cfa48cc19518451b963a281950e7a308a006c00d0dc9040600681008f2700343c9419d801a067248bc00d14f923fe0068a5a91bf00345ad48d7801a3012461c00d158122f60068cf0916700345a5489f801a3372445c00d15491d36006874c910300345e54865801a2c1242fc00d1821216e0068c6c90b30034632483d801a3172419c00d190920960068ab48fff003467247f9801a31e23f5c00d195d1f760068d0c8f8b003466847c3801a2d0a3d9c00d1a251ec60068cbc8f33003464e4771801a32423b7c00d16cd1da60068c328ecb00345364761801a31023a5c00d188d1d260068c208e8b0034626473b801a313a398c00d148d1ae60068b748d6f00345d946b5801a2e7a32ec00d1731196e0068b848ca7003456c463b801a2c8a303c00d165d17ae0068af68bab003459e45d3801a28ba2e7c00d1a0116a60068b368b4b003463a452f801a329a293c00d158513960068bec89230034573439b801a2f621cac00d19dd08fe0068c3a847b003466b41cb801a331a0dbc00d153103560068c28815f00345f1405f86b21dba022c05f15fa011439e8b0880bf00340ca8b04808b) (q (ReplayFast.packedGroup 6 0x4ce43cb877d015209dc9c3873d19911d4e0db81a3015205cc0bc81b706f61f043fb802900aa20ac5f28b8f063e320a2c4c173036e01b439e87531989160e1a783750632160c13b83830fde1dfc99c85890e7a33122c4c34f06ea0c642c1827707061fbc3bf9339036e01b42c481730ea746943e085d30051160e18c8179036e2f945ef93390efe1cf43f78be70356160a2c4c34f06ea0c6413b83830fde1dfc99c81b70fda1f5c3dd837b0afa330c2b4833919821624475457d8646144a19bc73d17cd092e8788337115905e60db86a10afa085c35190a30e8e041c39e8cd903261fdc2938c2b0c160c7c666817909ee092c28c8651066e13d4456806c8afb15f40db81a30e7a1a843a38cd88afb1a843a38b8e847b1a1c2be41b7836e1cf43a380c0836f06dc1588d43064a1cf411e47438d420ac2398c1930a4d092e08390a304951cae2a7811926da4de2394c13f062e24222ccc5990bbd1bf650f868915e10da61b4925e85b30b6417946e98d122cac0538b948d0b057470946719512233c53043878a4e2a0c51e8a93070e2942006c00d0e8617aa31dc9390ee918a689a8d910cf118364e4818e8bef115c22a8f168bab3d0c3bb45d392fa491a2e0d1cf0ea60bcc0cc458d84ee22d22c4c33d255d160e8d28b508ac709dc92845278a4e2c9c31d80bd16160c8c3a38b250d424694571865305da1fbc3e785630a32160c59088c915de22741c68b1e8b07158c28c863b0a4e2c9c05e8b0b0e8e2c948d2865306461a8457182ed0fda1f5c32a88cd15dd158e31d8527164e02f45858747164a469432986a115c609c438288c111f22c8437b81310aea156478186c70f81149e31d873d032a2c2a28cc51918a6065442c45198a321cf463445198a322fdc57f451990b216ec3a38c6713262dbc3508bc3041229d413e90a10a32318c87888ad23fe47ca28cca7510b216ec3a38c6713262dbc053827d0d4242849a683b3181513961de88bf0775137639e8cd888f70ac40db4407a13a189c0cf8501088e0ef2057c519011f023c44086e3032212442da829e811f023c3718191092216d4190811711fe101c23d882f09ca1e5415887890e061a7426e80230f5a02ba28cc73d0735101e15886a11046237a1ebc19105290e9e03e8294872f1b8c14f43898d4e0ac2165c3551ae10a560cc85d3052a0b2c194832b0eca1b8c2da829f122d0b2e14a832b0a4e0b2c2e9435386520302165c76510d620943f1887f122e1c141c842958596149c1b2838b011e095414a83530d4e1a942fb85ef0c8a21ac37e875286a7149c1b28107067f0b1406042958596149c2e983650716023c46690b508b6222c1cb82950e610b2e39c810703aa174c39c8107140a1cc43b286e3022e11ec445832106ba16d49da829f0f2a1e6c48b87d111421c0c16587290432069c111829b277215c218ac5d1074d0b564c382a6859301f41eb4299853209cc35c83150edd0a66440831501690a3609c872a8017002c0cc40c18182002c2b1424b814e0eca11cc09b068d05ee29780cd0735048e34489830cb90306005845b10661ec429381230e7603043d985cf0f62149c0918833062e0cb4350869d11ae4c3436480cd04c2116435b40c188b61a8441488d68017116c00581911166048c39d85270d42173c46b80c1040e082435b836102cf05ec1a340c19066235c1bc80cd06260a841aa811702da0cfc0d380c102ea1e443cb87bb21b61d9c3be855b0b12214435b8921047a238c45e40c1813e02a405388bd0d6e1a1c14c824c8017116c466845b001608e4203851905aa087c15085a91136101c10f800d051a12442ea93d90c0e0d9414c838b061e26cc36e86850a32127406680c10ef64c344e3898d0c5218f40dc809f112e07fa060c2990f121f4416481a70496093410680c10d76063c09c856102cd0b563e985a113661b74146889b27b20a7c3b48761016a02a42c6811902ee08fc3c987970f2a1274066877d107203cc909807b0e961a74364930d0c820e2214fd37d0b5508e622d800b080e0d9414c838b061e1f4c2d0889b13661b749ec828d0d0a14641bd885b10be21943fc888108e202a408b835504721e5c3ca829f0efa207c3e882d5059608340d3824d018216940129387256a01243a6884d0f45002e306821b00160644432421b8322194a005c60d043e116c9ec821b0015087e0c885ea843706444c1400b86260a84306845b0a324f641b281910c0e0314374820704120d1c047810d0b521274221800b0436479c39986711f36006487f421b86a616842e0845d0262003440e85831c11002e328821f04361d4c7138f9b0016482a374c19106a60c4c150875f0ca21d4c8f386dd0b8204c40068d1b058e34743e68edf0dd11d7e0c883530ebe205c374475fa7b2064430387b90ebe16a44cd86e98d421242306c45b27b205cc062851906ca183442d885f0d721abc23885b3022e0d543cb87950efa207c3e885a5256a266c328808f11021d4c1c586e90dba0c3c09882cb04463822306c17308b614649ec860d0ede197423886890b661e5c3ca881f0fa216ac36e87530ca24ad435a460d88b6146430693d90ed24a6c3cb877d27b21da411f899b132f1a8405a460d86b2116c9ec8173130603141b282a10626045c0ba87950fa20b1c36e87530e6617040989215171514669ec8365122e) (ReplayFast.packedGroup 6 0x382c353869b0e4a0d4a047c08f11ad09762ac89c2847f439412e823f10460ac212ec25d00fa217c1bc8743016908fe12e807d056208fc42f8379132d08fe19f834300fa1dbc11f82db0e764aa43cb881f256e1da43be82b121ca0a6c1c7834101690e3e066827307a21a744ed801686830d04879433f85620b1487242db85621a9c872872506ca0cfa12ec07d21ca097439d836505621a9c19f425d80fa10f405a825d04de0b6c3b78843047d0b6e47a90e484bb01f421e80b506ba0ac411f869d019a4c643b7825d0ed24514054849d111a1e5c1c785d10efa005c3a580f30e0a1b2403d864112f50976872807d087a02d4158823f019a4c643b78a05061e0d7412e89890ec234a400b425d8b7e01f421e80b521ca0ac411f80cd0d3a1c941b086871312005c1c7809f049a093c22d877f05b604440dc898f22ce097433c438f871e4a0a22dc8270d0e01f411f80cd049a4c4c00b89e9130a1d2a21ec8790d42116a10ec117002e0d540ba87950f12087221cc4d7241d0f5e08b811916c9089e3f482271c5a088c73a42278442089c7d843a78c62412a1cfc82f022e43da1c7d08b10a10e1e46985790d3604c4080800d1e650d1607780e91cb50cf607280e11aa10cde4a4921d1b660fac81142e7887a0e3c00b4295889e395c2288e5a851b167c04c818e828310e40a08016845b137c00b422b856201520dac07d00a904761cf801681ab14d42c2853280ab0f5c2448bf70529008631085fa802f015406a8a8301aa015400b8c95045a015406a8021191e04742938017192a0d743b886a119161c145e787010d3a14641bc80cd036a322494784c1043215a464693790f221eec49d855b0d9a0a5c5bd41b581aa01540108c8f0d3a1b2464586a1179e03343808705023a149c00b8c9506ba49ec054849d0f921e5c3f38b7b0efa09bc98680f304c224ec03d868a80430cdc02a80d5004204742938017192a16d41ae927b01521e5c40f81b51926195c64541b58042047429380d500aa005c64a835d24f61e4486d86a119164b545e7402180aa03546448525004204fc28c81b500aa035409c818f0192322c2e8811d0a4e005c64a85b50e3e1dc40b6873919261a7438184c10bf608644dc83b509a2027c22092830f22436c24987e4836b015406a8017192a1dc42ba828c8043015406a8c8b0ba204742938017192a0d740da8021191906d602a80d51912005c64a8337045a015406a8559191617442928017192a047429386a1179e1a7406685a7182e08ac5bd868706ce152c0da91230e0e27bc368811122fd06d61a283670bf606d437a82e725a20c3c418422b80aa035434e86a1179e04742938017192a16d41ae80a704e60824911931b0cce1e5c1bc86510f6e146411585fb0e0624ec0d3862c866f015406a8a82851b4a3c116c7391925005e08e852700aa035400b8c890b661dc4116910f182e0a342a48569191e0c8442484990a3204e40d188f9031e2dec6498a830192138a146c05501aa1dc43e08495045a443c60b80170b76047408f8a83071a2dec2e98c8f00520a341408c92845b015406a8c8d066e305c02a80d5023a08b4293401780aa035408e8527066e305c00b8c8d045b1f8c43f85190e0a323a00bc05501aa1dc411687c125422dec9478c9315060a0419b8c17092a005c647828d823a149c06a80551506029c08b83210ab2017c2ab828d0f2d08b602a80d519161dc42dd811d0a4e08b48878569182e323c2ee858f0a3213d412f923709ed08b606a8055191a152408e8527066e305c19e84cf191e1c14116433d823a149c02a80d5066e240c60b433780aa03543fb877084bf13ec486422d8fc614620e5d0d3026103560ca80d4836f1b8c2d5412d8152449206ac47b039608b428c87050f8a174408e8527036e035408b86a10aee49c419085a70272063c05d8581025a0ca4786422d823a149c0db80d5022e11ec35382f106260a8406082cb0e4a249a0dbc11d074d05e698a933c823b064402a81930ee10376269912e80ab1d1c0db8193070e06dc1bd852700aa037408e83770e7a336454e928f04ee15a43828ccf2246144a08ec05502f20cda06ec05502f20cdc02a858904ee0e1c0db837b06720474947854909820ddc02a8527069e15d42c687ed0fde1f5c3bf80dd040e0cf4104822d0e7a23ac28c89b91396027c1d98c2c845b2e4494188eb013e26e428c40dd84ee0ddc02a85270fda1fc43dd878904be0324066818f199204e4191928301ba05a208ec4dd00ab149c1c38179036e0dec950811d0672158c1bb858310562a6c5c7822d0fde4a3418f87f700a9160e1c381b7251e232c2ba4563870e05e45f2934d11962ee443f8be0823b0e1c950852702f21c1428c856314a22f945a8934d1196029c5dc811d17c1158e1c392a10ac61c1428c831902f24284293834f07061fbc3bf8583153608b61c392a1171e1dfc116928b00aa443c6664583836e149c1a7838709824d343418df911961a7437b866f0ec50e1e0db87310b060e1c2c4c73d15390e1e0bc858314a20ddc0db8107152605cc1bd85bb234a28f41c3827121e2194418f873506d6298a2c1c5830a3216243a9806d0e0a1cf466288f90ae91d4e2c485830a320d3c99c877f0fde1d4c3af858d86ee16323afc17917ca23e438285748ea705e43af458982f216243a9875f866e)))) (q (q (ReplayFast.packedGroup 6 0x244868886703c6007c7b9800107b104de01381550d663e32084c1551f1a01e4084841d1f0e18bc2148f8500c215b400180270d660344713885703f904260aa820480c304240308f870a76464a084c07900c23e1c20e83aa80c310cc7c2802702aa0f0c0a08389000601940aa8f8d0c5e01e40438055074209ac438886f21a2219c3b98e270122007c00080bb10ae09540e68f7280031dcc713800100c205c488c8f3b1f1e1134084896722aa0db409b426b82aa3e34317860900f20f74253840900c2018c79d8f7304d6075a1d0c62f0c12201c40590d110e60f74258857309c20e821c4c43302aa3e1401380791f1a149402a83890c5e0f3c1e58001093a129c4d8438980f205547c6862f0c12202c439838907b910ce03c842902aa0eac0ff841b84d625ca1d5cd8d004e18b474a407982aa3e3403c8d8d07e23e1c20d807902aa3e346c68403004e0ff47c283f11f0e10cc230846b1dca053c77185dd075510ce0aa8f8d00f236341fe8f851d4218e203cc1551f1a01e47c291950e123e4203cc1551f1a0f8c03c8f86883714f479d415588363e1c0aa8d8d0866148c2fc802707be3e1419d80410ad21ea400145f98bba148e0aa8d8d0866106c7c385231f0a0f7c01386c30995148e0aa8d8d08661f8477185231f0605444ab8f3a8a4705540fc8d8c82ab0554013842d0a46020402a45238c6e055620d8f8707d6195c2b685230c663dcc0f28f8302b6055477188051e75148e20d8f8707d618fc32384271f0a00b402b85f91d2a19bc2048807101a43443b5926101d6389c309844d0a46182a309c6130a6519be01685f91d2a0fac02b86610c2614cc3fd880310ce44743b583cf24c203ac713818d10ae3cec8478f728c27183c3098f8f1f2219141b84661893a126c08346578456191e20d8f870c820faa305c18d1e7515fe0bf93908a47464431c441b8a46106c01345238bba15fa20dcfb71e76106c291860a8c73053c77146378bba009a2bfc5230c723a542bf86368c73106c7a14637804e3634316c0e500a9182e6c683f7029e3e143f08ee28aff1b0c115457b863203de1bd873d0e8e01b407b88bd018206d49a1870511f21da4303833910fe1ffa07bc74700da1cf48d286a117e20ddc0c98835166633845548277019a0c8c289838319d21fcc45b877d0102128407b4319947e0c643f687ef21b61dfc39e8747173a01b432e86a116a62fdc466865317262d8c9bd80cd105e2e542bf857b116e128424743198cba28fc305873d0e8e2e7403685bb0d3a1a845a9837706320e0c1a4938a86331d1c036873d173a0c6418f8b7111822d8a305c2830a2a1a8403645f79bce41fc1f590728ba712840834445888a297a2d3c19500a9111652b8a1d14a6111451a458d902203c22c4c56f0101160e14680da843f08fc10f456787e637822a6c7cb08111176056866508b9147625d819f0a390dc63688022820b160c5428df100aa0414271854d0ace13841b8836b0ce2288a2c1c055020a138c2c1837106d60dbc5118a61109e28ea2c1c69100a904160828bf71445041602a870514e604142dd84e10b061b4433b84d70de224a22c1ca8500aa1c1453981050b761384368858309ae1cd4378836f14c224bc51d458380aa1cb4348410580aa16ec3978507242e1ccc5308a2306de28ec08283390e0a19dc539892f1509041602a85bb0e660dbc51d92171446141c530872f062204140568a7309ea2a122b3c6dd0dce1b8453085071521158e3508bf48abf1cf459d45559f7a3ebc1f08fa68aa3401c80683e12031150e80283ed200114d6822902d07c240da1eec3dd0c710e861ee83a084cb0f74132453387ba44821e7c3dd079d10261ee914087970f741e540178812005a205c40b002d0fee1fd801687fb0ff400b43f987f2005a255c4ab002d12862508016893f127c00b4497892e005a293c567002d12d625a801687ef0fdc00b43f587ea005a200c401002d146e2aa801687e30fc400b43ef87de005a1f6c3ed002d0fae1f5801687d30fa400b43e787ce005a1f2c3e5002d0f8e1f1801687c30f8400b43df87be005a1e3c3c7002d101620280168807100c00b43ff87fe005a28cc637002d0cce1a5833285fb0a5c17e4035806a2a42256c4bf095914560b092ca8a1f3e5c3a24417882e1de2121c29704850f161e289a08217150c085433b8c3a0cea283c919036914163fb81b483a70db40e944fd84fa182a27ccf2b0bee384227bc0131259138e19c80bd0b890fce1f9801682b3056432344df8abe005a26ec2a711462e1a26bc735118a1cba268c33923ce17120dfc1bf0b3d02060408016896f27a400b44a98cc21a245a94493896e146c27c8da4868b141c1a2933489130da437e447b8b7624fc2b786430d7a1cbc27b84fd246d0cf69ba833d271237ca0b0c27d26b1055e0ab895d1eb105660ac81611ecd0cde19b8016887f154421f801688b712a400b443d86420a9a1e8c45525e105666eb81591b050f162dd81b48397473c0e5438f8d4e08aa039c07312c10d4e1e28016867f08fc08b817302460314194833f0642382a19fc329047e05cc09180c500fa0c8473185150a1e14140ed8e5d0ab217140a5828d0b3e25948b342db847e045c0b98123018a0c84353807d033204c470582db1c321b8c1a942db82e601f4098823f022e031409181990642) (ReplayFast.packedGroup 6 0x352058c0b10331091e28d8233810205a2058c055037202c210dd03b041740941f1902e840b002c36640b183c602c41c780c0816308ac248807d0bd6078c432829b016216a406682030f8619542e887db0eba248425b89890c0d080e34e930d06c20a6c4c6895b0e0221b449d8243068e23bc01d93730ea902c6248807d0bd6194c058829b06ae1c7c0f1886506f20a842d4869d0f92165406691710c0e12843df87ad0fb21b2432a87c283c716a4194822b10460b1414d865306860d7c1b283410bd622cc19084910dc6015413985ed0e0a181c1be87c3033a3fd43d6835283b70fe41f0907083b316cc94d910108b9074e0668458830f082c1b392e1030d06e6350822a82cf0dcc0b341a79b5a0f94802414587de0f846d341238aa2150c1f183f9201503963cc849d0a5d023e00584c480c3048c353808f036a048c10f8355022e05d43cb881f0182018494c839681b3078c060408f836a087c1aa811702ea1e5c3be82db067e076c371808f01ca1ada055c57b0f31003e1c9838306a21cea005c4c30016066426184bf00aa003c0058385036a02ac06c89a30aca121c17687ef0fe61ed43be80e506b610aa072c8bd1336173a06cc6a70e4a0c9406040ab80aa1254353865b0f3214bc3a480ab0886051406086a101970c942a940618b4a216c95b86b880170a6c030909f00160a6c00784bf018a130c02a81230c82394403083290e2e391a030c29b001e190400584c300aa12fc35380c10e4a064406281231ca21c5c38a87091c8e393c06c8e54801f1a840308361058a130c02a8061077e1a9c0608725026e12fc10f8191253208bc066800b06c20a5c320838b0d7e1a740ec837d0f4e1c1c36b86d9068e083443084e1034e036c0c6808509ee003c7a88db10842053c77e8f051dfe039406541a78e4a3acc37187151d6a3ac406cc9b50ad61e9a030c4c301b2069c03081b90a2206620dcc20b0bfa0acc20f88b080c3069c06c829701761aec03080650d7e25aa030c29700c2190498692e5065a080a0d3c061034e06e4261800b0c82074c35380c105920cb20e9c0550d4e03041648207052e080c102930d1976091c34f81d2840f24ac41e83130e9106e626186a700c2030400582c9052e1904217832d070a3fec38a8ff8834f130c0cc40d9898622ba030c4c3115e0a5c3208061033a06e44dd4061897e018432086bb01760a5c35f896b252e06e40ce4061852e082c01888690d7e172406c84e880170184261826f0d4e06440d38725135e0ca400541a780c2130c0ea86a1097e0154137813704e6081c6018705034e0d242e280b10d6a0c5432e420780c2064426184bf00aa075410f86a701824a6411782070436216a117c5a5072e16a210dc4c300aa01840ea86a1043e1a9c0608357026e09cc0c8869d0d8609bc066820710ca1ae444681d9095d081e26180550d4201840ea8137019a12fc0c886a701824a6424a821f0d3a1b0c13786e3040e17140ec829f016107661b081d8840f04fc2e886550ab214c20ecd30d0322075425f86c912b6090c0dc89f503fe021c0ec41a784de08ba058c191092209cc10d40618d42130c13786c300c212cc34e85fb048606e48b68199031e02c494b80da80c3130c02a8061107a09dc350888080c3130c1df83ab0d4e030439286c304de0c4c03086a109660cb434e930d040609843648425085e459c28f810106fe4112030c4c3097e0efc35f86a103321a9c0608055118612cc08883ab05420c4c1ab871f04de0db4030824d049e069c10382c30f9a436c39e852f02f60e6c119910287570eac02a43bf898606d21d5c6a1118d0e8628092d28713082c9bb433b857a3cb2165c0911a910a6625584a1113d09ae1358ec11d920f8c769426b84d63afc1fc8eca84d70f841f68ec283fb07f473f8e7307c239aa0fec1fd1cd20f8c73841fd87da0fe473241e3836a1c9409b829904e6194c3b786b90dc60a841654079812a01e20e6cdd507be37720cec69d0bf505c6023846f229505560aa827d04ee2d5a0aacb8104e62f5209bc08f0169042616a8283115501e6231844a80af01e420b807901a218740848057008e11d490483bd09a6470a084c3d300f1015e068805712460e9442240d181a210041f98da681a336ac1fd900280af3d0c02b407981a201e41f783e10846369a068c0791b520fec211900080f301e46d583ef201101e61f384011b51015e50c805480a7064c02a400180a610c4000888880a7014c000851b1f15014e0008f8b050e3e1c1f68f8d07ce009c1f08f8524960cec44885bf08c23d1426840518b32151a000c079000210547c384211f0a05547c6805100a6015c08480e480af014c03c8001085e36340aa8f8d08423e1420a8f87005a18243178533089a015c40580d080af01e400084211f0a10bc6c681551f1a032c2708053082a3e1c02b862f079e14942b940d190e60342084c4bf05610396304862f21a221c4068c61107b901860bf817880a7177400040518002177402a400182aa3e3401386b30002363403c80610ada009c0aa8f8d01a23a540728051033a3e1c2078f850c1200b40298d8d00f205547c68f730c6249841df83dc81a303447b9800102aa106a068c00102aa4f12000c10900f201842b6802702aa3e34214841d00063e147c380650c1218bc09b80d107ba389c438886f0076)) (q (ReplayFast.packedGroup 6 0x7c0c4802b00920f4c3e3836121d6004c03a802d22fa421a016c1890c0618fc30d86190c3e07e400f80490f8e0d841e9863d03ca015c068802b21d6004c03a8149005a01641d488030eb245f47df922d218a06c47988e81056e05fc27b40598c7e18f430d86190c3e07e40f2805701a2007c0c4802b00920f4c3e3836121d6004c03a84e100b249347b84059831218fc30d86190c3e07e400f80490f8e0d841e9863d03ca015c068802b21d6004c03a81490c3a016409a917d1f7d0166270879d00b202348be89810afe3a0209ac4e1005a43ac00985ef0c0643140d882b722fa15044c08e8100f204d20a4d17d1bc101d630183fb1b2a36846c38de90072095c27383a90ff6200c02c8759011a48b40d88d5d1af60adc4a1854123da04d42db822a8093034431e843303f2187c30d804900ea364c3858d9680eb015c358802b031207940fc861b0c061aac111879d0f42219c43d83610bc619a42f487210e4e368a024c02b00ae038c03a402b8312034400f805703f218f431f804900563a4c30c843308d50126068801f1d2607e430d863d009235a415885dd0e163592024c18901a2007c749805703f2187c30c861b0c7a18fc1fd802d056217742358ed71d3e0124358872704461e8443d81490bc50626068861d0c3218f411585dd04f2416c385818884f3034431e8057003e3a4c11585dd0c3618740fc804300ea038c760870b1d8901d631e805700571ac4083401f8c7a08ac00f80d103f2187430d80430056413c38585dd2091010e6e5870b0bba3712015c63f0c321874068801f07de00ac2ee905a805718fc1f7863d0c36186430e861f00ae034400f804305e617747d293e30d6200ac024879d0f42219c45390bd04f21d32021c1e503f2366c7ea83ef08663f6200fc63d04560a1431f801f07f60f9402b861f1f5a18640fc835b0d561e8443d82230c3601d4837401f80ae07e430f86190c36180c00f8d8f1baa374c01c86ab0f4a43bc0218dcf09ce0d841d4404381a200de2ee80d10c7a18fc265401f81a207940fc863d0c7e0f8400f82c51b3e0a14265401f8ff61e7401b80d100ae07e430f86190c7a18fc2f7860306c210bc01c86ab036234ac1d48de1056e3574270813302620aec02180790aea15e42de92f7003d10be0fc84331b250b1631e82c480eb0d843588074806f015c0f281f90c3e186430d863d0c7e12bc01b8475085e37546d184871bd112be6b98d6d1ad635ec01c848780921e74162c867058911d623a84ed01a2015c0fc861f0c3218f431f8d8f1ba60b0411184ff0da511d6276803703ca07e430f863d0c060d841d487fb1006219c3ac922d058a362a1b0c44d0c7a034431f84c6850b177406841578db6370a068c0d10c3e106c0fc861d019e009c02b81e503ea186430d863d0c7e180c0ab8361050a376c6eb804909ce1e9487783a9029208aa142c15708ba0fec83c8f430e7e1ac4142415788ba414482a8dc30446137c3e3815688bb11748288dc307de411a22ec45d07f60f94831445d9b9a0f846eb424588ba4152068c1e501a207e430c861d0c3e106c067802700ae18f431f82451bb625dc23a42458102041c12286b108b911d66e68d9d058b42f412a920681a318fc8be40578c3a07d40fc863f00ae034420d9011200645f42484057858a015a219c5dd04550b162ee8432834f069c805405783ea07e430e863f058a015c6d6900507ca105c805446fa3da0f4a227c46f020d0d8e8fe896886c337741fd907a829311340fa81f90836186431e863f06c60524903896900620d841b3832c86c7187c22684c7004e047430e86190c3611d41798457089a131c08e8a13090e113c0628363044612466d583e520110d8e2de844d1426131c30083630b9613441a980811b99121e7a190eb26d2286223ad0151bb611741e98f4321d6172c767936901c605f4521446f8e8e2a42235cd6707f63b5222ed06707ca376a227cd5707ca39ba1adc35b1ba60f846f044338c7a08aa217cfb307ca365a20ac4151a1d0a161628fe7050a095c7a18ecc885704fc123442586322df220dc6190c3618f431f822b05e6106c25a849f0e722ac220dc63d0456186430d84950c3a18fc31a85ef0836109408384ab094201b423e83a5013e15240cb8b390d4a4a0c3758795054e1d6c19086e30e3910962e9841c8843173458b441d8e7a32a220dc22b05e6174c68144158e7a32c2204c40907be0fac6e44409a09a0fdc6e94315a32605020eecb330a2633a2025c04b03ba0c5400890ea87fb32642d78b0c87b31c9c5d443d79af20fa46b943d19bc20fac83643cb8dba141a1dfd283273216bc5fd43ab9bf21a0c34e8762839b07348348ddd07ca415a1cdd07d07ee37921cbc3f507fa376a1c9c99115f50e3e1c7839307da0fc46f043939ba61014836438f9bca420c1f7907087170d946f08dc907f237921b2c36520b6101482f436587fa0fec84142398472167a1afc35f1ba637841f08dc886bf0d6c82d83ef20990d6e1fd83e520d90d461fb840120b50d060ed905e819f009c06780391b8507360e6904f07d6372a0e6c3f703990cfe470813111563c4a194c32705d50c9639e8b5e852b113c1e88294862b17bc1da844a86272d0408b82db988a046457d42c987ae194a162c0d1200a40441fb8dac85871cf42e742b3822e08fa127c3530a36) (q (ReplayFast.packedGroup 6 0x23c182830b0ab202d41bb8277001e1fc43c4824702d2190403d8141092625fc10040b58b861d240bd87b1019603943718eb71d9a0db43a780b705ae3b42055c9ad004602cc1da9373028100560558199045606242e1870506fa1c0c34e819d127602d410c83b5002a036c9b98141001615dc11640b580aa0664065808f052e17d436640ab819206240cc809304562fdc057838500aa1c1445d837704ee003c3f687bb21b60b0c2e8855b096e440c2b288e3015502be46b80af016906be09c82468313003411541098ca24ba2080c34b0f0e1e243e787f111d1039e1a9906a801b039c38281b5001a01540cc8bf70d3604041c2857306fe41140c481090f621cec3ee89a30236235c799827702fe407474182970d8207a435b908704523f020c4c1f90c8202046f141098e7a039c0da800d03322fdc34d8101070a15cc1bf904506720df40ce852f20de04241a94159828208043478f928213002c97a8435095a10dc0f9852c81df13ac30640e781ce06d435380c10e4a0404006832d0d36081c48f800b207e350438f8055107a1d2407282a11346042447180af02f615942598cfe81cf1a9c39e80c0801b039c0da800c81cf064405886a10d4e1c949ec80c100aa208c030400d80aa1a8414d819102620034080869b070e3c240058f2d01de03b40738d7d1c323a3c9b991f4829316dc2b7850d09f6142c9944135847206fa084c34b06ae1ec2068c83d02f6039409f8eb7031a3d52067c4090489030e15980b080f3058417240758b721ff202cc05900ea41c41ef907c80eb0fd41f1906680b3417c82683e920a9015e02b81db06820fb48264057a0b6420c1f1906c809312d4255806c808703dc6504037854e1d1c612403386422bb2015c457003f08a421240018c3e106c0008027003e187430c861b0c7a18fc11582f3005607840f39199039a0914393802d0d62088c0838bb50e1a25c442b8492805b1244801402b8c7e18f420d801f000200ac30c861b0c3e009c30e8195008600cc0fb802d006d00ce20d8001003e18fc01987c722fa0562019c63d0c36000400f841b0c3e187431f8033005b1e74433802d240d010e7e8870d1fd500de01b902520aa400c82b86b104460e0415f84dc806f00e493489351d2e405c11190808067009c06781cd1d2e409481783e51b6d00b612a90bd005a40bc3869068805b0a1c7a190eb11e245f4008800705120e94061833d0e324dba000c00100aa00ae31e81070e72186430d82f30c7a06542274001803e187c30e861b0c7a18fc30184cb000200b4019802b006e02046d187131b3100de04081088057131c22684cb03c2466401b802b00ea40046e080e31d7d00de2ee803700b100ce31e863f0996186c000801f0c3a079c1438033008617747f84043803e18f431f84cb0002079c30d861d050e00cc38685dd1fa500ce03c83e1006500b631e863f0996010c0fb819503ce01240648001005a17747e540438c7a18fc265804300923d0c000805701a204262ee8d9e81a30f942ee8fe080af18f431f84cb0c32187426385b9002a3f0a021c0490c7e000431e84cb0c3a186c02b81e70085015e2ee8fd88087132c0408042809318fc7a180010c7a007c30e86190c36012426384cb0b72005402b807503ce01e638c8fcc80eb0fbc02140579f863f52024c63f1e86000431e84c7089a007c30f861d0c36180c1f0802b03ce00ce7e787131fc900ae1fd854900560f842738d8f219636d2015c0330055005604c80910901000631e863f0996186430d84c70b72007c30e85ef0bba0054000804900ae0f4c268851b00b336e481383e52061015e26585dd00ae44fc3858dbf07f640b202bc4cb098e16e403c90fd031d012620b863d0c7e000430d861d00921c4c019c0331b960f846ea40498996177401bc70d005500ce1f783fb209d00ae82e906f07ca378a000c0150c7a18fc265802b0bde0a1c352863f0c3a007c2ee81f70066016c30f86190c0609540009373267e17949088025006e1e7443390bd03920c6c7fa4037835e06c44b182bd0ae100ce7588eab07c23ab200ac63d0c7e132c2ee81c30056007c30f920704ce09a40fd93772422063400a402b838618f431f84cb00560654016c63d0c7e132c30c861b05e6007c30f826f03f60a1c30e85dd1a72132c2ee826f00ca4844175851f267e0424324853506420c8c21e828116c100ae0e1802b005a032431f801f04de18f426586190c360bcc903836323fa43343588bb50e7a2e1a016c0c9003e187c13781fb0c7a18fc26586190c360a0413e803323fa21f4136930304220a9c10b90cd197e1b8c71b819324b500ae31f81c3003e187c13781fb050e18f4263844d0996187430c861b0c0600ac31e803304fa0a0406f826f005900ce10b81950dfd00b630c861b05e6032400f861f03f618f431f91fd219a32fc1369303054e4dcc37185e51d1100ae12b802b0bba41b482d80331f7d00ae015906107c241d2015c02b209a40ac7d490bd057e4b12015c3e109ce3ec481a82bf0da5007e30c863d0c7e17bc0fc805701a2007c0158049005a037c0718d5d0562176c1e9807923d900b6024802b0312007c068805703ca07e430f86190c3618f431f83d321d61f1c1b0801300ea00dc12b802c806f186402480d103ca00dc7f7402d8c7e18f430d86190c3e07e40f2805701a2) (ReplayFast.packedGroup 6 0x7061c6800c83731a4400641b7916e00320dac5cb0019069e3e0800c805300a400641a5a13200320d1d28f001906668d2800c832f068c0064195a29e00320c9d179001902f605e800c832315a4006418b8ade00320c2c56d001906062db800c82ff065400641458982003209bc4bd0019049e2ef800c8243176c006410d8bb20032084c5bd001903662dd800c81af16e400640d187e6408a061c6450bf50306491800c81631b3c8da40af801a16e48ed90890d4902ae0568a2281333c4414a88a8812f3d647b083e31ed102460c9800c811f17740064049809206d405a407d887608b2038c039101101be317848500c101560cb800c8027069c0098145200100762b088f28027069c0a283fb1b5100360068054801f1bd41b8400d8372004c115800d05360074038806f001e064405885b5047e08bc41780cd0f2a1f4403e8209014e179c333821d092a042203ec1b70d7101be11586a700dd01c603e822b0d4e02bc392806f801e030200ec013001a08ac353800f0322030c06c4013801e08ac037822b0d4e0304392800d00fa1a8409b80130b4a033442f835706f6216c0c882030162142400e40138456004c037c58b0d0e238c006808104561a8435380c100fa080c99f87a70aee49c49f0401380fa003410f822b0d4e030439286a1026e0de41bd8191040602c494c89f3003900361c2800f00fa0cb4009800d24e215dc0408db9267e05340f3818e801b0664115800d001e01f4196801300de003c9a892db0d4221dc038864100160a5c40c823b257101c6986818d029a44d432085c30382085410092b91a32021436081850872167c989844a80df08ac005800d0332170c1c286a7001e0304392807d065a004c19c818f019201bc06b8091051a026404b80af021a44341a380d106da11642b2406f80fa08ac007832d1a921904005937300e201bc4a6820112fe0502009c07d001e08ac35380c10e4a003426980130ad606642e1808f031e0a348c685a300e20692047c4d30b86167c0c685ad013620fc2d1401384560034269838500fa003c19681990b86167c0408121030a05fc233853b03d21c04009871b011d004e48384470596118c49d80130155023e14c808f1b6d0486115800d09a60e1403e800f065a06642e1859f03f6062c0938121067a0bd4224808e824306640c5818104560034093812103f6134c03e800f065a170c2cf85fd10da1c041a381350c9e1a34979418b83f608ac006838500fa003c19681990b8602040c5836d040a3d0c0dc927f0966369436286c704023ba40a0420580fa003c196838504561a8419e84b30d8e36920fdc199045600342e1806b03ce07a64ab818e83cf4cfc2c0822a83cb02046ab40f9810212d407c408f811e13220f1c297040907860d187ea83b703345ea41d9a6fe4a0a0e9c081019a128425b882d01e5073608c8177233a1cda0e2c4cf0a9e0e8a0e1c4db0a8d06fe25282770506301a0dac45b0092041a07bc40107ce0fcc6e040b580aa0654542810300aa02d40ca8a84816b01543508a53037e29dc1bc8193144e06d41c880f715420e3405a41b580aa064c513834f037e29dc0da8729154106fe02a8193144e1a845298705032a138c54281b506ee2a8407bc57d01ee14520dac055036a29dc47c8aa9032a06fa0dac6a114a604fc0da884b0fbe1954532910f03aa2aa40dfc73d150906d602a88b7049e2a7a0c4d3912421058e2d38a3b02c6014c1c881890ca606d4521870514721f8c2828a36836b0e3402a41898b4e28ec0298391129e040a0bdc0010c85014e02985a71475014e02981638e7a292a029c053146e0dac02a85bb0e8e041c34e938a80a7014c2ac831f0ca6058c0e28a3882c7194c39e887f1496290c47c81038e8e041a078c6891726029c59440e5829e387a065caa9146602b452540b78a4e407a05ac73d155102ce39e8ab08127110c0ec406180c6153200ac00f032600540308562802b00543828092802b02cc00a82b500c2003c05b80cb016a029c3508324819701843508aea816f01843508bc0816b0c8c08b83b302ea0cd43ca87bd0f121f4436a870b02d6020445b86a117f502ce00a8061001e2f746128b891632328408b80a70982017c3cb877d01664e7406480f501e2128403d856d03a20a442a240b3822e017c3ca8789001e029c05985c48127171400a8689093a024c6128b190ab216cc0b18d3b0945024e030844d018a110c24e86890b8a174400783230ab21a841be8bc115d600a4737855708e205b42d98d210a52040a030c0b5002a024c030800f0e0a171405b809f014e2e2418c8377098226e42be8ba8816f02dc6128cab1942045c18883210ab203349478cb30b12163205bc377076630fc5b580cd0646116205ac0150126018415a868924f61e5c3bf877d0fde4e1c5d18cab06460bb2059c321022e0c442ac816b196622dc04040938326003a030cb190ca62bec18e81d3167500560ca800f83121c14007819110d6078c02a80c3047e06d41aa81b9015e08ac14d8823033a01843d6808124e2005435b85cf014e09cc2508662802b08fc9da87950f120c840b5400f837206240cc805504560e1400a818f028e050c00780b31372063c382800b0d8e15dc93883051d723fe406f8e5c801f00540c78143028e04e40c48199012608ac5fb80af070a015438288bb06fa))))) (q (q (q (ReplayFast.packedGroup 6 0x89a17ac2f502fe08ea17ac06d016a129c2c9422789621d04558415b82b6089a16dc2b905b61d04470429986ba237204bc09705ea0a647ab4227844e36020adc15b1eca100c7b0430180824cfa17ac3f507be3d9216dc2db056e046c18942f3821a167a14cc299012d0bae1a982c9810212840478dcc858335dc6bc83ed1ae509fe2938ddf0e2e36e212fc191087e04dc03e9199045e097c0da84d30302167c22382c109ee0154368815f0dbe1c1413f42c1832243ac03e427f865a080212fc1b50dda134c0c8818111f616c42cf4237830a049a089c113046e40bc2019032846f0fc41f5903a844f36141f48d8284370bcc10d8f2307d63ca210dc2f305d6100c78f41e7823228ca0ddc46525d506ce17a81ba80ef01dc3e391ac82b70fac1f88f6882a70b0432641139b6e36d41f48dba819f044c10d402d819e00b200fc455003d044e08983df07ea40ca089d02907d2408a071c0d9127d033e06783df07ee36a2067cda707d64002051c59f246e071c2fd83ad0325009647082b904fe0b22003c00702a6033c0f380a3268a011c42280d7004a11fc22391fb108a035c30e86c909a100960128153000e038c83383ef20f1038e012800708020f42051c0250102028c0c08153004a0fac1f79079032213441a98007019e142c2e08ab10e7a05fc54340a3800e054c06781e7004a419c20083d10fc23c9405180e3201e056c0fa903481c7419c73a80eb04de03b40f780e281db093411381628147011c0768882804b00940038dd302a6376c1f383d103ce033c08980a3004a035c0038dd302a6376c1f383d1019e06cc28581911bd21704268835315621c3439e86e31b7a2a1c1958a668367009406b815308fe111c00380cf03ce18743648153000e374c6ed83e70aea0f42051c1531bb6009400380cf03ce374c1f383d10146044e02380eda68a097c8ea40a382a6376c0f38d5d01da36bc362817a804b001c0a980cf03ce374c6ed83e707a21f846bd8503110621140248d95004a011c0c0850b032235742688de9078e185416080a301da1b146d740a3857602d40518237257e299a051c19b022602b405187570f4a06ca0f3c153000e079c6e98ddb07d237920f3c1e708060fac83841e7a0fa0fc48334153800e054c047838e82a7001c211808f06bd038e0ad9034800f001c1ce80e30716023c0718007072e0e6a071cf4321d6001c0f3917d08d60c04071817b0d964d6c1fd8d5d01be36ba071c00721d63d0c0f3917d060211ac00887c701c6361c6f083172382054c6bd4317a2fa001c0f38f4321d60f4c180812108c647b2071c3fb01c6406c365817a86030c7c0938301062d0c7e1ce83510acd0c5e6ed83fb26dd0c0608480d713e9079e8758007073a0c5c08480d70242043405a89f506020fcc0f3431782f61b0c8be8126861745f40d141e787f6376a003c31f03ce0c5c192800722fa420c200830b20f9001e1928007063d0cee23080c0864b0c5c3e38f5f064a079c82f831f067605140bd433ba1d60f4c18f831720aa11f41a881910afd0c7e0f383170096417c1e990eb00221ab482a83511b220c7a192c14f1e390c7e0868ee4862f079c6e48de50c3a0c7c003c0d70c3a0f4c8758007241206447a28461024d079e0f383171b910c7e93683bc862f45f46f083ff1bb60c2c025c04b07a50c2e06b846108dd079e8be830b07a60c5c025c04b24da079a025c04b11250c5e202840320f2035c23091ec8617100c31a8365011e415217ac2f507d20fd478a42f59e460f7c78d42f387ae35d2175c3f107d235d2172c3230636315a16cc4d327790b5e73b8e6907be39c2165ce6f07c2399a15fc5010e5d072e06c81ca837706ec794429987d23d72108c299042109e67b18f5b07c63dba0ddcf1f07c63c5a033c2bb01ee05fc1368339037602240338050837707a407b806b045607e40688547057e00f40f8802703f2049c06c89dd029606ec13c8c0d062e306215fc54701ee00f4035822b03e2009c0fc80d1057e049c06c89dd029606ec13c8c0f062e3072162c2c301820f4a161c8450be60eec93682e6857f047426f90508577128424b80b480d70604035426d8a360d4c831422b84da08aa07bc45d01ee117415d8dc507be373a15dc45d07d60fdc82442b185623cba14cc29920820f84814429987860f8c14c4211842240ca13cc70f0675084681183f92061025605f80c5012a0842136c27907fe09b213cc27907ce0fcc825427984f2414a159cf211e320f8c79742b185620f841fc8f2285633c6c1f68f1485432e1c0538b168533409c1f6902285133d8c0a88f20850b0a1438c9396850b39fc38b8e5c84f30f84832426d84560fb41fc904684d306f40008200848f129c0364245893e174a11fc2cd144508f606b90be847708ec05a806d094e325a11dc23b020e126c543423b8962127465442398c424362117c4d3043903760c080dc845b380476880eb1ad10346116822f07ce0342117d02507c240ba02bc6b100ad08b6818903907be409a115c22b20a241241f49058845708ac83183e320ed08ae1ef83f520d5003616c800c80eb01d40064223a1aa00320a4c1490019087e28e800c80a30144006421d8976003210cc47b001908563ea800c842342ac0064207a34e0032102c8b90019080e11e800c83f7138c00641e98b3200320f3c4e50019) (ReplayFast.packedGroup 6 0x15240bf86a100164b6c3839157055a1b5c06b859f08e608f40fd890722c205041a4807b26e6036c0c78139008a017446d404582d21e1c3bf878510821e2402282cf00e207345888cb3170205549c74071924a10442e881bc808b1fc40388045127a29ec5b992a918f901c639e82d100e217442088155157101c60de893d19ed01be001869d003a06143438367083e152c36b820d005500be23983c0803b002c0938003036e007433a86bd068100760d1800b034e000c0db8699024e04240bf86a10d821af48ab83410a5a256c21a843f24c60f6c017801d018a018437481551265018654480b502c6111455c84f11455007600e8119038a194c9aa8271144500be0178f2f0e163cd2017c7090e2a3cca00dce150e123862001c641000500561918a88800702fc00d800b0d9a00540c2829b036e1a84048800301461c1c368802f11a2236c44a805d80ba0c8c18d87170e1a2bf40538e8680bb0c8c18d8b6c805f02fc0058003031e1a7400a810d030a1a840db86cd01464b6c33c81c703260e7405d91df051a036c03287070da2170436c809103f60a6c13781e322c20d24075400380161b3414b80028057112c1794003831a000a00fce0d08a2385a002c32305d1000e00586cd053606dc00a8185017e006c0fd826f000602140a3806f25ae0332001c1b702160054086859f00161b3414d86a103ae04e40c2837d012202fc00d81fb0a921a7435380750896002404591350136031c178819d0e060c243018159068e01ec21481eb00060d2404c8005003e3a9c752802b1bdd007e717801f1d963afc6fb92cf1d8d007e7c486330f56219c3cf886f03620f7415e8e8c800b38bc070800500ba007c7c4863300c21eac242879f09f244444ba401f9c5e00bc71e8fdd003e3f5a017c0fd00e2099469e802e81fb1cac329802f022a20ea017ce0704523bda002c19b01aa212c867878f02ca0af40d8879d0f4a43bc0028fd51fc600ac71f400590ce016c0e48005005e073c12c825b022a03f431882651a8a1e0a070c0b5064206c43ce87a510ce43bc99b80e100b63e241d381ce81c33f5c0708e3c813338bc0b482950f0a109442080d5032a06c415b8099115208a470541958f3a1e9443390ef1f124cdc7e64075802a002c366829b0d42075c0c2837d017e006c0fd826f0d3a01d41d581930ec60ebc1868429019b0334005819511b61c3438b8e8701c241fa0cac091036e1a84005833d059e241416685130475033605f801b00161b3414d80cd0e1a1c2475d40cd845a236c75e40bf802a061400586cd036e078c04893cf018a0df424183af031e02fc085823c803700540c2800b0d9a1a7400d809106fa206406281f30d1e050436b91d4814706140c7810d0176477c051401b8122002c36681f3052e0c3c00a818503f60a6c137869d036e1a84037801b01ae11fc0c9839d081e0eb434785fb25ae1b648b0834901d604e40c681950ca606f40e280cd059a0b3a066c0cd045a116440d8b18838b2bac39e8ae0837b2cec39e8b0e832b24240de8909032a07340e28a7b18e603345e441cd859e076c65141c592120b443f7877f0476029c17b83bf019a33da075c18f019203ac0ca81c516f21cf45b641c5922a06f65c0873d175106560ca8915037a0dd416887ed0fde1eec3bf917124920efa0dec2cf19664ccc5ea4195832a0b3c6308c59014e16d40e64195838a29ec22c8bc881d7194c0758b090e7a2bf2075c13f032a0b3c58c881b1eda388c0758d88832b0b3422c873d15d501be00a818500161a742e0837d033e050200dc00b0d9a0a5c00a818505361a740db86a100360c9c17f83731a2e477c019c10d0269006e0f98185036e002c086837d25b6050433c8eed0781005600586cd053606dc35081a3034e049c08480150e0a256c00d830f12160a5c0f99139018a0b9c1ed80e500660ba411f80b4806709bc39e891d01961a240ee401b80161b3414d81270d4200544ad870503d211e4380869d0d9204242cd81a3034e09bc0db8261018a006c1d0895107b6063c0648285128a031414a80b5084a0ba422c84a88037049c08480c50b42069c09788d102ce01bc47292c3031e0cf409c83db00f600cc0ca801b0e21065613182ae8067234406292fd0066098c1b482848067239409880c500661abc08c8e0a825f06f432c826880df234419f401580161b3414d8127021216840d181a704de06dc31d81fb25ea1dd41be839d032a3e4c17392db00f6077c9b982f103e60c3417e8019025e0ca415a801500de156447088ab1e6501be0e283230067031447286e91cb2269472d8e5f00de38ea00ac29b04de00cc19188e5002a1564821403380660cfa1a0d2f510ea1dd2168c3751a7d0b3e5398a2315222a241ae891484270b3c098415d85a2084a072c15d0d0a03946ac423f82c602b411f4317849a0c5a195c2e9016a02ae0558a3a85af060442242cb85ae0b2c1f383f31cc90c9606b847e863f17dc18f83f107d2377218fcdd5080641a218bc22502c5091e117918d100201f211dc73d1571044e08987170e1a17da016c1451bf20eac407802d0d8a0502113c4950092089c123823b034e062c0c28cf519f6024459c850510fe0a9a189c0d9046d0bd63798111034908ee0bf87470475091e33082470169089e0bf82f50cc2089c20e8d02844f05fc11d82f50cc2)) (q (ReplayFast.packedGroup 6 0x18c402d92b281e30f8c31783c71f4a3f6425c81ce81d701f48358fbd20b20ac47f6889902a21e747b7886722363e24178814c819b03341f18288819b3d6c0a88f18815b023c00740ab801e023c091400f801e08ac2ba8181028202ac4e4818f25b64d440e38678815708ac2ba818102fe0ce40a0800f0122252c07880bf019a03ac07b8053016a02b405588f9059903de34488f9012903ae0a0829701d503c60bf81410122252c024802101b7032c03681070d1202a40cb84208197036c05a80cb0e8e02aa06dc09701971d1c39c811f0069025e3a382e88043032c066400f845615d40a0800f01b6025c88d88010076008206dc00f045615d40a08139031e01942f292110043085423e85e1088e0082007c22b0aea05fc0a080db267e00f401d9351001e178203ac06d00ea0a9a075c00912aa1b3434080d081c30aac06fc2970405036e468832d019d034635085fb01dd03367378e7307ea399205fc0bf03f5032e73c83e31ccd031e15d8028817f0d4c01440b3826e02ca05dc739089d02de1ae8cbe8167035c11b40a38a4e08ca04cc067005102560bf8005800a02540018099016a020405180910d8a00a435e869d094202cc6e6835300021b2419c40b3a6e64cfc4a5864903e205f421240a3812a020e00185d4800b02540018099000a23643508003013602440c78581038e13ac1dd82e709f6020a04dc1410d42000c275818e800b02d4001809107b6001429f80c1058608aa002c003005212841ed801103f60bac88d83531392252c020906505fa0c14737800504150266004817f012b01b43a383951941022e5c0876d194501ce2e081970d2901be310837080bb1704111885480a30e4c371855c805305fc02880d700521524004805d150e000c040806f0182232c65283d31956024458785b50d3a01cc1cf8c1b001e022c62b92db0e0e04fc215867900e227bc3c381110efe25b4954846522fe2dfa045c003001206744dc82fd064e0004155811280e70144048806f00120c3c172804b033a26e417e812b0cfe0ed404a406f80ba01bc0488b0e80df017401480030aea1c141728ca300a22a1c040854911ba0d241ae933b195501760488051000600a4004869d22fa01746fc819907560dc40cf861b0556050202ec003064601740de80b3010201ca02ec55f01660d3c00480c106720c8c001805d00de1cf42b182ed08b21fc40648789035e063a037c73d17450176001808106461a8400482fd11ee1cf42b18c7704ee04fc05b878d07050146028805d012201440cc86a114522a1c05a8a41132a295202ec0b3150d0146048802900120144060818b010201740cc910f018a03c4025806e80eb16cc1cf406fa21e1a8447c80ef065a354202ec1bd00120144014818b0102030402e873d069e158c0378ce124f609dc255937e80bb1a8404080091956325c5e99145095602a43cb81d90efa017407982fd04ae4c340778d9c80a300a42a48051000615d4040870505ca06f40398ca3053232aa039c0290a921cf41a788dd19ed014600180d9005215d434e853f0a7200ae146802a80970c8c1908c1a8053000c00480290182068c161817f0baa014411580f7029607e417280d08053002400883d30052068c07b81f901a20c8c048817f12962c3c5438c9701520b2a014c0110012049c0d182d68023002409381a3030200bc1618f7b0455002e2638009828a002c356808f001600a403d800900fa0f4c047802900f6002403e81210021002600581450242012c1dd83b9001217bc22585810b3e042c0c7404b811e002c014817f028a0204025850301221b1c35f80730672146c18b8171279a063c8b692da80e700a403d808f0d8e1a843828073231900a604886c7005101be67080a9167501ae065808b0d12029c5994029828a002c3568029011e01d40358dad02fe0514005807d0a06364c04c80c500de0cac1108653063202a40b1409980fa140c6c98dcf0332143c04c931513ea011c23b93cd0eaa42543138179034a378c9f082c102a60ce204cc50f1bbe140c12680fb0012486428087091bc501ae0058526805300a4005806b007e4cfa035c00b028a252c35f824c8053002c0a2894b00ea023c0bf802903e2140c0f681fd024608441c0832a805301d4047814500161b0c35f80290a4e252c350933f09d60104135806b0245022e0658689173901d60058287082e002c090817f00ea146c19c8011802247b203ac00b011e46640bf83d31e86377c005939d04fe1c2419682dd1bc501c626c84d50ae901be6ad8d5907da0fe46aa804b1aa500460a2800b21d600446c8406b81be0c5a02ec05d16fe09dc5aa405d84fa09cc5e940458be600ce0c8806a805f10fc16282e6803b0f4c03e401982f6097a001c0030d7a1b04048801902fe06dc005801d07b6042c43b802f0f5a19f4311868106e600cc21a402f836e007408586a103ae00640bf8a0d00061af434e86c1001606743649135029a00bc3ba802b0d0e148200ec0030d7a1a7400c817f036e1a84005818f0d76007401186c90dae00bc3ba8315021a4dcc2c1401d8d7a1b0404886a10cfa1a041b981a9068e059c17f83070a41006600181b7001600740c286c1119a0df435e8239008a06743d686230c4a0504194869d012200f493193bd003200aa022c06f036e000c46682390d7a00740c2837d0122) (q (ReplayFast.packedGroup 6 0x69c2ba8287001200844648488805b019408c8091005e194c016802b129600a415d84e100121a64143805900420254332806a805f024401580651296090c143802e805b019408c811b012200ac4a58029057613840c48009005a0a5c0cc86051152014408e9056805b1384004802900ca0aec048802b1296062427784890a0e0754016406580560a1c00480910056038423e867f005f263401f402d80d61cf4195402b89c200ac014802f057615d40168121027a1b22016c4e1005e15d4015802905761284048800904de0a4436080070a7600b44ad8701028244e4969821b063e1c9c0f3402b80ca13840a781bb0056045414880112619053e01784e101bd00be004802e81bf15d4086895880571384032862b03fe1b041488297040200242ce859b0c963eac09385750a7614fc015800909c2166c09385750a7e056c04892f30ec6084c18f821b029e1c246ec406581221384004843f028204342ba853700ca43ac91b851701be4f3c23e867f0d9101960a08ee5087d018e031806481bb064406e414d81b2135a0a4c009052505160c88246827b00242c34133800223ba097c34f0e5104ae350817a8247060487a41218012255208ac0090d99044e0148cf4822300a45d0410b80522ce2084c0291a0503f606c85c681ef0644117401180061c140ce863d00220f4c01f8575076a00a400480bf057641942f7819f0e1241a2078c0d70901031e1b3866a8177046417d4049818e012204bc1a5036a06441d8840d0df6026a045c2df0a0d01f615d826c80f3036405a8bf70a0a170408f8207161a306490a864516fa0ba403c8349022e017c3508797044e01cc49b877d0c46198c07a800f00f6032403e83db031d01e63288b0d17a22df405a820900f20ba41ac82310f724244333928300be0ff4650910f11d901e603c816117a1006e33e86a1033a141498686c1065a1af4290400f818a1a5c07887470116006c05e8c99012e062c040800e803703c434b80bd09c21d1c34b80970035022e07887470d2e1a2404584e1017a006e06281b90a0a1cb490a813111c2006a045c0f10e8e1a5c05d818b017a022c58840bb8d1203c43a38697018a020405d800f017a2e02078c0050d2e03142a4806d0d1203c4024808101ee003c59f80750c8a0f12007c837009206440478d5711ce3dec00740f789c20474975808f1ccd03c603686890d2e03140c58505044e04c415c808f1c2103364eb84f307960a9a05dc0810d12113406284b10d4e197c14080cd106e001428c80ba81d70f4c01f40cd811e39ea05dce511ab607cc72f40b7801205fc0368c5f035a0d3c3ca87d10a0a0a9c0cb831d022e2ddc13e824b21e2194419a8d630b8102be1518e7e805f068c01740ad82324d72023c59d23aa4f0402384128157131c017409d832202042938519006605ec6ef409b85b2151a032d11d10ce18cc03240938ba21e0406a408d869e02da03bc029195101960e7813f079d016e3628267015d012e05d8106800b05fc18d8323009600143828c5f11a21ce42828c6080970014382870d0e2e0c3c0048003018205fc46888c906460c6c46d804b012a468448984ab20a6277482b404b800a068c382817f11a2002406086a1061e0244986853b12b6263429f812f0c36189c04d400582fe0014468850500b60c8c18d8c610e72317a002c17f00b61c643868717061e012c28282a901220c8c002833900821ce458c8cb300d2244497e4041997e2c5c9b58cb0800b141404882a90302019465f8b17020e01040c58127040a32a44888495000a024c5c340418e0605ec03b8081007e0104285814923ca0bbc49880b113590196282809105521c0c39c8a91011a019403b8081096a00fc020850b029224c483f4041a10a09fc020840680cb2c640c5820519562444032408d963205ec000818b12a60814037ccab00cb2e243b6800480970c840bf805b00ca0ce40dc834917ee065c38c870d0e2e0a9c3a38b6115da2984053804b034e01a460e818b096a0f4c10c80ad104239e2034c8d51315012e5fb8aed032e2d8406c808f009601a449f813111c23cba034c9410dde4212025c0a70e0606840258bb70eda074c09b8c1880cb016c1918321087a1ce4612405b82fe1c5c386805b25b64d440048003017e236c1b883d305ca1284834405b800602fc1e9805b002200fc893907280b700040ce4057a226189c2cf850102dd013e3a38caa807f003c047802503f500e6322806e804b013c28d82b3001e00e428d807d009e002401289c904f2054409f8211098e01f40f6800f02fe02441968057055600fa02bd0b901dd00fe007817f007209bc00482750f4e1a8c28392db0d26089402b8b76804b05fc03e8091024209bc004805b007e09d415581d126e61a8c1458327004a147c037896e80b701f4048894b01b607f201fc5d702fe024400492a105b6147c10e84d500b613ac04e818f0bfe00fc8b6405b8712179437c92fa809f246c03e4039815602b403e817f0672016c0f5851b00fa07cc10888010e2e01f4908806504d601a4027855520d641647b78fed0336185c01c88530f561ebc868879f24d206c410b82b7026613841d4844d0cda04f40fe808d0ead016e0bf8339015a01f4055851b03e607ac0ef821101d6033488d818d029a09ac178805b1e320f8c790405b81e241247d68fe11132) (ReplayFast.packedGroup 6 0x2e41288943024501d60b4802d00ee110c05485b302b202d4270816d067215642e8816702a2019403a835501e6126403f800f0f221e5c09c90db103e063c09580c90c1e099424687fb079214a43a887e482cf01dc016910f011a003c069815786ce04842a540d781ae03cc06a802305ea0192075c02701d5015608587470e720154587411d82ae047444340bd82ce1d1c39c8cb280ab015405e8b3a82df02040b5415582aa376203ac15100e905560478dde82131d1c39e802a809f013c0aa8108809f1ce40274013801a004a0b4c18b040904a674086a91cfd04361ac804d0251034e016810d00c1033e06983388157009c055400f819e4404096400783c22e02001c003001e001a066c003019902de05b80068157000c055409d800e000c04e41678006105203ac00300e9036e00180da80e7000c039404180060102046c0030119028e051800681bb000c06e416380060a840034161800609120adc2eb000d0566001822681f303e40034037800600da0abc00308410556001841c82a7000c1524151800610f202fc05f000d053e25a800681030204003414992be001a0a2c689000d04fe00182d4827b000c15c412d825a001a095c453000d04a614780068243000c107411d8006173208dc345000d045600181be821b000c4bc4107800624dc0034105800609d2081c33d000d03ee27e800681eb000c7dc40f388e2001a077c0030b2103b6446800681d34ce400340e7a206001a070ccbb000d037e0d5800681af451400340d5a3de001a068d289000d033e93d800681834a3400340a18142001a052c0a5000d029e0538006817f09f400340a98152001a05ac003133d02c60798006813303d4003409381d2001a03fc07f000d02260018c868107000c62f407d800632c2038c003174d01b60018c7a80d7000c687406780062cfa032c003054d01860018b8680b3000c5da405380062c5a028c00305390136140800680970a0c0034047894e001a022c277000d00be13d8006805b000c036402b8006301a011c003197d0056001800700da09ec5e8400782fe000c0258bf7002a288c0cb8a3b0006005400380b5020e1db4543401d828a00fa00cc00300660062009c0d7034e004c2368461057d004e00980330045004e014801d07a604ac009402980060062011c0031ef6008a009c00304ea0a740094027800605ea011c17b007d00861ce840a800f0054003401b89ea1b742e040158006040a006c003031606441be817b007e0edc89380b10b81001e006870500060e440bf8007020e2a1c10280030a3205ec008400780060e440bf8107150e001c001818b0a3205ec1e98353048a00fc49890648023146c1e980e6801b05fc0018a73001a0e4409f831b0ab2012c2828bf714c2155c511400d816600340018191000d00362938003020e146446d817b2082012c004c5050659001e54481050095000e001817f000e003408a80090332006a004c00d000e04540138015004226342ba803f0d9e001c0138021131a00fc05f80110012025404084ab26163732010c011001a001c08a802701220024311867f0d0205044a580950d1212ac0104011801a001c08a8091005600243508011004619fc34092db01820182011c6a100224c340068007022a0484013801500461b240688071007e07fc239804d01f5001e0138015021a152400680090c7a00b406080bf067200bc022804700a200a42e886a100224c340c7869d06e219e435e81390882167400380d50126211c425875d0f1e122c25088db00a607bc07690a50305014e81b8fcf1fea1c9c12b8a5e80a300bc004802d018218f400a810d0022063c34e8628808f00b410c8014808b002401680c10d420044077402f805a005410c802f26e61604044402f802a18f401480c9001200b40608339017e04342a480110d3a19e42208093004e0054175813f14e61cf4540402d8c7a00544c68574804f45f400ac083001a002409381810346052401586a700ce044a006c29b001a0ce400a917d0d8a003401f83010d82003414d8339002a1b1401f912700120c7c05f802905220a5c00385c10e4e004416488db00a62a0452f8a91027e0bb43fa824e802b00a400481a307a601f2006c091052e003406282ab0346005429d8009028207d40028336802b024414b800d018a4f3c0d180090182011c06f400d8012030400680910a7600a4148829b052e00ac00481a703460aec03080810dd20a1c6ab400d80520244148829b052e00ac00a8027008a0aec016802f077204a403085f1001900be00480c0805b00ac00480811aae030437440278d8a00a400a829b005600240d18191005a12840138e791cde0fc41808d56805b0024544873d07562ae2013c029094200b400a8297005600240c8862b004e1b041d58301033e001c18f822907b100560488009002a1b0423e401585360a5c015800900ce0aec0c8802f03ee07cc01080cf0dd20052017c29b052e00ac004814103ea0cdc00a86e903c900ae017802b00a21384004857503460262015c30b00a200ac04884e1001200a487582870f8e3d0c15d939113ea282c0fa8a19016a04740ab405180561384422802f0aea068a017c901005500b600484470ce60c92015c02b06020244270802b031200240168287036500b6048802b00ca252c01482bb09c2002408d802f005a)))) (q (q (ReplayFast.packedGroup 6 0x240104013810215641a9815b1b9d00260058001067215640078009004e4a84009801a801303640b9894b004e14640a780228003003c06c800b02e6005c000814f0a32149c00a894b0012008e0658e7f011e39e200ac00b000202042938519029e0082004c0270003003c00080150296002200ac173030a005c00780d90016005401180cb00620392011c00102e6005c00780d9011604c4269818f038e167a00ac185001e05cc00a803d005500560c2800f0066005c000830f030a46340e180150046003c0f68085010e00bc499802906de0922017c017001e05cc018401580f6002c025802f010e049400a8bd50152158405640338832069a015c3130832026a000c1730002005c0c2800f005600c60cb80c48057065c0148284800305cc00b8023001e0004018818d0056065c06289c5020a0014070402b886200aa018c185001e00c421881a68063061400b800f01b2002c0b9811f000a032c06289468047008c00780d9023e03ba011c023031d00ae189800e8047008c0128051005600044e2402b802e00a40c2800f050a052c196836b078a0574283402982e602a40538319065500960cb800e8047005c0078173018a090407e40178166002c0a785190a4e020400b8021804e055200bc01700160274013801b8102149c0058519029e0014010801b03e640ec04790408043002c3a38005001e01345c08df10692237200dd019011e404a00bd2a1001f002c3a380170042003c0b980231956009409184d3030206140599237038e006c6c8821f121e063a012c021196604642b08023002e002c0b98047004a0014059803502ee1e5c3ca877d0f120d3404c40258016011c0108cb3023215842d78017004606140078173005e2f740128035194200c40bb8c610f2e1f8c40f8c25005223f2012c137030e04c47934023867200840078023196621fc0ab80368047008400283390ab2005c0078169009e048402185d10b6621746128355093234ec07640178016053c28c85270102009c00b83d3007e0c040aa40178016003c01085270102001428c814f013a1c143808cb318c2046446e8019065e0cc43c287870f1602ec3eb877f102a04ec17c80d502ee102c00b8095013e0284052839d0cf603c407f825502a5008639c800a8037062c26980dd02460d9c0c081351eea48dc169821e801f003c006800b0e722e24053804d003605a40a785190a4e020407c809d004e0f4c3bd801d1026008200dc00d00161ce4037400f8016003c023804e801f003497e800b000a1ce405e8925171216bc09c932d01a100363a3800b80160034007801b017a0c8c391937b02721dfc3f7873d00b203ec06f82ed00ca02243728108801f003c006808d001605cc03e80230b5e158408c93790dc21e443ca80050082436c41c892500320ce42798139031e02cc2c280c9005a039c03b401b801e003400581730646006c032869b026204fc09e873d003201ac2b0887f1e66061419c401b86460034046800b017a16bc391937b0ac2237409c87950efe01ec41c87ef0e7a063c00d8089021e04bc168833904de045409989c480371c14067400f801a023400587870efe4de405e400d832e03640058173000a003403e816300c216bc2b0811902ee0d6446e8795124a01ec04088390272033426684cf0b3e0ce40c28547016608dc20b80c508be0a14072834304250036282834f000a002c032800d014e01c42d7937b0ac2429c1cf877f066a024c7ca400d82e6002c09e8065001e00b4006834f000a05d43ca877f0f121f443f7801901660ce4188858f00e201b4060833500360b1a00cc52702dd003e006834f02e611342d980a901d203140ac8797103e003c0958651073a170411181cb1e7e04f427c8371011e038c70987151c29003608881130a0a03ec032400b82e605b40c0800b064600340c5801905e205a401680db0b6603a43ca879b0f1200948878065032e03140e0833906fa156412e8e711cba348c294852b0606165c720844311090096005800d02d200b407487950f121e4486d8159003205cc0c080db03160c8c1a7804f0e0a110c00783390ca215642e8848f0192063c09c81470612050c18282531cba01940628235018d00660058019004a141439e8088804b002c012802d01d21dfc3f7801906460d3c16880df0e7a0114887802b009e0164007802986ce218c3288968804b05a40064019801a062c102800b00ca1cf40b9800d0316060401680e90f221e543eb87d1024e00649f285ab06721b7404b4019816e0222006c00b064602040068049005a02a407487970f2a1df43c480b11a76028a006c019004a00cc006804e804b00640758019076e4cfc04085270302049c23080571bc6009c3848dde80333d1419d8018801705cc03a85270102009401680a90052002c0248e771296375a014c0750102149c014807e804b01d429380810052009403fc077006700cc7bd8027060200fa019c33906fa056a012c0750a4e020401483390102149c0c0807706a6049c0198005004900ce19c807706a60df46e740258a4e3dec81881f9004a41ac2308501073100a60c080330322134c2cf807f005201dc23081611bad01fe0c880aa80eb06040c58169024e00b403b85b3015201d426980d70f2e207c095812d073a194407b81b50dba1c14041829f00ca443c17082e301a6) (ReplayFast.packedGroup 4 0xc2b08bf70ca602fc191850500ca04f437383330202223c00c816b0e3a02cc03d8635002d000e0008bf70e8e019a000c00b0e8e0034001807b0012000419c8559001e006c00a8321022e21fc0b587870efe017c0b48006803714140074015801a0024007801b002a029c4e6401b826e062c0d340158006005401d800d00f6000419c8559001e05cc60e88e102ee1e543c4883902ca262c09c86dd031e0f348b440158012003409b800300020ce42ac800f0016306c0238e77000a10a472d819309ea0cb2006c00300f6000419c8559001e002c012800d002a16cc0868005073e14145b04015801a006c00a8c98803700942128359001a000419c800f00d21b7403c4015804a0034083802902e60314001800900020ce42ac800f0316443c7278c1903e60c8472e400382e6003c0008009002a005c19c85590016065c06280290006006c0c581288037065c0148173018a017400d808f0251006e1be8140800705cc0628039000602ba00bc0d9026e05a41be814100ba11941d686450cf1005600480010672156400780d90016038c00a81a70316109c0cb8505002e030c3229215065a234433c84690206016c08d40178b821b440a6401582e604dc2168197018a00a490a8e81000a1ac472e81f51c9d002600083390ab2002c0a785190102)) (q (ReplayFast.packedGroup 3 0x390407780631c9e229405f804d0e99001e00180010a4e020401380070012002c0298519029e0552005c003000e002419c80010e8e0f4c009810a8013009c180937307aa0072003c0030002070408e400380060004048811c800714140488003000204c40cb80c5000e1d1c033813d00ca00b42b086e7028a3864709885501ea023c00f84f8800f0314098800100a62c444708b0d065615840a4808f1c25000e04880030002001c190850515d9001e001800100a64a84329804d0a0a23840988055008e001c19c8009026e3c2c78081f303ea005a004c5190aea009c008400781661c1428c80271e1d000e3a380012542) (q (ReplayFast.packedGroup 1 0x4740b481c1000a4d4496d815f00e500160018001023a070419c8559032e194c003837d02d206040c580c50e4a001406d8e5d1ce20c141818e1f031e) (ReplayFast.packedGroup 0 0x2fe024400180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34304 : (runProg 6 (evenMask 217) (s34304,get4 s34304 0) p34304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 57] [12] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [12] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h79 h80 h84 h103 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s34304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z7643,(R u1 Z3 1)⟩,⟨(R u84 Z1039 84),Z4675,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1836,Z5575,Z1836,Z1836⟩,⟨(R (R u113 Z2521 113) u115 115),Z6898,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨(R u12 Z159 12),Z3830,Z7809,(R u12 Z159 12)⟩,⟨Z1217,(R Z4847 u72 72),Z1217,Z1217⟩,⟨Z1975,Z5694,Z1975,Z1975⟩,⟨Z2773,Z7017,Z2773,Z2773⟩⟩,⟨⟨Z429,Z4155,Z429,Z429⟩,⟨Z1394,Z5129,Z1394,Z1394⟩,⟨Z2170,(R Z5830 u103 103),Z2170,Z2170⟩,⟨(R u127 (R u123 Z3037 123) 127),Z7230,(R u127 (R u123 Z3037 123) 127),(R u127 (R u123 Z3037 123) 127)⟩⟩,⟨⟨(R u80 Z709 80),Z4515,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u64 Z1624 64),Z5457,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2300 45),Z6770,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3399,Z7498,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,Z7679,(R u65 Z32 65)⟩,⟨Z1107,(R Z4756 u72 72),Z1107,Z1107⟩,⟨Z1855,Z5603,Z1855,Z1855⟩,⟨(R u113 Z2553 113),Z6926,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨(R u29 Z1255 29),(R Z4869 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2037,Z5723,Z2037,Z2037⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7089,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨Z492,Z4184,Z492,Z492⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5151,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2187,Z6071,Z2187,Z2187⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7258,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4538,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,(R Z5484 u103 103),Z1733,Z1733⟩,⟨Z2329,Z6813,Z2329,Z2329⟩,⟨Z3491,Z7522,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7712,(R u65 Z65 65)⟩,⟨Z1137,(R (R Z4805 u72 72) u103 103),Z1137,Z1137⟩,⟨Z1871,Z5633,Z1871,Z1871⟩,⟨(R u84 Z2673 84),Z6964,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4011 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1327,(R Z4894 u72 72),Z1327,Z1327⟩,⟨Z2070,(R Z5753 u103 103),Z2070,Z2070⟩,⟨(R u119 Z2870 119),Z7130,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z528,Z4356,Z528,Z528⟩,⟨(R u93 Z1485 93),Z5176,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u123 Z2229 123),Z6521,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u64 Z3279 64),Z7311,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z934,Z4582,Z934,Z934⟩,⟨Z1763,Z5519,Z1763,Z1763⟩,⟨(R u109 Z2361 109),Z6839,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3540,Z7549,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,Z7760,(R u1 Z103 1)⟩,⟨(R Z1173 u55 55),(R Z4827 u72 72),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1951,Z5661,Z1951,Z1951⟩,⟨Z2751,Z6987,Z2751,Z2751⟩⟩,⟨⟨Z357,(R Z4035 u72 72),Z357,Z357⟩,⟨Z1352,Z5104,Z1352,Z1352⟩,⟨Z2136,(R Z5794 u103 103),Z2136,Z2136⟩,⟨(R u60 Z2958 60),Z7202,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4439 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1528 93),Z5432,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6737,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3339,Z7362,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4627 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1820,Z5544,Z1820,Z1820⟩,⟨(R u49 Z2490 49),Z6864,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3589,Z7598,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7652,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z4695,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1843,Z5587,Z1843,Z1843⟩,⟨(R u49 Z2525 49),Z6905,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3858,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1228 84),(R Z4852 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1995,Z5708,Z1995,Z1995⟩,⟨Z2777,Z7028,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u123 Z1402 123),Z5136,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2175,Z5841,Z2175,Z2175⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7235,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z715,(R Z4522 u103 103),Z715,Z715⟩,⟨(R u80 Z1649 80),Z5462,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2304 45),Z6776,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3434,Z7504,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,Z7691,(R u1 Z37 1)⟩,⟨Z1114,(R (R Z4760 u72 72) u103 103),Z1114,Z1114⟩,⟨Z1859,Z5612,Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z6948,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,Z3890,Z262,Z262⟩,⟨(R u93 Z1281 93),(R Z4874 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,(R Z5728 u103 103),Z2042,Z2042⟩,⟨(R u64 Z2851 64),Z7107,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z504,Z4327,Z504,Z504⟩,⟨(R u84 Z1444 84),(R Z5157 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2204,Z6081,Z2204,Z2204⟩,⟨Z3183,Z7266,Z3183,Z3183⟩⟩,⟨⟨Z900,Z4547,Z900,Z900⟩,⟨Z1737,Z5492,Z1737,Z1737⟩,⟨(R u45 Z2333 45),Z6820,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3498,Z7526,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7734,(R u65 Z69 65)⟩,⟨Z1142,(R Z4809 u72 72),Z1142,Z1142⟩,⟨(R u109 Z1906 109),Z5639,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6972,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,(R Z4016 u72 72),Z300,Z300⟩,⟨Z1331,Z5089,Z1331,Z1331⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5766 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2878,Z7138,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z556 79),Z4380,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,Z5183,Z1500,Z1500⟩,⟨Z2242,Z6713,Z2242,Z2242⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7322,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4592 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1782,Z5525,Z1782,Z1782⟩,⟨(R u109 Z2365 109),Z6843,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3546,Z7568,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,Z7773,(R u65 Z117 65)⟩,⟨(R u119 Z1190 119),(R Z4831 u72 72),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1960,Z5670,Z1960,Z1960⟩,⟨Z2757,Z6994,Z2757,Z2757⟩⟩,⟨⟨Z365,(R Z4044 u72 72),Z365,Z365⟩,⟨Z1356,Z5111,Z1356,Z1356⟩,⟨Z2151,Z5800,Z2151,Z2151⟩,⟨Z2978,Z7207,Z2978,Z2978⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4450,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1532 93),Z5439,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2269,Z6745,Z2269,Z2269⟩,⟨Z3357,Z7371,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4636 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1824,Z5552,Z1824,Z1824⟩,⟨(R u49 Z2495 49),Z6875,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3595,Z7606,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,Z7660,(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4703,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z5593,Z1847,Z1847⟩,⟨(R u49 Z2529 49),Z6909,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1234 84),(R Z4857 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2002 u55 55),Z5712,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2781,Z7054,Z2781,Z2781⟩⟩,⟨⟨Z459,Z4170,Z459,Z459⟩,⟨Z1414,Z5141,Z1414,Z1414⟩,⟨Z2179,Z5853,Z2179,Z2179⟩,⟨(R u60 Z3067 60),Z7243,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4527,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5471,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2308 45),Z6798,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3451,Z7509,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,Z7698,(R u1 Z41 1)⟩,⟨Z1119,(R Z4764 u72 72),Z1119,Z1119⟩,⟨Z1863,Z5618,Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z6952,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,(R Z3991 u72 72),Z281,Z281⟩,⟨(R u93 Z1293 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2046,Z5734,Z2046,Z2046⟩,⟨(R u64 Z2855 64),Z7111,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z508 u76 76),Z4334,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1469 29),Z5161,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2212 u59 59),Z6157,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7273,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4559 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1753,Z5499,Z1753,Z1753⟩,⟨(R u45 Z2337 45),Z6826,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3506,Z7534,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,Z7741,(R u1 Z89 1)⟩,⟨Z1146,(R Z4816 u72 72),Z1146,Z1146⟩,⟨Z1936,Z5648,Z1936,Z1936⟩,⟨Z2734,Z6976,Z2734,Z2734⟩⟩,⟨⟨(R Z322 u15 15),(R Z4023 u72 72),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1337,Z5093,Z1337,Z1337⟩,⟨(R u45 Z2090 45),Z5774,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z7149,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R u12 Z568 12),Z4403,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1504 29),Z5421,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2248 60),Z6720,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3318,Z7338,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z967 84),Z4603,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1800,Z5533,Z1800,Z1800⟩,⟨(R u45 Z2393 45),Z6850,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3566,Z7580,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z7782,(R u65 Z127 65)⟩,⟨Z1203,(R Z4836 u72 72),Z1203,Z1203⟩,⟨Z1966,Z5678,Z1966,Z1966⟩,⟨Z2762,Z7002,Z2762,Z2762⟩⟩,⟨⟨(R Z374 u16 16),Z4138,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1360,Z5118,Z1360,Z1360⟩,⟨Z2158,Z5809,Z2158,Z2158⟩,⟨Z2990,Z7219,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4455,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1536 93),Z5445,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2290 u76 76),Z6754,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3382,Z7378,Z3382,Z3382⟩⟩,⟨⟨(R u84 Z1031 84),Z4651,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1828,Z5557,Z1828,Z1828⟩,⟨(R u113 Z2508 113),Z6889,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,Z7615,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,Z7667,(R u65 Z28 65)⟩,⟨Z1096,Z4716,Z1096,Z1096⟩,⟨Z1851,Z5599,Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z6914,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1242,(R Z4863 u72 72),Z1242,Z1242⟩,⟨Z2032,Z5718,Z2032,Z2032⟩,⟨Z2785,Z7085,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z472 12),Z4175,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u60 Z1420 60),Z5146,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2183,Z6017,Z2183,Z2183⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7250,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4534,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5476,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2314 109),Z6807,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3456,Z7515,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,Z7705,(R u1 Z45 1)⟩,⟨Z1127,(R Z4801 u72 72),Z1127,Z1127⟩,⟨Z1867,(R Z5625 u103 103),Z1867,Z1867⟩,⟨(R Z2651 u20 20),Z6959,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z291,(R Z4006 u72 72),Z291,Z291⟩,⟨Z1315,(R Z4887 u72 72),Z1315,Z1315⟩,⟨Z2053,Z5741,Z2053,Z2053⟩,⟨(R u64 Z2860 64),Z7121,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨(R u29 Z1475 29),(R Z5168 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u123 Z2218 123),Z6403,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7307,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4571,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1759,Z5511,Z1759,Z1759⟩,⟨(R u109 Z2357 109),Z6832,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3533,Z7541,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,Z7748,(R u1 Z99 1)⟩,⟨Z1160,(R Z4820 u72 72),Z1160,Z1160⟩,⟨Z1945,Z5656,Z1945,Z1945⟩,⟨Z2747,Z6983,Z2747,Z2747⟩⟩,⟨⟨(R u79 Z343 79),(R Z4030 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1346,Z5097,Z1346,Z1346⟩,⟨(R u109 Z2121 109),Z5784,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u123 (R u113 Z2934 113) 123),Z7176,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R u12 Z575 12),Z4426,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1508 29),Z5425,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6724,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3328,Z7354,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1017 84),Z4614,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1815 u115 115),Z5537,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u80 Z2474 80),Z6857,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3575,Z7590,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3811,Z7798,Z139⟩,⟨Z1210,(R (R Z4841 u72 72) u103 103),Z1210,Z1210⟩,⟨Z1971,Z5688,Z1971,Z1971⟩,⟨Z2769,Z7010,Z2769,Z2769⟩⟩,⟨⟨(R Z379 u16 16),Z4148,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1382 u59 59),Z5123,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2162,(R Z5823 u103 103),Z2162,Z2162⟩,⟨(R Z2994 u124 124),Z7224,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4496,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),Z5452,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6758,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3393,Z7492,Z3393,Z3393⟩⟩,⟨⟨(R u84 Z1035 84),Z4660,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1832,Z5568,Z1832,Z1832⟩,⟨(R u113 Z2516 113),Z6893,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,Z7636,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7644,(R u1 Z4 1)⟩,⟨(R u84 Z1040 84),Z4686,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1837,Z5577,Z1837,Z1837⟩,⟨Z2522,Z6901,Z2522,Z2522⟩⟩,⟨⟨(R Z164 u20 20),Z3837,Z7818,(R Z164 u20 20)⟩,⟨Z1221,(R Z4849 u72 72),Z1221,Z1221⟩,⟨Z1976,Z5698,Z1976,Z1976⟩,⟨Z2774,Z7019,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u123 Z1395 123),(R Z5130 u103 103),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2171,(R Z5833 u103 103),Z2171,Z2171⟩,⟨(R u127 (R u123 Z3038 123) 127),Z7231,(R u127 (R u123 Z3038 123) 127),(R u127 (R u123 Z3038 123) 127)⟩⟩,⟨⟨(R u80 Z710 80),Z4518,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1627 u16 16),Z5458,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2301 45),Z6771,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3401,Z7501,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,Z7688,(R u65 Z34 65)⟩,⟨Z1108,(R Z4757 u72 72),Z1108,Z1108⟩,⟨Z1856,Z5604,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6929,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z256,Z3881,Z256,Z256⟩,⟨(R u29 Z1261 29),(R Z4870 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2038,(R Z5725 u103 103),Z2038,Z2038⟩,⟨(R u127 (R u119 Z2828 119) 127),Z7092,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨Z495,Z4314,Z495,Z495⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5152,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2188,Z6075,Z2188,Z2188⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7259,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4539,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,(R Z5486 u103 103),Z1734,Z1734⟩,⟨(R u45 Z2330 45),Z6815,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3493,Z7523,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,Z7713,(R u65 Z66 65)⟩,⟨Z1138,(R Z4806 u72 72),Z1138,Z1138⟩,⟨(R u45 Z1873 45),Z5634,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2675 u115 115) u124 124),Z6965,(R (R Z2675 u115 115) u124 124),(R (R Z2675 u115 115) u124 124)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4012 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1328,(R Z4896 u72 72),Z1328,Z1328⟩,⟨Z2073,Z5754,Z2073,Z2073⟩,⟨(R u119 Z2872 119),Z7131,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u79 Z550 79),Z4362,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1486 93),Z5178,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u123 Z2231 123),Z6523,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u64 Z3280 64),Z7312,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z936,Z4583,Z936,Z936⟩,⟨Z1765,Z5522,Z1765,Z1765⟩,⟨(R u109 Z2362 109),Z6840,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3542,Z7552,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7769,(R u1 Z104 1)⟩,⟨(R Z1174 u55 55),(R Z4828 u72 72),(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨Z1954,Z5663,Z1954,Z1954⟩,⟨Z2753,Z6989,Z2753,Z2753⟩⟩,⟨⟨Z359,(R Z4036 u72 72),Z359,Z359⟩,⟨Z1353,Z5105,Z1353,Z1353⟩,⟨Z2138,Z5796,Z2138,Z2138⟩,⟨(R u60 Z2959 60),Z7203,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4442,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1529 93),Z5434,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2259 60),Z6740,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3341,Z7363,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4631 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1821,Z5546,Z1821,Z1821⟩,⟨(R u49 Z2491 49),Z6866,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3591,Z7600,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7653,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z4696,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1844,Z5588,Z1844,Z1844⟩,⟨(R u49 Z2526 49),Z6906,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3860,Z194,Z194⟩,⟨Z1229,(R Z4853 u72 72),Z1229,Z1229⟩,⟨(R Z1998 u55 55),(R Z5709 u103 103),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2778,Z7039,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u123 Z1406 123),Z5138,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2176,Z5843,Z2176,Z2176⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7240,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R Z722 u77 77),(R Z4523 u103 103),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1654 u95 95) u128 128),Z5464,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u45 Z2305 45),Z6793,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3436,Z7505,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,Z7692,(R u1 Z38 1)⟩,⟨Z1116,(R Z4761 u72 72),Z1116,Z1116⟩,⟨Z1860,Z5613,Z1860,Z1860⟩,⟨(R u113 Z2558 113),Z6949,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,(R Z3978 u72 72),Z263,Z263⟩,⟨(R u93 Z1286 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,(R Z5730 u103 103),Z2043,Z2043⟩,⟨Z2852,Z7108,Z2852,Z2852⟩⟩,⟨⟨Z505,Z4328,Z505,Z505⟩,⟨(R u84 Z1450 84),Z5158,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2207,Z6113,Z2207,Z2207⟩,⟨Z3201,Z7267,Z3201,Z3201⟩⟩,⟨⟨Z901,Z4548,Z901,Z901⟩,⟨Z1749,Z5494,Z1749,Z1749⟩,⟨(R u45 Z2334 45),Z6821,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3500,Z7531,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,Z7735,(R u65 Z70 65)⟩,⟨Z1143,(R Z4811 u72 72),Z1143,Z1143⟩,⟨(R Z1920 u103 103),Z5641,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6973,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z304,(R (R Z4019 u72 72) u103 103),Z304,Z304⟩,⟨Z1333,Z5090,Z1333,Z1333⟩,⟨(R (R Z2081 u72 72) u103 103),Z5769,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2885,Z7139,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z557 79),Z4383,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1501 29),Z5185,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2244,Z6714,Z2244,Z2244⟩,⟨(R u64 Z3284 64),Z7326,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4595,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1786,Z5527,Z1786,Z1786⟩,⟨Z2381,Z6845,Z2381,Z2381⟩,⟨Z3550,Z7571,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,Z7776,(R u65 Z118 65)⟩,⟨(R u119 Z1193 119),(R Z4832 u72 72),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1961,(R Z5672 u103 103),Z1961,Z1961⟩,⟨Z2758,Z6995,Z2758,Z2758⟩⟩,⟨⟨Z366,Z4130,Z366,Z366⟩,⟨Z1357,Z5113,Z1357,Z1357⟩,⟨Z2154,Z5802,Z2154,Z2154⟩,⟨Z2979,Z7208,Z2979,Z2979⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4451,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1533 93),Z5441,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2270,Z6750,Z2270,Z2270⟩,⟨Z3359,Z7372,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4642 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1825,Z5553,Z1825,Z1825⟩,⟨(R u49 Z2497 49),Z6885,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3613,Z7609,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,Z7661,(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z4704,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z5594,Z1848,Z1848⟩,⟨(R u49 Z2530 49),Z6910,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1236,(R Z4859 u72 72),Z1236,Z1236⟩,⟨(R Z2003 u55 55),Z5713,(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨Z2782,Z7082,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z460 12),Z4171,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1416 12),Z5142,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2180,Z5855,Z2180,Z2180⟩,⟨(R u60 Z3068 60),Z7245,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4528,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2309 45),Z6799,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3452,Z7512,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7699,(R u1 Z42 1)⟩,⟨Z1121,(R Z4766 u72 72),Z1121,Z1121⟩,⟨Z1864,Z5620,Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z6953,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z282,(R Z3994 u72 72),Z282,Z282⟩,⟨(R u93 Z1299 93),(R Z4883 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2048,Z5736,Z2048,Z2048⟩,⟨(R u64 Z2857 64),Z7112,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4339 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1470 29),Z5163,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2213 u59 59),Z6179,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7275,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z908,(R Z4560 u103 103),Z908,Z908⟩,⟨Z1754,Z5501,Z1754,Z1754⟩,⟨(R u45 Z2338 45),Z6829,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3527,Z7536,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3738,Z7742,(R u1 Z90 1)⟩,⟨Z1147,(R Z4817 u72 72),Z1147,Z1147⟩,⟨Z1937,Z5653,Z1937,Z1937⟩,⟨Z2742,Z6977,Z2742,Z2742⟩⟩,⟨⟨Z323,(R Z4024 u72 72),Z323,Z323⟩,⟨Z1341,(R Z5094 u103 103),Z1341,Z1341⟩,⟨(R u109 Z2110 109),Z5775,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z7152,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4404,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1505 29),Z5422,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u12 Z2249 12),Z6721,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3319,Z7340,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z968 84),Z4604,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1812 u103 103) u115 115),(R Z5534 u103 103),(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨Z2435,Z6851,Z2435,Z2435⟩,⟨Z3569,Z7581,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,Z7784,(R u65 Z128 65)⟩,⟨Z1204,(R Z4838 u72 72),Z1204,Z1204⟩,⟨Z1967,(R Z5680 u103 103),Z1967,Z1967⟩,⟨Z2763,Z7003,Z2763,Z2763⟩⟩,⟨⟨(R Z375 u16 16),Z4139,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1368,(R Z5119 u103 103),Z1368,Z1368⟩,⟨Z2159,Z5812,Z2159,Z2159⟩,⟨Z2991,Z7220,Z2991,Z2991⟩⟩,⟨⟨Z671,Z4462,Z671,Z671⟩,⟨Z1552,Z5447,Z1552,Z1552⟩,⟨(R (R Z2291 u76 76) u124 124),Z6755,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3384,Z7489,Z3384,Z3384⟩⟩,⟨⟨(R u84 Z1032 84),Z4655,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1829,(R Z5561 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2509 113),Z6890,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,Z7633,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,Z7668,(R u65 Z29 65)⟩,⟨Z1099,(R Z4753 u72 72),Z1099,Z1099⟩,⟨Z1852,(R Z5600 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2550 113),Z6920,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1245 84),(R Z4864 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2033,Z5719,Z2033,Z2033⟩,⟨Z2786,Z7086,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z475 12),Z4176,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5148,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2184,Z6033,Z2184,Z2184⟩,⟨(R u60 Z3072 60),Z7251,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4535,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5477,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2315 109),Z6808,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3458,Z7516,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,Z7706,(R u65 Z62 65)⟩,⟨Z1128,(R Z4802 u72 72),Z1128,Z1128⟩,⟨Z1868,(R Z5627 u103 103),Z1868,Z1868⟩,⟨Z2666,Z6960,Z2666,Z2666⟩⟩,⟨⟨Z292,(R Z4007 u72 72),Z292,Z292⟩,⟨Z1316,(R Z4889 u72 72),Z1316,Z1316⟩,⟨Z2055,Z5743,Z2055,Z2055⟩,⟨(R Z2863 u55 55),Z7122,(R Z2863 u55 55),(R Z2863 u55 55)⟩⟩,⟨⟨(R u12 Z515 12),Z4351,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1476 29),(R Z5170 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u123 Z2223 123),Z6449,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7308,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u84 Z923 84),Z4572,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1760,Z5512,Z1760,Z1760⟩,⟨(R u109 Z2358 109),Z6833,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3536,Z7543,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,Z7749,(R u1 Z100 1)⟩,⟨Z1165,(R Z4821 u72 72),Z1165,Z1165⟩,⟨Z1946,Z5657,Z1946,Z1946⟩,⟨Z2748,Z6984,Z2748,Z2748⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4031 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1347,Z5098,Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R Z5790 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),Z7180,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4427,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1509 29),Z5426,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2254 60),Z6725,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3333,Z7355,Z3333,Z3333⟩⟩,⟨⟨(R u84 Z1018 84),Z4615,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1817 u103 103) u115 115),Z5538,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u80 Z2476 80),Z6858,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3577,Z7591,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z7800,Z141⟩,⟨Z1211,(R Z4842 u72 72),Z1211,Z1211⟩,⟨Z1972,Z5689,Z1972,Z1972⟩,⟨Z2770,Z7011,Z2770,Z2770⟩⟩,⟨⟨Z406,Z4151,Z406,Z406⟩,⟨(R Z1383 u59 59),Z5125,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2164,(R Z5824 u103 103),Z2164,Z2164⟩,⟨(R Z2995 u124 124),Z7227,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4498,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,Z5454,Z1606,Z1606⟩,⟨(R u45 Z2297 45),Z6759,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3394,Z7493,Z3394,Z3394⟩⟩,⟨⟨(R u84 Z1036 84),Z4666,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1833,Z5570,Z1833,Z1833⟩,⟨(R u113 Z2517 113),Z6894,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,Z7637,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7645,(R u1 Z18 1)⟩,⟨(R u84 Z1041 84),Z4687,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1838,Z5579,Z1838,Z1838⟩,⟨(R u49 Z2523 49),Z6903,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3839,Z7820,(R u84 Z177 84)⟩,⟨(R Z1224 u20 20),(R Z4850 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1984,Z5700,Z1984,Z1984⟩,⟨Z2775,Z7022,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),(R Z4159 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u123 Z1396 123),Z5133,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2172,Z5838,Z2172,Z2172⟩,⟨(R u127 (R u123 Z3044 123) 127),Z7232,(R u127 (R u123 Z3044 123) 127),(R u127 (R u123 Z3044 123) 127)⟩⟩,⟨⟨(R u80 Z711 80),Z4519,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u80 Z1644 80),Z5459,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2302 45),Z6773,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3432,Z7502,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z7689,Z35⟩,⟨Z1110,(R Z4758 u72 72),Z1110,Z1110⟩,⟨Z1857,Z5606,Z1857,Z1857⟩,⟨(R u113 Z2555 113),Z6946,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z258,Z3887,Z258,Z258⟩,⟨(R u29 Z1266 29),(R Z4871 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2039,(R Z5726 u103 103),Z2039,Z2039⟩,⟨(R u119 (R (R Z2836 u103 103) u115 115) 119),Z7097,(R u119 (R (R Z2836 u103 103) u115 115) 119),(R u119 (R (R Z2836 u103 103) u115 115) 119)⟩⟩,⟨⟨Z502,Z4318,Z502,Z502⟩,⟨Z1440,Z5153,Z1440,Z1440⟩,⟨Z2189,Z6077,Z2189,Z2189⟩,⟨Z3158,Z7260,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4540,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5489,Z1735,Z1735⟩,⟨(R u45 Z2331 45),Z6818,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3495,Z7524,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,Z7715,(R u65 Z67 65)⟩,⟨Z1139,(R Z4807 u72 72),Z1139,Z1139⟩,⟨(R u45 Z1885 45),Z5636,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6966,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4014 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1329,(R Z4899 u72 72),Z1329,Z1329⟩,⟨(R (R Z2078 u72 72) u103 103),Z5759,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u119 Z2873 119),Z7134,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u79 Z551 79),Z4374,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1493 93),Z5179,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u123 Z2235 123),Z6547,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7313,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z953,Z4584,Z953,Z953⟩,⟨Z1770,Z5523,Z1770,Z1770⟩,⟨(R u109 Z2363 109),Z6841,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3543,Z7554,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,Z7770,(R u65 Z115 65)⟩,⟨(R u119 Z1181 119),(R Z4829 u72 72),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1956,Z5667,Z1956,Z1956⟩,⟨Z2754,Z6992,Z2754,Z2754⟩⟩,⟨⟨Z360,(R Z4042 u72 72),Z360,Z360⟩,⟨Z1354,Z5106,Z1354,Z1354⟩,⟨Z2145,Z5797,Z2145,Z2145⟩,⟨(R u60 Z2961 60),Z7204,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4443,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1530 93),Z5436,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6741,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3351,Z7364,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4632 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1822,Z5547,Z1822,Z1822⟩,⟨(R u49 Z2493 49),Z6869,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3593,Z7602,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7654,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z4701,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,Z5589,Z1845,Z1845⟩,⟨(R u49 Z2527 49),Z6907,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1231,(R Z4854 u72 72),Z1231,Z1231⟩,⟨Z1999,Z5710,Z1999,Z1999⟩,⟨Z2779,Z7047,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z452 65),Z4167,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1407 u95 95),Z5139,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2177,Z5845,Z2177,Z2177⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7241,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4524 u103 103),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5465 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2306 45),Z6794,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3437,Z7506,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,Z7694,(R u1 Z39 1)⟩,⟨Z1117,(R Z4762 u72 72),Z1117,Z1117⟩,⟨Z1861,Z5615,Z1861,Z1861⟩,⟨Z2574,Z6950,Z2574,Z2574⟩⟩,⟨⟨Z267,(R Z3979 u72 72),Z267,Z267⟩,⟨(R u93 Z1287 93),(R (R Z4877 u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,Z5732,Z2044,Z2044⟩,⟨Z2853,Z7109,Z2853,Z2853⟩⟩,⟨⟨(R Z506 u76 76),Z4329,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5159,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R Z2210 u59 59),Z6115,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3202,Z7269,Z3202,Z3202⟩⟩,⟨⟨(R Z905 u20 20),Z4555,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1750,Z5495,Z1750,Z1750⟩,⟨(R u45 Z2335 45),Z6822,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3501,Z7532,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7736,(R u65 Z71 65)⟩,⟨Z1144,(R Z4814 u72 72),Z1144,Z1144⟩,⟨Z1924,Z5643,Z1924,Z1924⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6974,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z310,(R (R Z4020 u72 72) u103 103),Z310,Z310⟩,⟨Z1335,Z5091,Z1335,Z1335⟩,⟨Z2083,Z5770,Z2083,Z2083⟩,⟨(R Z2892 u128 128),Z7145,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4387,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),Z5188,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2245 60),Z6715,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R Z3288 u63 63) 64),Z7332,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4598,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1788,Z5530,Z1788,Z1788⟩,⟨(R u45 Z2383 45),Z6848,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3563,Z7578,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,Z7777,(R u65 Z125 65)⟩,⟨(R Z1195 u95 95),(R Z4833 u72 72),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1962,Z5675,Z1962,Z1962⟩,⟨Z2759,Z6996,Z2759,Z2759⟩⟩,⟨⟨Z369,Z4131,Z369,Z369⟩,⟨Z1358,Z5116,Z1358,Z1358⟩,⟨Z2156,Z5803,Z2156,Z2156⟩,⟨Z2982,Z7209,Z2982,Z2982⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4452,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5443,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2273,Z6751,Z2273,Z2273⟩,⟨Z3361,Z7374,Z3361,Z3361⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4643 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1826,Z5554,Z1826,Z1826⟩,⟨(R u49 Z2505 49),Z6887,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3614,Z7612,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,Z7662,(R u65 Z26 65)⟩,⟨Z1091,Z4714,Z1091,Z1091⟩,⟨Z1849,Z5596,Z1849,Z1849⟩,⟨(R u49 Z2531 49),Z6911,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1238 84),(R (R Z4860 u72 72) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2030,Z5715,Z2030,Z2030⟩,⟨Z2783,Z7083,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z463 12),Z4172,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u60 Z1417 60),Z5143,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2181,Z5858,Z2181,Z2181⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7248,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4530,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5474,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2310 45),Z6801,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3454,Z7513,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,Z7700,(R u1 Z43 1)⟩,⟨Z1124,(R Z4799 u72 72),Z1124,Z1124⟩,⟨Z1865,Z5621,Z1865,Z1865⟩,⟨Z2628,Z6954,Z2628,Z2628⟩⟩,⟨⟨Z283,(R Z3995 u72 72),Z283,Z283⟩,⟨Z1304,(R Z4884 u72 72),Z1304,Z1304⟩,⟨Z2049,Z5738,Z2049,Z2049⟩,⟨(R u64 Z2858 64),Z7115,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z510,Z4343,Z510,Z510⟩,⟨(R u29 Z1473 29),(R Z5165 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2214 u59 59),Z6187,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7280,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u84 Z920 84),Z4563,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1755,Z5504,Z1755,Z1755⟩,⟨(R u45 Z2339 45),Z6830,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3528,Z7539,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,Z7743,(R u1 Z91 1)⟩,⟨Z1148,(R (R Z4818 u72 72) u103 103),Z1148,Z1148⟩,⟨Z1940,Z5654,Z1940,Z1940⟩,⟨Z2743,Z6979,Z2743,Z2743⟩⟩,⟨⟨(R Z325 u15 15),(R Z4026 u72 72),(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1343,Z5095,Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z5777,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),Z7153,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4414,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1506 29),(R Z5423 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2250 60),Z6722,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3320,Z7345,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z970 84),Z4607,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1813 u103 103),Z5535,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2457 u16 16),Z6853,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3570,Z7588,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,Z7788,(R u65 Z129 65)⟩,⟨Z1205,(R Z4839 u72 72),Z1205,Z1205⟩,⟨Z1968,(R Z5682 u103 103),Z1968,Z1968⟩,⟨Z2764,Z7004,Z2764,Z2764⟩⟩,⟨⟨(R Z377 u16 16),Z4146,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1374,Z5120,Z1374,Z1374⟩,⟨Z2160,(R Z5819 u103 103),Z2160,Z2160⟩,⟨Z2992,Z7221,Z2992,Z2992⟩⟩,⟨⟨(R Z692 u16 16),Z4470,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),Z5449,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6756,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3385,Z7490,Z3385,Z3385⟩⟩,⟨⟨(R u84 Z1033 84),Z4656,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1830,(R Z5564 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2510 113),Z6891,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,Z7634,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3674,Z7670,(R u65 Z30 65)⟩,⟨Z1101,(R Z4754 u72 72),Z1101,Z1101⟩,⟨Z1853,Z5601,Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z6921,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3877,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1251 u72 72),(R Z4866 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2034,Z5720,Z2034,Z2034⟩,⟨(R u127 (R u119 Z2815 119) 127),Z7087,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨Z478,Z4182,Z478,Z478⟩,⟨(R u12 Z1425 12),(R Z5149 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2185,Z6035,Z2185,Z2185⟩,⟨(R u60 (R Z3076 u59 59) 60),Z7252,(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u109 Z2322 109),Z6810,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,Z7517,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,Z7707,(R u65 Z63 65)⟩,⟨Z1131,(R Z4803 u72 72),Z1131,Z1131⟩,⟨Z1869,(R Z5628 u103 103),Z1869,Z1869⟩,⟨(R u84 Z2667 84),Z6961,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z293,(R Z4008 u72 72),Z293,Z293⟩,⟨Z1321,(R Z4890 u72 72),Z1321,Z1321⟩,⟨Z2067,Z5745,Z2067,Z2067⟩,⟨(R u119 Z2867 119),Z7125,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u12 Z516 12),Z4352,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1477 29),Z5173,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2224,Z6475,Z2224,Z2224⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7309,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4575,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1761,Z5516,Z1761,Z1761⟩,⟨(R u109 Z2359 109),Z6834,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3538,Z7546,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,Z7751,(R u1 Z101 1)⟩,⟨(R Z1171 u55 55),(R Z4822 u72 72),(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨Z1948,Z5658,Z1948,Z1948⟩,⟨Z2749,Z6985,Z2749,Z2749⟩⟩,⟨⟨Z354,(R Z4032 u72 72),Z354,Z354⟩,⟨Z1348,Z5100,Z1348,Z1348⟩,⟨(R u109 Z2128 109),(R Z5791 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,Z7182,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z580 12),Z4431,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1510 29),Z5427,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u12 Z2255 12),Z6726,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3335,Z7356,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1020 84),Z4616,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u80 Z2479 80),Z6860,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3578,Z7592,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3823,Z7803,(R u12 Z146 12)⟩,⟨Z1215,(R Z4844 u72 72),Z1215,Z1215⟩,⟨Z1973,Z5691,Z1973,Z1973⟩,⟨Z2771,Z7013,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z414 1),Z4152,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5127,Z1388,Z1388⟩,⟨Z2165,(R Z5826 u103 103),Z2165,Z2165⟩,⟨(R Z2996 u124 124),Z7228,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z696,Z4506,Z696,Z696⟩,⟨(R u64 Z1615 64),Z5455,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u45 Z2298 45),Z6761,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3395,Z7494,Z3395,Z3395⟩⟩,⟨⟨(R u84 Z1037 84),Z4667,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1834,Z5572,Z1834,Z1834⟩,⟨(R u113 Z2518 113),Z6895,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,Z7638,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7646,(R u65 Z19 65)⟩,⟨Z1042,Z4694,Z1042,Z1042⟩,⟨Z1840,Z5582,Z1840,Z1840⟩,⟨(R u49 Z2524 49),Z6904,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3854,Z7824,(R u84 Z183 84)⟩,⟨(R Z1226 u20 20),(R (R Z4851 u72 72) u103 103),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1990,Z5703,Z1990,Z1990⟩,⟨Z2776,Z7024,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z441 65),Z4162,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u123 Z1401 123),Z5134,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2174,Z5839,Z2174,Z2174⟩,⟨(R (R u123 (R Z3049 u115 115) 123) u124 124),Z7233,(R (R u123 (R Z3049 u115 115) 123) u124 124),(R (R u123 (R Z3049 u115 115) 123) u124 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4520,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1646 80),Z5460,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2303 45),Z6774,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3433,Z7503,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,Z7690,(R u1 Z36 1)⟩,⟨Z1111,(R Z4759 u72 72),Z1111,Z1111⟩,⟨Z1858,Z5610,Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z6947,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z3889,Z261,Z261⟩,⟨(R u29 Z1267 29),(R Z4872 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2040,(R Z5727 u103 103),Z2040,Z2040⟩,⟨Z2840,Z7102,Z2840,Z2840⟩⟩,⟨⟨Z503,Z4326,Z503,Z503⟩,⟨(R u84 Z1441 84),Z5155,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2198,Z6079,Z2198,Z2198⟩,⟨(R u64 Z3169 64),Z7265,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z883,Z4546,Z883,Z883⟩,⟨Z1736,Z5490,Z1736,Z1736⟩,⟨(R u45 Z2332 45),Z6819,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3496,Z7525,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,Z7733,(R u65 Z68 65)⟩,⟨Z1140,(R Z4808 u72 72),Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z5638,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6971,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4015 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1330,Z5088,Z1330,Z1330⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5763 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u119 Z2876 119),Z7137,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u79 Z555 79),Z4378,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z5181,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R Z2237 u111 111),Z6575,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7314,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨Z954,(R Z4591 u103 103),Z954,Z954⟩,⟨Z1774,(R Z5524 u103 103),Z1774,Z1774⟩,⟨(R u109 Z2364 109),Z6842,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3545,Z7567,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7771,(R u65 Z116 65)⟩,⟨(R u119 Z1184 119),(R (R Z4830 u72 72) u103 103),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1957,Z5668,Z1957,Z1957⟩,⟨Z2755,Z6993,Z2755,Z2755⟩⟩,⟨⟨Z363,(R Z4043 u72 72),Z363,Z363⟩,⟨Z1355,Z5110,Z1355,Z1355⟩,⟨Z2150,Z5798,Z2150,Z2150⟩,⟨(R u60 Z2962 60),Z7206,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4449,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6743,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3352,Z7370,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4635 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1823,Z5549,Z1823,Z1823⟩,⟨(R u49 Z2494 49),Z6871,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3594,Z7605,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,Z7655,(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z4702,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,Z5591,Z1846,Z1846⟩,⟨(R u49 Z2528 49),Z6908,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z218,Z3864,Z218,Z218⟩,⟨(R u84 Z1232 84),(R Z4855 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2001 u55 55),Z5711,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2780,Z7050,Z2780,Z2780⟩⟩,⟨⟨(R Z455 u77 77),Z4169,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1413,(R Z5140 u103 103),Z1413,Z1413⟩,⟨Z2178,Z5848,Z2178,Z2178⟩,⟨(R u60 Z3066 60),Z7242,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),Z4526,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5469,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2307 45),Z6797,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3439,Z7507,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z7697,(R u1 Z40 1)⟩,⟨Z1118,(R Z4763 u72 72),Z1118,Z1118⟩,⟨Z1862,(R Z5617 u103 103),Z1862,Z1862⟩,⟨(R u49 Z2578 49),Z6951,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z269,(R Z3990 u72 72),Z269,Z269⟩,⟨(R u93 Z1292 93),(R (R Z4879 u72 72) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,Z5733,Z2045,Z2045⟩,⟨(R u64 Z2854 64),Z7110,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z507 u76 76),Z4331,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1468 29),Z5160,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2211,Z6125,Z2211,Z2211⟩,⟨(R (R Z3205 u125 125) u128 128),Z7272,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4556,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1751,Z5497,Z1751,Z1751⟩,⟨(R u45 Z2336 45),Z6824,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3505,Z7533,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7738,Z88⟩,⟨Z1145,(R Z4815 u72 72),Z1145,Z1145⟩,⟨Z1925,Z5645,Z1925,Z1925⟩,⟨(R u113 Z2726 113),Z6975,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4022 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1336,Z5092,Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z5772,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2916 u59 59),Z7147,(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u12 Z567 12),Z4402,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1503 29),Z5420,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u12 Z2246 12),Z6719,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3317,Z7336,Z3317,Z3317⟩⟩,⟨⟨(R Z960 u20 20),Z4599,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,Z5532,Z1789,Z1789⟩,⟨(R u45 Z2384 45),Z6849,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3564,Z7579,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,Z7779,(R u65 Z126 65)⟩,⟨Z1201,(R Z4834 u72 72),Z1201,Z1201⟩,⟨Z1963,Z5676,Z1963,Z1963⟩,⟨Z2760,Z7001,Z2760,Z2760⟩⟩,⟨⟨Z372,Z4135,Z372,Z372⟩,⟨Z1359,Z5117,Z1359,Z1359⟩,⟨Z2157,Z5807,Z2157,Z2157⟩,⟨Z2989,Z7210,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4454,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1535 93),Z5444,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2279,Z6752,Z2279,Z2279⟩,⟨Z3375,Z7377,Z3375,Z3375⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4644 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1827,Z5555,Z1827,Z1827⟩,⟨(R u113 Z2507 113),Z6888,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,Z7613,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3660,Z7664,(R u65 Z27 65)⟩,⟨Z1095,Z4715,Z1095,Z1095⟩,⟨Z1850,Z5598,Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6912,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1240 84),(R Z4861 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2031,(R Z5717 u103 103),Z2031,Z2031⟩,⟨Z2784,Z7084,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z471 12),Z4174,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1419 12),Z5144,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2182,Z5864,Z2182,Z2182⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7249,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4531,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5475,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2312 45),Z6803,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3455,Z7514,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,Z7702,(R u1 Z44 1)⟩,⟨Z1125,(R Z4800 u72 72),Z1125,Z1125⟩,⟨Z1866,Z5623,Z1866,Z1866⟩,⟨(R u60 Z2645 60),Z6956,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z290,(R Z3998 u72 72),Z290,Z290⟩,⟨Z1307,(R Z4885 u72 72),Z1307,Z1307⟩,⟨Z2050,Z5739,Z2050,Z2050⟩,⟨Z2859,Z7120,Z2859,Z2859⟩⟩,⟨⟨(R Z511 u76 76),Z4346,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1474 29),(R Z5167 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2217,Z6221,Z2217,Z2217⟩,⟨(R Z3209 u125 125),Z7284,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u84 Z921 84),Z4567,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1756,Z5510,Z1756,Z1756⟩,⟨(R u109 Z2356 109),Z6831,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3531,Z7540,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,Z7745,(R u1 Z92 1)⟩,⟨Z1154,(R Z4819 u72 72),Z1154,Z1154⟩,⟨Z1943,(R Z5655 u103 103),Z1943,Z1943⟩,⟨Z2744,Z6982,Z2744,Z2744⟩⟩,⟨⟨(R u79 Z340 79),(R Z4027 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1345,Z5096,Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z5781,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z7155,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R u12 Z574 12),Z4422,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1507 29),Z5424,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u12 Z2251 12),Z6723,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3325,Z7353,Z3325,Z3325⟩⟩,⟨⟨(R Z988 u115 115),Z4608,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R (R Z1814 u103 103) u115 115),Z5536,(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨Z2472,Z6856,Z2472,Z2472⟩,⟨Z3572,Z7589,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,Z7797,(R u65 Z130 65)⟩,⟨Z1209,(R Z4840 u72 72),Z1209,Z1209⟩,⟨Z1969,(R Z5685 u103 103),Z1969,Z1969⟩,⟨Z2768,Z7009,Z2768,Z2768⟩⟩,⟨⟨(R Z378 u16 16),Z4147,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1377,Z5122,Z1377,Z1377⟩,⟨Z2161,(R Z5821 u103 103),Z2161,Z2161⟩,⟨(R Z2993 u124 124),Z7222,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4495,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),Z5450,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6757,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3392,Z7491,Z3392,Z3392⟩⟩,⟨⟨(R u84 Z1034 84),Z4659,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1831,Z5567,Z1831,Z1831⟩,⟨(R u113 Z2515 113),Z6892,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,Z7635,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3675,Z7673,(R u65 Z31 65)⟩,⟨Z1102,(R Z4755 u72 72),Z1102,Z1102⟩,⟨Z1854,Z5602,Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z6925,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z1254,(R (R Z4868 u72 72) u103 103),Z1254,Z1254⟩,⟨Z2036,Z5721,Z2036,Z2036⟩,⟨(R u119 Z2817 119),Z7088,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z491,Z4183,Z491,Z491⟩,⟨(R u60 Z1426 60),Z5150,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2186,Z6055,Z2186,Z2186⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7257,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4537,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R Z5483 u103 103),Z1723,Z1723⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z6811,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,⟨Z3489,Z7519,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,Z7709,(R u65 Z64 65)⟩,⟨Z1135,(R Z4804 u72 72),Z1135,Z1135⟩,⟨Z1870,(R Z5630 u103 103),Z1870,Z1870⟩,⟨(R u84 Z2670 84),Z6962,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4010 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1322,(R Z4892 u72 72),Z1322,Z1322⟩,⟨Z2068,Z5748,Z2068,Z2068⟩,⟨(R u119 Z2869 119),Z7128,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u12 Z522 12),Z4354,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1483 29),Z5174,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u123 Z2225 123),Z6507,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u64 Z3278 64),Z7310,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z929,Z4576,Z929,Z929⟩,⟨Z1762,Z5517,Z1762,Z1762⟩,⟨(R u109 Z2360 109),Z6836,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3539,Z7547,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,Z7754,(R u1 Z102 1)⟩,⟨(R Z1172 u55 55),(R Z4824 u72 72),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1949,Z5659,Z1949,Z1949⟩,⟨Z2750,Z6986,Z2750,Z2750⟩⟩,⟨⟨Z356,(R Z4034 u72 72),Z356,Z356⟩,⟨Z1349,Z5103,Z1349,Z1349⟩,⟨Z2133,(R Z5792 u103 103),Z2133,Z2133⟩,⟨(R u60 Z2950 60),Z7185,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u12 Z581 12),Z4435,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1527 93),Z5429,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u12 Z2257 12),Z6736,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3337,Z7357,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4623 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1819,Z5542,Z1819,Z1819⟩,⟨(R (R Z2482 u111 111) u128 128),Z6863,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3579,Z7597,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3829,Z7805,(R u12 Z152 12)⟩,⟨Z1216,(R Z4845 u72 72),Z1216,Z1216⟩,⟨Z1974,Z5693,Z1974,Z1974⟩,⟨Z2772,Z7016,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z415 1),Z4154,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u123 Z1390 123),Z5128,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2166,(R Z5828 u103 103),Z2166,Z2166⟩,⟨(R Z2998 u124 124),Z7229,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4514,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u64 Z1621 64),(R Z5456 u103 103),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u45 Z2299 45),Z6767,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3397,Z7495,Z3397,Z3397⟩⟩,⟨⟨(R u84 Z1038 84),Z4668,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1835,Z5573,Z1835,Z1835⟩,⟨(R u113 Z2519 113),Z6896,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3635,Z7640,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34304 ok34304)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s40120 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490073) (lf 738675560972320788) (lf 155653)) (node (lf 26941055082509) (lf 819750800632234030) (lf 1071939182068416526) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 7822176178857304195102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 7527136372163099492404) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794827) (lf 3211591) (lf 1130504672680280102) (lf 43432789794827)) (node (lf 8929043885775664726162) (lf 105558351306816) (lf 972885281718435862) (lf 8929043885775664726162)) (node (lf 1728595) (lf 1144001175227056158) (lf 1728595) (lf 1728595)) (node (lf 139104396091597) (lf 9371909859828724056118) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 153935386165256) (lf 3219847) (lf 138003206422598) (lf 153935386165256)) (node (lf 35737953558569) (lf 1008923970718318659) (lf 1098987168514752560) (lf 35737953558569)) (node (lf 9076798002144061472918) (lf 8855401018067335692328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566579) (lf 7896161338824648720460) (lf 8389566579) (lf 8389566579))) (node (node (lf 30239724199943) (lf 1008893184392323102) (lf 1044925280483049480) (lf 30239724199943)) (node (lf 12685058205) (lf 7895990175650529263644) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 9371954890327439704108) (lf 8523604047) (lf 8523604047)) (node (lf 139104664527037) (lf 138001863180296) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597587) (lf 3227941) (lf 1130531059751780372) (lf 1597587)) (node (lf 1062952877763674276) (lf 1080959575597277230) (lf 1108015258624950286) (lf 1062952877763674276)) (node (lf 119310502125765) (lf 7895990176750040891422) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 9371864822732938641460) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509587) (lf 3539279) (lf 101163324604464) (lf 46731190509587)) (node (lf 134702322573477) (lf 1144019866924638272) (lf 891802890870849572) (lf 134702322573477)) (node (lf 12544308438262509879316) (lf 6641602578033813061672) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826572574767) (lf 7822338327135587500096) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85837127663780156267462668) (lf 756694358065217564) (lf 138004682965102) (lf 85837127663780156267462668)) (node (lf 101717107974313) (lf 1135039058432458864) (lf 1071975470918910008) (lf 101717107974313)) (node (lf 778323) (lf 8855220876281263800364) (lf 778323) (lf 778323)) (node (lf 1135041812513980596) (lf 1080980466318344270) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 8486322024707362447522) (lf 864783498371137576) (lf 14495907848) (lf 8486322024707362447522)) (node (lf 12953575607) (lf 8855256896282189807644) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 7527091332868290822190) (lf 876645) (lf 876645)) (node (lf 8523849841) (lf 16844439564) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1105927) (lf 3211569) (lf 891797948437413910) (lf 1105927)) (node (lf 131404458746023) (lf 1008905279020367907) (lf 891794094777827348) (lf 131404458746023)) (node (lf 1679437) (lf 7527091324072197799966) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 9372026952319524274228) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 954862087519248516) (lf 3539291) (lf 135250333057072) (lf 954862087519248516)) (node (lf 65424767508503) (lf 1008918477656555596) (lf 1062968270321975332) (lf 65424767508503)) (node (lf 134705007206549) (lf 7895990182247599030312) (lf 134705007206549) (lf 134705007206549)) (node (lf 1080995317913796782) (lf 8265105220901695832128) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1843357) (lf 954870333855924252) (lf 1099008061853302892) (lf 1843357)) (node (lf 1007659) (lf 7526983236581629083676) (lf 9076861042636729712710) (lf 1007659)) (node (lf 2056403) (lf 9371765739143089799212) (lf 2056403) (lf 2056403)) (node (lf 140204310323415) (lf 9372081013107238862932) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 26940786647049) (lf 783720904101576748) (lf 130856380121096) (lf 26940786647049)) (node (lf 12953559225) (lf 8855337961075482624028) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 7527172397661583638574) (lf 1925315) (lf 1925315)) (node (lf 925761) (lf 16846094348) (lf 925761) (lf 925761)))) (node (node (node (lf 4899020807) (lf 3440955) (lf 1130494776941264932) (lf 4899020807)) (node (lf 62126769446953) (lf 1008906378532012067) (lf 972867689532129302) (lf 62126769446953)) (node (lf 61028197523471) (lf 9371810767442782191646) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722466349) (lf 9371846809433940754486) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171532423) (lf 3342697) (lf 1130538758749208632) (lf 118208171532423)) (node (lf 135802102669463) (lf 131954482479182) (lf 1044953871946678310) (lf 135802102669463)) (node (lf 119311441748167) (lf 7527172394363048755240) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 8265096218100487585864) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99517413531813) (lf 774708756708950046) (lf 14495629320) (lf 99517413531813)) (node (lf 2056347) (lf 6420241642551826022428) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 8855355984270085161004) (lf 15101305045) (lf 15101305045)) (node (lf 958521) (lf 16844423176) (lf 958521) (lf 958521))) (node (node (lf 127555698237606) (lf 954857689941966892) (lf 828753594659684364) (lf 127555698237606)) (node (lf 97926681115943859833552900) (lf 8855392004271011168284) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 9371900848231422787630) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 10402267150) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 81372115238932) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 900815587817930787) (lf 118758396182542) (lf 90671650296583557193433100)) (node (lf 963880284776317062) (lf 9297915704756752678942) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 8265006135112823734324) (lf 6912794663) (lf 6912794663))) (node (node (lf 43433863667727) (lf 3408201) (lf 1130512369261789222) (lf 43433863667727)) (node (lf 64324987412517) (lf 963875884313002048) (lf 1071975468637208598) (lf 64324987412517)) (node (lf 5839151123) (lf 9371900839435329765406) (lf 5839151123) (lf 5839151123)) (node (lf 139104127590573) (lf 9298239977124063477814) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 253979) (lf 3441021) (lf 1130533262130511942) (lf 253979)) (node (lf 3825655849) (lf 1135024764781297750) (lf 1062977062656868400) (lf 3825655849)) (node (lf 123709622509769) (lf 9371954888128416448552) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566517) (lf 8265105227498765598796) (lf 8389566517) (lf 8389566517))) (node (node (lf 88859811120682653817520134) (lf 1080953531370700830) (lf 91262686642184) (lf 88859811120682653817520134)) (node (lf 16980091037) (lf 9371729701549977747484) (lf 16980091037) (lf 16980091037)) (node (lf 17114603743) (lf 6715425586424339398702) (lf 17114603743) (lf 17114603743)) (node (lf 1139548160517701820) (lf 16846094344) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 1130534358286712852) (lf 1409359877)) (node (lf 26941189349391) (lf 1135014320159031342) (lf 6789077440436839301140) (lf 26941189349391)) (node (lf 128107668906183) (lf 9371729702649489375262) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807456308923179341512744) (lf 1080962874132250676) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46731190509573) (lf 3473749) (lf 108862053597232) (lf 46731190509573)) (node (lf 134702591025317) (lf 963880284506996808) (lf 1071946878650023972) (lf 134702591025317)) (node (lf 134704738771155) (lf 774711500119310376) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826438094895) (lf 9298077853035035983936) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10551960965571011592206) (lf 810737553593761820) (lf 135254427000950) (lf 10551960965571011592206)) (node (lf 105565532897460) (lf 1144046255204073539) (lf 9076861034940148318264) (lf 105565532897460)) (node (lf 1007699) (lf 7527082324569524437036) (lf 1007699) (lf 1007699)) (node (lf 2023543) (lf 1135024762163740750) (lf 2023543) (lf 2023543))) (node (node (lf 1384489) (lf 900827139132686376) (lf 134148203610120) (lf 1384489)) (node (lf 12819292335) (lf 7527136358968959959068) (lf 12819292335) (lf 12819292335)) (node (lf 942115) (lf 8264961095818015064110) (lf 942115) (lf 942115)) (node (lf 1040481) (lf 137998775795724) (lf 1040481) (lf 1040481)))) (node (node (node (lf 4764803079) (lf 3375413) (lf 118757323137046) (lf 4764803079)) (node (lf 130854635823274) (lf 1080962877555081268) (lf 7231952420594004721684) (lf 130854635823274)) (node (lf 12249052438445024641036) (lf 8264961087021922041886) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 109412288176133265261412394) (lf 864791189248278582) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5838659603) (lf 3440993) (lf 891813891691561016) (lf 5838659603)) (node (lf 93696104730989123407855654) (lf 1080976073842098252) (lf 882796790993518630) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 9371729708147047514152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 8855446067257749012544) (lf 1974385) (lf 1974385))) (node (node (lf 319523) (lf 1008892084880957468) (lf 1099009161364930670) (lf 319523)) (node (lf 1548459) (lf 8855148809891132719132) (lf 1071986468182671468) (lf 1548459)) (node (lf 9224371956932425629850) (lf 8265006130714777223212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050111280365782) (lf 9298239994716249522262) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 57727112224777) (lf 810742495423397932) (lf 1071986461069115400) (lf 57727112224777)) (node (lf 581699) (lf 7822338307344378200092) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 9298059828740921819182) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 138004547862540) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006739467) (lf 3350935) (lf 882795697320525860) (lf 1006739467)) (node (lf 11216124835161333678124) (lf 1080963973643681827) (lf 972868789043773462) (lf 11216124835161333678124)) (node (lf 100949364644899552838074382) (lf 9371846796239801221150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016382146554406048989228) (lf 8855355989767643299894) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963857191810515078) (lf 3309933) (lf 138003206406212) (lf 963857191810515078)) (node (lf 135801968320663) (lf 139651063988302) (lf 882806686598234160) (lf 135801968320663)) (node (lf 135804250415303) (lf 9298059825442386935848) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507124990184) (lf 8855401035659521736776) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 125906229469349) (lf 878300893987373086) (lf 118757188075528) (lf 125906229469349)) (node (lf 4362575917) (lf 7895981168451274506268) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 1080958476085739564) (lf 14832803997) (lf 14832803997)) (node (lf 2056315) (lf 137998641561608) (lf 2056315) (lf 2056315))) (node (node (lf 3154468875) (lf 1008900880973791267) (lf 1062950674377408524) (lf 3154468875)) (node (lf 125908377182341) (lf 9298122869240100470812) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 8855446057362144362542) (lf 16443613413) (lf 16443613413)) (node (lf 3457291) (lf 138001863180302) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1130504671472320532) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 918829986596020270) (lf 118759604289550) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 7527046288075924013086) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 7822320306140008218676) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3391821) (lf 1062940781927301158) (lf 10134659219)) (node (lf 64325524299813) (lf 1008913531800387648) (lf 9076861016248450646038) (lf 64325524299813)) (node (lf 16309215443) (lf 9371909846634584522782) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 900825483825446976) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269907) (lf 3383707) (lf 1130537660177088582) (lf 1269907)) (node (lf 3825639465) (lf 1080987063388209219) (lf 1071986461069115440) (lf 3825639465)) (node (lf 123159866687700) (lf 6641611587432091074604) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664576213) (lf 8855446073854818779212) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 127005338443943) (lf 1134993975838007326) (lf 118758396182536) (lf 127005338443943)) (node (lf 4362592287) (lf 810733700068573212) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 810743595673223214) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 138004547862536) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 738675561106538518) (lf 2483134469)) (node (lf 25841409253391) (lf 864790095440904244) (lf 972867689397911572) (lf 25841409253391)) (node (lf 15638143177) (lf 810734799580200990) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388489) (lf 9371900851529957670964) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516339626117) (lf 3424599) (lf 127553751547952) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 1144024264971190339) (lf 8560118002699601379364) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 9371720700947792756776) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192090799) (lf 1008911876090347584) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14966579351) (lf 864780749122306076) (lf 1071984265065775208) (lf 14966579351)) (node (lf 516157) (lf 1144052856904466556) (lf 1071975471724216388) (lf 516157)) (node (lf 1810635) (lf 9297969755648862617644) (lf 1810635) (lf 1810635)) (node (lf 7986667575) (lf 1135039055815114830) (lf 7986667575) (lf 7986667575))) (node (node (lf 57727112241189) (lf 1008898686447255592) (lf 1044936275599491080) (lf 57727112241189)) (node (lf 17114325167) (lf 8265006121918684200988) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 7379562416274619760686) (lf 1990885) (lf 1990885)) (node (lf 8523620417) (lf 10402267148) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2617434119) (lf 3506485) (lf 1062934734277804054) (lf 2617434119)) (node (lf 35737416622125) (lf 1144013272338382900) (lf 972885281584218132) (lf 35737416622125)) (node (lf 15906480331) (lf 7379562407478526738462) (lf 15906480331) (lf 15906480331)) (node (lf 16040943819) (lf 8855301946572114755638) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 3162467) (lf 1044936276874952760) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 116553870327875) (lf 7231952430489609371686) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 7084369471799921393704) (lf 1761367) (lf 1761367)) (node (lf 7584211049) (lf 9372026958916594040896) (lf 7584211049) (lf 7584211049))) (node (node (lf 1400995) (lf 1080971123422527516) (lf 1130538762775740532) (lf 1400995)) (node (lf 1564843) (lf 6420223628153316507676) (lf 8781713156148537688168) (lf 1564843)) (node (lf 8389402717) (lf 7527172396562072010796) (lf 8389402717) (lf 8389402717)) (node (lf 1144050110474928310) (lf 9372026976508780085344) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 57728185999369) (lf 864785690951942188) (lf 738671705165299724) (lf 57728185999369)) (node (lf 1630403) (lf 9298077833243826683932) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 8265060175009817395246) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 138005084798988) (lf 3326211) (lf 3326211)))) (node (node (node (lf 24740957888523) (lf 3522881) (lf 1044925283906158628) (lf 24740957888523)) (node (lf 3691421747) (lf 1144014371850010678) (lf 828744798566744086) (lf 3691421747)) (node (lf 16175079629) (lf 8265060166213724373022) (lf 16175079629) (lf 16175079629)) (node (lf 132507057873101) (lf 1008906378532208694) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 1130533261996294212) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 1008922877850550356) (lf 1098979471933243440) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 9298077839840896450600) (lf 135804116164759) (lf 135804116164759)) (node (lf 111830139851395719213236274) (lf 9298239987019668127816) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 125906229436549) (lf 878307491057238046) (lf 118757322309640) (lf 125906229436549)) (node (lf 4094009373) (lf 9371720694350722990108) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 9298113870836938735660) (lf 1826911) (lf 1826911)) (node (lf 1007723) (lf 137999715434504) (lf 1007723) (lf 1007723))) (node (node (lf 15772000427) (lf 1080958476085649452) (lf 129756868476940) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 9371954881531346681884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 9372026949020989390894) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 127553751547918) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 1130512368053829652) (lf 1204363)) (node (lf 103365704237220) (lf 963865988708352046) (lf 127557845188622) (lf 103365704237220)) (node (lf 57729259970569) (lf 9371720695450234617886) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 7896125296833490157620) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3539277) (lf 1130537658029604902) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1135012670153392192) (lf 8560036937906308562980) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 9298239963929923944478) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298240007367613317292) (lf 8855337980866691924032) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10478020865789331144716) (lf 3539327) (lf 138004280311912) (lf 10478020865789331144716)) (node (lf 4362543145) (lf 1135030264486920288) (lf 8560172056890246201400) (lf 4362543145)) (node (lf 778333) (lf 7527055302971760164908) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 9372026965513663807564) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100617059360903) (lf 774711499381112872) (lf 1098969576328445960) (lf 100617059360903)) (node (lf 8523341879) (lf 7084369465202851627036) (lf 8523341879) (lf 8523341879)) (node (lf 15101305049) (lf 9297969756748374245422) (lf 15101305049) (lf 15101305049)) (node (lf 1148555360443547838) (lf 138005084798984) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 137998776008726) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 918841538447507508) (lf 972868788909555732) (lf 91277957943850287122169870)) (node (lf 99740291179273090748661770) (lf 9297969747952281223198) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080992019110461640) (lf 8855446060660679245876) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 810733704834072708) (lf 3359067) (lf 130852286480432) (lf 810733704834072708)) (node (lf 9002857885867424645268) (lf 954875276826345539) (lf 972886382169604132) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 7379481348182792060968) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773485231) (lf 8265096213702441074752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1581215) (lf 918841536836894748) (lf 1108013062084804712) (lf 1581215)) (node (lf 516147) (lf 6641539521041959993372) (lf 1062968272603676742) (lf 516147)) (node (lf 1827019) (lf 7527091331768779194412) (lf 1827019) (lf 1827019)) (node (lf 113039213249465437307715638) (lf 9298167936022699835476) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 31338833174537) (lf 1134999476013858856) (lf 118760543928328) (lf 31338833174537)) (node (lf 4362575921) (lf 7527172387765978988572) (lf 4362575921) (lf 4362575921)) (node (lf 1990887) (lf 8265006131814288850990) (lf 1990887) (lf 1990887)) (node (lf 8389533793) (lf 107762541953036) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 1130537656955863062) (lf 13355901063)) (node (lf 62126769446959) (lf 878307492667850806) (lf 9003056024455457079316) (lf 62126769446959)) (node (lf 130306960629957) (lf 7896071241543333707806) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722712141) (lf 7896107283534492270646) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 100615985488019) (lf 3178857) (lf 1071957876786708536) (lf 100615985488019)) (node (lf 105015777091735) (lf 117660831105102) (lf 9076626837863919976486) (lf 105015777091735)) (node (lf 12618104422856248672278) (lf 8265006128515753967656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 62129722695729) (lf 9371864833728054919240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88253503491431971867082756) (lf 1144003926019784732) (lf 91262015356936) (lf 88253503491431971867082756)) (node (lf 1466523) (lf 756690504540028956) (lf 9076870070726705397868) (lf 1466523)) (node (lf 6241820701) (lf 918828887218683948) (lf 6241820701) (lf 6241820701)) (node (lf 974953) (lf 10402881548) (lf 974953) (lf 974953))) (node (node (lf 128105521160357) (lf 918828892922937388) (lf 118757322309644) (lf 128105521160357)) (node (lf 46734412161093) (lf 1080949679992717340) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1008901980485697582) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 85222217662478) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9887652997285959254020) (lf 3227973) (lf 1098968479434702884) (lf 9887652997285959254020)) (node (lf 12148170899) (lf 918839888039215168) (lf 1107967979624464406) (lf 12148170899)) (node (lf 1843401) (lf 963857187447881758) (lf 1843401) (lf 1843401)) (node (lf 130307900154029) (lf 8855392018564662329398) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825377289) (lf 3375481) (lf 1130537660042870852) (lf 3825377289)) (node (lf 35737953558581) (lf 1135023665269669972) (lf 1044942872669356080) (lf 35737953558581)) (node (lf 9076798002144061571270) (lf 1144006672785195048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 1008918473160114252) (lf 16577880275) (lf 16577880275))) (node (node (lf 8412526037914533249156) (lf 918821190502998046) (lf 90163174998024) (lf 8412526037914533249156)) (node (lf 12953559213) (lf 7379481341585722294300) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 9298122878036193493036) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 16844718088) (lf 2056427) (lf 2056427))) (node (node (lf 1417261) (lf 1144008874291871788) (lf 747680004065902606) (lf 1417261)) (node (lf 56630687948871) (lf 6346436652957855711262) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986815079) (lf 8264961099116549947444) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 138004682096654) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90119) (lf 3522841) (lf 738671711003901972) (lf 90119)) (node (lf 59926672416805) (lf 864786796906020910) (lf 90163174998030) (lf 59926672416805)) (node (lf 98531217821735768159698950) (lf 7895963155152276619294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 864790089736650804) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863536651) (lf 3227975) (lf 882796796832153638) (lf 43433863536651)) (node (lf 1482805) (lf 107215269249088) (lf 972886381230080022) (lf 1482805)) (node (lf 5839167571) (lf 7896161313535881281566) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091565) (lf 8855446061760190873654) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 153935386148872) (lf 3375485) (lf 1044943975603830854) (lf 153935386148872)) (node (lf 4362543159) (lf 1008923977362178134) (lf 127557845188656) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 9371909852132142661672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852679253) (lf 8265096220299510841420) (lf 7852679253) (lf 7852679253))) (node (node (lf 56628540203047) (lf 1008895937332641822) (lf 1062939679260966920) (lf 56628540203047)) (node (lf 16980091061) (lf 8264925057125391384604) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 9298239971626505338924) (lf 6375989279) (lf 6375989279)) (node (lf 1139548161054703836) (lf 108862053597192) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 1062934734143586324) (lf 7158066364012550996100)) (node (lf 129754989961380) (lf 1080971124630487086) (lf 6051207677487115059220) (lf 129754989961380)) (node (lf 128106595147973) (lf 8264925058224903012382) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161865) (lf 954862082686828596) (lf 7584161865) (lf 7584161865))) (node (node (lf 3557007381) (lf 3375445) (lf 138001057775664) (lf 3557007381)) (node (lf 103916265447589) (lf 1144021520621748288) (lf 118758262046756) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 7084324435803647606824) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856700463) (lf 7896125303430559924288) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 990895282651873428) (lf 774708756574732316) (lf 134154915373172) (lf 990895282651873428)) (node (lf 106115288719529) (lf 1135039055815114819) (lf 1098997068683182136) (lf 106115288719529)) (node (lf 778315) (lf 9371729710346070769708) (lf 778315) (lf 778315)) (node (lf 1135041812513849524) (lf 1144030862041055310) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8486285992611741450374) (lf 864783491928686632) (lf 127550328537096) (lf 8486285992611741450374)) (node (lf 12953575599) (lf 9297978754052024352796) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 819750794927980590) (lf 827427) (lf 827427)) (node (lf 8523849825) (lf 85222083428364) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 1130512368188047382) (lf 1006706695)) (node (lf 104465350082726) (lf 1008905283517022260) (lf 118757188304916) (lf 104465350082726)) (node (lf 42336231399437) (lf 819741998834958366) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992018976014504) (lf 9372080995515052818484) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1237015) (lf 3318163) (lf 138005219033136) (lf 1237015)) (node (lf 65424633258023) (lf 1008918473160097859) (lf 9003074047650059616292) (lf 65424633258023)) (node (lf 134704470204565) (lf 8264925063722461151272) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144046262788374702) (lf 8855401031261475225664) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1843393) (lf 963859940924637212) (lf 1130537662727225452) (lf 1843393)) (node (lf 94905178124558540946620442) (lf 711654508266242076) (lf 1062977069904658536) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 7379562415175108132908) (lf 1728667) (lf 1728667)) (node (lf 140204310323383) (lf 8855446079352376918102) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 57727649128485) (lf 783720897659125804) (lf 134154915053576) (lf 57727649128485)) (node (lf 106115624304824) (lf 9298059818845317169180) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 900815588220796974) (lf 1925283) (lf 1925283)) (node (lf 794689) (lf 127553751547916) (lf 794689) (lf 794689)))) (node (node (node (lf 2751537157) (lf 3473723) (lf 90170355744804) (lf 2751537157)) (node (lf 11215908654132681343016) (lf 1008906383028650038) (lf 9076536757075279380502) (lf 11215908654132681343016)) (node (lf 12322920488879339946054) (lf 7896107270340352737310) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68726792429613) (lf 7822338321638029361206) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118209782210711) (lf 3359083) (lf 891820488761327684) (lf 118209782210711)) (node (lf 135801968418983) (lf 138549404860494) (lf 1062968270456193062) (lf 135801968418983)) (node (lf 135804250415315) (lf 7896107275837910876200) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175194349) (lf 8855392028460266979400) (lf 16175194349) (lf 16175194349))) (node (node (lf 95119098552453) (lf 878296495940796446) (lf 127550328258568) (lf 95119098552453)) (node (lf 9224227824150015983770) (lf 6641602571436743295004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 9298077842039919706156) (lf 16980386013) (lf 16980386013)) (node (lf 7852597305) (lf 10401988616) (lf 7852597305) (lf 7852597305))) (node (node (lf 127555698237604) (lf 954870334929666092) (lf 101158828245004) (lf 127555698237604)) (node (lf 117111747322053) (lf 9371900838335818137628) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 8265105211006091182126) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 16844718094) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 828743699054944276) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 900815593925050414) (lf 108856349163534) (lf 90673421238059478307651620)) (node (lf 1035937878814244998) (lf 9371702681051725103134) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 8855301945472603127860) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448981879698046982) (lf 3457353) (lf 138003206160422) (lf 9961448981879698046982)) (node (lf 31339638464533) (lf 963875879145463872) (lf 1098997066401480726) (lf 31339638464533)) (node (lf 14430150867) (lf 8265105202209998159902) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 9372026953419035902006) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 221195) (lf 3506557) (lf 1071965573368102982) (lf 221195)) (node (lf 466999) (lf 1135024762163740739) (lf 1071984262045827120) (lf 466999)) (node (lf 123709622493385) (lf 9298239969427482083368) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852564533) (lf 8855401037858544992332) (lf 7852564533) (lf 7852564533))) (node (node (lf 88859811120685952352403462) (lf 1080950779504255006) (lf 828753594659684360) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 7084360458003596869660) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 7084360467899201519662) (lf 17114587351) (lf 17114587351)) (node (lf 9335178535360133824700) (lf 127553751547912) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 1098963531162615828) (lf 2483101701)) (node (lf 26941189316623) (lf 1144009973803499566) (lf 972859992816402452) (lf 26941189316623)) (node (lf 14564270277) (lf 6715425577628246376478) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 1144013269854961716) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46732801187861) (lf 3539285) (lf 138001997414448) (lf 46732801187861)) (node (lf 134702591025301) (lf 1008916280780783688) (lf 1098968476816900132) (lf 134702591025301)) (node (lf 119311307530389) (lf 8264916056523206393896) (lf 119311307530389) (lf 119311307530389)) (node (lf 110621361578709332567834670) (lf 9371864829330008408128) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10551960982613777399830) (lf 878300893853155356) (lf 138005219836022) (lf 10551960982613777399830)) (node (lf 101717040857256) (lf 1144046259834699888) (lf 972886384317087812) (lf 101717040857256)) (node (lf 104576584825608356753915930) (lf 810742496161595436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986896951) (lf 1080987063388209230) (lf 7986896951) (lf 7986896951))) (node (node (lf 26940786663461) (lf 918826693899681832) (lf 882806686598234120) (lf 26940786663461)) (node (lf 12819292319) (lf 864776895597117468) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 8855256906177794457646) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1040449) (lf 90170355646476) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 138003206029334) (lf 1543626759)) (node (lf 130854635823270) (lf 1080962874132160564) (lf 972878684514353172) (lf 130854635823270)) (node (lf 12249124504285601153036) (lf 8855256897381701435422) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040960235) (lf 7822284278442500816950) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563207) (lf 3473761) (lf 1130512370469748792) (lf 2080563207)) (node (lf 93696104730989123407855638) (lf 1135019269370642508) (lf 118758396264486) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 7084360464600666636328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946281) (lf 9298167925027583557696) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 417827) (lf 1008913529384468508) (lf 1130537662861443182) (lf 417827)) (node (lf 1548443) (lf 9297870667660967264284) (lf 1099008065946943596) (lf 1548443)) (node (lf 1810525) (lf 8855301941074556616748) (lf 1810525) (lf 1810525)) (node (lf 1144050111280365750) (lf 9372026971011221946454) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 31339370061833) (lf 878300894926897196) (lf 1099008059235991560) (lf 31339370061833)) (node (lf 614467) (lf 7896125283639350624284) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 9371846805035894243374) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 130852286480396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 80396297311661228071944203) (lf 3375425) (lf 891802896575283236) (lf 80396297311661228071944203)) (node (lf 11216124835161333678120) (lf 1080963973643788342) (lf 8707610882799672016918) (lf 11216124835161333678120)) (node (lf 15101173961) (lf 918821190637289502) (lf 15101173961) (lf 15101173961)) (node (lf 110016824881924623630434348) (lf 9298077847537477845046) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 963870386419851410) (lf 3162479) (lf 1044942876092203076) (lf 963870386419851410)) (node (lf 7010591510958326464662) (lf 963886879429279828) (lf 118759604289584) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 9371846801737359360040) (lf 119311441649815) (lf 119311441649815)) (node (lf 1990771) (lf 8855446071655795523656) (lf 1990771) (lf 1990771))) (node (node (lf 125905424130181) (lf 819744752982736926) (lf 747680004065902600) (lf 125905424130181)) (node (lf 4362575901) (lf 8264916049926136627228) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 1135001672419491884) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 85222217662472) (lf 1024123) (lf 1024123))) (node (node (lf 7181033515) (lf 1008900885470511148) (lf 118760409694220) (lf 7181033515)) (node (lf 8412670172896167502018) (lf 9371909845535072895004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 9298167915131978907694) (lf 15906676933) (lf 15906676933)) (node (lf 3522827) (lf 108862053597198) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 882790749048438804) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 918841538044854318) (lf 1107986671322202126) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 8264916051025648255006) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 8265042163909842763828) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3440973) (lf 1071947981182058534) (lf 12013707411)) (node (lf 64324987297813) (lf 1080969474624847936) (lf 747687701318516772) (lf 64324987297813)) (node (lf 14430134419) (lf 8855446048566051340318) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 7822320312737077985344) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269899) (lf 3408255) (lf 1107994370387132486) (lf 1269899)) (node (lf 3825639465) (lf 1080987068958376032) (lf 1108015258624950320) (lf 3825639465)) (node (lf 119311374647496) (lf 6715398563727063498796) (lf 119311374647496) (lf 119311374647496)) (node (lf 139104664576181) (lf 9298167931624653324364) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100616656707719) (lf 1135014319085289502) (lf 1044926379994693640) (lf 100616656707719)) (node (lf 8523358271) (lf 8264952078723155656732) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818524) (lf 7896017207143898185774) (lf 193520556818524) (lf 193520556818524)) (node (lf 140204310388927) (lf 130852286480392) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 747682760361295894) (lf 4630618117)) (node (lf 61026049777679) (lf 864790088998453300) (lf 8707601874500905631764) (lf 61026049777679)) (node (lf 1044953874296258756) (lf 7896017198347805163550) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789388457) (lf 8265105214304626065460) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108525670533) (lf 3473751) (lf 138004279394352) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 1144024269602144328) (lf 8707691955289546227748) (lf 9002857885867424759956)) (node (lf 134705007239381) (lf 6641611585233067819048) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203907735783) (lf 1080969471202017344) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 999903581552459926) (lf 864776894858919964) (lf 1130534363923857512) (lf 999903581552459926)) (node (lf 499763) (lf 6198817663272125448220) (lf 1098997069488488516) (lf 499763)) (node (lf 2056413) (lf 9371756731943835041836) (lf 2056413) (lf 2056413)) (node (lf 69826975260759) (lf 1144052852273938510) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31339370061863) (lf 1008913530189774888) (lf 1062950674377408520) (lf 31339370061863)) (node (lf 17114325151) (lf 8855301932278463594524) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 7527136368864564609070) (lf 1876163) (lf 1876163)) (node (lf 1024113) (lf 16844718092) (lf 1024113) (lf 1024113)))) (node (node (node (lf 4764917767) (lf 3522869) (lf 1130533258909286422) (lf 4764917767)) (node (lf 62125695688749) (lf 1144013269854871604) (lf 1062968269248233492) (lf 62125695688749)) (node (lf 130305886871749) (lf 7527136360068471586846) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 9298023804341949300790) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327059) (lf 3195235) (lf 1130531062167699512) (lf 30238650327059)) (node (lf 101717107957927) (lf 116561319460942) (lf 972878685722312742) (lf 101717107957927)) (node (lf 65426780905495) (lf 7379517376979811090472) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856913457) (lf 9372081002112122585152) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1466531) (lf 1134996726765027356) (lf 90162369495048) (lf 1466531)) (node (lf 1564827) (lf 7084306414808068325404) (lf 9076861061328427384936) (lf 1564827)) (node (lf 6510321693) (lf 8265042159511796252716) (lf 6510321693) (lf 6510321693)) (node (lf 9372058511608756486326) (lf 9372081019704308629600) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101716168335525) (lf 878307491996762156) (lf 828743699054886924) (lf 101716168335525)) (node (lf 1663171) (lf 9371864809538799108124) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 8855355985369596788782) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 135250333057036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42333143932939) (lf 3547567) (lf 1062939682415673380) (lf 42333143932939)) (node (lf 7717969971) (lf 1144021519950659638) (lf 118757322522646) (lf 7717969971)) (node (lf 1843405) (lf 8855355976573503766558) (lf 1843405) (lf 1843405)) (node (lf 132507057873069) (lf 1080963973643878454) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675913) (lf 3506547) (lf 1071964473856475204) (lf 1543675913)) (node (lf 9076653869361651826838) (lf 1080980469741125716) (lf 1107986671322202160) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 9371864816135868874792) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 9372026963314640552008) (lf 16577896691) (lf 16577896691))) (node (node (lf 6641602578041397330052) (lf 900806791724818462) (lf 1062931982679457800) (lf 6641602578041397330052)) (node (lf 8389107757) (lf 6641611578635998052380) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 9371900847131911159852) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 91269867290632) (lf 2072827) (lf 2072827))) (node (node (lf 11745452171) (lf 1080971124496269356) (lf 1099008059235991564) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 9298239962830412316700) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 7084369478396991160372) (lf 15369543845) (lf 15369543845)) (node (lf 3162383) (lf 138004279394318) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 118757658886164) (lf 1335435)) (node (lf 1062952877763674276) (lf 1008901984982138926) (lf 129756868476942) (lf 1062952877763674276)) (node (lf 1477237857281687620) (lf 7084333437505344225310) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577781927) (lf 8265060178308352278580) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3359055) (lf 1107976778201088038) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 1135012667535679552) (lf 8707610890496253411364) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 9372026940224896368670) (lf 64327135043605) (lf 64327135043605)) (node (lf 1957999) (lf 9298059838636526469184) (lf 1957999) (lf 1957999))) (node (node (lf 10478164980977407000588) (lf 734173611149213724) (lf 129756868862060) (lf 10478164980977407000588)) (node (lf 532537) (lf 1144037461594194016) (lf 972886383511781432) (lf 532537)) (node (lf 761939) (lf 783720898397323308) (lf 761939) (lf 761939)) (node (lf 139104664330421) (lf 9372081008709192351820) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 127005875364007) (lf 783718705078321192) (lf 101158828245000) (lf 127005875364007)) (node (lf 4228243487) (lf 7527091322972686172188) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 9371756733043346669614) (lf 1843421) (lf 1843421)) (node (lf 1148555359906676926) (lf 135250333057032) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 828744803063103510) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 98961281540148) (lf 8707610881700160389140) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 9371756724247253647390) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 9298167918430513791028) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 954848892909928580) (lf 3391835) (lf 138004682096688) (lf 954848892909928580)) (node (lf 1499191) (lf 954875284275494988) (lf 8707755005684329529380) (lf 1499191)) (node (lf 134704738771093) (lf 7527055300772736909352) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 8855392024062220468288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1843359) (lf 85767142006812) (lf 1130538761970434152) (lf 1843359)) (node (lf 516139) (lf 6715326497336932417564) (lf 1071975471858434118) (lf 516139)) (node (lf 2056415) (lf 8264961094718503436332) (lf 2056415) (lf 2056415)) (node (lf 140204310421719) (lf 9371954912317672259668) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57728185999399) (lf 1144006675268616232) (lf 1062958370958917640) (lf 57728185999399)) (node (lf 4362543153) (lf 7822320292945868685340) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 8855301942174068244526) (lf 1892547) (lf 1892547)) (node (lf 8389533761) (lf 108862053597196) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 1107970730551590934) (lf 13356032135)) (node (lf 35737416605737) (lf 900827140072210486) (lf 9076861015148939018260) (lf 35737416605737)) (node (lf 1062970472097464516) (lf 8265006123018195828766) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478765) (lf 8265042165009354391606) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118208171532435) (lf 3211625) (lf 1130534360702631992) (lf 118208171532435)) (node (lf 135802505339063) (lf 123151745400899) (lf 972885282792177702) (lf 135802505339063)) (node (lf 12618104419007622332438) (lf 8855301938875533361192) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7584194609) (lf 1008916274136858696) (lf 7584194609) (lf 7584194609))) (node (node (lf 88255274378863047984037892) (lf 1144000075715338268) (lf 3221340168) (lf 88255274378863047984037892)) (node (lf 2056371) (lf 8264898035527627112476) (lf 9076897092324469669996) (lf 2056371)) (node (lf 8389369933) (lf 7822338316140471222316) (lf 8389369933) (lf 8389369933)) (node (lf 974905) (lf 14496784507) (lf 974905) (lf 974905))) (node (node (lf 101166412513444) (lf 918841537910636588) (lf 90163174998028) (lf 101166412513444)) (node (lf 42336097181701) (lf 1134992876326469660) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564549) (lf 1080959575597367342) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 90170355646478) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887797112474035109892) (lf 3293509) (lf 91269867372582) (lf 9887797112474035109892)) (node (lf 16308936883) (lf 918839882200670272) (lf 972878684648570902) (lf 16308936883)) (node (lf 1974473) (lf 1008893184392675358) (lf 1974473) (lf 1974473)) (node (lf 139104396091621) (lf 9371900852629469298742) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1261038683465875464) (lf 3424633) (lf 1107993270875504708) (lf 1261038683465875464)) (node (lf 31339772813353) (lf 1135023667417153620) (lf 1071964470836232240) (lf 31339772813353)) (node (lf 8191327264458147414166) (lf 8265096200508301541416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 1080976068271784012) (lf 16577880243) (lf 16577880243))) (node (node (lf 8412526040113556504708) (lf 86866653634590) (lf 828752495148040200) (lf 8412526040113556504708)) (node (lf 12953559197) (lf 7527055294175667142684) (lf 12953559197) (lf 12953559197)) (node (lf 6376054863) (lf 9371909854331165917228) (lf 6376054863) (lf 6376054863)) (node (lf 2072701) (lf 101165472088072) (lf 2072701) (lf 2072701))) (node (node (lf 26941055131685) (lf 1144008871808360492) (lf 82466593488910) (lf 26941055131685)) (node (lf 47834057990151) (lf 6420223629252828135454) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 8855256909476329340980) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 698140415546802196) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 747682760227078164) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 864786790463569966) (lf 118758261948430) (lf 59926672416781)) (node (lf 127008023044231) (lf 8264898036627138740254) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 7822284277342989189172) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750407) (lf 3293511) (lf 1130511269750145062) (lf 25840603750407)) (node (lf 31339638579237) (lf 954868685058244672) (lf 1044953870872936470) (lf 31339638579237)) (node (lf 7718215763) (lf 8265096195010743402526) (lf 7718215763) (lf 7718215763)) (node (lf 132507057627309) (lf 9298167919530025418806) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269787) (lf 3391869) (lf 1130531063107223622) (lf 1269787)) (node (lf 4362543159) (lf 1080981569252753494) (lf 129756868476976) (lf 4362543159)) (node (lf 123709622509781) (lf 8855446054063609479208) (lf 123709622509781) (lf 123709622509781)) (node (lf 7852679221) (lf 8855392030659290234956) (lf 7852679221) (lf 7852679221))) (node (node (lf 88858040197222780681601030) (lf 1008893184392585246) (lf 1071946878649925640) (lf 88858040197222780681601030)) (node (lf 12684992669) (lf 8855220867485170778140) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 9372026947921477763116) (lf 8523603999) (lf 8523603999)) (node (lf 1139548161054703804) (lf 138001997414408) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1089541) (lf 3326245) (lf 1130533258775068692) (lf 1089541)) (node (lf 1433647) (lf 1135002774548742190) (lf 6124994653782087483412) (lf 1433647)) (node (lf 14564270279) (lf 8855220868584682405918) (lf 14564270279) (lf 14564270279)) (node (lf 7584161833) (lf 963869282075787316) (lf 7584161833) (lf 7584161833))) (node (node (lf 5704491029) (lf 3391829) (lf 107762541953072) (lf 5704491029)) (node (lf 134702859493557) (lf 918844280247222307) (lf 1044925280483147812) (lf 134702859493557)) (node (lf 102762974726246480931749908) (lf 7379472340983537303592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 61030076637231) (lf 8265060184905422045248) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1302559) (lf 783715955829489692) (lf 138005085618292) (lf 1302559)) (node (lf 106115288703145) (lf 1135039060579942512) (lf 1108004267937939512) (lf 106115288703145)) (node (lf 1007711) (lf 6715425585324827770924) (lf 1007711) (lf 1007711)) (node (lf 1103514964915290292) (lf 1008923970718318670) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 8486322021408760414342) (lf 900812289282998307) (lf 129749620228104) (lf 8486322021408760414342)) (node (lf 12953575583) (lf 9371765730346996776988) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 7822239238048180518958) (lf 843843) (lf 843843)) (node (lf 8523849793) (lf 137998641561612) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1543577607) (lf 3309873) (lf 118757322350614) (lf 1543577607)) (node (lf 1071961176664260774) (lf 1008905279020490804) (lf 1044916484390125588) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 7822239229252087496734) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 7379562420672666271798) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080563219) (lf 3375457) (lf 882806692436803640) (lf 2080563219)) (node (lf 65424633159703) (lf 1008918479804039244) (lf 9076861023945032040484) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 8855220874082240544808) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788341934) (lf 9298122889031309770816) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 123158188507292) (lf 963856087936163868) (lf 1108015261108060268) (lf 123158188507292)) (node (lf 1564861) (lf 7895918118056491204636) (lf 1071984269159415912) (lf 1564861)) (node (lf 2056395) (lf 7527136367765052981292) (lf 2056395) (lf 2056395)) (node (lf 140204310192311) (lf 9298167937122211463254) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31338833158153) (lf 878297596391964716) (lf 135254426697736) (lf 31338833158153)) (node (lf 1597507) (lf 9371846795140289593372) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 8265042160611307880494) (lf 1990851) (lf 1990851)) (node (lf 7584096321) (lf 138004279394316) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 4899282953) (lf 3506491) (lf 137999715532836) (lf 4899282953)) (node (lf 91882494649641645491191848) (lf 1008906378532118582) (lf 747680004737122326) (lf 91882494649641645491191848)) (node (lf 12322848423038629232654) (lf 8265042151815214858270) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68726792233005) (lf 7896125297933001785398) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782145159) (lf 3178861) (lf 1130512371275055172) (lf 118209782145159)) (node (lf 135801968418967) (lf 138546787237955) (lf 1071975469710950438) (lf 135801968418967)) (node (lf 122610110881991) (lf 8265042157312772997160) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194345) (lf 9371900862525073948744) (lf 16175194345) (lf 16175194345))) (node (node (lf 125905692598437) (lf 783715955963707422) (lf 675621309442588680) (lf 125905692598437)) (node (lf 1548349) (lf 7084324429206577840156) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 9371864818334892130348) (lf 14832804045) (lf 14832804045)) (node (lf 860217) (lf 16844439560) (lf 860217) (lf 860217))) (node (node (lf 1400875) (lf 963864889196724268) (lf 14495907852) (lf 1400875)) (node (lf 125908377247941) (lf 8265105201110486532124) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 8855401021365870575662) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 101165472088078) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 828747553519894548) (lf 1335429)) (node (lf 90673421184014633310388236) (lf 900815587818102830) (lf 14495907854) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 6420241643651337650206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 9298023803242437673012) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105863866925062) (lf 3162443) (lf 1044926383417786406) (lf 9961593105863866925062)) (node (lf 64325255864357) (lf 1008911880586788928) (lf 1108004265656238102) (lf 64325255864357)) (node (lf 16309199059) (lf 8855401012569777553438) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 9372080996614564446262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286299) (lf 3539325) (lf 1130534361642156102) (lf 1286299)) (node (lf 35737953542185) (lf 1144031964036055126) (lf 1099005860212703280) (lf 35737953542185)) (node (lf 1008925627905638600) (lf 9372026945722454507560) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7852433461) (lf 9298122895628379537484) (lf 7852433461) (lf 7852433461))) (node (node (lf 100617059377319) (lf 1080971123556745246) (lf 882796790993436680) (lf 100617059377319)) (node (lf 4362592311) (lf 7379508363183486566428) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 7379508373079091216430) (lf 14967038111) (lf 14967038111)) (node (lf 2089087) (lf 138004279394312) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 1107970730417373204) (lf 4630585349)) (node (lf 61026184060967) (lf 1144021519413788718) (lf 738671705970737172) (lf 61026184060967)) (node (lf 15638012101) (lf 7084360459103108497438) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 8265096207105371308084) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516339626131) (lf 3359063) (lf 14496784432) (lf 99516339626131)) (node (lf 134702322458773) (lf 1080973874818842696) (lf 1107975676205858852) (lf 134702322458773)) (node (lf 134704470319301) (lf 8855211866882985787432) (lf 134704470319301) (lf 134704470319301)) (node (lf 110620845065368920025317422) (lf 954868679756595264) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10551960982613777399822) (lf 819744752848519196) (lf 1062977065811017832) (lf 10551960982613777399822)) (node (lf 105565532897448) (lf 1144052854756982908) (lf 1044953873959944260) (lf 105565532897448)) (node (lf 1827037) (lf 8264952087519248678956) (lf 1827037) (lf 1827037)) (node (lf 8523800663) (lf 1135030259721961550) (lf 8523800663) (lf 8523800663))) (node (node (lf 31338833174565) (lf 963862690173468712) (lf 891813885987192840) (lf 31338833174565)) (node (lf 17114325175) (lf 7822284264148849655836) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 9297978763947629002798) (lf 1892581) (lf 1892581)) (node (lf 8523751521) (lf 137999715434508) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 1044920335768289302) (lf 2617368583)) (node (lf 1071961176664260774) (lf 1080971125033140276) (lf 8707691946493453205524) (lf 1071961176664260774)) (node (lf 100344827939107644646129676) (lf 9297978755151535980574) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 7896071254737473241142) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691241495) (lf 3514795) (lf 138003206307896) (lf 3691241495)) (node (lf 93696104703966975552176150) (lf 1144026463994478659) (lf 1044926379994775590) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 8264952085320225423400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211053) (lf 9371954901322555981888) (lf 7584211053) (lf 7584211053))) (node (node (lf 1351843) (lf 1080953531236483100) (lf 1108016360619688046) (lf 1351843)) (node (lf 2056381) (lf 9371657643955939688476) (lf 1108015265201700972) (lf 2056381)) (node (lf 6510321749) (lf 9298023798844391161900) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280234678) (lf 9372081014206750490710) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 57728186064937) (lf 819749701120606252) (lf 1108015258624950280) (lf 57728186064937)) (node (lf 680003) (lf 8265060165114212745244) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 7822338317239982850094) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 138004682096652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624500363) (lf 3408193) (lf 1130512369127571492) (lf 13624500363)) (node (lf 11216124835161333661736) (lf 1135007172595253302) (lf 8781397859094644441110) (lf 11216124835161333661736)) (node (lf 16174915785) (lf 7822338308443889827870) (lf 16174915785) (lf 16174915785)) (node (lf 110016824881924623227781164) (lf 9371864823832450269238) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 963870385950048390) (lf 3244399) (lf 1130531062973005892) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 1008922875703066708) (lf 1044936275599491120) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 7822338313941447966760) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913395) (lf 9298167929425630068808) (lf 7986913395) (lf 7986913395))) (node (node (lf 99517413499013) (lf 864780749256523806) (lf 828744798566531080) (lf 99517413499013)) (node (lf 4094074925) (lf 8855211860285916020764) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 8265096202707324796972) (lf 14832738461) (lf 14832738461)) (node (lf 1040507) (lf 137998775795720) (lf 1040507) (lf 1040507))) (node (node (lf 11745468587) (lf 1008900880973979692) (lf 118760543928332) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 8855446047466539712540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 9371954891426951331886) (lf 15906676901) (lf 15906676901)) (node (lf 3178765) (lf 138001997414414) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1130511268542185492) (lf 1335431)) (node (lf 130303739125925) (lf 107214061289518) (lf 118760409694222) (lf 130303739125925)) (node (lf 40136939708425) (lf 8855211861385427648542) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 8855337974269622157364) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 3457357) (lf 1130534359494672422) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 1080969471201927232) (lf 6789149506826970382372) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 9298167906335885885470) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368015970476) (lf 7896107289032050409536) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1286173) (lf 3441023) (lf 1130538759688732742) (lf 1286173)) (node (lf 466997) (lf 1135030262339436640) (lf 7305793459875714990136) (lf 466997)) (node (lf 123159866687688) (lf 7084333445201925619756) (lf 123159866687688) (lf 123159866687688)) (node (lf 134706483601589) (lf 9371954907919625748556) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 127005875314855) (lf 1144003926154002462) (lf 1062940778772611080) (lf 127005875314855)) (node (lf 4228309039) (lf 8855247889082935050268) (lf 4228309039) (lf 4228309039)) (node (lf 15101321433) (lf 8264952088618760306734) (lf 15101321433) (lf 15101321433)) (node (lf 1148555360443678942) (lf 138004682096648) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 1130494776001740822) (lf 4630683653)) (node (lf 91276186993368266130636814) (lf 900827139937992756) (lf 9002749779680795328532) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 8264952079822667284510) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 8855401024664405458996) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136348821) (lf 3490135) (lf 129752774836272) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 112155421147203) (lf 9076626836764408348708) (lf 9002839869819446395028)) (node (lf 121510599237781) (lf 6715398561528040243240) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192058031) (lf 1135012667535769664) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302685) (lf 900827138327379996) (lf 1099005862830047336) (lf 1302685)) (node (lf 499755) (lf 6346391615862070296604) (lf 9076861041537218084932) (lf 499755)) (node (lf 1810587) (lf 7084369473998944649260) (lf 1810587) (lf 1810587)) (node (lf 69826975260727) (lf 8265105231896812109908) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 26940786663433) (lf 1080956280485314600) (lf 1071957873766367240) (lf 26940786663433)) (node (lf 9371810785588483047582) (lf 9298023790048298139676) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876131) (lf 864786791201767470) (lf 1876131) (lf 1876131)) (node (lf 1024097) (lf 101165472088076) (lf 1024097) (lf 1024097)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 1071941933532561430) (lf 4765048839)) (node (lf 35737416622121) (lf 864791194952532022) (lf 1071975468502990868) (lf 35737416622121)) (node (lf 14832738501) (lf 864777995108745246) (lf 14832738501) (lf 14832738501)) (node (lf 9224444023324234301610) (lf 9371810780636921724982) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836371475) (lf 3309923) (lf 1062950677531951160) (lf 47830836371475)) (node (lf 135802102669491) (lf 117658683621454) (lf 8560118003799113007142) (lf 135802102669491)) (node (lf 12618104422856248672326) (lf 8264961092519480180776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7584210993) (lf 8265060189303468556360) (lf 7584210993) (lf 7584210993))) (node (node (lf 1351717) (lf 1134992876326379548) (lf 14495612936) (lf 1351717)) (node (lf 2056383) (lf 7379454319987958022172) (lf 9003083092232709718120) (lf 2056383)) (node (lf 6241820749) (lf 8855337969871575646252) (lf 6241820749) (lf 6241820749)) (node (lf 974965) (lf 9372081028500401651824) (lf 974965) (lf 974965))) (node (node (lf 128104447402149) (lf 900827139401121836) (lf 882786895388639244) (lf 128104447402149)) (node (lf 1728707) (lf 963856087936253980) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 9298077843139431333934) (lf 7047258149) (lf 7047258149)) (node (lf 3449251) (lf 138005219033100) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143932933) (lf 3178821) (lf 1130533259848810532) (lf 42333143932933)) (node (lf 92487031301390908245950482) (lf 900825483422752832) (lf 1044917583901753366) (lf 92487031301390908245950482)) (node (lf 1974477) (lf 9298077834343338311710) (lf 1974477) (lf 1974477)) (node (lf 139104127639757) (lf 1135007169977630774) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3825393685) (lf 3252619) (lf 1130534361507938372) (lf 3825393685)) (node (lf 9076653868811560468630) (lf 1080980466318344259) (lf 891820483057057840) (lf 9076653868811560468630)) (node (lf 135804653068439) (lf 1008898681950814248) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662547) (lf 9372081006510169096264) (lf 16443662547) (lf 16443662547))) (node (node (lf 8412526040113757855906) (lf 900827138461597726) (lf 1107967979624251400) (lf 8412526040113757855906)) (node (lf 8389107741) (lf 6715398554930970476572) (lf 8389107741) (lf 8389107741)) (node (lf 6510338127) (lf 8265105209906579554348) (lf 6510338127) (lf 6510338127)) (node (lf 2089211) (lf 137999849668616) (lf 2089211) (lf 2089211))) (node (node (lf 15772016811) (lf 1135001675037114412) (lf 1108015258624950284) (lf 15772016811)) (node (lf 1630279) (lf 9372026939125384740892) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 7527091336166825705524) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 129752774836238) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 138003206012948) (lf 1597579)) (node (lf 129753983303844) (lf 1008901980485607470) (lf 130856380121102) (lf 129753983303844)) (node (lf 1477220814650114056) (lf 7527055295275178770462) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15503777959) (lf 8855355988668131672116) (lf 15503777959) (lf 15503777959))) (node (node (lf 1946329107) (lf 3408207) (lf 1130538757541249062) (lf 1946329107)) (node (lf 101716973740197) (lf 1135014321366990912) (lf 828752495148138532) (lf 101716973740197)) (node (lf 12544308438262509879364) (lf 9372080983420424912926) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856929839) (lf 9371846814931498893376) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10478164998020038606868) (lf 711654507528044572) (lf 138004548747372) (lf 10478164998020038606868)) (node (lf 466985) (lf 1144037459110920259) (lf 8560181064089500958776) (lf 466985)) (node (lf 761931) (lf 7822203208151649861676) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 963886874261880910) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 127005338427527) (lf 878297596123529256) (lf 107756703318024) (lf 127005338427527)) (node (lf 8523341871) (lf 819740899323330588) (lf 8523341871) (lf 8523341871)) (node (lf 1843417) (lf 7084369475098456277038) (lf 1843417) (lf 1843417)) (node (lf 9408965512754617893054) (lf 138005219033096) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3522863) (lf 1130504671606538262) (lf 13221798021)) (node (lf 91277957943849737030778894) (lf 954862087988478004) (lf 9002758786880050085908) (lf 91277957943849737030778894)) (node (lf 13758980235) (lf 7084369466302363254814) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 9371954894725486215220) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 954862087519248530) (lf 3440987) (lf 134150821412912) (lf 954862087519248530)) (node (lf 31339772698647) (lf 963882481382768716) (lf 9002902910864219226148) (lf 31339772698647)) (node (lf 134705007206597) (lf 783718699374067752) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144046262788374758) (lf 9298113881832055013440) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 15101075615) (lf 954852741669879836) (lf 1071986464089030764) (lf 15101075615)) (node (lf 1007679) (lf 7084261378811794538524) (lf 1098997069622706246) (lf 1007679)) (node (lf 1826971) (lf 8855256905078282829868) (lf 1826971) (lf 1826971)) (node (lf 140204310421687) (lf 9298239993616737894484) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57727112241161) (lf 1144021519011135528) (lf 127557845188616) (lf 57727112241161)) (node (lf 11806208975238779568176) (lf 7896107269240841109532) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 9298023799943902789678) (lf 1892515) (lf 1892515)) (node (lf 8389402689) (lf 138001997414412) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 108862792450183) (lf 3359035) (lf 1130538756467507222) (lf 108862792450183)) (node (lf 62125695672361) (lf 107214598160438) (lf 738672805482364950) (lf 62125695672361)) (node (lf 43435743043599) (lf 8855301933377975222302) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930637) (lf 8855337975369133785142) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782145171) (lf 3228009) (lf 1130537659237564472) (lf 118209782145171)) (node (lf 101717107859607) (lf 123158389325902) (lf 972886382303821862) (lf 101717107859607)) (node (lf 12618104422856248573974) (lf 9298023796645367906344) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7584161841) (lf 1080973869248528456) (lf 7584161841) (lf 7584161841))) (node (node (lf 88255274414891845003001860) (lf 1144021518205829148) (lf 107756703039496) (lf 88255274414891845003001860)) (node (lf 1400987) (lf 8855193845887406506012) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 7896125292435443646508) (lf 6241755165) (lf 6241755165)) (node (lf 7986815033) (lf 138005084799003) (lf 7986815033) (lf 7986815033))) (node (node (lf 127554691580068) (lf 94568939372588) (lf 828752495148040204) (lf 127554691580068)) (node (lf 97926681079912863791333380) (lf 1144000075715428380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 8265096203806836424750) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 91269867290638) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9887797121270128132100) (lf 3342661) (lf 137999849750566) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 918841539252813888) (lf 9002839852772854530070) (lf 12282388627)) (node (lf 1974497) (lf 1080950779504345118) (lf 1974497) (lf 1974497)) (node (lf 132507057823949) (lf 8265105215404137693238) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 153933104447496) (lf 3449251) (lf 1130538759554515012) (lf 153933104447496)) (node (lf 3825655861) (lf 1144030864524427348) (lf 118760543928368) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 8855392010868080934952) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 1135019264605536332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368103) (lf 107212987547678) (lf 891802890870751240) (lf 1368103)) (node (lf 16980123837) (lf 783712102304301084) (lf 16980123837) (lf 16980123837)) (node (lf 8523604055) (lf 8855446056262632734764) (lf 8523604055) (lf 8523604055)) (node (lf 8389566573) (lf 138001057775624) (lf 8389566573) (lf 8389566573))) (node (node (lf 24741897609229) (lf 1144021519279570988) (lf 828744798566531086) (lf 24741897609229)) (node (lf 98530627489893313900199942) (lf 7527028273677414498334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 9371765743541136310324) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 675621316220600340) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 85222083657748) (lf 1106053)) (node (lf 59926403915789) (lf 878307492130979886) (lf 91262686642190) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 8855193846986918133790) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 7896071253637961613364) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863536647) (lf 3342663) (lf 891803996086911014) (lf 43433863536647)) (node (lf 31339638579221) (lf 954868679756505152) (lf 1062968269382451222) (lf 31339638579221)) (node (lf 5704933395) (lf 8855392005370522796062) (lf 5704933395) (lf 5704933395)) (node (lf 139104127590605) (lf 9371954895824997842998) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 237595) (lf 3416479) (lf 1062958374113345606) (lf 237595)) (node (lf 3825655849) (lf 1080981565829988419) (lf 130856380121136) (lf 3825655849)) (node (lf 119311441764553) (lf 9298167911833444024360) (lf 119311441764553) (lf 119311441764553)) (node (lf 8389566549) (lf 9371900864724097204300) (lf 8389566549) (lf 8389566549))) (node (node (lf 88859811084653856798556166) (lf 1008913529518686238) (lf 1098968476816801800) (lf 88859811084653856798556166)) (node (lf 16980091053) (lf 9297942725255005323292) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 9372080991117006307372) (lf 15101321431) (lf 15101321431)) (node (lf 1139548161054572732) (lf 14496784392) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 872488965) (lf 3162407) (lf 1071941933398343700) (lf 872488965)) (node (lf 26941189349415) (lf 1135002771931029550) (lf 675621311187435540) (lf 26941189349415)) (node (lf 15638012103) (lf 9297942726354516951070) (lf 15638012103) (lf 15638012103)) (node (lf 7047028777) (lf 1008905279020580916) (lf 7047028777) (lf 7047028777))) (node (node (lf 5704687637) (lf 3424597) (lf 138001863180336) (lf 5704687637)) (node (lf 101716973625493) (lf 954873085252239432) (lf 1062939679261065252) (lf 101716973625493)) (node (lf 12544308438262509764628) (lf 7527046293573482151976) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 69826438291503) (lf 8855355995265201438784) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10551816850382935736334) (lf 878297595318222876) (lf 135254426697755) (lf 10551816850382935736334)) (node (lf 864792845495992488) (lf 1144046257687216240) (lf 8707908139066776682552) (lf 864792845495992488)) (node (lf 680011) (lf 7084360466799689891884) (lf 680011) (lf 680011)) (node (lf 1135041811574325428) (lf 1080981565829988430) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8486322024707295297670) (lf 900812295390167080) (lf 130849266073608) (lf 8486322024707295297670)) (node (lf 17114341567) (lf 7379562406379015110684) (lf 17114341567) (lf 17114341567)) (node (lf 843811) (lf 7896026214343152943150) (lf 843811) (lf 843811)) (node (lf 1040497) (lf 85222217662476) (lf 1040497) (lf 1040497)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 118757658902550) (lf 2617319431)) (node (lf 130853629149350) (lf 1008913530995081268) (lf 1098959680723877908) (lf 130853629149350)) (node (lf 12249124504285601153092) (lf 7896026205547059920926) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315742795) (lf 7527136373262611120182) (lf 7315742795) (lf 7315742795))) (node (node (lf 3691175955) (lf 3408225) (lf 1130511270958104632) (lf 3691175955)) (node (lf 93694038668630720082395158) (lf 1080976068271767619) (lf 828753594659766310) (lf 93694038668630720082395158)) (node (lf 8117540287063797563540) (lf 9297942731852075089960) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144045712696983726) (lf 9371909865326282195008) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 303139) (lf 1008895937198424092) (lf 1130538762238869612) (lf 303139)) (node (lf 1548467) (lf 8264852999531353325596) (lf 1099005866923688040) (lf 1548467)) (node (lf 1663131) (lf 7822284272944942678060) (lf 1663131) (lf 1663131)) (node (lf 135805189939383) (lf 9371954913417183887446) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57728185999397) (lf 810742501865848876) (lf 1062977062656868360) (lf 57728185999397)) (node (lf 565315) (lf 918820091125661724) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 8855337970971087274030) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 129752774836236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152082650513412) (lf 3522875) (lf 828752501791981604) (lf 9740205152082650513412)) (node (lf 11216124826914795126824) (lf 1008913531129298998) (lf 7305658333195195957270) (lf 11216124826914795126824)) (node (lf 12322920488879339945998) (lf 8855337962174994251806) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016824881924623630630956) (lf 8265060179407863906358) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 819742003734659206) (lf 3244397) (lf 118760410406980) (lf 819742003734659206)) (node (lf 135802505322663) (lf 139646433083459) (lf 9076861025044543668262) (lf 135802505322663)) (node (lf 122610110881943) (lf 8855337967672552390696) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175177961) (lf 8265105225299742343240) (lf 16175177961) (lf 16175177961))) (node (node (lf 99517145063557) (lf 810737553727979550) (lf 747678904554258440) (lf 99517145063557)) (node (lf 4362575925) (lf 7527046286976412385308) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 1008900880974069804) (lf 16980353237) (lf 16980353237)) (node (lf 1693418338862825528) (lf 85222083428360) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3154485291) (lf 963864884029186092) (lf 118759604289548) (lf 3154485291)) (node (lf 117111747289221) (lf 8855401011470265925660) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 9371909855430677545006) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 107762541953038) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 828743703551475732) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 900827139535339566) (lf 129749620228110) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 6641602572536254922782) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 9371810779537410097204) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3375437) (lf 1130531060959739942) (lf 1543675923)) (node (lf 64325255864341) (lf 1008911876090257472) (lf 9003074039953478221846) (lf 64325255864341)) (node (lf 14295916691) (lf 9298122870339612098590) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 7527172407557188288576) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1302683) (lf 3359103) (lf 1098987171132375110) (lf 1302683)) (node (lf 4362543157) (lf 1080987066810892384) (lf 1108013059601662000) (lf 4362543157)) (node (lf 1008925627905638600) (lf 9372080988917983051816) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727329169461) (lf 9371909871923351961676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96218610196615) (lf 1134996726899245086) (lf 891803990382395400) (lf 96218610196615)) (node (lf 4362592303) (lf 7527082315773431414812) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 7527082325669036064814) (lf 17114587295) (lf 17114587295)) (node (lf 8523800687) (lf 129752774836232) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1130538756333289492) (lf 1409392645)) (node (lf 61026184060943) (lf 819754099167117364) (lf 6789140490831622602772) (lf 61026184060943)) (node (lf 128107668906181) (lf 7527082316872943042590) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 8855392017465150701620) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108525670547) (lf 3408215) (lf 16846094384) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 1135017070347386952) (lf 972878685588095012) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 9297933724652820332584) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735787) (lf 963875879145553984) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86441664369572064459407374) (lf 878301993364799516) (lf 1130533264412213352) (lf 86441664369572064459407374)) (node (lf 105565532881064) (lf 1144052852273938499) (lf 1062968272469459012) (lf 105565532881064)) (node (lf 1810643) (lf 8855247897879028072492) (lf 1810643) (lf 1810643)) (node (lf 8523800631) (lf 1144037459110920270) (lf 8523800631) (lf 8523800631))) (node (node (lf 22542605918217) (lf 1008898681950502947) (lf 118759604289544) (lf 22542605918217)) (node (lf 12819226783) (lf 7896071240443822080028) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 9371765740242601426990) (lf 1925349) (lf 1925349)) (node (lf 8523751489) (lf 91269867290636) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 4764852231) (lf 3473717) (lf 1130531059885998102) (lf 4764852231)) (node (lf 26941189365801) (lf 1135006073083625524) (lf 8781478922788425629716) (lf 26941189365801)) (node (lf 13758980293) (lf 9371765731446508404766) (lf 13758980293) (lf 13758980293)) (node (lf 15906726059) (lf 8265006136212335362102) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838725143) (lf 3539297) (lf 1044936279022436408) (lf 5838725143)) (node (lf 93696104730989123407757334) (lf 1144026468625399884) (lf 1107976775717486630) (lf 93696104730989123407757334)) (node (lf 9003002018649834291348) (lf 8855247895680004816936) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856946225) (lf 9298239982621621616704) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1368227) (lf 1080949679992627228) (lf 1130538762373087342) (lf 1368227)) (node (lf 1564851) (lf 6346436651858344083484) (lf 1108016364713328750) (lf 1564851)) (node (lf 6510321741) (lf 9371810775139363586092) (lf 6510321741) (lf 6510321741)) (node (lf 1112522164304265398) (lf 9298240000213807661152) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 57727649128457) (lf 864785697394393132) (lf 1099009158747635720) (lf 57727649128457)) (node (lf 1614019) (lf 8855355975473992138780) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 7896125293534955274286) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 134150821412876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 111062084173963) (lf 3440961) (lf 118758262923300) (lf 111062084173963)) (node (lf 1466419) (lf 1135014320695902262) (lf 9076545764274534137878) (lf 1466419)) (node (lf 1679561) (lf 7896125284738862252062) (lf 1679561) (lf 1679561)) (node (lf 139104396091627) (lf 963870381587415094) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 963870386419851398) (lf 3457393) (lf 1062957274601717828) (lf 963870386419851398)) (node (lf 9076653869361651925142) (lf 1008922871206674499) (lf 1062950674377408560) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 8265060171711282511912) (lf 135804116164807) (lf 135804116164807)) (node (lf 7718199347) (lf 9371954905720602493000) (lf 7718199347) (lf 7718199347))) (node (node (lf 125906229502117) (lf 864777994370547742) (lf 891795194289242120) (lf 125906229502117)) (node (lf 4094074909) (lf 9297933718055750565916) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 8855392013067104190508) (lf 16980353181) (lf 16980353181)) (node (lf 1007731) (lf 90170355646472) (lf 1007731) (lf 1007731))) (node (node (lf 11611234443) (lf 1008913530458210348) (lf 127557845188620) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 9298167905236374257692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 9298239972726016966702) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 14496784398) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 891797948303196180) (lf 1597575)) (node (lf 130304812884133) (lf 954858789453594670) (lf 118760543928334) (lf 130304812884133)) (node (lf 57729259986953) (lf 9297933719155262193694) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 7822338320538517733428) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3490125) (lf 1098969578946330662) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 1080971125838446656) (lf 972868789983297572) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 9371954882630858309662) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 8265042170506912530496) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51129237020685) (lf 3506559) (lf 127557845606504) (lf 51129237020685)) (node (lf 4362543145) (lf 1135030259721961539) (lf 972885284000137272) (lf 4362543145)) (node (lf 123159866671304) (lf 7379481350381815316524) (lf 123159866671304) (lf 123159866671304)) (node (lf 139104664461525) (lf 9298239989218691383372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 127004935774343) (lf 774711505823563816) (lf 1071947978161569800) (lf 127004935774343)) (node (lf 4228309023) (lf 9371756723147742019612) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 8855247898978539700270) (lf 1843423) (lf 1843423)) (node (lf 1148555360443678910) (lf 134150821412872) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630814725) (lf 3440943) (lf 85222217875478) (lf 4630814725)) (node (lf 91277957880799342247591950) (lf 918833290969448500) (lf 6789149498030877360148) (lf 91277957880799342247591950)) (node (lf 7181279307) (lf 8855247890182446678046) (lf 7181279307) (lf 7181279307)) (node (lf 132506789159081) (lf 9371909858729212428340) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136283269) (lf 3539287) (lf 138004547862576) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 954875282128011340) (lf 972885282657959972) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 7084333443002902364200) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735727) (lf 1144019866924728384) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12953313437) (lf 918820090991370268) (lf 1130537662458789992) (lf 12953313437)) (node (lf 1007677) (lf 6420178592157042720796) (lf 1044953874094161990) (lf 1007677)) (node (lf 1827027) (lf 7379517379178834346028) (lf 1827027) (lf 1827027)) (node (lf 69826975031351) (lf 8855446078252865290324) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 57727649128487) (lf 1080971124227833896) (lf 118760409694216) (lf 57727649128487)) (node (lf 1581121) (lf 9371810766343270563868) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 7896071250339426730030) (lf 1925351) (lf 1925351)) (node (lf 1024065) (lf 138001057775628) (lf 1024065) (lf 1024065)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 1130534358420930582) (lf 11208417415)) (node (lf 62125695688745) (lf 864791188510081078) (lf 1098997066267262996) (lf 62125695688745)) (node (lf 15906480325) (lf 7822284265248361283614) (lf 15906480325) (lf 15906480325)) (node (lf 1941613) (lf 900819986267308086) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 3342691) (lf 1130533261190987832) (lf 47832447049751)) (node (lf 105015777091751) (lf 117653516173379) (lf 8707691956389057855526) (lf 105015777091751)) (node (lf 12617996332616565440534) (lf 7379562412976084877352) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7584194665) (lf 8855355999663247949896) (lf 7584194665) (lf 7584194665))) (node (node (lf 29140078370853) (lf 1135014318951071772) (lf 129749619933192) (lf 29140078370853)) (node (lf 1466539) (lf 7527028272577902870556) (lf 9076870068527682142312) (lf 1466539)) (node (lf 8389369941) (lf 9371846803936382615596) (lf 8389369941) (lf 8389369941)) (node (lf 7986913385) (lf 10402881544) (lf 7986913385) (lf 7986913385))) (node (node (lf 128105521160359) (lf 918828887084204067) (lf 1098959680723648524) (lf 128105521160359)) (node (lf 1613893) (lf 1008892084881047580) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 9371864819434403758126) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 85222083428366) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217805837) (lf 3195205) (lf 1071946881670430756) (lf 42334217805837)) (node (lf 12282405043) (lf 900827140743299136) (lf 1071939182068629526) (lf 12282405043)) (node (lf 16175079625) (lf 9371864810638310735902) (lf 16175079625) (lf 16175079625)) (node (lf 139104127639725) (lf 8265096208204882935862) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825393673) (lf 3309943) (lf 1098986071620747332) (lf 3825393673)) (node (lf 1515577) (lf 1080980471888609364) (lf 118760409694256) (lf 1515577)) (node (lf 135804116066455) (lf 1080956277062484008) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 963882476215320652) (lf 16443662515) (lf 16443662515))) (node (node (lf 8412490009117514285188) (lf 918823944785068062) (lf 747687700647411720) (lf 8412490009117514285188)) (node (lf 12953559221) (lf 7084333436405832597532) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 8855401020266358947884) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 10402267144) (lf 2056435) (lf 2056435))) (node (node (lf 8633859947400709554314) (lf 1135014320024813612) (lf 1098959680723648526) (lf 8633859947400709554314)) (node (lf 47834058006599) (lf 9372080982320913285148) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 819754093462863924) (lf 7449944167) (lf 7449944167)) (node (lf 3293455) (lf 130852286480398) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335443) (lf 3195173) (lf 1044920335634071572) (lf 1335443)) (node (lf 129754989961386) (lf 1008913530592428078) (lf 134154915053582) (lf 129754989961386)) (node (lf 13490512069) (lf 783713201815928862) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 9298077846437966217268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465171) (lf 3457359) (lf 101165472088112) (lf 29139004465171)) (node (lf 134702591025331) (lf 1144019869408149568) (lf 882795691481890852) (lf 134702591025331)) (node (lf 12544200348022960848916) (lf 6420241649148895789096) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826572574799) (lf 918839882334961728) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10478164998020038606860) (lf 878288799225069596) (lf 130856380489838) (lf 10478164998020038606860)) (node (lf 106115288719541) (lf 1144037463741677664) (lf 1044953873154637880) (lf 106115288719541)) (node (lf 1007709) (lf 8264925065921484406828) (lf 1007709) (lf 1007709)) (node (lf 1135041812513980628) (lf 1008922871206674510) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6715398561535624495238) (lf 819747494782369827) (lf 108856349163528) (lf 6715398561535624495238)) (node (lf 8523341855) (lf 8264961085922410414108) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 7379517380278345973806) (lf 843877) (lf 843877)) (node (lf 1040509) (lf 10401988620) (lf 1040509) (lf 1040509)))) (node (node (node (lf 107763146588293) (lf 3178801) (lf 882790749182656534) (lf 107763146588293)) (node (lf 131403384971431) (lf 963869287243235380) (lf 828743699055116308) (lf 131403384971431)) (node (lf 1053954476615417994) (lf 7379517371482252951582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1049465172316979368) (lf 9298239976024551850036) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 954862087049461892) (lf 3473755) (lf 138005084799024) (lf 954862087049461892)) (node (lf 65424767508519) (lf 963882476215304259) (lf 1044953871812460580) (lf 65424767508519)) (node (lf 121510330671253) (lf 7822203205952626606120) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372026984762366017710) (lf 9371900858127027437632) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1581213) (lf 954848888547205148) (lf 1130534364192292972) (lf 1581213)) (node (lf 417835) (lf 7379409283991684235292) (lf 9003074066341757288518) (lf 417835)) (node (lf 1728715) (lf 9297978762848117375020) (lf 1728715) (lf 1728715)) (node (lf 135805995245751) (lf 9372026969911710318676) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31339370061861) (lf 783720896249823267) (lf 129756868476936) (lf 31339370061861)) (node (lf 12953575609) (lf 8265042150715703230492) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 9371810776238875213870) (lf 1990891) (lf 1990891)) (node (lf 925793) (lf 14496784396) (lf 925793) (lf 925793)))) (node (node (node (lf 2751537159) (lf 3391803) (lf 747687708499165220) (lf 2751537159)) (node (lf 62126769446957) (lf 963877534855512118) (lf 6789140491931134230550) (lf 62126769446957)) (node (lf 52232104501263) (lf 9298023791147809767454) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727060930605) (lf 9298059833138968330294) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615985488007) (lf 3309929) (lf 1107986671658254392) (lf 100615985488007)) (node (lf 135802102669479) (lf 131948912164931) (lf 8560181054193896308774) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 9371810772940340330536) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510992432) (lf 1144024264971239496) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88255274414894044026257412) (lf 756694358199435294) (lf 108856348885000) (lf 88255274414894044026257412)) (node (lf 2056363) (lf 9371702679952213475356) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 8265060173910305767468) (lf 8389369885) (lf 8389369885)) (node (lf 958569) (lf 10401972232) (lf 958569) (lf 958569))) (node (node (lf 1044936279962468516) (lf 107213927071788) (lf 118758261948428) (lf 1044936279962468516)) (node (lf 97926681115941660810297348) (lf 8265096193911231774748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 8855392014166615818286) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 137999849668622) (lf 3178761) (lf 3178761)))) (node (node (node (lf 25840603750411) (lf 3162439) (lf 828753601303609382) (lf 25840603750411)) (node (lf 16308953267) (lf 105564055650368) (lf 9076626829067826954262) (lf 16308953267)) (node (lf 131956429390024) (lf 1134993975838097438) (lf 131956429390024) (lf 131956429390024)) (node (lf 132507057823917) (lf 8855401025763917086774) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 153935386165268) (lf 3187075) (lf 118760544624710) (lf 153935386165268)) (node (lf 3825655861) (lf 1144030862041055299) (lf 1044943972181000240) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 8265105207707556298792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 1144026463994495052) (lf 2007157) (lf 2007157))) (node (node (lf 30239724216359) (lf 954870333990141982) (lf 118758261948424) (lf 30239724216359)) (node (lf 12685058221) (lf 7822203199355556839452) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 9298167914032467279916) (lf 6376054815) (lf 6376054815)) (node (lf 114852565098911132447113276) (lf 107762541953032) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 59926403964941) (lf 878300895061114926) (lf 118757322309646) (lf 59926403964941)) (node (lf 98531217785703672605851654) (lf 756691604051656734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 7379562419573154644020) (lf 7986864231) (lf 7986864231)) (node (lf 3473689) (lf 1130485979774369812) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p40120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e4a3d485d922221741a1547d844a51f2a63c77d1ac551e60a481b528f153163798748a9871184a5894bca983178432586e10d2552fe0a08516a97b180423083fea9770224a1354b98b7e1b02a5bc14f273d133ea2f808c8997132c29784cea96b0de410c43f1879e0fc2a59c3ff296302343fa8882a95f16bc36054ad8c1a18eaa55c53f0a7213e2a54c3570485529e31d85cb03ea1ac41245429830e09ac413d429104d52961a48242a94713b417080eaa9430b84196543d829250f2a4fc78f293b08b4664549b8c8a19a2a2ec60f07a210a4a2e54998b7616f4011549787920b141a7948128d751ac442549589de15229f4c3d10c1a10a49f448f78dee0d8a173c2e305ce0d8a469c90111a616aa39cc60507920d3c26988850e72230c47b41a5829e0692a49c149008e50f6303943ca923192c349548f85be0692a46c3c7005a0f7aa45c64b0d815226370860b0d81521e0fc8692a8fb1b24a3e547b879e51eaa42c807102550be0fa836290ef50bc43b54838292181c1628188a8f700eca3d5481829218240c453f18c224fc2a3fc907118e164aa3ec3bb04d551ee21783f0a8f308ac0c3547787920524304818908020aec268874ea8eb2214a358186a8e7001c00b85ef096e0fc2a38c007002651be25c80baa8db12ec15580bea8d7230c41654698b7e1b1a280c22d030d13fe27f85370a01519e02d93b8a8cb122c27e54638de617bc2e55369879e4da2203c2c5080d0d3e30284d3080104c6098944e85e7230c3f242f185e20d3c17954618bc618fa203c149080d517e41587f591ea1fd2a2ec4eb0819516e005800701cd516600380e8880f17f4028818885730f4420342b585720d1c15a539f80b64e7aa2bc4e9080d1c9e21685e50c711c8e39187bd0f62343a391cd070f4a3422077c5330a5a0eb43cc40eb81de004c07546998e4e16c439146958d3216bc34a483391e220caa2ac5f302f5514e257854885b71bcc39042d585b60b541b1545187520baaa27c09101d151363b29218a89721a447054498bd64e320adc1470062081c0ad5447812202fa3a8c6f30e491d363a685b90ea124660a781a78c36069a433c919068621cc433485991fa2162a22c72d1d0d510e3a5874905d213eaa20c48d0df950fe0a881ef0045509e0249426a87b0afc0c4543b8c120ffe1e483fea8730f2402a8400a86f09dc1b1543586960d7410c5433829e185c2e552df808e012496f54318d8a1f7a40fc067103e50be48087e0908723d4421542d8c52061ca15c6c511b150a647f883ea84f0f241ff887f80ce21fc47f87dea84b07b412148a791fa229aa11c5cb0eee1be42a45421885e18e2a0fc60b0c755076185831b1c8923ee1a1886b122221723eac7d511f50f761e383dca83723fc43f5419828e056aa0bc2430d8150563058638a8271ddc37a8548a8231c6c3c3540f812202ea3cdc58f07661e6aa06c7750b161d143cc540b8f2e0b7c125540982120e5c066812aa80f04241cd80890259501638b87110b951e263ba83a70b121e64309837d0ac61e2432580c0a8071624a00c775074e1e6a9ffc4d927fb4e6c40a53fb8ad61e22060c7730f0e1e2437985e90b9502f605e800b01811f3601d83ec8f9700143e687caa7f3194421f440f80b2103a3fec8fd0ff9103e1e884f70c32103a9fbc3b10f394fd62f283eaa7e7179c0ea863ca7e3053c16e81d703494fbe2ea815aa79b0f449e653ed875a1e5a9f5c4bb0a214fa6274840c897b12b425e8548a7cf0ba49e953e584fe0d8a9f1c27705d94f8600c80e88f3b1dd43ce440987a210229efc3cf029a00f401153dd891615229edc1ed043123ae47f88eaa7b33fe47fb8548a7af17cc01e83ee90f7230c43d53d59202207a9e9c6f30e9d1026275842508114f4621393cf8c1e4f229e6c4eb084a1032412c039055a02fa3e9c7d3104901be089806ea7970f4420453c987a2102a9dcc3d127714f1e2bc85831acd361e3da8d86a75f0e8c1e14811a75e20429e2c46527871f5c40b53c18b164efe3ba879aa77b192c35e53bb8eea069c30b861b0f394ee630e840aa76f186c0d253b5829e069a9d9c09701cd4ec604880e6a75f244446253ad816602bc01153ab83da09229d4c565098d4e9e1e8840ea74b053c30e81a691cf21e43f8c8f50fe1226e488889a90a723d447347db8fb6214a9d1c7730f114e864808876a73f18740d2539d918a22b648888ac913f201c46347d78fae227a418c907106122d646688b4a7371f54458539990f6230c41153978ad6116a9cac37927014e4e42688fd10111e5e3ba8796a72321dc48088daa71f18940ab92a4a71b192c348538b83da0912321c60d0c71190632085ad0c854e262dc85bf0d794e1e2d685af0d79242e3ec890aa70b184c3a548ef8fae23ba9c1c15102a60d8a9c0c1ed043d4dfe4368807920e201a9bec16106fe0862425c90710954dee1e983d50a914de624184a0a6ef120c26c5375853a4dc29b9c27726e307b41bf8362a6df041c2af811c8fbb1f7445684d8a6db08e419f82caa6d709c416553698bde0fc2468c81d0d8b23fc41346c38d8616dc36248718fb621c241ec7db10791f263e488d10b5520e64788838a6cf122c2644905920e24129b2c86b26c724444085361922e20664668818921f2444487535f86fe086a3ecc7d910194d7632a835d0a91) (ReplayFast.packedGroup 6 0x555e0ec85e72aab0a9c0bc5541aa8247d2aa7c603117d552e146954aaa8347349899359045e010ca96802700d2554c3ef87f3011a1184aa0954eaaa7473403380f701f24d34948925b28ba51ec9a084152669553e8e693592a9e554607b9290aa9f11849a0954d80b24f3aa9fc603004e54faaa5c5dd02b95526216863caa8f10ec32a554584ee0bbaaa1c87d0fce019aaa0c427268154fe11980672a7b50c40c3552daa5a54a2a9dc6110bce18faa96d52d26a6473498981b5039607049739329258a4fc401c92912a7303cc92d553788621902a9ac60f085218faa99d1cd01e64a44a2e934caa57184431f5529a39a54b49a9952b035247348a391450bce05e4a9992912a52015ca8d5533a39a03dc0799329054e496aa98c42307dd54b6a9691ccaa5f18740d1552d839e4c4aa95d2c503824c4aa94d2e7036a4c4aa93c03104025062a92c4d10805548e2f88178aa4316b49e4551f8bce05daa8ed3d511b618a29ccc5df28324e641ef551b8c22179ca8cc1a5034605e49b98176aa2f17cc0bc551586a2087aa89c5f302ed12d62fe81bd030d12ae25a84aaa7cf186c9f35511824a0512a87c80f023d54361d083c28fd720cc3f554b1809e52f411794b0aa1709dc157550984fe5102a83c1f50b95130e26183f2aa0b16dc34748e78bae01a4019820500fa239c1ee55038b220512a80c60b0bc21b8431d54ff8bc218eaa7ec3ad06c553ee2b18782a9ab158426348bd8c9622f272cc5db07bd318ea6a8c63019a3962a6ac0d1019e30faa62c18928d61002a4dc5d311e1525e1158186899f182411584cea92b17941f7491184562442a3cc60d0c7d51de30694c4a8eb4a540db929ca8c7206c295536989864da2a21c58f026541b6835906d0a9150b61ab82f4a8431f3c4165411813a1f2aa05d3bb0ba600d446d93a107bd500e2fd83fea7df013411585fd030d4eee2e98628a6bb51aca404907920e50ea94cc5eb07dd2446046945f030d241e443882f030d240695281b32531133e267818a881b187420648ff80aa51da04cd37b013123f630d944291e70eb4a0548f18bfa50b2471c5cf2929235e30094748e73014c39c48d5829e4eea466c77926b9230e02194d491831b3ca4d48bf808e51e245ec3cf28c522ee02a9496869f0f241a748b9828e4fba44bc77328211e263c4940290e71794a10411d820e0472093c109024d04b6084812c8eff1dac3bf415f828e057a0acc14702b105760a3815c823f041c08f4121820e048208cc1070231046e083811a87c30f1c1f0412f821204ba095c109025504a60848128831705240c5418582920612200c3c90801061e0a481868f231db43c843fd87920ff2201c3c9080501ae439806a903721cc40d480f90e6203a401c873100521a646688969003233440047d190d21f423f3c8690fcd1f3e46187ce910b230c44247f791861fda3e3c8f10f8d22564788894911723c4445484d91fa213242fc90710bd1fa648387e89123241c448464992221922430c91110c1215648888548fdf24043f7443991fe10e2002c8ff00091bc647986f08c93238c32445ab91ae16aa446c8d50b5514ae460852a90cb22f42954863917e14aa430c8b90a55217e45d852a8873223421c434390ca0d0a423c86106851fae43183428fd3217c1a14275908e09d2035c7eb00d51f1e3f4806a800b1f1c00247cf8f9e00123e8c7d1000953e62df8690a9ef185415c54bd809e52f2a40c055290151560a69454a8831ddca20415b8bb2056aa1dc05528754fe61e993f8a7f71dcc9fd54078b06501a3e6c3cf0f99102602c8408a7eb0f3c9fa53cd80b24f329f9c61127e51bf63bb86fc83ef05440fb47958eea1e523ccc7750f31068e0a781a28343053c0d0443f87a610fa091c10d024505ee0a6817a82f305340bc4175829a05d20bbc14d02ed067e0a7819e87db0f3c1f643f3879e0fca32ac7790ca91e1e3b987868f0b1dcc3c247838ee61e0a206c3d108190a060a98280892b0f5424a4173829a05ca099c10f02651e2e3b9878a87df0f3c1f743eb879e0faa9dbc057276d13de30c84f6a7e3015c9f8540d875a50323cdc7750f354e9602d93a4a7af0f3c9eb54f586ae0d4417654f386560ddc1964223891613e210ec21d0692088aa78c619279150b60db942ca9df18549e454ed8c961a3a9b9c3a926e520364068343119a2192417c869105d52560e69494a9d70b4c1b1542d829208b4369942ca85750ac31454e9910a230ca73c8df29cb1b7431448b18a5622c426c53b7829e0ba49db54e38582134c72c54e1829e0b7c30d81a0a91f053ca4754578c32515a452c90711494dfe9bf83bca8a7186c16f93d28133504c2a48099092912fe25f945287bf0f1c1ef54df8da218a20c4c149031153761c18362a8eb0524a5e823328e9069e02b814f05d2069a9cfc14f273d14060a48500a9b71354a6cc52b116322c447e88bca9af10849e4539f85ba4e7aa6ac5fd28f1534e2e985f70da618a2a3fd47f1149523e30d948ea9a319342a454cf91be1f9646187e500cd512e3f3944b0c515336a2587e6a92b1b6431444f389e65252a65c7e504ce230c422545d80b25172255c4ab0a9123d6307840b87a2102a27bc3d100b213dc206440b8822102a3f9c8ff0fe523b647a88eca93708142eb8445293553264138266a8530524a14547b8bca)) (q (ReplayFast.packedGroup 6 0x1522aa8c8070ff5550626484c52a5300ec94c54dda7260a6aa65c03902e553160c68242a6d30c8c320535b9a421aa46c253598bce05d2933cd691df601dc5ec518f99ee0224662516f80b24f2a8b5d26722de0154029916aa2df499c8c7805122dd499e02280470092499a9a9c5df2a4d4d363048186a6831c9438f827729b921fe43f8400a66b207ca93409381260a02994d54106c54b9e015881f2ad94b161d9858f0f31496e2c48798a4431b9431e51f5893639628e6c42f0c7d1f9626882bb298913963f2882c8483473412092e724b613940d7952900724b12272c4e5239a488402191f5266a00b403387df0d8a09049739559265213948e69221008647d499a802d00ce1f849ea925b04824b9c2cf85fd26a6555cabc92c4a65309049739329269a18242fe934129964d4a9a6c4e5239a488402191f5266a00b403387df0d8a0904aac92e6a6534ca4aa891cca62716fc392529180d2061404580d30f9513968fa9335239a10549a0934d26b210649a9860b08220ae427286e50c7216bc9c386c107621e628fad1f5269a4a449a9925b007655a49b4935b0ba2090497385fd239a06f4910806909720fc41f685f308824b14abf8829262555fe8e680270fde4f5403d815d022a55f614180bcaad31044ab454b98b7252e2ab4c24125ce4734910929126a617f40de95710fbe1b14989c8bf26254a4692d947b2699496e8e6925b252255f2aacd4972625554e1458158a997109caa65291a4b6532c9a99291262554ce2f99568a523090497391cd037a00a4910804326b24fbc41682f300ce03cc20b9291269a4d0430a93cca9974734014824125ce488402193590c16532c96281af2a664d043049313292e20b41798067082a4cd4a9cc6e50e4d532e98981d90bce4d6430591cd005209049739221008606d4a9993410c1222fc31f882d08221f92120d1cd29964d4caa9932927e24a44a9c94cb26a6554c9949313239a555c96281c10481555e01c95568483532c9a995532652075caac8241239a4884021957f10460bcc03384110c8155fe9ac824129964d4caa993292b064d6c2ee9579aaf24c4aaa9d4cb26a6473498981cb2afe4b1401592210086554c3f093d52a964d6c2f1824126b2185c31c91f52a4e177c2169334aaff532c9a982412afe4d62ac2c00702f1560e2f181d7283d56062088638aaff179c0ea941eaafb03e4994557b80ae0b740d254e7807217c41568178a9974d6430b94e7299555ae45784d4a9cf47349a6957b266a539c01391f4a9cf10aca7385cd0baa1744962956b26b5539e8e684170bf648840219313039e019c17994e6aaf717ec8e684172626073c91080432acb00b4a6bc06705e6237c8a3c6dd277509068e6922100861b2412081a9228e5594a6b93412aea4b140e99329269a47340219575258a00f42f9957b08560fc2abdc4b70ec64d6aa6bd3590c2e016ca6b9564aadb1754a9343f38be600f41f9556583521b249ac8617239a4cd420c802d00ce0bcc46f93bb0bf6532e9a0805b269a10949e45147a28e4d62120d22126264d6412091478dca4d4a120c765239a073c36493590c2e010c8a391452652532c0d094b7034a090411f93410026001caba92c52ada0d8c14e82810b6205e2a65d329239a073c36493590c2e010c8a3914505ba0b5c16992912aca089411f819906c6532c012957b258a00f401c91f5266a496c03483c70832174c04780670fc20bcc3e588df0b4e18a2abdc025239a073c2ea957526824f2420880670fc24f54abcd52723e9532e99491cd039e010cab6934127921044a6592c50056175403387e10fc64f54421815d04d60a0c1db832ea997473415191f502e655c40fc94caaaef210c133556da39a010caba92c5054647d40b981f92ad955d62fd84172ae9559616982d726b2185c8e6804303460044003805b2682105c2fd9565258a55d601585d52acd55968a391452aca07e48fa956d8bf6473420b802700d255c43f082f30fde237c03e93bb0c5211049a693350b9a10ac1f7556582e605dc15185af03ee0d8aaa0c65303ed54b62df85af0e494d669ac956523ea54b48e688df05e655c491054df8baa17dc369951d2a4d4d669ac952d2aca55049a9956d258a17542fb94deaae3009c0218066aadb4d64aa093530da24d34ab882f311be55b29cfc1d3273d55c68e6957100864882ab9c4eb08421032ab8d565239a47d4013952d00cd55be1548178aadb55949ac954126a617dca968629277617342e8933526b610acab5c4b72ad300f41f85567a896019aab2d5672aca4a42ab3d54126a6473420b934108124d32ab2c4112a824d4c8e6841726824d3420c9335228e4514079925b097216743e6850f089e1154270c4e509c21522a6bd4d72699558e15380b8aac3174caad555f89721f32aaec03b26d1556e1ef83dd0aaa120c225889510c5546e0ea951aaa631794a9845018c061402aa0d31326b247349108043045e550436287f32a9e4b9caad808d00d247d2aadc4612682016c9e85541aa824ca4aac91cd2626010ca9693590fbe1fb440e806723ea01a4aad925b2a6603cc9a092910c0211849f8891125cd556e8fa8411239a556c99a841526824d342ce851709764d6c2ed9527279e4b140039556aab755642f2803b2aae0fbc9628441040201f2aacd1cd004a00ac01492c524b6) (q (ReplayFast.packedGroup 6 0x4440899549029e008c1e78962ac5b27047e5962b845e3e7ab11d62b2c463f1ab0bc9d913ba0d2c1ae821f0a8e04441a985350226116c1e78023029e0914aa489c12c56585c7e3562b840208148395549aa9208bc1159092aa93151c29e85350a863f7411693d893b327741a5835d043e151c08883530a6a044c85a8fb12172418c4ec820708b60f3c011814f048a41ec4e089df84663f824eec34b06ba087c2a381110a6a044c08789df216a3ec4b139063040e276422d83cf0046053c2de896120f655240d4842302b642a440e860900aa1b140c389dd01123f82aa4c14f20f616f42da8997036242c4372954893b3418c10381110226276422290a5079e008c0a785b520f60fbc2168f7703ba06bc4cb56279f6242d41a5835d043e0444089814d27be547401190a503520f4422285d7006642a4b1583dd10fa3ddc3f39626ac5710547bb56179f5e3e7c7d5822b04062702a8ec1110226585a4efd62b06960d7410f951d0222044c4ef8203040a3eac0a68023040a044c08882031f564f7c29a854708b63ebc1ae835304863e7cb16822b0cca284ab16cfaf06ba0d2c1a9853504863e7c11593a31451585e0bb814d0b66008a4efc34b06ba087ca8e962b2c2e14d42a3845b13bd2766088811313b2276c01149df86ba04441a98113021e090c4e08963004627744b0962d13b1258e08789df13b6258cb16c0891fce11147cf561786960d7410f951d0222044c1e793df004658b4b0b5631ac6206ac0e08f72ac63417c0da8f6eac5b10b40ee89972c5a070c0db905eac5b41c40d5908cac2f0d2c1ae821f022604441e7802327be5474b0b962d132e07742de85b52c6958b62de85b50352070c0d592212119585e089811127be417c0898111079e008c9ef83532c2e3f6c11589c0ac570d2c1ae821f2a3a04440898fc7212258b4011814d0b6a16f483982010356265cb1890ef0846441cb19962b10524f54ab6912d2c6b1b9431c5633829a10b40ee4423a792108c0ee563186960d7410f9091029a41cc0d58fc70402265c9a9881d0d8a58ac88393d103b958ae30480552c5558b61a5835d043e54748488fc7079e0f4487791070066182402a963120e608042ef81ab283258b440e5631a1220f4488380550c120f3c87780330b6605dc0d48f8f082a58be03387df2c5b1b14b15d4971fe954760888113029e008c1e783d10b6654747e390ef220e00ccb15907302ee06a40ea8f8f225a1064a6bc0490bf6535ab15d62903823e3ab14c3cf21de177c01983d1220e3e3c20a9628ac4f0124033551d8a6a151c1e7845b07a2589410185d913b6589c7dc8fbb006e58ac7e186d90bf6104c0e1951d117158ae101962aac4f080c1e78031088a589c875962b8dca1b6c4f9562980924cd2b13c2030db2070c45c89f3104211f442189ef0f8609b2b12c5b307a20f3cb12820513b6111483490e302ee07547bf90eb082e1b644eac9d508f627cab12c111021a3ee47dd8fab0bae05dc0d481d303aa3ed47af8fc3005a106436c85fb0c52236c9d083df092e03e405d8fa2938b3f2c7e385cf06960d7410f8fb102220d4c0898faf048a08b44e082031f5605349ef80231f720f447dd8055082623c24e0c111022627144e08022ac47080c7d5540b822604449ef8fb900723d7c7d184192816126c7e785f101f23ed40e9961eac43033c09448978ace0e0c44b561f855205d233ec077023d19c6338867d0b9558262a78077023e55e4b04561d8bd617a4262561b90b221bab0cc7790ca319442a4561782a2053c12156158aa6564ab09c0db01c2008ab08c4ff0a06122c28b560f8916141c263560d832a0772afcc2ad2bf1582e0f98248ac13153cae556078cf619bc2e556058e261c642e556038b7216b439256018fae22ca109d55d024508361098335041952463719490abff063412355fd8c9a10faafdc3890f0d57362b795ccabeb0da412895f4abf317c40bd424b8b161e62123c24b06a2091aafbc24f2beb079c10755f389062182af8c6b72bd557be3948798abdb1624af5c3b1277d08e604486a9047157a630d81a0abcf0df49d155e58b165002af1c36d02ae0c4c14d55e18bda05daaefc089107b08e441e8466a62717a49898692a71f09749c755dd831e066419555db83f60a529b0c2dd00ae4ec2097c79126c204ba41dc83b047157662f68174abaf1fa442b82c69077206441d55d582fe08d2485d5cf12160482ae9c5f10bda1e2aae8c1e704a6083aae7c6650ab61dfaae6c3892745572e21a844aab9317a4a48488d8f9e2232ae3c67f0ce6172aad6c563070e16241d693a30f324efc33b95acab670e1cad955c583da0ec412455c382c20abaae0c6110c7156fe0b081daab7b17ac1f855bb8e5256e631087668fb70a643ed88aaab6f10d422355b590b22052ad9c5632b3956c62f783eeab5f185c0d055ad8c260302ad5c1af259956a60cc8242ab4f203c45555a58b06022409755a3843217b40bc55a1834e0782acfc48b09f50b260bf82c8ab3b1a0c9d1559b8d0a087aaccc2ab0d31565e9e1846690cf1db439b827110cd565630c82b8ab27028c08e5591856e0d5c10d558f86a2086aac6c66517e5219e4338790ab170e8c12444a989521522ac4c3f709b9561e06882caab070a24108557f8c22068241ec83d114155e644a880aaad317c40ba5559887e) (ReplayFast.packedGroup 6 0x1b6c3be8d829a7314d41a5878b03821764a93882310f60814012835d043e443c87f85470a6a21cc22d90e3088a0f843838d628e1f07042ec95271042210c3f88853040a0094387807d00064cd420885e30c16081431c86c90cda2d3e3db826c8e1f00943878a138c1654e2387c4450bc6176430586e50e1e18e24eec3bb1a951c3e0e08411084e4cd402490e2851f01fc102896306960d7410f8547022214d40898a1313ba2d3c9ef80390bce059c0ec845b051e1c3c22290c501f2404a387c34b0a6a4e8c3874ca3821a028c5b3470f821a2d9c69480a31a520d4c1ac900d0e420bfc37982ed1a710a3e29a854708b60d2c08685430f1613341478d2916ce358c6ad870f015640aa147c445218a43dc80986e5051e34bc32e8d30969f0814012834b06ba087c29a905f008e328c3c59079169e182c2a385350dca531c393845a994706a42f18b4f0c161b94393863920d210442eb954307b92d3e30584452a7241a24eeca13040a01fc1a5835d043e2774b188d5893bb081403f896306960d7410f8547022214d42a1811327be00e42f3845b169e2774b0f878b099a328c0da9083200a425c2228fe58936356a651cca7195e19743728cac93bb081483f90c5036a27725a7c20506960d4c17b81cb07860eec6514a13840a01fc1a5835d043e284c0e58b4f1ab31b9436d8cac969f0754509807f0c1608144b180251fb601a43728b4f0fc21fbc03e84450e4e41a25a7c043039600945a780669427284c0ea81d720cd284e03f860b12c60034007834b06ba087c1a981a31ab2179c5098fd38b7e529a473c44511cd3566372953720dd284e305800f0222044c9ef85e72866209c7f290c5088a239c208863e904f0d642a1948f104d26661ac85431f563f0c7da85e70c22523c4cc48e991d221ec1ee49c98dd61f224ccc5cb104f587c37e46ada7aa2102353cf7f007a3dba03fc35d06a6092403f466985ba516a2ffc43128c101fe4b1834b06ba087c356962300fe1b3c2ff8f6f0cd21a9c413905e8d4f1ab42ff86691ede0d2c1ae821f12c601fc3679623004a1a9c4cc93b51426075c83389c9004a151c29e85350a862d3c0338049008a41b4818945d20dd2d3e07c80f7200241bc818803b28ba41a420a906a942700947b781e320e20b7481880451426019c20c80f320d200ec8004a138d9e27263f18843010a3f6a4ccc5f50c3a184483590710092173c20b95668d4f327c1178fda8cd33dbc0d49631039e068c30890708bff1ab42ff81a92c6207040e181a30c223e2a2ffc5ff06960d7410f89630d5a01fc32296230d9e17640ad882110a619a4421826d0882588c1a5835d043e1a9c1db810d021e11f40a246a7821a14f41a99267277e4d6a2ffc34b06ba087c4b186ad00fe588c29a853d0a8e150c46680251f563d7c2ec81c12832207436289990bfe3ebc02385008bff19143678fab0bb200940e0941927aa236c40e8147001a003c1a5835914263f0c30881d7276a3ed43538fb9078e17fc3e486eb0b96178c3198fcf05620a3469745ff8bfe18047e98fbb27d23efa353cfb51f56051c006800f06960d6401d85e51f460abc2e5828b0dd6272468887c90bfe1a9c7e9873d1a65284e2fb86290832105c7dc8fbb1f7e00ecab98fa301e63e9a4ccc34b06ba087cb158c9e810b08bc133407fac4641dc7c9807f028e3f2c0128547021a14d408781c102b6266464f8b4f17f2208c04290270076116c87989dd888a329a042cfcb1fee01a4042809d0f9d01fe7e581a902b620843f8807f00763e4c81389d98222043408780f901e6436488f90550b3a039c191814480ff3f2c01285470a6a043c22d90f3088a346460885470a7a14d42a1807d00fe4f62356c96306960d7410f85470222043429a811327be00e422d86ad21e63f2c7c99027088a08145b389d902ce028c69449d9994e06d40e79093226223b630881a28d5b14d42a3811302224f7c22d896300720d2c1ae821f0c8a1b3c47689d91ebe3e8c3568faf034617d43088fc3039e502a356c1b50d59276610289d9088a3464aa48d190a7a0d4c0d1861b0f3a35943548d5893b308143678f7f1382420c0d1861d0c22438c8758417039e329423d8cac938308b40da8c9e91db1b3c01c811302224f7c01281a902ce23b410289c11efe404c4ec9083104f08b4301804704ce209c0c349d9822604449ef81d301f243124e2c4e905dd2706102810d088a175c4608d1916ce34a4474822d10f60f741f080ab200a3d9c0ea8419203d23b60d486cf0c8a00e47af8fa30d5a3ebc0ea8fc30bee502a356c22d0c06011c0c3882b11da1ab47df8f9f08c23eec07984091f4d258e1a5835d043e151c08883530a6a044c4ee89d9029a05549ef951d2c4e008c22d83d112c6270410296251f963ee47dd8faf138a0914367822d1f86288c31b8f5f082a283a4e0c3d10a6a151c22d835d021a0d4c7e3913d21de441c4e08245212208b45098077124d27063008033035207547c7912d082a012403386d3299a4eea4b1c34b06ba087c4ec962713ba0d4c4b1913d2c2e09244e05617845e3fd24b1c34b06ba087c29a8547022604444ec93df08b60534011962702aa27741a99625048a258a4ecc9dd06960d7410f835313b2585c12496230222044c4e0962d12c644f4839822d2122053c01185bb034606a4b1449639382)))) (q (q (ReplayFast.packedGroup 6 0x3f82217c05f0843178437384310c7101fe02f85e106ba0d2c01e803b0432418c7bb807f215a108421746a78dc218e2217c42f069614d437384570bfe121e3c386948843401c7bb810f0bea182c308860f217241ec854804701e640dc14784d128b60aeca40882d110a100c2308fe0851f044408780e882b71b9c31e407f835206bc83d8611239a42b202fc96300fe017c852803d20c63ddc856815b035207240d790b120f61794217952a82b70d2c1ae821f12c601fc85a8fb100be4294856803d0076401c012828f2162418c0ad882305e63ddc2158421087242a4024841700cd10e69e68170884342c4831815b103a1b141038f770a7a0d4c2fa8421082e42a4323861d0c3241ec0ee90c10f3a011c0c4872f1961108683182071eee04440878ca501e658340739036851f00f483190b51f62056c40e86c50076401c7bb800d001e0d2c1ae821f021e0a3c21090a90c2241eca4080f30576516c81b4421885e179483190b502b6207410385d9028e401c1a5853506b20a3c85484210dca17fc3c590bd056e0a4c3be8d3088430f2485a85470a7a14d42a188cd2172172c322860113910a3ea2e817181e640da02fc07f1f6242d44b1834b06ba087c2a3853507ae175c222845b051e081c83190ad0072401c7bb83d7004a043429a854300be05c41ee88750d8a10840ba85f1217a133424d8e1701462f22210c039200e3ddc088810f035203cc07c9037213e516c07481d3057613ac83d9481215105c62088419082a1084858405f9eee059c0b8805f0832105485895352151017e0b38039200e3ddc1e38025021a0f7443a8439154a33845dc805f00e21c3a21cc039200e3ddc088810d021e03cc07c9037213e516c074831f0a120512147c5350a8e0f5c22d807f1f6242d4222896306960d7410f828f00723ddc803843901f2427a21cc439200e0aa46518d288873401c1eb85350a8642f42668fe4851f14d42a383d708b601fc7d890b5088a258c012834b06ba087c8318f77007e10e414782ab0f16531c85e44399eee418c22285d7213e07140ad8ca71046078c43d83dd08221054210d3cf21510a3e222810f1822175c08680bd092e0f8443e87d302b601940d78d5120f64d8481b80cf1aba141c856407f80fe3e3c03f834b06ba087c4b1828f21de003c00680251f8e10848398039087244b420c81cf0ba63fd4ab887df05e6446c36288df27de424424394e48c8f1094a7744878bf217ec8a2910709d210942064439a1de108483984870872104420a93cf220d121e2f38353035206d40e5909121aa18440d18827294d10e6877842120e6179c81184390fc21f7c9d086c523ea450432386a7220e21cc84881d52c3e121a439c609117e3fd2353c5e70c1e446c21493e90c7e09040ea81d9212250f486a46478092011c02291072122414430781d52af6121e07c90d4887303cc033911b20a20124a2e9106884307049a9882305e610848968439220e012420a8066884307049a9882305e61064210443983824d4c41182f311ea1086ab88ff4851f3f1c012803d0076588c8398f8f20460704147911b01e64144210912d117220743628111021e03e4a2d80e921aa0aec27582dd220e5204848442181e64144086810f28ba441c07c945b21aa0aec9f8859d21220514a4083b726d220ac364884304d90a3e7c7803d20e60704012828f0fc24f54ab6912d085e446a147c41100ce012488d8421220d01fe03f828f1f0d057e034807c80ff0a3c1a5835d043e258c03f8f571ebe08140128547020a043429a810f02be0f5c1e385d7088a116c4eb8b67182216746af8f630af2154c2c9806911ce231403e84110fda1fc4a7788791f060f846b08005090e2184323845d0871057e4b1807f051e3d7c10280250d4e3dfc0a3803b08563d9c0af842b29de3e0c1e48d611ec601a44394d61809e3d8a4ccc1a903863e2c372953682bf17640aa820502b6057c0d4963103860a4c30b8f8b28c23e5a439d0971ecd17fe2f18638851f01fc14785ff1f7618549e484251f7d17fe147807f12c600947cf90051f86182c4cc85ff082a3ee47df86e510e517fe01290051f86012403387e10fbe4e849ea86c51ac217fc0ea8faf0c12525a6b0cfab0bb235822ffc0250222044c9ef80391f723e8c8fa8fbf0bfe3f3a4cccfc312c60034007834b06ba087c1a981a9036a07040e58faf1f5626640d185e71fa53586b1194191f550a3e03f8963004a0d2c1ae821f051e35846b18ff1200b012436c85cf039e105c2fd95669ac701241e48205004a01a46b1900521d600f401d9071203e051c0e0815b212f207441080050fe2027403c5005882a239a6b1c6d90b9e073c20b85fb289655c26b0c0251ac6081488186d9039e4014414884104ce08946b0803b202e3fac9f7908701e603e430b93b52082419e16e90c89ac3151c29a845b21c6111420c8d6108f63542802c5cf0a8e044429e85350a86044c9d093d502b641b49ef90e3088a10641ee4d638a8e14d430a93c90822107c212845b1ac608147f38ff1088a1b6423d8d609ac7239c8734d59a86255c2387c09d00090a3e14781c10bb2549c41182f300fe258c01293d10e1e4cd4ab88d3980923faa387c6e50a6a0d2c387878b0c1608141ae821f1a7210546b18d592245358e372860b1ac621cc87b4d638dca14d41a5878b1ab3) (q (ReplayFast.packedGroup 6 0xbcc1ef8067092e011c0228439210e410480b80e701f2419a47fce1711fe17e403f887f00be345c089811127be370432585ed029a14f41a98d3921fe0f4430a85cb274e1af439d87989a73174c32580270bda073c32386dd1a7217d436082251fd655c43f087e32742210c1ee82670882521a6e0d0e70c8e438a47fc5f900fe385c43f8027022604449ef81cf0bf6012403387df05e61b14a0d88df0cd213446e090050ba243dc7f287650eb2431487d861311fe514c84150058bf653926e0c5f900fe385c43f81cf004e535a43fc11302224f7c03f81cf00be195c7df8fb9005a37047e58647200a3eec2fd804910fd370603f86d31b8140160168647200a3eea84bcfb9194717ac6515005809217ec7ac81cf020a509c033857b0fc24e847cf845d2ac1385e03f86dd1a2e01fc2fc81cf0c42017c70b80272182425c8a2900520dd45162128ce722474ee40ee50c18bf601247ab806720de0bcc46f8629277617342e8906920f210ac22b909b896e0faa70bc07f039e3efc7d585d500563f3c03f81cf0c8e3f2c2fb8629299a385a84bc1cf0a8e14f429a854320da4b9c0218feaa00b073c97380431fdd3f963ac875f21f61bcc87b4e1780ce011470b4dc1839e37041e881110226053401180391fa73e8c0798e178ea23e9a6e0c11102263eec7e785fb00924f7c7dc802d299e4eea68bc6c90bf201fc02f86e31a2e370402f86e30d9201fc0e785470a7a14d42a18e171f9e3f4c83694df22153f4e01386c9039e17ec0248f5700ce41dc17988df29a618a4834875f0b9a11ec23a83eb096e41e27e7cfab1f763d5e02495749c2f017c371807f039e044408993df1c2e3ee47e58fbb005a534c02494ce9c2f044c08893df0d92073c70b90f3221617ec69c4e17822604449ef86c9039e17dc69c90e31ac23f9a69cc0272776237c17995711a72019a6e0c1cf0222044c7df911f21fe009c2fb94df009241bc03393df05e6439c46f93ba9a2f017c37186c900fe17e40e786210222044c68b8fbf223e17dca6f906f27be439c9dd88df05e655c47f74d1780be1b8c03f8657084a0d74086835308fa11d49e488f50c3a0914aa48b79197237146e08dc303ba059c0b18d8d1a2e0dbcb0445f980fe0d7429e83531f0e17e47c98e1707a210947b18249277e08bc6e5878f28ae3e6a70bc07f0bf23e4c7af8f831ac23d8a6b1c05511e1358603484612961354626880e8936f013ca5945f980be192c7af85f91efe00cc2e98f8700fe0d741a585350dba191c3718f830bf635449dd88db11b24e849ea86c507be0f74658849708823dbc0a685ed0d261a3c3c38d610c260304379872526fa26da6b0c5fb0a7a0d4c3cc86bd0d86185c1128f7300aa061a6a8c53d06a606a40db81cd1ee63dec30b948f0f321af2658c1c32ad917e67c38f5f00fe017c1ae81110696044c9ef82191ede17540e1956d29be4f547c988db0c9632c436486290bf217ec2fe875f0eca3e6c7c18f731f2e3dec2749452996317ac22b86929947115ca484bb99772185c309909a9773453430d90928cd3012420044398222043401c80ba885f192ca194171879e0f442194117a14a03c62f58cb080ff01fc858811701e23ddc0e481d1037a418c84f907b0072401c087866902e103c603f90b1022e10bc856805f06ba0d2c29a80f108223ddc20c8417214a42a401e803b08ae086480383eb096e10e42db87870d2d1d46088810f09d603a2078c07f2162045c5dc842f004a42b47bb80f100ce1d943a8909e9773174c2ea90a5007a418a3a8c7e127aa4e84012875921822ee43a890a5194600e480391f5217a1bcc15487249947009408690631aa200fa3a8c025007a00ec831900702ba0a0c149875121792ee69ea93a1004a125c1ef90a5007a418c651815c92c705b410c40f18222043c0248047008a42a483d903709d603c417482dd21821d7484f442f822e0094856807f2162017c08785cd0b5a17ac2f685e9214a418c85e89631eee00fc20c8bb9092e0f7c43e87e70fa6552c84f8067008e01142174bb9a1623ddc20c9063021a2ee44118d51aafa05725dcc2f300ce012402290a9279a40da4b1d06303923dda08bd0ad0222044c4b180230b66044c08890ad12c6008c1e890a900fe42c402f8ce1214a104c7bb80490ba63ec401985350a86045c24b83df10fa1f9c03381a903a207244bf909f20c655bc266497f835207440e4909f2aaa418a08bd0ad00fe42c402f8ce1214a044c088896300463ddc7d88d51217a045c0d481d1037a427c83d948f1771045e1e890a9082617ec1e890a9215a3ddc0248033021a043c2ce89a7200e126c8fa894112fe2bc443a887d022e15e42c9941b0fce2314200957126c658824d3c111021a02ea4b1c05f19c2429403f90b11f620d741a5814d0432258c20c8f7692c742c40a69063029e41ec0d8810d03ba269c4cb8963124135468588f771aa21d9484f4d518222043ca3690070eb24304a51817099c317ac2158cb188ae0fba651c4b9096e401c14990bc97731d5c860407f80fe23d402f842121592a962ff878693af17844e4c6e70c71258e03b846f135523d60888113293101fe03f90ac919b1b9ca7f407f80fe017c0d488738dce54da387c5b70d2d10be81b936120f501fe856807f214a3ec4217860b0c22183c85c907b21523ddc02a84152a7e) (ReplayFast.packedGroup 6 0x1b9c2f0841114522a941e8860f1b1b008c0b1863c94530a3c03f834b06ba059c10c805f0dce10449f9954906a60924089811127be17841ac90050e4e18f4307860d11ea0bb40b683c311fa072c65b8cb305f232d247ed0c9082a4312393c05f0dce0d2c1ae816704324014147807f27e655241a98249029a0444089816311ea008c47f8a290786167450387bd143d10e6013802d1f71059e147835d06a6092480088fd051e017c23786e700fe10e4393954902cd1c9e0d4864088730d2c1a98fd282cf017c393843911fa0a3c237847327a2059c3738d8d202e385c210803f11e9405e1a583530785385e373853d021e4da4210851527621834b084d8d80be178403f811102262a945078a0b1972008c0ed86431c2d059e088810d0226053480b8aa5141e2de465c802302ce00e46c680a32035405e373834b06a60f0c802c1d92a6d400647e810d021e11cc0a24fd38c22068c0eb83c291fb017c373834b0a6a1a5447e87869b8341dc8358601284d2776033804921fd23f602f86e70bc21a4c2db89dd00be1b9c2f086930b6e18ec6e0842708620a3c1a9853d00be1b9c9df81130222178434985c10b86008c2db85bf0e4e14d42a18fd30e9651dc47e84fb05c2076c01c81672c1e1c927e9c28f06a6370421384310822017c37381130222178434985c10b86008c393843900fe0d2c086810f08f2385c1e181449c2f150c29e84f9004a0444086810f03ae0764aa4814501d20edc8b580670fc6210c1318fbf040241dc7ed953f20bd370602f86e70bc21a4c2db86389a3b010c45f882d05e64f4455280668e4f1b9c2f084570d2616dc393443980fe0a3c02f8f5f1efe3e4c37385e106ba0d4c29a854308721d447b98245045a37040ec961f2aae3e5c7b384cd093634746ef825d197d37062f086e70ea23dcc6a8c22d11c33dec1a5835307861b541dd8dba8ea3184447044399f261b9c3a8843893bb06a431d47518dce3dbc10087511ef60d2c1a983c30daa27723a8c1d72a6e3e1a21ccf6f04023e4c1ae83531ee6091411686d51a410a3e02f86e3051e1d4421c4aa5a1fe105487348ff869614d455248278056009c7d547518bc25244305846f0c7116a60e093528873017c1478ca3010a01fc7e18f8b21d6009c2d4843920e24d4c41182f30ea255c47f8475188221054a77910288733e2c2d486e30bda10e43a885f50c2a185c96f908d00ce209c3ef47518c961b8c2f68691292216a43a888ff1aa2010c7f84d518bda5244220864b0dc616a465190eb0a7a0d4c03387e10fbe4e84a0d83dd0b3e176c89a91170c8e440c33484d10d7a1b043cc818d27a534e601c95f891ff4234237804729de019c88187df0c12209e36288bf1fe11d460a6834b0a6a54740ba800f0c0b58143c345a98c9606a40da81c10396423483890cf029e185c2f6951d104e003c2e5428f80be1b8c042807f06ba0d2c0fc82190bda10e43a888ff1f86445c013811302224f7c8758647220601242d485f511ea185c01c908d203e06d40798067209a1f7c147941b09a219a22d4c647220601241e380270dc6192c69c91390c0a06a40da81cb211a433c0d181a52af63fc411282bb209a01a41a7888111061fd435e808b0f1a031439c85a90f95181630280490222043c03387df28360d3c3348d51209934e632391031c2e34e46e04e17835206d40e5908d291e433a6e0c049004e019c4ec87e3044a210c1314d39821a043c1db8ca18b3a05124ecc6e32915270e30586bc91ff182c02f86e306960d7410c85ed0c760754371864b0c160d741a994168ea3021402f87511f1523860ea863a8ea33e1c30584208873044c08893df082253bc21c94151f1510e62088439082a5054881443988225054875408580be0d74088834b022610e4042875127be08646514751882253bc2fc8419082e37022fccf8308263dfa042c439082201fc02f835d069617e410c87510832105c0428fbf1f723eec22b95291fa502160e7834b06b221fc0429077223e43cc10085eb08ae54a41f59027096e452415b89d9013f0a4c6504085839e1b4c470809f20de02147f748e18da641a40428fe6813f1b4c0e7834b06b217ac670845700760fac25b82b7013e40047eb8085840255b43568084813f0d741a98249039e1884086809f04023f6c11788e100ee028c6c748e1a2462d4204fc6d3004e073c47087ef27aa32c47ed8069008608bc03c89bf1386344404f87ca91c32104079808504ce3f64ab9954890ff073c2a3853d0a6a150c83690e3221643fc100956d0bd6338422b803b07d61b4c4109017096e210c887826701e61d5c112822d2082444c0d390868ea317e403f8f5f1f263dbc3698201038655b44108843010a3d8a2fcc4390822044408993df0bf23dfc2098f831f0e0f44a2b87591f3517e6089811127be053420c841721ce438c1e880230072404c20480f3207d10e603f8111022617e40e78e1727be21fc01388ff0ea210e42fd804900ce1f7c179941b11be238468bd4d3297a3f9a470d14721e51d4647f85f900fe385c43f811302224f7c68b81cf200a34e447087e70ea140161e8807f06ba14f41a9842528ae4f243ce861d048a55242ce8dcb1b8a1eb46e34d39a23e534c8734751804e55c40338fef008a1d447ec4439804e044c08893df039e043c88590e329a6174c46d88df2742))) (q (ReplayFast.packedGroup 6 0x1fe30b804300ae3dac7af8f770082001c2a3835d069614d41ac82191ede080401880fd1ece110c7bd81e328f61b942188f7f0bfe01fc7cb82b11f1e116c14684451a51110e0d48111021a075c05d8f8b092e12e42fc93991efd03f60188201028e06a40478005103a32c4aa98f8b03ae3dea017cf77000208bc7c98f871ebe0d741a5810f005e08647b782011332027e5fc8089195102762218860805f01ec7bb8001045e3e4c11295af005e3e2c15d86170086015c7b58f8707ea3d7c00b809d1efe17e413488e71f1e192c2f686bf28661e34375873d0e723e6a017c043000e0d741a5951f2a02087a000c35d06a600bc124804300f6063c7c38f5f013a3dfc0198000813b3d7c7bb8043000e0d741a5810d06b23384215947128e6087c7c78f671f2e0814a898f6f056e266404f400180863ddc7af83f51f0e01ec02b8f6b005e063c0cc835d06a609240208001033a00540038017013a11bc07e409d87ea09a47bf859d00d211fc208843111ce3e2c7c785d30c96168c40e8875196202747b784970bda269c34781791ece58148fa8f968b4717ec1e4941b0fe60014200808b01ae1b7453442699efe1b8c3728f8f1f1617e447340fd9efe010c7bb8f5f07ea3e1c03d80571ed600bc0c7835d06a609240208001079201a400385470a6a110423a845b04d2133c0af87ed000a168c0a383dd01fa3dba267c1f9142909a643a8879000a1fc40a3807d1ede07e4af040018b3a01a40208007021a00040478f67134e51c425d84971efe3e5c2ed809d10ea1fcc062808a81fb4fcc2fc8f8a805f3e1c2ce804300f6015c7b58f5f00d20104086810f028a0edc017808d0fea220c07e8f930c02307c067840281fb010c0208f5f00d202343fb884500f63ddc30b80fd29163ddc7af835d0696087c7c782051a3500be7c3859d021e04340a283b7008601ec02b8f6b07ea0f247af80691eee01041ae834b08c23e4c30b82691ece133c37180fd043e3e3c4208205137e00ba267cf5f1eee0d741a5810f2916087c7c782051a42303436c80cd01ea3e2c6898f7b08624da2134c59d000e04344d394710976125c7bf8f970066176c04e88790fe2210c07e948b1f1e0814222815e81fb1b243718269040a3e3a04ecf7f07be0f8420885f908823e2c372847e80f73e1c1fa83c91ebe01a47bb80430082001c1ae810d06a6043c7b9824300ba0524304822b018616740a283b7099e117c2308f9314521b0c5b180eb0576062c41493a101fa0fdc0178f67134e51c425d84971efe3e5c0198e58805f1fbc01787cb013a01e403d81f9040a08042208f8f1ede17b4a484cb3918a164a07ecb811bc6154c2c988c90ffa03f4017941096c714f41a984ed0f3128a636486e5285206dc7c544cf84561824267808d05761fd407588832a49285610095e11edd1816302868e93bb522c4738f8e938304440868029104e558c7d148ff8b6616d401148f58b8216cc23d846f0d25238665887c5aaee2082205cfc3040241c2042c0851f710a3e2a3853d0a6a150c7dd820120d9059e3259488810b0804834407f8bc2192c370860b11fe1a4202fd07721b2555c8134043810a01fc14781671f8644c47c5805f00861f1484681b5008e1404414882d27aa0bcc7f8840b11ea00ec01c90eb0b5241c23e2c3d10222044c0a7861d004600ec01c90eb20e207049a9882305e63fc4205c40b2ae1010e02f808502ce3e2c03f8fc3051e44c41ae811106960d4c08987c504923fc411788e100864f7c10c90710402448c64f404380fe02140b38f8b00be0d7414783530f8a09244708fc31fe244c480f90eb00864ee48464043878e01a402180270292140441491170f961024047904c91c306a40da952f21191f16212911680bf02140b3828f06ba0d4c881824900bd1c9e088810d0072558a131c1cb219d017e04281671f160a3c8988fc300fe098c0a7805f21d61054470405f80fe3f0c02f835d02220d2c08983cf0bd64f7c22b8023043200ec39387c5222d23866b08ff08f8b10ac84d4727a03e41c410081c1028e01241e48027069604341ac9135056e177414995271a522d8c04e881d00e60012131c28f010a059c89886011f16012403f8fc3004e0d74088834b022642340da822d030e20b41798067082a43ac9ef821920e2077410089c082cf0a3c03f805f06ba0d2c1a985e10dce059c10c82631f261c9c31d81d503b23dcc1228d508e4f3e4c1ae83530c223dcc122822d1f0e4014470426386960d740b3821900be1b9c2f0828f00fe0d4c1248a2904c610c439393f30c7a55243078cb9036a2672131ca2900fe0d7414783530492044c088834b02ce08649ef843900be1b9c2a3853d0a6a150c3e285f50c22183c3069549133a098c3ce81b51a3a33246628cbd0d3e4f623e2ca2900fe0d7414783530492044c088834b02ce08649ef8439029a017c37385e1021a14d42a18d8d04c6068caa487c5004605b401c84c7133a06d40238b511966019c65f87df01561b14813954f1fad26767d79093210e35847ee47c5aa92267450a81b52126421c2308fdc84c70a3c514807f06ba0d4c124811302220d2c0b3821927be10e40a681f900be1b9c0d4816303aa277401195490fc6288c507884308f2098c3e28a1e9b1b0534088811307a2109c6c64a29822604441a5835d02ce08649ef814d00be) (q (ReplayFast.packedGroup 6 0x1c1f880c7099e07842d187270d4e42e4852907b1fc242c47d884192a7d1a9e1f886a711863fdc7f88fdd29363f9a461c6050fbe0bcc36288df136e230caa79130936f423484994d321051c9e20f897e8d4f031c208897f0d4e106481f872701e6404a353c6a720991afe7f884191fcd1a9e39380f3203d181603395711381133e26790b11f62010c7f0805b20f601041f880c70c0a54fc35390b88c0b104420c897f2149133e0218007018e17b40bb817906a60d7402d824300b20fc429e8359021e1a9caa48bfb099e33144db89dd198e19dc30284050c32330417a879d196a1afc66449dd87e21ee466181430f7632da302c015002e031c1a585350c0926de3468473198e1ee4661497f88ae4f5a353c35300860d7402d8243018e168e32586150dc61b021f8c0c704c706a41f8800112fe17b4021800704c605e415385a300ae1a9c0e7901f01e64132353c3f10002168c02180570d4d25fe4bf90b10392418a4bfc1cf038241c2353c3f1206e42c40e490630bda010c003897f01e6401a131c26303a2073c84f426384c642c21f8c3f10352178437394ac87e30fc40d480010086015c02c950100ca1a9c0218041119a06d47d88fe1046601a4a6190a8919b267483d43f180020fc481b81b520661844210904687e306a42f089b70086001c0bc8001069614f41a9853506b2150c466860f0c22140c17a83f1055228a419687870286277428a4a298a6a150c4db81a90002233430883f12aae1784021800702f20aa4264835906a60bd429e860f0a060d2c087878713ba56f45528c6293bb16dc2f0862b08de1a3a1f8c9dd07e241ea4eec1b50372427a466c1a9119926de4b981a90c2223324ccc35d06a60924a704973ac6241ec83181af1eed23fe23089b69107066c17a45f98222044c47f43fd8d861e64069c6130d81031e06380d3225a10c488d40d39f1e031c0699107084a446a069ca290bf6034c87785d3018e10447e38ff52ae20bcc46f86290dba42d2110c049005a019ca1387e10fbe117c22e93a12836556c33440d3818e10ac88d40c79fea034c84880c7133243bc021800706ba0d2c1a9835907fa414402c8f8f220e105c896911b28f651cc81191410bf241cc11082b7052642d4121822b2c4634422fcd47b06ba0d2c2fc821f2a2517e61ae834b06b2076410f82b328a90ff64cc90ef0086001c7c780f3204617e488d40d3818e2664877804300b6015c8838f8f20a2105c896911b28f6220a063c99921de010c020800706ba0d2c08789dd1f1e29a402d80571fea441c82883c9216a087c7e380272ae201a43f087df28360ff40c980d312e630fc06387ca87fb3294a89962281a70f240208193031e034c3e585a729762822069c0d301aa367c04483fc94d33fd48488f8f13ba010c534905100b2441c30490b51f8e356445f4a69a1223e3c4ee8043008242d47e3822b004e55c403485a50fbd27767c78a2913ba44b2514c1cf21692776021800703520d741a590b5043e0704a8f90729333010c85a8a2900ae3e3c82889dd039e07040e5912d20e6266486a49dd808628a47c7802d216a3fd402d910713ba010403387e10fbe4f54a0d94bd227a29a42cf85fb225a1b949f990732c465062534c0431452016c8838ff513ba3e3c016804100ce1f7ca0d94bd227a0bcc46f83d70a8e14d488d859d14d2116c23f4a698d921b949dd912c945342d44ee8043008242447c7802d036a29a4514910694d342d48488f8f036a00b44ee8043008201647fa90510456019c3ef85a500d23f1a514c6092c5d285627288be93bb3e3c20c8415005a44b4883911b13ba41cc2ef8043002e001c4d3909120e606bc02c90511fea010485a822b1f8e01a4a9385a510392776021805920a2179c07b90d503b254d24e4c8d1283126fe20a83fe934f0444089814f00b6008a40fc5df006e207ca0c4999aaae220e07990228b4b05243f986c5030e061404585a501a60012420c58502591fd62e781bd0c511fb63d58d088e7314f4375c353277d1afe06b873720b51a9e85c81b5212517fe8588417215117e6088810d28dd168e2d1907b039e42322d1c1b5037a42c2267c34b06ba087c34183530086016c121853d0dc655249df8cc7199211f43d18cc2890f3f3c7e1444390862d3a1f8c1cb20fd00060008f6284d308b4a64850081fb178403fc60b0d4d01ee36e826680033d7c7bb8043000e0d741a980011f06016c7b98243045603f41348f8b036e4fbc415884300f63e3c267807f04cd09a60008f8301fa09a42f095351f0d09a607e8f77008600047c1805b1ee608ac1a9835d04863d7c003834b043e3e3ca8f82052c62327a07ecf77008600047c1805b1ee608ac1a9835d04863d7c1a580fd04d2087c7c7820507e21b6c69043f18a7a0d4c23e86e5277e347c3d48d2284d303f42f080011f06183c21389c881fb06a402180011f063ddc02d8f7304560d4c1ae82431ebe0104003834b021a14d40878f8b03ba07842fe93ef1056210c03d8f8f0bda01fca148267076e07e40a2817b08e611f4154848680ff1b243698f930c2a522a03dc2050db2099a017d3d708ae087a000c02f00f63ddc000822f1f26185c1128f8707ea0f247af80690086001c1ae834b06b201fc0e981d51f1603f42f98ce108560fc4a39821f09720acc0bd40fd87ea3dfc13485f913b9) (ReplayFast.packedGroup 6 0x27c3738113082a421c02385011056210c41487ef0c0610442f0853d022e167404784411fd60edc0218fbb02be01a432086390a2a09ac02e828f1222183407281d90d3e444c3ce88fd057e36ba089c35d06a609148718fe708c21b546ed4105a21610548798ce1223d03f6063807b0c1e017c20889d6811f04340878ca080bf022c04280c700f60fc41ae811106a6044c373809f00be0f444d384270486168caa48a0b1b8e008c020805906a60d7412195491412283403387e10fbe1b143f986d50a8e14f429a85431f96424c9ec929120a9017e29e805f0a6a151c2a180c700f6021407890e31f76022c04f83f10086010403387e127aa16a483687df0d8a1b9c2f0808f22161a9c3a8908680bf01ec02f8027005210e47d1947b1f7d027e078843880bf031c03d805f011f182c32586e106ba0d4ca0b95010c161b84325809f0085017e07e804907e2019c3ef86c50fc2010c1e4808b00f6151c29e85350a86041402b82210b3e169c3008fcb27b2415499a80690f96023c07b805e8443509c1108431223d088623084311fdd03f6063807b01fa01241f880670fbe1b1404585e10dce5704082c3f5119a55249a6408b80f6022c21890ac8117031c03d808501e24294016808b2152041402483f100ce1f7ca0d80fd217252f47f041178dce167423f40f1885a03c2082c411082a045a045d0ad00f6183c21080c6810b001c021407d8c12241a03dc40b010a01f48818feb21520fc47dd80c7020a55c43ef86c527de421c3f188430bda010c003807b1f763fac063910b01160416208841912fe438a045c0c707e255c417988df29a6438c67090fe80fb031c042840b0086010400383f100fa105c2fd822100ae04140138067284e1f843ef87e305e64e84a0d884311be0d647f08fef01163fdc6708d168117015c7ec869b01150d660218057018e17b400383f108c2022c81b905500f7192c30b86e30d8208940c7817703f201ea045c04102fa031c2f68015002e0d2c29a834f17720d641fe911f21ce44a432586e308ae022a1fec007002e031c67090f30c963f94a19435982fa2ee42fd80c70bda001c00b83f106b2150c2e993bb07ba1b24220876507fa074c0bc82a907fe1bf4217914c87ff005400b834b0a6a2664325808a87fb1b7484f41058bf6105c1f880c7020a3d647cf83fd0fc21f7c9d0941b07fe100422e845f1f7e338421c95611f710ff67d3860501ee3ed2110c043000e031c1108439004e33847df4221808601742fd841700820fc408780670fbe1b14a0d840109a208841fe8fdc8443105c2fd804300820fc403387df2836100426886c506a60d74121805d021e088483d83fda9020aec075422187e2105c063853d06a64fbc4ce864b0dc60ff20a3c44101ab174c1ee407d8086010400383f1018e42c47e18ff1004e1afc03387df0d8a01f48268057211a182445f407d818e42c47f88fc30086001c35f8d612262021420580c300ba185c03e822513b101f606380070d7e358489886170c9601042f68015002e01f40fc81770dc6027e0c786c080fb031c3258069004e0fc41a5853500ce1f843ef87e30fde506c421807d069e099c22091390d92022e060868e810b102c021804107e2031c1ae8353021e50d4413809f00ce1f843ef93d52836121c1e48085044a090c0cc824900ae063c04590b120e23f0c7f8904d028e4cd410080690f96167c5fc80d50801022e1e4804300820fc441380670fbe1fcca0d94350bf610041108fdb1f5640c4034808b01aa035c4cf80048443010c02083f100ce1f7ca0d85fb08020f243f987e1028e08847f08fb1206e01a43e580d5011508862ea83f10bf6031c08292e71eb23e7c1109096890f440c854828f117241aa042c043010a07740cb804107e2209c063840b013e019c3ef941b090e17fc40f8f57099e4b9c3698fca8bff27640634487808607740cb805700820fc441380c70816027c03387df28361f849ea8015216241c47e18ff1209a4d4c99a8d61069e43ac2ee9131227222f489a409fa86a010c00385ff0d7e10448818fbb0832438c651887e810b209ca1a840b0086001c1f880c7021e021426784870d7e0a3c7f5809f193d1afe20b8415222e3384875448787e2102c4138085099e151c29e94350086010408685350a86019c3ef941b0d7e230c243881f20d9230e5a88c9f197211e423783711986582465d44878086010441380670fc24f5426784870d46094c45c9130890f50d40218041021e121c9738201013e3fc240fcfdb297a41da35fc827195232f46e0820104a6121a267c5ff21523f8485890b90bee1184a1340858816209ca1a804300820fc4063864b0dc6328c04285ff2162429403385d30fc24e841ee86c1088216b4a4840858816031ca1a8ca30dc60fc408684cf16a2327c6628371051e021412f8415196e32e40a1846f198632ecb048cbc899f50d40218041021e133c2438cad180e08048c78fda899f094c36e910320e243ac20a881e8817010c02d84cf03ba0d4c1ae82430082001c1f880c70b46230c205908d20be41ec7d786bf2105230e20f80f08817010c020840b217244c483b8fcb21e61afe20c92e68817209ca1a804300821a9c41682f300ce1afc1198c9f1186021420c840a918742c420c90a48d4f180c28089df030d133e1a9804306ba016c12180590082))))) (q (q (q (ReplayFast.packedGroup 6 0x122c1f193a8a26357ac3cb858b225b186c3a7512980ae091a891c199048d447e977929d040e478a88dc2af21d605da88bc5ed0d21444e0c88246a21f1de4a1740df8916141c2b283e30989036606f80d900453e8e1bb93ae9ef73e8c7bd8ecaa1f715949ee50e7a1ce43ea885d383220f15bc08695cd20da192c3cd51038ad64fec33a906ca1ff030c11047018e021f227b9c56d07023dca87dcf530f563b2a873c79f21cd43de3989586a1e72054877c7fd01fd2b065608ac5004543ae15785f10565439e3db8ecc91fb09dc47e50e383ce429286cc7a7192d43563d38d80a19f3a0c864d40d1e8503ee40a87fd01f5431648b8790a1830f6424e8527088d223690782072405083e7b5820e830717b49c641818306060444650b98b1a04ca838cfa720e142d62ac80a5094d42c62c680e3026542a61ca839d1d0d4296351883aa13f1cc424180d709b1426e7b582089fe3203c7f85097874e0f0a0e3d18b22ee071c8c950938a8214cc2635091901620cc106508d818603fa7d3c7ab1f4d421e2c7937a9fc3182c7f050838e6241fe24184278afe109a83dd551020541ce2ac9072a0a3414495295ab2345414682881bd03924a4a83bc55906d641ce052811ca0e3419c764506f86ae0a86150821aa0db1dcc962879b0b1e184c7d5506b86360c7466c506986fe0ab409150678f4e3b3282fd58f0785416e3b9837f136e086c29a82a90f15415668287a71a113fbe1bf829d1fdd41468bc81b1231141360529378a08316ec2e086bca07f0c2c66a503790aa0b1a818d0311d0d40ce1bf87190d121e12818c7a71d05409e64b87a71925408e34186e8a03f072c0e781b525a9406e0d9918ca02f13d440a501386ea4dba803c58b2bd5401632589b6a0031cb473e4ff7864a0f0a27ac7fd0201017602e93bf0f2e13d40754ff58e52092a7f8c90d0efd3fbe10a83629fd73f947be81cd1f193f9e066916c9fcb3de485181d121653f86306879c9fb702947ed4fdd8c76507c30687969fb7569c9bc4fd990aa20127ebc17f060e462a7e9d5af2bd21e5a7e7c8a50ff53f2e98393030d964c127e3c09b056d327e1d88c9e9f87033416540b58ad202d27dfc0c305e93eee2c294089f471edc7d14d23862e0c0c66a42798b1e0ecc691409184f202441574f9b9f363a12336c7450f3919ae1c18f9e8b4319b42d0866a9f731ca434d87909f6b058410e4c9f8d761ae464f46858d0a08727d8c7c119253ebe34195cc9f574dec0604fa78f823d427d1c7c11e9d3e7e34093fa9f37341c0bf8dea9f2f07b47c9c3b10d6e09227c7c19b27153e0e3bc81f106c53dfe088827926e10b4611a833f05a13dee3d98ec89eef13b42884f738162048a7b7d5f51ed720cc4054f678a72235a7b1cb8302fe2d6a7afc05703453d6638f82b29eaf02b405880229cb3160ca044e17871e0e446114dc18c96086a6c6c86b26c63566a038f2a9aa316b4a574d2391aa015c0994d1d81a203fa68bc35706920d745b14cc182d2078a65fce7d019e312265dc27b0df932c64f589ef0b952c3e5878b130b9532a632f8d5e994b156c2af8bcc994309e40114c9f86fe4dc49c1827b0b9530360bf92069077501c1cd883a97f710d475849998e8626625fcc381021a09dc5dcc3b10eea1d0c39e8b63a706541c1b14b4f87220e346244a29871e28a2534c16103b928a61c68da8941b035c0934a0b8b6216b43a74a0990a620824efc363270607c42e549b786fe26da4eec16f043927669b283bc93af006407646f98df2172a401c803116d27060f6837f00024dd410c49bf82da08724dbc21b134f0a741b1499f8b1e0ecc3ce40b5816a048a4cec6bb0b95266639e85ca92231ae4aa3490788b230d247ec3ab06c5235e0f88654919b206c1fe48c381ae15fc095486983e60ffa41ac869106922f60aa81e2917305840f1487f83da086a413c6b10d6a172a3fac5fd0fe9207e1b896088fe7153425042138bde084a3e3c57326ed1dc602489be8edf15fcb1046f186de564a324c04d292d09d63b886488297052c13a410b8ede1bc2035c10b00d51d4608587c68d7f0dc4261435986ea0d62353c055269919f62f8961e8c7b00d48fa460586e6573a2ffc4ed27cd17560db93ee8b4f0f44a2b434f80a60d3a078c5ef01e1168e01e95128b3f15bcafd440d80b610322a3c03d28a9133e1d886bb03224e2a261c55d0cf912d62ae937f0cf9121e9eb8218816702cc091445f831a514222ec589075a1e62109c3eb0ada084a22cc6b70f35114e7e08fbf0a9110e61cb830b019a049c40b8815107221649b64427a7fe04aa210c351068a086a205c57f019e04aa1ffc3a929890ff621a85550a550d662af811e859f1a349fd42cd87621adc3cb428f8b061e643ca838b0d36565c09642218766510a094c45308b2152208bc5e9085d044e1678339059904162c193c5025103f602384b481e300ec261409f8c96023e30a86bc81171b449dd4085a856061a02fc4570d1d000602f800080fb015403e407f80aa235a03dc0370bbe506202fc0c700f61b9c063808500be03f403d80f100fe184420885e106960d4c31e81d70786023a03fc0c700f6017c20885e100fe031c042805f01fa01ec078811301160414116809e8227421c20a8ce1210503c60788aa4813f017c07e835d06a60914063807b010a03c4045810507e2) (ReplayFast.packedGroup 6 0x468e97091bd036e46428cfd1a3233a104c8cf56378a7e14c4264563587061e2a04ac095017558be0a6962eac6715bc3c54feb837a41f27f2cfeb1fc902d61c080b4ac63019408048fd821e23f2966c68323993fae7f581cb039e434a80fd01f2599180e1168602941328243335629ac524cb420a9336ac5f054410d562dac5246dcb15c413237158a620b84192655589e2a7854d1d4158962f68696ac47195c0005621a7ae0fac3e685ef05694b860da81cf25c1180e3019428ac3f15442a68ebcac37029407f5617873636ba837c37f20dd58461c196050f15583e95192cb035e468280fd01f2c1e06dc0e6918aac1f407c8c981b323614a5e94b9191035645fa94bc1c1036a4a5ab04c71d07dd269e0a689a6abf70fbc00685caabf3230c544559184ee0eb41754cb7873632daa7ec5b50b861a5a387c5ad0e1d12ce9eb84b289970a9c26554758aa2154c2a78bd08967131c15684c4895312cc25449df86fe277a96ac807023d269e0a781da92030dfcac848118bd60faa151c8110255071e15189a683631dd413b94fc835b06b44809475036207240e34901835a07440dd81c6835b240496a81ad038a071a96ad2d5035e46c2480c901256157d6afa95f9036207248c855f9a2fe06f494b55f5a57e46f40d792e0ab9f0d5c1a482b6a59b573c96392cd03a24622ae7d5cf234606ec8cd55cf837a06e497655c987e60ada265d3d70552132aadec5510a9e3aa2adad363281132869c18ca106c54b96117822b25c956ae11993068b7316e42d6871ea3cb479410392a285930e541644f59a1d63d62ac9d273234203cc921558f8ae613524ebc01113ad561e2e285bb0e9d55f6a4288c284630e6c0848230aaf717142d98724a2070ecc881509180ee198484886beaaef0e4c1c88c96898701dc33084c2a7bb041c05593dd26e955d609f8b92aae7230c719554b819e0e6caa555718736102a04bc10f012e04caab7c59f2b925732ab6c5e90d25559e0328c64aac7015c27d556182ae0974916541f8a6a507c1f8555ba99648faaa9c567280a1e1aaa8c0ff0ff21fec42a880705960ccc839554f819e552e879840aa8a31c34a285543900a21241b780a30de20a642a586ff0f0d08c69b1885510ba049c11882c6a9870d8c1698242a2db033c8b64fab821a3eaa65fd141197d51b6a3694c29f5715bc7d554df872e537aa8ec6c128014e362f0938ca92f17c4390544da89a525c71d544d8e125472994d44d2421025e04b836284fb006413e9328a2170ecc08687750712442a172c2e10651025e1728096aa7f0c5418d8e088df34dec37c8548a207043c3ba93832205025e04b86fb05014d861cb9360aa73159c9d14285820e04245a34209820e0a141048120816715a41c280b2aa6f048ca97d4e7043154ae2be848307fa3ac2a2ac0a328a954a668281571af95496ab495d90a8e463ea65918eaa3b1c1c7165517aad257643c240fb81f604aaa89c27128a1541e1b38298aa0307f414a4227844e0b1aa11c619284553fe45684d6a9cb029c9bc54e19f761cbca6fc81510b23f0aa6bc397073e3a1aa66c1e706da1fa27e1c27105fa3f0aa34c5b928d153262929408a98f212c14c54c585fa0a628a4c8310fd20a241054ca999523c4c6bf86611e9d32a68a4865d195145268a48d7ca9871bdc4ce54bb870e0d8aa59c165043952c610c864b295f17b4347545186de51449ba54a78cee1a244cc549987661dd4087938329324e8aa51d4850de1526e17e82caa93319dc83654978e1a3ce2a47c62103b952261b781071092214442e87d90a3e1bc2a43c0a306de041c9b682950a3e4fbaa3bd3930de151ce3788395101b09c4406536d86de028c9b686f0a8e3026c14a546f8f4a3252800c72f200151b62e28021050151763d58e08a8af0f642535455814e2f7a167c387059d51460559352a8971a043c153df87924f7aa21c38d07263a1aa1ac0cf01fd50c63d58e3ca85f201c08c542b8f8238e2a13c78d20e11fae37f87eaa8431bcc3a5541f8cae579aa0bc5670f0d50562b38f36a8230df43c3466d875a19b2385c3a106460f0a382c7050e1616aaa05c70d053142c630785ca9ed71eac5f847eb8cae1e0a143c3ab2161082614582870fd60822142c36d0509130eae88f6b09854ffe32b85672bcd4fbe4268846a7d338e43d38e3ca7bf0154a1086a69f730e7c2c283a3031a0c8c9ef8819122e0f0c1a3834905da3ee412253df86460e7c2c2812b01864f7c1ff53e7a80e359a9efc35708bd43be8778808a7bb2014404885d109a576a142c80510162174419833f050a0822400c80110a107ee0fd834284770e441de423784760cec11b53b987ca463a9dac5e30c7616e439053a98bce087214bc84b052d4e66b0d83bca6eb0dbc2ac80ab0239230e1cb88c2a6df00f4a8b536d9012213414a536981a2378a9b0c0d70afe0b2cada812aa6b7079442e5353a7260a627f8c55f06ea3fc41ac534d8072503a99ac72f0e623d1a973cfbb25bf521435f499d8d722672948c6170d79499e3d58e86a41f001c05d52078f4e2c4a8fad40f2235478e2c2839f025547361c1871b0ace1e2a420c39f1081463e2b2845b0a7e13328a6c30b0636393a691cd231c9e0c1c66c51498cca3c428a3c38d077945164778816a28303440668c8aa27b16fc2db874ea2731ff440a51358a0e)) (q (ReplayFast.packedGroup 6 0x1d2c26882bb1b5518be0d48067082259cc07c953320524462201c04708c2598203eca0f06aa0d6c03e862d0c1a18bc1768403069a0d543ba83c30fca39843d38e5c8fcb1dcc18284e59d321ecc74d4403829a179c85884032a66139425b875b0ec24542272c75b2255100e3ad968c80fb05342f390b10806283c45d87790eee59ec2e5807d21ca00b4272968b0fca288e3ad91148fcb1ddc3ba969889cb06a43bb877509ca1d24276910089cb4224023911509ca524a03ec7e5082a4d743ad81a906be0d543ba90c3213a50f431b9687048a453c116807d145a1a7c511543d8ee61dd4b44535d8fca10540d487770eea1d243a584d109da0aec8458daba6ba23a23f2c1a90eee1dd484286090eb643f43a4874b09a213b415d968b290251ac3344403ad06283c45d814d1f1a179c8588f85080659ec3f244039eea182402a8f7903520d7c1aa877506b618b4306860b05da3e741228f95287a0afc116882d1b5659b46d7888509a21a7c20147e5a1623e147ba87770eea1d6c7ce87e52d165a6627687488fcb182402a81a90eee1dd43a487e50e9542c63bc877707a242c2b4bc7790a8a0d8429d853321fa4394b4ac3d128455a4e3b19124ad2303e480e568f804e00a47d254e38be61ddc3b994e2ad0b183c0f045b98ee61d5cb3e90dd096e16e2507ca0f218e59ecb4190d30c1a18bc8709533219a12dc3aa90dc941f07847be96852196105484081a906be0d543ba814d0bce428c507862d0c5e182c12290db045a01f46e5869f1b8d283e851908103521de41af877706aa1dd42e5968f048a436c116807d145a283c34f863714455a3e3b987752d0e18dcb44caaf0f3e2acab43c77520815a163bc8777029a0f44b4190d30bce42c2b41c62103c1538e25b871ea2d71de43ba808ea0bb440487491210c2a59ea825c3d10ef21ddc3ba814d0b9617c481a96850ea613a43bb853b0eea15043a584fca06b03dc8275029897240822d0c77d0b41297e88c84171f1122ee1ad835505d606a41af853b0ee61dd42a081e12d12297c2fa862d0c5e182c30782450a0622ec870909d218641748a782bd045a2aa66d6879f1b5d22ee8b5835f06aa09141ad82eb20965a0c8148aa91176538c81a48bb8eea0afc45d8e611cba59b43509056ad070d7c1aa82450eea42ac844910d057e08b4b36502986be0d541228775205240d484a82c109a659b474086a11cfd40a63ba943d057e20b4442902920ae59b41169038acdb369c3968daea0530afc3ba84d32cda3a0473f80f50d3e40a4a3d9120a0970d7c1aa824506b60bac8519081207a432c86d82c509a65a0a554caa90eb63df420a90c695530d341aa83c306b60bacb4390ca94bf05341ad835505d607842f396890ef21ddcb3d85cb03c2412c29d854107a2140c1ad835505d610c45548a7314be5a367ce9115082a43f252fc77514be0afc162903c94e73dd484484152109297e539872d14bd412e1ad835505d6433484583d10a761504281904b0eea0af45398a5f0e5a44aa554c53b0a820f44281835b06aa0bac3ba8a5b15522acc39b90e1213a0af482e568b9f12440420a90e8ad131ddc3ba860d0e955a1e1af8355048a42ac8449043221a0af411683bb1b395a163b19150ad0708b46d356818eca1d64870567f89d645bab3ec75d219959ee3bc8777029a0f3c2f985ca91c71de43ba88e32102431c2fe94d32776436c364808e91c70f443bc85450eee0d8429d8533029a238ca1185cb0c2a59ec3ae90fcacf7534cb3cc75d229d59de89f94d321e1238e2f685f111c617f43b1909891c7238c3b19142aceb1d94863407d845a01f2b39d10521da10547c645d18ba6174487c48d191a201eab38c2032831477e10191de8d5b1ab4136566f8bde4d9ab36c05309a6100a042c5fd010959ae1c8836704e20ef4118886aa18b16141ce94070d5220648625669814a43bc83950e38112438a64fc775193d599e066940905fa43cab32c02d0bae0f7ab31c37f26e23e0c360482b8c92057c3f8882aacc301a4119808ca873009ca1c565f808e50e60da806691d31824a1c48c1888a00cc47488c0acbb519c121509182ae4242b2dc3f7237154a6a948e38acb3055c188929cacaf105495b56558a7e14c426256539ade199478241c583960714953520f8026483a82fc37920bd593e1d3964eaca304fc05d564f86ee0f0ab26d3330efa4cbab25d1bf0efa470ab24c661195d591e08d9645913e164ab21c37d0f094de62a6857328fe4de29b3c5610a0a4d9aa68d61d0d1e1de4a685641a0265214095563f8de25214205563d86fa3e7ab1dc3b10f2d585630782b8aa8f19d4aa352f98112565a852c08921494bd697c8419082e4bd2ac2c1a1033e16b4ac255ab82e605d400385ad03494ba6afa89a8a20f0e24883509f8afe427a506c397141924460fa8910994b154465252e586de58522d2c35d0002195c1a5821e8097012c2d248678732219a25ac37109694b5696a8812a43b4a5cb07520dab6a2312904d2e524124874116920ca5cb4b94ad592caa5a302d40a2411f86e2047a8d5c6bf1a69406e80d92d1036a46aa80dc1cb20354b268ce92c903724ba2b1cc5770af215cc64853b78722102a1dac3b506c54c7630e85caa5ff4edc27c51ada356104c8d652f9a5f2105497f5319a632105498e562bac524b868db962b2379) (q (ReplayFast.packedGroup 6 0x58ca234183809e05ac01e90ab03aa44140e990cb0b7206a43b994d30c8e44340b086e30305191e3bb87730ec6525c888416b829a00f431785f103a607540b590b321461d8c85f416b829a00f4317816902d617c430e85b90ea613a40e981d503521f8c323803d03aa074c274814d0c5e17c43a9861d02d605a43f1903521a5191e02d87e7207a0114a1e94d321b6191c86647e78ec603dc82c47e38a6615049e684c50fce1f8c86947e7ad2643323f1d4472d2116e63a9804f007a074c0ea814d21ca431c876862f0be216e23a9c04f007a074c0ea814d0be659ec317861b219644143ae91148c5f1de43bb83d1263916e63b190f889d3013c01e81d303aa1de43bb814d1f1a3df47c283d10c3a1f8c2e5409f8ef21dcc34784411ec200cc06a404f8c5e00f40ea84e91f1a17ec7bc81a90b723e042e994e9029a1ddc3bc87e7007a13a40ea8f8d0c5e1d4c7b6804f105a172c010805701da3d940c694bd013e3e52416c6171f2a52f47b2404f8bf61344200804f1ec91d4e3f3862f007a07542748f8d0bf63de40e98f7d0ef21ddc1a683550eea0534029834f280610047ce84d10c361d4c2e583c3031a0eec04f8aa3140e1aa47ca47e7807a07542748f8d03a63df43f1c5f10ec63e622dcc03d03aa13a47c681d31efa59ec30d875d1f3910ae01e81d3069a0d6c21585b88c5f00f40ea84e91f1a074c1a6835b0822104c7c08f890b7318bca9944e987ea00f40e981d5069a0d6c27485b9082259cca9991190c5f12dc25c82b31fd116e601e81d509d201241fa85b9110e1f9c31780271f8916e6274803d03aa16e43bc8777079e17cca19882c8b7300f40ea84e92166074c869804907ea06a4876802d0c5e1f7c3f1941b108616e4416d133297a3fca317c03d03aa074c31790d28b731de43ba86170d8e51f435e44e9807a13a4b3d861b0b721d8c3ae912b29c645422dcc03d09d259ec30d81d30b724382274c4170bf6012401e81d3035213a48519565218d13a63af803d09d2449407b90590eba4544393c4ed00f913a601e84e9055a03e407b901d1ffe17fc3ae902e89d31ddc3b9949680fb1ddc3ba861b0e9100f603e88bf007a3fe43af909888a7422c7fc9099083e1d5c84e441f8eee1dd402f409f8ef21dd4363403d80fa00f445f8ff90ebe3e6202fc61909d21d2201ec07d1ff222fc02f803d082e01f404f8fed105a0bcc02394390ba2107c3ab8fd0883f22fc02f86c511b206a401e84170bfa18a4364804700fa3fb4478882d05e650e420f8fd50c263f3220fc7790eea1af43f2914e813f22fc03e8ff928d622fc02f882d05e61b1446c803d082e221447484d1008e50e44bf85450a7614cc2a0809f1fd2114a04fd67b07ea22fc03e81d90eea0c840b08dab0e9a1d5c30f8ca3048100f602f86c511b222fc03e81a9007a107c85785fd0eea43a420c93bb29a625fc36491212202027c88e45d58ba61064a46441f8eee1dcc50a87270baa2aa420f90aa8e4f1c9c8804aa98baa104420f897f221117561af834d0a661504a9984c9043e2aa201ec8bf00fa07640a68ff90baa0f3c01e85f32cf63fa46708325270a4d74a498a2d0c2644443ab9114a9271b641af83550eea09143749493045a533e6f887ab1b754d763bc854506c214ec29991432212508c3ab82408bab01f47fc805f105a0bcc41493a1008e22fc2ea8411084a42aca1c8fbc8bab17442ea8419291a125c82ec59d0a2d17563af90f880bf011c45f807d0352017c2088419082e17547fc935d02d2533c85390e50a024172a67d3d7079e011c07e82250eea05349c28501292611d436154938ef215141b0853b0a66452c886942329031d5c8a753858ef215141b0853b0a6642ac85f94230eae430a9aed35d1fd2429a9aec5011fd2439482eca2d21e93fa62a38a0f807a0d7c1a68a0e8bab42bc280905c80bf01f43bb8773142a01f445f805f1fda4e1446f82f326ba01f445f805f1fda17547f453858ba206a402385010bfa062415d80fd044a18a436494930eae4e1401680fd04b2597c3f093a1290252329c2c7770eea43f49c290f4a9271dd4361914aa9031dcc3ba870d0e0e1e9c76983251c8551ae3af90bea87b00b4a674ff98eee1dcc50a405f917e01f402f8fed8eee1dcc3af8a15217d36ae1548fd0942b0aa4a4b405f8352011c28088bf0baa59ec7fc86151fda59ec0d488bf0bfa1754023850100be236446f82f328723fe4309941b031223a43988fd480bf06a402385012cf600f445f807d03b225fc02f8613227e3384890405f92fe011c28085f30ef21dcc50a875904821b8c02f4a15acf6187c393913e92ff1b643fa48bf80fa07648598f8d211e25fc50a967b0bea36ac41688bf1fe536ae0238daa942b50f44bf807d03b23e348478047216606a43bc835f06aa1dd4876802d04863fcc36385f5142950f64bf807d03b23e340d49028a6bb00b4b2f5029a11e011c85991330a0220b46d5c2f328723f12554c2a70a8d25fe03e81d9211e42cc1af8355082225fcb399119145a0914899822d211e0d543b9877506b610242d3904f05ea44ec1628aa8945b1de41af83550eea185412186c692ff104403e81d91f1a423c85981a92cf654cc9eb85f50882446425c897f1f8a5a3c897820510563fca507cce1043d22ee1af834d0e4e087a03ec07d03c11f963bb87750e92) (ReplayFast.packedGroup 6 0xd6029875f0069056e39185b880ff1c8c1e185b880fb4e742c9405382be056c89d85d121a644640298727209e03dc7c64053a1a6017c8478f8d03721f94309913300fe3fca01ac5d102b61ddc3b98035223244dc2f8871f21a6017c01e834d06aa42cc7f287f10786142c3f140358ba200d42e99674806b17440af805f0ed2014c46d88d92742506c01a90dd1eba43e47cc85fb005a523407b86690ee20f74241857b086a155445840358ba200f4a738035218e405407c8f80806b00f4a7385f100be1ddc3b9871f092e0f7c2ea80351ed1014e02991250be212da029c5fb0ba2017c01e87730eea176c02986290f661e9c6874053807a539c2f885fb0ba2057c02f87770ee606ec87090c7202200d438f849707be21d4a0d81cd0bfe01f481e84d100a610020e6d081037a3df20ddc1d10376073483e803d29ce3e747b485ff01ea3db22edc76521b917460af815b00be3fe42ed913722a217ec2e88763213217f446c86a50fca18a430986d122951a960db90be8bfb1d8c84c80550bf61ddc3ba941b080213443a486132296358c85f45db82be056c2ed875f2275176e7fc815b00be1d7c2ed85fd2041176e87685db0ec6423c02a860902920f2429987730eea150404d849b0c7a133443a86c528361d74474943b0c261344899874d0576062c35486a50e023d023b1c7770eea186c16f874a8ebb1ddc3ba87490e96134416f88e9211d17f60ad805f007a191c15385ad06560b7c3af8f8d211e1f940da90b282bf057c0ad8ff90bf9057e0af815b007a1d743b187e708ee1fc685990d3069a0d543b9877507860eec2dcc5b919bd1f9e0ad875d0ec642cc869805f007a0d341aa83c30fc70eec66b476382b63f922dcccd90f4633720afc5b902b61d6489990b302b643b40af912f0ef21dd43b19291211d1d8e36d815b007a1dcc3ba87631a1a1e7c6854763836a3e320afc05f0ef21dcc2f6868f222e3f1422081f900661d8c1ee88790fe2057c7f947638bb644dc7fc875b21a516e62dc875d8eba3fe43b14647807255522dcc15b0c8e16b402f87790ee61dd43c787e3226e16e4897868f21661b542378ef28b731e3c36685b88fc71e3c7fc90d3069a0d543ba90b307861b541dd8ed08c8f056c01e87790eee1dd40a686470b961d747fc878f1fca26f23b1c7292d011d760ad85fc8c8f056c2f885fd8eb21d5489b45b98ee61dd43be8f5482b7179c0ad847b086200f425b863b0c1a44ac3aa9124896f00f43bb877329ce16e20adc03d0bce17f41aa835f0492017c0ad8fb31f9a3e8411784611b85056e01e85e70bfa0d541af8249096e017c3bc85450eee0d3429d85330a8205340ad821f2a3e003c00385cb11da17d432390bb27b243d4473913e82b7009c01e85e70bfa0d541af824900be1de42a2853b0a661dcc2a086e70ea6056c88b93f3088217d40fc8647217642549ec81b51055191e323907d1fc601a411988fe8c8f35847ef81b5045a32e225bc5e7096e1d4c373846f1ef2179c02f803d06be0d543b987750bfa4fcc7ca8f75048a08b46e58dc70f42372225bcf91007a12dc32084311f1116e6849871e896f3e042eb805f0dca3de47ca88c11ec1017e01e841100be12dc2f385b927ae51e4b4686470eaa3e647fc875b1ef91d4e3bc87730dce1a3a323c4110b724f5c3a984b700be00f42f394792d1a1054323875521f1191e20885b927ae1d4c25b805f007a179c2fe94792d1a0d341aa8ff90786191a3a9c4110b724f5c02f84b7007a179ca3c968d0ef21ddc3b98775029a17f4886878f0ea618442e5946102b62cc4888877d22111d4e20885b927ae017c25b803d0bce51e4b468f850bfa44343c78a73221a0d7c1aa8775048a42ac0da949c8c8f1dd420a90f5214e431c3c783bb0396337a2fec60b244116e625b803d0822190401e85450a6616e42d186e708b516e61af834d2b3512de25b805f2ce644140c18a5e896f017c208803d06be0d3425b968b005e168a25bc4b7082e104c0c18f80896f017c7c2841921ca060e01e8a0f0b4505ae0a493de80bf05ac215805f030643b202fc16b0822017ca9987590a760f440a685330ef215141b085f3284644ac25b875f22a1017e3bb877521d216ac02f90fc8b571d743ab90c71ff243e2274c7572295060e01e88bb0b4505ae0b58419029a13a43178f750eee1de41e885cb0c2a14ec299854506c2508c7ce8f89007a0d541ad84091eda0bd41628f951eea0d7c1aa82451ef206dc0c1404d8da606dc026826889d305ac20c8411083f17c42f685d3078e5484020805900b63db47ba8f891f223e647b285fd145a3e54322823309d2107c7ce44e982921bb416285ab105e062a0b5c42b02d63e32215c14d0bce42c20b5c411007a0d7c1aa9119083e44ec204904f02d652dc84782c5145a44cc8598245036a060e1168cb482d7107c1aa835b28ce0bd2027d4b7138a103201ec03d02d61044a33816b009e00f40ea8f85220a1064880842b21c905ae027803d03a607540b590cb220a060c0b48646830716e401e81d5009e05ac88285d321561d4c0c184e922121de42a287770a663ef422d88c1040a111488689db286513a601e804f02d6075488281d3219622e43234183807a0754027816b220a074c86584e90b7200b43bc87730306236c9d085d501aa03dc24b844101f2410c34b90191172)))) (q (q (ReplayFast.packedGroup 6 0x5c00782d7236e46e41ee86e70dca18fc8df91a1238206a4300864500fe46bc1dd802f22fe546c8c8822d00aa50a2017c5d7006e080c504802e80ff19141e791b70bae0f448dc85b3078a075c0ec919122fe01fc10188e50ccd0bae17582f316320f443db879f15222c7c56e84012cb62c0a200c35b0b16500437283dc85e710442dd85b305e618fc1ee43df86f24eba179c3df079e0d6c2d985c507aa46dc1ee86e70dca1004390964b05e61f0c3d484c5153a2cc4203c52d280110063da87c30f522a7459883f3864a593a1efc47506b50f761e883cf25c10d862e085bb0b6617145878ac50cba2c621adc3cf07a210442dd85b32c5a18e48de42f395f60f6456542eb879e0f44b4582d7054f0f4c1ea82a685af0f441e78aa51f0d0a9e2cd85970a9109960f683790435074613b837f2b8506ee1cd81b98272261a0c5c809114e127a0c1c7750b124dea0afd01b2591056e2d985c50e420f4498d87612679051e369826881fb0b5ca7540f18c96193c12440d58b5a16dc3494085a8aa333203fc8eb0d8a18040a48055045a1f24280818b0d5606a439a9479238901e68de917f0386468202fd2f5233d014e0788122809f177410087c52a4d011626395b1099100f601e8d050c46339201ec6250c4e3baa01ad3a32b9a158c0a240338ac65042017c203037e5062001c02f007a000c9b7803505524334b3d875b0eca44ac3069118805f00d401e80030be614cc2a0802f0c8e1324a99846f07e500be01a90cd000659ec019861b0c2600bc216805f1fca01148148f8c808b00d4b494033800600bc216803500664462017c03d00060d342d1835f005d00d60c18002806759f48954025822a0512001c025000600d402f87790eee14cc3b98541029a00cc8729105078e175c2f380452aae3fe480c84cd222218f424d8875009e10042e5404f8bea182c3068611221a445484486450dda05243e440458bce00d401e90cb220210c4a3c8a22806710ac0128033226643b400185d700be42cc4608fc480671de43ba8615011611ec35e4025800600d402f803d0ef20d341aa87730eea173c012803321ca43d48b586150d923e0404586c7214e11dc11281cf02b6013c1e18045210900ce012803300a63e5404584251f11014e01a8f84806700d401980531ff21d7c8884053806a1d948654033804a000c2e7805f007a00cc7fc805322961b5c3b98079212a06f43fa88db22424e84212815f2cc901e6a5b82df2901013e0de804e80a71de43ba86150d8e1af411286c9008a014c0e78fea80a7017c229804f808e0212019c0250066109404584250c42017c01e835506b6436c0e88053279a013c175905719a60b0482540538c3259e2019c0250c423f9401e8779069a0d543b987752242185435e808b08ee01fa012c0030b9e188402f803d0c8a17dc01280331fda429c7bc90a31fca0f1c02980f7207242bc3ba842509d633ac4d284f719c6234c39990c280a717dc36585cf00be236c31487f503a24204a338425219900ce01a90aa804b00942fb80030d96173c02f80331f02073c31488d90d8a014c842861d00b64f2421290e880a708b407e4045807a14ec2a0861d296e016c9cf82df27924e9c21284fc8067000c2e7805f118200cc7b0805f0b9e230432b81cf29a6236c9d0805f007a0d7c1a6821f0cfa3f4431e8fa5054e532a019c00300be173c46080251ec23edc07b8fa908123f02012c0030b9e00d402f90e511823ef2001c03500a643948848f851f7a00cc0a391052156017c3bc8775039e000ca69910d0dc606e401284412112035443b965e804b1b8c94840038ba63ef4019805f11b6237c9d087ef05e600941ef806703f2125c001804500f2410c08a80a5269a40620a3d0ab0bda017c3a986e71f0a051c844846f27e5051e3bc8775036a011cb2f87df0d8a14044e1910c80a7017c3bc8777029a0f44215805321da44bc2f68fc50c5e172c8598033211e17d430a9133045a3e3404fc1b5008e54f4b2f405387a21de43bb814d00a618542e585ed0116109488e408ba8ce28b2029c14d0116027c31785ed00a5027e04f907d037a3de204fc1b7039e3dd2045c1bb013e051c85b808b272200920a3c7790ee6051c89f911708ea12da0a3c05f29a6236c9d08025028e00b47c84147804a174c02f803d07be051c0bb81730b5a17c48a1863d204a44741538425279a435c20f80f720a5051e02f803d069a14cc01c911d204a048c21280a516a9009602f803d2bc212dc0128146837700d40a690f10bda16acb4b409f87a2017c3bc854506c214ec299814d013e022cb3b94d30bda18bca1188e3229e3fe4274408b80be42ec2fb808a813f0f443bc854506c214ec299814d013e42dc2f694230eb2430a04fc8d90d8a0f443bc854506c214ec299814d013e44fc2f6862f284642548a7840720ae1024890409f91b64e842e9805f007a1b4c0dd8ce7084a44742f681b9013e110401683dc83770f441af8777069a05340dd86190a1506ee36988dd108607e401e835f06aa1dcc3ba85b9048a06ec84e822d1992331c3d282648b730f441af8777069a053430e850bab8e087a0ddc35f06aa0914215803d03761dd4a4f44b78ef21dccb1244018efa2bea0e6c7790c161dd435e41bba11e1d7c3b290991ff242020dcc7790ee652ba0afc70719d1014e7c881cf216d) (q (ReplayFast.packedGroup 6 0x6ec15a83c108562c7c09c89870eea291c02f85b30042005c00784c1064650344d98179160603a40678ffb244e488c0d58157244a27bc0f680fc898306ec56e8a470272299c02f8987085b160cb33442b88561e7c58c442b8f1a1db41d181bb148e0dbc08a810700be16ec01085c50ee60df421589b30e160f0c53382810e960bdc15a827107321cbc816836326b6550a215c37d0376291c08a805f0b66008400781a902f2481cb1e8ac5085627bc0ab807701724742215c68310fd0ad6010800f017106ee1bb82b513660c949d7842b163e0ad44d9832506ee045402f8021002e003c50f81bb0e16299c09c898701ce161406696411632225c05d830b245110ae15a83f313650ad615a81150042003c05d842b063e04e42dd81a9002e0694533805f0042261c07380cd244a489c0da916488570c740d4805f0042005c2158a670272261c07380cd245110ae02f900d079e492480883770b66003c2e28277074210b49a08f59055e446c10a84eb23a649342228ac4856b0ad444b8b18856b017c809880526c60ddc09c879f130e2c7c84b8add063e160ca048a6680bf0ad44a580a3148e10ac4d984c100bd10ae2ea8a9101360ad44a5842b014615b452344c18982189c55545ab81360a7229dc5830212120c46693b680bf026c02f89b3056a252c21580a3148e15b429d8a908adb151458c8377064a0f0c1d3879f163d14ee4a580a30baa291a1e8c56d02450d8609f8a90856b026c0bbc29d0b55057e3e08b0e80bf06a42dd85b307a20f3c02f802f0b9e2aaa02fc09b0b8216ec2d985c500be0194555847b161e05dc4a5842b0146291c2a2815e82ef05dc14ec56f0712048a0bbc5c50b6616ec2e08b0f02bf1ecc58c405f82be0c740d491b106c2145c02f894b016a0ad202fc1a902be0c748d8836115563e2c7c685bb0b660f4400b800f079e028c52385d515220c7c53381a5232605fc50f83a300be06ac8c0829d26e205da1b0c09b08de11ec1b0853b129610ac0518545148d14ee04d82b50702139e2b7812286c317042d9868f06c2471a15ac13f065d057e18e81a90b7616cc01080170c7e057c15a8a470146029c4a58af10a0e2c0c09f8135065e261c074916c856b057c2d981a90b7618fc04d82b5129604fc54884e70f6e2c642a284530b161442273c5b3035216ec31f815f056a252c09f85d8856b17545488377013610ac2a28b190a0e16ec2e283cf07aa1e7c58f82b5074e1334216852d0e9e1e6215ac377160616ec84b8139063e139c53393d3197e1cc48ba415f8b7616cc0d4863f01e6057c29d82b50bae252c21585d50a0e2a442e885db863e54322ebc5b30b8a175c288871f08a604fc2c585d9896e2a422ebc71b0b572c6409f85aa8a7703cc2d981a90b7618fc18e8021002e003c2e28a4702f21c940518507129604fc09a832f01d2497c0e0927082bf026c1e783d502be291c05180a712962bc42b484cc82bf026c0af82b5085a2a442ea894b024615bc29d45d5813610ac2a2853a856b0e0c1bb85b882bf06a404d85b3001e057c1bf94f302ee0ad20afc0f30b7616cc0d4863f02be0cb42e885070856174e09f894a8ba316ec0d48017034a299c01085c5160603b43a7873124f206d4937415f8b7606a400b81a514ce03cc2d9863f063a026c01085c5079e0acc0af85d10a0e2c0c076874f0e6249fa2e8c0f3002e2bc4215849b129649f409a93b28b9f10cc23d863a89cf008400b80e901ce141c2738af10856029c4a58a4708a60c7c2dccb190b571edc54844c18b8216ec2d985c50c4a13022d1d1ad082e106498a4545879e0f5438d85418ace133229dc7b7163114ce13882ff0e624d82285c72f061205fc96c44eb87a60f3c346939689d3159c26344c188f62c3a25bc7ab163d114e3b9810d0ade4dea216c277063e0aca215c0a515e110960528aba883f199440f4409814a591a1adc2a715220d6c200c7bf152d0d6e017847b14ed0a9e1ad8477054d0f763d587b716610eee2ae963e86b70d6c2dd85b308f218e21adc3d1079e10cc153c02f054e050c53b42f3802e010a153c02f002e010c2cd82a703061dcc55987a5155d0bae1758ac90cca27ca175c65d0cbe276a146c58709f50a2e1d1942482b71764b38407b840601ea03fc7f71089012610091f0805f0f3c1e8807f2c5210442d985bb0c7e0f3c1e8807f2c522a94b458017001e06a41ad86c90dca0f74017840103b2546c17983bb02b6105402492db26621824116942882b71b241e892dd2676011c301402f879e0f4403f962906b60f7437386c9035200ac0ad81d705e60eec017828d082a177c1459338851b0f3c1e8807f2c52056c0eb82f3005e0d6c1ee83bb00561b9c36481a9265e1764145c2030d5a05720adc07f00560f3c1e8962906b60f7437286e70352056c20a804925b64cbc175933082b70f441e7932b25ba4ce499d804704062344280402f85060f3c1e8807f2c520d6c1ee86e50dce1b2417b83bb051a0a2c204841502b64ce499d877b0c8a00ba204c5b30b8a0f3c9999251265e1c9426087210406579c9d1838713a5100603f83d1079e595c95c43dd80fe0f441e783c5a5ee105497e435b8b660f3c1e8807f2c5216ecac042f380fe0f441e7931b082a4c5a175c5d90406272428042d78b16152203fc2eb0ef60f441e7835b0d925a2c20885bb0b66) (ReplayFast.packedGroup 6 0x18a42c988c7100e1af41e786bf0e010f3e3df89f285d71dd42c485990b8216cc34883d3079e4dec22d80c705d62c944fb866115950f5639a90410eea05c43ae83d50ace588caf3475d85e615842e2801c8ea7050c00e42f38e6a41043ba82f326f51cd68208589003a14b400787350b8216cc34995e70b891cd6820858902e2162c23785148e67162c28a45c58f6a1efc592400f8e6600743df800e8503158c0c1402188020072007d0410e6617042dd86c103da0ec400e87750b7616cc0108017001e171417987b5164a090c1c38363043254641ff937d05011cce2ce8170895716243ba8017008612aa2a0c003043512ae2cc937a87ab0f4c1e783d5095612a42a044c386e2130a393c37d07851c063df89508d7b1efc56441718b8216ec35e802f054e00742dd85b30f861c0454b846f074e04e409f87b5037205c43148951164a18ec304837d1fee2932380c2a70ddb1efc00e46ad8cc2207a200c7c3080100be153801d005e1efc55646ab81f248aa352c5530c111a361b796688c07154c2a689408bef41cc052907a8b930fdc23144118822145c017435b870e0ad434195392af5068e1c393a282ef1f0c3ba8591002e11d423d8177027e06e40d185c90af20d6c02185f7005e145c28a85670b164dea1adc5c90af2068c23a8177027e06e423d859106b6162c28a802f0bef1a3449a435b8b9204940d1847502ee04fc0dc95f106b517260d1847502ee04fc0dc81390c52247c3048968834705dc09c81a30bee05dc09c862908ea04fc0dc81bb02ee17640d181390c5204fca0485c9125d068e2dd81770bb218bc35b801706ee425c19281a30dc61b9423d8591112e590c28b82a90c0505de23d8667150615d40bb897114ee00bc2c88515281a164c9068a588d1b182451a45fd9472272c35f892a8b9316442a987b50b9229ba1adc6290b2623144639363100e17dc1ad94090736501c52e840b281a2b621adc92725ca27fa0bbc17706b616442fe92c48cd31f5c46585928bfb3ddc1104177821e17f40bb46678a9e11d453e46478376501a322c349212d17f62b385fc8c7b15442a78aca8c5f0e9ca0087970b16561a314c5750af225f230ec0a72ccd18262c9889f25c9180e01792e88c03159426645ff873658fa2fec7b5153917ee06896688bef1ed44c945f5860e055c2eec27126d9176618f964e8ba3028c07f45c988560072260c4350112119a229d407086a4be2215c579281206ee9b18cb28373154c2a7893882ef1dd4843405f8d02573200ec1b902ee252c0078021003a005c0dd842b08ea2b041e783d5056a27bc03b847b1556017c2b388970172133202fc05f0042003c1e78af101760f648ea42b5870e1a0c3c241b982ee252c0dc8a9100be0dac0078021003a005c0dd842b08ea2b042ae811d1012229c37f8453056a159c578847b28ae2aaa229c94b03720c6c54842b582ee252c0dc8a91056a017c1b5800f0042007400b81bb085611d4560855d023a201c43685c10b7616cc2e283bd08a6287c1288cb1096f0e1cace445382ee252c0dc8a91096e05dc4a581b915220ad402f836b001e008400e8017037611d4560855d023a20149b195f108b2162c4c3840b16050ad62e881ba82ef05dc15a842b0376003c2cf8021017e12ec260436182ae096c94e42b586c206ec215889715e2003c010801d002e11d456084530b921eac58f91070b16261c581851101d2033c82482b48baf4dd42ead5a7094116e60328102885710ac2dc45a38b464c648d845d3a76e033c87945d1871e0e4c1c88a1f163e11644c344eb83ce117e044883a885706e42e942b58b162b7429d8b0283770ad44a58b13027e06ea15acb13037206ee3e08a90837317142d985bb0b82117c58781b905ee10ac50f81bb148e0dbc08a805f056a13ac2e8832314ce09c41ca8299109221543d390f7163e2c0c2c5951c8ba317142d985bb0b822c3c02f89b30c76095c312924488bf06ec08a8021001e02e422f44c1805e11ec555445f88be06e421581bb148e1744533827109811746523805f0b7616cc00b800f064626cc0bc81a309d61744923923d035648d22e8c5b30b8a1c8439285cf8ace15b634195e6898306e417b81bb148e0dbc02f84c109d60a62260c84d121221443ec81bb148e017c27584c120261bc458c854b2bcd130622f81bb148e0dbc32b86831632157c3bf445f83720bdc2158a1f0376291c1b78115020e017c2d98021001e27bc0bd81e708be0c8c05c8a6704e20e5426084eb05322124428885d0fb2147c8048201024113ae1e783d50dfe1c243868b190a822bc2260d00327de0a5222fc5b3001e05ec4f78a1f148e017c01089b302ae093c05c922c837306e458c837d0376117c26086830f0a579c2b3957a898306e458c837d0856287c0dd8a47022a017c2e085bb0b66008400785c5161e0f0c56e86c107421a8c05c8a6705fa493a22fc1b916320df42158a1f13de117c2e285b30b761704587825307862b741d290e3130d117e2158a1f03ce06e458c837d0376291c1b781072c7a425c1e18ac5163e0e2c1d086bf0eda203453341b995ba10ac50f805f202620149b19407037110ae2158b1f15ba0e8c0dd8a47022a017c0108017001e04e44c3858309820f0c1a3837d1632404c402936301725024533940d160603a4067845f24520c444d944c1822a))) (q (ReplayFast.packedGroup 6 0x26c247ac79f137106ce0a8801502a606cc1be804306c506ce0d989090b6a053c0a885c702a605341b183c3021e04344b9814311ea0c8c1928721123e1df44748a4f14da263c2bc96670146254a48fc01f021a003405c814d217a40ac83c820311b123d647a89b89217242c527870d15f1242e38487071479242600081b3270523c691e9247036e49621bdd2b325de08048f441b386ee23c448483c106f60ddc0a7814d03660c4c2d981cba33606bc96341b3829e053448585b30366072c8bb490b803e003405c814f02ae06ac0e088d922cd242652781430f6a290a478c14f029a23c447fc9b9028623d63da89b091e30f040ed48ed82a2054c1bc962f2c460d8a475ca490e122c82474ca430e122c52473c3a506fa4e0a472c0a312791cde39b88be91c715842e185bd0b6a171c24584c708e611e400748e1814a029c49448dfabf2295246ec10d0ee60e249c148db938e1c244fa48d9938e028c49148d38f561f0c4dd89b111a31624af848cd8af216142c18f2e91971eac4fc48c18f861ed454c48bf84e2526a45dc66f11764efc296853927460d2432a48bb868a0d449d185310ca922c637593ec913f1d043f7488785f2544a442c18d27c521fe124842f048521e6877901290ef035c17f8731072e4daa3ddc7bb100921160fa954690770504741813f105f1f0c728482d8aaa4302415c7b90f31209e3a0873b0a89203644b8e788fef1a6c2a0418383da060a3fac1ed2756060e1219381030608623f8c31b2cd11fbe2c587948fcf0e443f2d0f3025517562ea811c8fc70e0c3c347bba6c6501a2ebc5890ac61e643dc93be842f4be4a0341898ab202ac2eb4047819e41fa015c02b035e011c4e48188842b085410b83628f5f1eec3d087af19b91eee68787bb19bd0b0666d8d0d0f4a342a15ec2c1057a4b3a15fd279057e49923e4ca0b29591ee630993a30c9603023c4c64b0c2a1512111c58704450a8e2bc82a30b251dc62f7878a801f003cafd4769801e277a3b2c00f2c211d8e0078ca08ebb003caa94753801e3d5a39ac00f294d036600780d88e67003c4ce4727801e327a380c00f16c51bb60078d168dd7003c4cc46bd801e2ee2356c00f17f110be007842e822f003c08b4691801e571a338c00f104d199e00796128c7b003cb034629801e19c2301c00f2c0917f600793ac8bb7003cad645cb801e50fa2e0c00f286516ee00794048b33003c3c440c1801e03022a2c00f0b95008e007802289574f44003953088b734446958089181d1096212845b1a521974697445b8cca197c70e44259c3e34c43308e3e813f000c04f90651f66081c85b441fa99a21b2208c95f12ca093c4b0409f8006027c2089074813f080c1008fc8804f009c04f4411840a3eb2203c1ab03823dd2200c00320fa41940d78f7887bb122c28284c48237029408d435b86ea01dc48542a786ae0d2415741c383860804470420d82ae0832140c3150636332a0c1c00f0bda10ba017c00b28b100763d487c31d55003e007841f003a00bc140400f801e0f741ad82a70b321654375818286b700bc1ad801c87bb107c2ed43d58b121e521e7c8970a210d6e140840085e70eb49df402f88b604e40178143003a26342bc84ab05e600bc0a1801d0b7604fc0d289510c122932179c02f028600742a9813f12a107162c7940083730e840e24177874e1c9a0b8d515078500be0a1801d02e200bc0a1801d027e1a0cb1e95e703720d6c2b381a5082204e423d89750856296a017c13f028600741db802f02ee11d41ea83cf080e164c463880707ba1e8c1794407880e050c00e802f02ee0f3c1db847507aa1b2409f8593118e201c21289d50c12272c44b8410884b0dc435f811d0136109405185450bf9101e0a1801d005e05dc09f85c0805f050c00e840702e20df42b384ab2746180c47a802e8c070df40a1800f2746500447a8732880f04fc0a1801d0e02101c0a18517005d101e0a1801d027e18a4208863d0c06003c23788f50cce27cc3dc89f706fa101c9d146678286007422d8ae1159215d4204463d93c62a9c57b894108de2aec3568ad28c5f0dc4839440980ee1022314c1430bb712ac00e41c5863e55120dfc1bf254e4acc0e59182837f06fc8d981c125dd06fe0e281bf234917161cf840a8b831ea44ae417182e21712255c7bf095516ee007862e8a830e9c3cb44ab8f522caa22dc1430dd90f3e2bb83ce87bb257456786bf13f9005e1af8540801f005c0078752802f003c00e845b07ba2a8c3cf801715390f7625583dd002f003c00e82a70b2a166400b877300864dea2d9d295253a06d48bd44ab801e007422dc4ab054d107e2ce82a687ab06e409f8666850305dc14043d393b24eda1e7c57515d106961bb85da801f003c0bb81a505031f0c3d48aa2834b003c0bb85c10b761b1c140800f0dc6579c2b3837d2c861b949d783cf0b2216ec00b957b063e0aa40d2841108f626a428b95f4879f0c94abd4281801e05dc37182810b8216ec363813f272a0bcc3d18ae9159e257420f89fc85e718f45658b3112ae27dc2bb82ebac8a1afa140c475001d05c60bb87a90f6a2cc2010d3d30f31003e1e7800f208205c401082eb0ac60a041a593a280430bcc01043cf801e17042d986910cae41041e7801d00020a021e7c40105e70bcc0a1801d0b8a0f540a1801d001e04fc30181390ad6) (q (ReplayFast.packedGroup 6 0x41dc5798f9f156d11764338289134e003c4e7814512620dc44b682f702a2237c194845d07fe280a22ec9311462028c37f887711d20d4c22e48df85ee0c8438d8a55055e2a121a9c5b5001a007c2e3872501720d4a22ec7291512237c396845d153d23a60a7814d11cb523c3b3487791f24d8ca038a7e90cf0a2437f89a705ee003c0a78153029a04ec4338931151a21dc19083ab14624b9405188090ffa1f5407f80c305ea56ec0ee4867821e0a244d3800f10ce0e941d9858f054a1e6419482e10265219e09d82bd8f860a4e3d58b1a8513269c17b82bd0526239409a88e90e96003400f814d0276219c4f58a43128e02e450d80a3020e0e3c12881e7245a402492383bd051223ea474c29311ca04d415e89a705ee0c8409d886713d6251c50d836904a204bc436880720ee2bb444b82be91cb1f0c15e48e38ad6512a470c391071a25aa149c2bd134e0bdc14989610f861edc3d587c11306263c4ca89890282158c46c944b11a2246c4bb8965071e12d246dc6b70489236612f825112ca23444c445958dc207721a9c50511c50a4e1498141057a167c15f4293857a269c17b800f028a0a4c190835308471edc3e0889708fa2c821a9c00d003e054c0a680bb056e0d941c183bf0f6e29b457c82af819a59a2149c293134e0bdc15e82af0ba6007c00680b9001e0ca421183530f5650344fc4353857a05343d5940d06a6491c91a820123ad108e157801f001a02e40a7814d147e2bac38692570f820774289863716090a4e15e874b003e003405c800f028a0e444d382f7002a05349b380e908d6108c4948943276e033c3d587c126c60a4c4ac894d10d61654af883bd04a22492235c8d90ba62792211d3670ac211ac051842288d728fc9db87b70f82204c5278a49100e512c35f8a3688474d9c1c8814f029a174c0ee8423100e21b41de87ab0f8209445868b0511a22862211d3670ac216f42da86bf20262af4584846b289618e215ec9a705ee003c0068015003e05344e788db12da0af4546814112620dc42118321146202e405188e126ce2a2407480cf244e488c07f8201285e1fea470c93101462a14386859d24ad108e1b8896d05ee005400f8a550652039c06684232cd22a12211ca55019a16f40a78015029a1584470809b11be0f742c385050846567a46fca551512237c89c8d1c91c329542de85c702a6053415b936707061d3c54488df15321cc4409855f24f2498c4038201023d0af62c882bd0289236e17b814f02a6053409d8135151a24c443b8321075628c497280a310121ff43ea80ff0f6a030c54c81dd05ea188439487670e1a1efc3d48a8515262a7c2b3879b0dc21e0a43bc10f06521ea454f83a507062302433c14f02a20ebc121474b86ce0da44e34293a4564a2c14992608a171ef452744118f6e1f0459043bf8f6e254a1d2c77507664e0a15fc7c30f6e2c5215ec59f11810abe47088e5147906ce3db898e825f0ef43e18a2882531eac5154033951a1ea454f400f8066003c0d983a307420e9c1d285bd002a007c2e3874b025227e44ca8a2b025e039c0a782bd064a0efc4dd412f849e26ec19289a68253171c0d983a7074216f43a58033001e0e8c1d2838b029e005400f8129064a039c15784110b0a0afc4cd872f019a49bc115822d025d0afe0a7814d0e5e033493181ab24dd0abe157872f057d0efe0bf80cd24c90afe0a792cf24f205fc0668964855f257c39780cd24f104a62e381b3074e0e842de874b0066003c1d2834502a605341578129077d0af628582bd057e49c215ec2c5057a4b1a285d2f3057a49e21dfc14f002a1cbc97982bd276249e2094c14d03660d140078153055e0ac42e383a7074216f43a580330746053c4d383bf0252142c4cb43bf829e05344cd872f06124b640d592b48253003400f824f11ea1c6cb28403383660e841d3812914e1003e0d983bf03660e9443383a312ca003c4b383a112d6007c00a83a7132a039c43b82fd0b7a171c09f874b00661cbc9094877874a0e844b582fd074e053c1df92c70b7a49c497882c528424bca433c86703660e9c5288877074e0e8c5158a51074229c417e80cd003e00541d280e7077e04fc01991fc90ef0e9c1d08a7105fa033400f8015074a039c1df927090cf06cc1d088670253050c0944867803e0e8400a83a501ce171c1d385bd0e961cbc066830b077e49fa094c7a914c500ce00f800d0172053c0a6822b246e236494a820123c1003e00781b30dfe00cc1d3834502521e1c2b387a906a729443868afc82531bfc521870d282e2bb2007c6ff03660e8c1d083a7074a0e2c46d890b001e53f41a98b2d149e263c5368a250eda09c408494cd10ae1ea443b88e902522c221a9c3a70e12247a094c56506aa0d4c24583dd0b0e04a2007c5c7074e0e842de874b001e23ac433865f1269219e3d38b2c801f0e941d383a10746003c43384710f6a23a2433cb2d08e21ea4474400f9272250448586ff0b8616f42da85c7001e248c47483dd12562cb4527898f14da2894584836d021216140f388670d522b8a495c5c70b7a1d2c49549399216158449c494188ee24e647489238f6a248a495c92b0cca24d6120870914a21cbc517492b8e1228da0d9c14303661dd4495892f8f6a1e7c58d492b8366050c3b98775124f2cb43d48b1492471ea4596491f8f3e2942484c9bb0f46) (ReplayFast.packedGroup 6 0x6e47b8786802b0d1c3c086fc801b00541db800d0252007c0d485bd0b6a053c0a8814d0c7606b4197832d0e960e0c4b981b0802b00540a7814d003e25cc00685c3152606a40a888df027a0cbc1bf81b111c90056006801f035216f42da814f029a18ec0d6400f8d5213aa006c12911c2007c09e800d063206aa006c12911c204f40a7814d003e25cc00781a902a20cbc19683830362232c00681290ee62384007801f03520cbc1c18151002a053c0a6897300361d8c1c5832d0362225c17b813d0d92096c019814110ee223209ec14f029a007c4b9800f02521dcc0d485bd0b6a00340a880150036273c18e81ab065e0cb41c1876311fa06c416a83a905b225b4501824f20a204f4019863f0a12219c54480cf24f104f600f814f029a583a094c129001e0de400f962f0cae0fc447d88d3028604a6094813d003e06a42de85b502a2171c0a9814d05121dd40e584110e3e0cb419783ad09ce280c12789cf26be098c3b4415f828202ea094c01f029e053409481ac827b007c0a7814d20a204a600f81a90b7a16d423b81ca803f170c00f813d02520a94470815e854b072c00fc01f027a0a94094401f828616d42e388d90e42142c2738a9914620d4c0a0800d003e0efc05c80a3248d236609e815126fa04a2285c5c30a15234e49789268a1704f4094850b054b0e1c152450b827a04a42da85c703960a24208871f09ce2a640a088d306fe142c39083531262280c0a7800d003e02e4051923d045647da469c13d054a04a2460c63703b9219e54f872d15110d4e3848a30827b04f44d08353027623fa1d2c0a3247d04f61a9800f10ce0de44dc83a5027a24221a9c8c10ee60d4c4d0800f11ce23841d38143136a26ec3d689b086a7257c1c888c1131a24841b588ff11b2234c470899b132e094418d83bd096a21ac4d593631f3e238c9db838306a626b24c6c14111ff1f0c4d848c191fe26844dc84e70f7a26c22e1c151029a52d400742bd87061c92144c8c105122a620afc15f15261efc5464033857a00ca0afc7c30b8616f42da85c702bd262603b8f6f0d7d0efe1df893091bf06a42de85b5029e053431d88de8823104454987b315312306144879f153d16ce1bf81b0857f122c28284fc8397230415f8a8c8357053c0a685b30356072a2fcc4bf07d217e24c3d4b725fd1f160ad82030f89260e2ac80ab0941156e2ad84350a5525fe2b3897692fb0e24b1949778bc617843c144778c7e11dc31d49758552548a201c2330806517c35347f5870e1dcc1d481ed0b4a4f943fa4971a49603cc8d7496b87520d5c13f887e92830e944a0421580060852474c39711d1046e2ac811a86b715741ad496984a6438a4b3c6e12719088e282822287bb15841ee49658bc60b6a376c3510dd90d3641d8ba0802f0d3400b4961800641824aec0031ee12566001906492af0dc49ee495386da4522104c371041106060a4818092a31dcc7d5494d8752530a168c39505a109f6088827c9297054ca364947870a54da4a1c3b122612506087906c927b0e5ca704939861643da49ac30b1a3924b60018fee838f000c0e3492b872e3f0a494c38729311bb61af86ec908b162c9fb8845104d24962c588270f31248e3df87a91a19247e2c5891b86fa0e9c415c82b2801242e1c88cb691c30e1c47048fb82a2054c3ba83a706c523d63b994ba91db0ec41b148eb870a08620d5c14f029a16cc0d581c12315239e476800e91cb1e9c54f48e18d0658ba38fc14f02a21c7a46fc32d03592376155832891b71254aac48d98f8226d2446c7ab12b12216371824690cf043c3b988e68e971eac3e08b268e930dac2ae811c8a17142c518471f8762236a285c4e70a16290a273c47d0821108e2418188854b05440a6821885270c8444242898f561edc59641298252050414489a7001e16d42e382a50e420ca446e83ad00660a4c007812902820a9414485b50b8e1c844d3832911ba0eb43e18032854b04a40a081350512269c007832105560a941e8842314aa2a344b68a79019a11ae1cb854f0545108e094814108460afa22ec5792811108e4d38289054a04a415584e6836709441de412985121bfc4d3800f0b6a171c094872106420a940d98125028a108c4e78a9908ba18142398a7888bb295448193632812160c53f44238b6a171c38f84230e4106ce0d9896d02760e9401941b3836604ec15f43a5821e0e92094c9a7001e003400f886708ba237c1908145017204a44b0891b12ce028c3d5899511b21674921412988ba269c46f83210e9623ac433800f05121bfc17b846b0722007c00a80e9028a1d241d683a9025209441de886b26c64edca038ad48e9316f40a785c702a6053417a87290e9216249df87c1111a094447093b7102a1f5447248e1960a1adc50c488d872205341de886b10da4d8c40393b7128628fc58284b501461adc55e811914322b5434080891119237e475845d10ce0a244d388e105ee003c19482a50e36237c48d892d127a250c474c0cd2105237e007814511c200d43d587c111be2584474899491d711744338289134e0bdc007814506a60c84152871b11c200d43d587c111be25844ca891b11d3236443b48df8ee6195c000938311be11f44a648df86d623ac47488df076229c41578afc91d7273415789e091d3094443b48df94020abc50b487786d612d41de886d100e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5004547874514ca1cec3a084a30f824efc588834502a622ec3c2850b0dfe1c644438a448ea71cec3a0841d03722c5c2b3875302a61e0c09487b18d5e22ea3a9c41d03722c5c2c5888d107a2a3a0dcc41d116e128c2af876b020e10741e683cb11562c043d88a6515b615ec4308753108a2014061872903721bc452247b1883a1dac251855f11562c0408387310f6221123a9c4a30abe1dac0838752894b128c1e383cd01561292455c58b1155232e09c898491571074251855f0ed6041c1e683cb0f662c44af8813915b628744c294070b06518a04bc09725891ee608483cd07961db43dc4871870a048a413d3c308d1137e0f881ef2ab1035e06b88c327fa137a3dec50b0b761fbc1d886150d8119a62f185e112f9128e25187a90946209c20e813f0f562a3a251c827094610744658669162e2c0458e841d0ade16f454787bd107b1f0458847bd883a15bc2de8a8f0b160e241e383cd1f3e3ebc46f95f10f7a27b42cf940d15de28741b486ff14ca094424e8305115621c4097466991a6209c46587c311c220f447185690b7a237c33448e18f86209c41e87c3104e232c47088e3827e2a6a470c8d30b161f0c41383c7079a15bc2cf85bd22161bfc3348a8712de57c42a6849d140a228c9b194071501237eae6859f0cde04a446cc6b3113d234e25188d30f862a2a469c13f104d232e3da841d027e22de3db8a8e916715d431148b195be0f241e588638aea118a41ec13f1541209e20e8949116610744a4893b0aea128c4a283c7079a0f241e5886312b6162ca00883d074e1a6c3cc87b50f7e1d0439d8955129e054c1be888d0f0a24fc37f849d104e118a431c41d0f52252241ec41d1292152c2a885c312a91ef620e87bd15de155456147bd8a9a153c55c46698f861ef2311c3c9079619a423144a38946188c43180cf107a24fc45b88b1126522de3e18622907b188c431813f019e20f2431c623094622dc09f84a30c46218c45b883d8f8620f245bc863127e22c4459c7c3126522c648e87a912b6163c44687b512a922362b385c290c70f241e6857309ae22dc40d81090e3e04ac19e87530a9e15444318933126e2554b1e87bf129d21963df8b2890c704fc54d8a7b07123e7c3dec7bf1529188e20e8949083a188c09a89848f6315ec56d4623883a1c7c311473584020a52251c735083a128c4c2813512911cd639a886309461ec43de48638a9a218a3dec8b10f7a20f609a896e8f7b0edc09f888c8e6b128c39a895b083a25242a68573094624741e683c9258a1ca403ec07d2b1d1cd639a883d026a10744c287bd027e25ba41ec991083a2c5c09b87c315351d960bf81128e6b1cd42a68573078e0f342cf86ff28fe127239ac41d163a442c4c242c5814e0b12251c41d079a0f2c084871f0afe033c25188b72736206c095833d10ca15344a48623827e2a3a238c1e71079107623881430e6a1d942388143151615fc20e8aa108f229d425188b3116e222c40d840b073628144688623152921161e683c910892226354879090c71db41e683c9079615f439694da8ecb11c41e483cb02861074550813b12de2a042c18733140a5034af68a570d361d92399c39b0e6510760a1847108e629ec3b6847914ea0f1c1e683c90796050409d893312de041c2ae858510be218c4308889112a201422386bf0de2195c4e88a331f6a268c032841c9163041c084888d926604e448e4753879a0f243a942c58e1a0b12333c88d025511c609d88b10cce25e423888b10f82262a458c4731161188e1e383c90c46106a15fc587057d22c63338ab507221f0456388b10f562b32458c8d10e662842446d3fd09ad219e9c496190b81199e0a086668f130ae49e585ad000e0fba333c7890f8211f44a7855d020e219c2c483c9079604ec56f898b0722160c3998a212bd61a6c231889d100e199c378876b1496225c59147898f8211f43c4487787de0f72433c7c10f5611f459448458cce55aa415c5330699209e44d88a28f131e244a747b98b0a21823d7c3eb102217bc3c147898eba2bd23c0c6570dfe25f23b2c46327865022399c0890e651d8e38681888ebb0f1c1e6818b8ab202940c590768ea7199c45784d68e9722542264735827625ba399c3c90796160c9e2812c8e43195c4be471f8afe4edc40a939b09451bf608483cd079615fc42f88af09451be6398839701ae109a251c3cd0792033c26b42c58946146c253402b858a00aa375c1650c66078a348d0e70f86439c3da87a91da519c63788fd9117d199e1e583cd10bd135628d85190e5a1352326c385270118fe2b1878a8c7b1b9c321463b88ae2042006c3a706fa15ac00645dba7da176a314c1f300dd180e1d8938a8bfb04ec63445db933e1fbc07545d78bae028c0538bba8baf2e340528e1085831ebc16045c78bd21934019400d801a20aa2e1c00d123516f6006891e8b77003449245b5801a21122ccc00d1161151600687888a1700344134509801a1ee2273c00d0bad11de00687648823003437c43f1801a1d721dfc00d0ea50d4e006895085b30034b4a42d5801a1cd206cc00d01b10a960068732851300343754263801a1a420e5c00d0ce106ae006866682a7003431e4151801a18a20a7c00d0c05053600685fc827b00342ed4129801a16ea060c00d0b31014600680c0806700342a24023801a008a00fc0512905) (ReplayFast.packedGroup 6 0x177e10f821d0072172a015c6070bbe00aa470c6772a5a25f2469d08d044122de18d830b116d232e06993be81bb039406e8022917715e463541d3843a087c0e9942c916f0c546f948b3876619cc33f85ba91630c2c66848ab870a04341b18f8303da1b1a345c27705e919e634586790065128638384a0915300642499558817f002405f829c91331a2439243098d064e02164c3090591222e0bf82c690cb1ed43df8c9890c71ea43da8c9c908b1efc5f340fd81fa18ac0e58244907b0a2416648278026001c05f48038e520bfa3edc7bf1cfd1f463df8d768f9f1efc64647cb8f7e1ea47a547338d1219dc019471f9d8e1cbc726470585ce1bec89646fd8f523d32333c5b129f111261ec84488cab501c75742d18af215d463c423782fe08dc168869b0e521502328c65d0cbe3572315c77727c901f603e8704830301f40c0462380fa1f42002c07d000916fe03e87ce8a8b01f43e545318dfe578a295c55f0de1128e1ca88be893b0f8c28a9636888f1efc7a4441da90a4b9210ac5831e49060e9c08219030609fc10a441b819a0a8a1e6c56f0ad9089e40988150fd2216411343cb8b060f1a1e4c38709cd0f1e3518452869710d4a0380890d52565a17fd4df281103b602b80ec85ab184c3b980d32cc609dc89e41c58a12151427c41b98b160d141a593bf2c3216ea06bc58b0916159c3b9878327461c5c1a2834b0b7619449df407d83721ea403e869b0946154c06b88b315cd035e295813901ae06e403e869b0946154c459897a81af14ac1d381b90f7e01f434d844701ae16ec35786b915be107451040d7837215e403e869b0946154c06b862315ad035e0dc84a30aa61bf419e80cf037215e41e683c90ccd01f6223852b03720b5403e85bf074e07142a085bb0b321ca43df898b160e035c535407d8a560bfc2a082d50e66500429695e70cae15b43948571088e0e9c2dd963d00fa06e425189e7157e207c56b42ff894606e429587332c7a0b542a983c7079a0f243d48acd05fe590caf386ff0ace2bfc3ed871f093a408c52988a90c42053c445841b0c562ac217fc4a30372154c1e383cb0cae1a0c17f42d58e6614ac0dc85310b7e50042a0852d0b1644f4af382d50cae19d43df81b909462b1c56f881f13e116fe2df8865037116fe3d481b88a6316dc2df87330a5658f40a988bb2c86579c37f85310ace19540f881b90f521f6e25181b90aa60f1c1e68acd15fe27ec24e95a70d7d1cce3998802883b06e42ba83c9079610723dcc37d07e1111e22387b90e6706e43ed85750946154c1e683c90f521ed4597882713221ccc2c98a27118a0b34af888ad0e52162cac78b0a904f06e43da87a9165e15d425185530f361a6c31147b9888e16bc2d6852b094606e42a9837d0cf61d741f895e70dfe053c29687a90f722bfca008ad10d3622ca3dcc1b90f5214ac2518553078e0f341e483cb093a228c44d871f14a6500451d869b10c5111e401852b094606e42a983c707961ea43df8b290f72209ca0896430a5a195ca0084470d36223c44d88b0904f16bc40185ad0a560df41f881b90f7e2bd40a7871f1495200e0dc87b50f7e2c8a3edcae50f6a06e23dcc52b03722b1c3da8b2306fa15ac34393a28ebb19ecb21452b837214ac3ae87a915422a042ba87b9277e1e5c2c5872900fa2a2a3dcc75d0d362a040dc85750946154c311475d8f8606e23a5c56702521e0a295c1b90f8606e43d48aa107660ec44b78a050e662a0203ec4a30372154c1e683c900f91296207822081af06e42b983cd0792035a20ed4070112209a17fc9fb00ee1afc3a5880a8373107417f8a8f03721eac58e42ff883a06e458e876d0946041c1e683cb15b616042528ac30aba0bfc2958805103604e44c294071f761bc450e8a65148a1d4e18f8fa2894b10740dc8b1d094a2c5c3d084751621129620e963d162210740dc87a716390bfe20e81b9163a1ee446541b9883a129454784a303722bbc2ac82ff16020f1c1e6871f148a029424f88a3115a1f6c0d28a648e3f128c1e68762894b10740dc8aef0eba128a0dcc41d03722c5c2b384a50dfe1c7c3a989848fb71cc41e683c901a2136a3a9c3b30b1e10740dc8b1728222a3c25187c112521e0c9df8b1113da195c34086b71586262450e471f883a0bfc58081b9162e159c25286ff28221c7c54745c38ace1e1c3c183470d0e19d4144859928820a92252c41d03722c5c2b382ff1602128c1e683c915b615ec2528a8f0b86163c44b8985148a033c051831509ae200c07f44a5883a2b6c18d84a50ea629123c9c6b72bfd1d4e251836b083a0bfc58081b9162e1c7c05189850b1e1d4c402884910d61f043a4829916222b0c19c95f1059e0ef450e825113d91d4e2bd83cd079222b487f84d6894b10740dc8897162d11362488cba85ff0bfc2c5841d0f320ec450e841d258a261420e873315b50bfe20e874514ca1d040dc8b1709460f1c1e5875315de156441e87930a160bfc52283832066053c28489ed0f0a15ac1b88657158601dc226950f11310bfe251855906de09c438682ff01561f6c252479389461074577855914ca1e4c522883584e20bfca284793883a1abc35c8a1d1622194c325879303722c5c3ba84a3078e0f2c1c185090f0a4fec29a8ac306c641bc4f6837100ee198422488352ba120f620e875315de10742c581b9162e)) (q (ReplayFast.packedGroup 6 0xddc2bc8a170b160e9ca008799212e285434d872905ee0c944098817102a201c3eb88590d7e2874066811302fe13045ac4a178af2285c50392df281127c650789f10af2162c1d3813f28021e6434d8729142a204c40b88070fae1afc50e82ff09822e4250ac5791435284625387a9141e285450c83770af228446c39409019a162c1d38799212e205439482f7064a2164089817f0f6a32ba50ec7b51745286650c858b280227744d64a1ba80e50243da8e7494330e6c20d8a178f6a3a3250aca0f13e215e42c583a70f3227cc3948a1105fe1ed46984a118f6a34fa4f9c58b13e65002507d40d034a27c609f8a0713e228263da8e42940f1ed45fb49f18de220149b1940713e1281618387649407055c91649a7843a3ed40b689a69403154c2a594750b7a2f4a4ffc6ff2c8527f609c8c7293f704fc5e949f99b2e4b945c249f393e626b24fbcc3125ca2d0a4eec67f13b927d609f8b4c93e70de433f909729660caa4f8c7b51e6527be32e8661182d27b65ba86bf1a2527ae1a686bf1a79279e5d286bf1a81069e0d384f893cb2f74a038b4c93c70c542e849e198321afc5a649df96fa1afc68d4999983e1a7c6144993849626644c981612a591e2e01d878a92a3172c4a8493b8f8624ea248c48b0921260e38689828ab71dac2ad493186de24c231ec5e10c7906de1cc81b693b7249c7bd4309870e0c224ecc1ed07fd0a4e1d482928e6f0be4b3541b781a21cda0a3c1b7028d0d4e1c4835293ab1ec41c1866d029e14bc3c2867b02a6142c65d49c781465902336c383029e1e1a253c7c30cda129c6d98c1b0a9e271ca06842b1b3919b63e1866d2b7a129c2c889450d220e6ca06841b13a31ed4729466d93aa19b43d48eab0a9e15e44e8859293971afc6a7466da81a27541cd89cb137a391c066866d0545272e4ea84a70a9e50341cd85790546164c06688c526c6272a4eac4a713aa1ea463049d5894e1efc62e87b12a06167cae685e90a161b8c3f749d387b20b124e8c8c526c6501c75b49cf83de07c421f468ba066142a336c5532c4e237c5d440b1821a0eb43a2858b0cda1dd413b81b1016202b4b3185cb0c2e039434549cd967a1bc461649cb987a501c72449c98aea15e462a44098a9e10224e1c6bf0de2349a476d1ab173122ce37888ec894f1f0c25342a1a58a1cec3a0879b0766043c1c388b312521ccc3c2824b0ace194ca9682a11f0522ce1d987b113860ad42f885ba894f04d4253893b094e252425388b30aea56f42c988c7100e26e647f86bf0f6a3532459c4a70b221a4425395bd124e15d42c988c7100e22cc47f95bd0de224ca47fc7b5176922ce1bf88b30766270c10f816f0c1307c42dd44a7826a129c5d48e9f137215d42a985930c12231c7008807003a23fc6a288970c5e3a824dcc9bd094f129c5bb89b9138f1ea46df49b99b6a15d42a78593118e201c35f8d150c12362c47f891d8f7e36ea253c9c7123a129c3d48bb6894f0a1c2a789b90aea164c30488c7100e229435f87a91caa383c6a7830b259a1a0c15a8ebf0dfe029408d84a7088a3ed466f832d034205fc96b49c7924a24761d989c90f62503496285bb04f21d0433d874b138a24745d58e491d5a20d470149c587061c643c2491d87661ec42dd867b258a1d043a587290a9e15d42c988c5118e232442a88070ffa0884061940d123a2e641ca830b022622fc07f82cb02fe2e2c04d826f16a60e0c38c8169056d2476a0686f10d7e247469a89c71a8d2476a06891d138a029470249c9a58a1e6c3a0948b01ae27243df8eb2939350342a785750b2623243fe822101861efc5d98e511d76271e185961a938b03fc17b830b116e0c74adf8cd0938722cc10e49bd8f7e3a9a4ddc6a11d6526e63d48eb6936f0efc14e417b82f600e414e49b5877e43aa071c0e3044126ce30784f8925b24b415487849327264c36048e580661ccc47246698cd218e24d8c0cd1ce5006e3b995cd0ade006a4d6c6af132d06860d095af0c221ba24d5c7b51d1126a63df87a90f6a3d524d3c3790d060ad410f821d06a225d41e149a58f7e326a00dc01b0e6509fe13f82f4934750246d749a18f6a3c6a4cec01706f226dc1e1499b8f6a30224ccc3790d861dd41d383c304960cac0f89004932f0e9c2dd49958f5237c24c9c1f11b8126463da87bf1bdd263e3da87bf1e79092e36180d3049526369d187850ace580a4c5c2ff1c7d26163df87b51a1525ee1ca867092f3071c10c42d78eea0b5a274c48b09d125be2f093a892db539c10e495f8b1619b24adc161054e4df23c5d2992aba1e2a0d3c1a709f52556a33968511cf078447381da91ab162c46a93a52ac51a3e2d6950481e30e8c0f68379272a17b4078868e8bdb087c2f6821892a301bc011494fa812368a4a4c7b51d5125163da8c5e927f1ec428580330d661fba49dc7b51d6924de3da8dbc92671ed4706493184e2028ca62428f886a022414749278f86249a497ce0b1d762ecc41a8e50924f1efc3da8ece924b1ea43df8ed09243392c72383d91c89247e2c595f0923b0ad43d888d9029d016624584f900b2519248dc7a91e7d24260528f0691ff16341d987990f3640cc357850a91f715ac23b48f7854a16d2476d0731c612266a99821c89230e1c29784910f0e22649d148e78bce18e2472c1f1043d238e3ba81ed11d906b69eb85e50359) (q (ReplayFast.packedGroup 6 0x6644db4a4d829a048a525c389053a292435a86b107e129261d482472c1606640a64a47829a1c5c3888199148b072c1234a3d8812540a51dc7c318b928461d8858b2bd61e6439d86bb03da0e1c399821e924b1f0c49249e78f521f0c63049cb93962eda4f0c54f13ce225c3d489e12c8a1afc6a790771ae5279e2a787a913c259144d149e18f862eda204c13f0811269e46288c726c6201ca0486f10d7e34924c5c6f10d7e34c2313c807146d102609b8627131621943d489a50b16503444687bf1692269c63e8c8713f615d4204498b8a9e247c43183090f5227845088c808c4f1ed42a781370af2262c31387a90eba50343df8593241a0d32313c5790a9e247c51983090f52279c48f830916e20df42a781a50e162e5c5af951702ae164c23d88c7178a22944e980650c4e2f8c8bf91810ace21cc9d14a338f522fda4c5c5790f6a04dc2a78a3313161ea451e87bf1476164c4f5c8c5118e4d8c403940913d528ee2bc8a3a948709748484a3d826e1ea41d1837d07860bdc2bc87bf147628f434588970fe63cfc51fc0cd072e288251ec54f0af21a942c9920d1bf528eea0681a50d4a39024c5c579074626a42c595eb281a1e6435c87290a16262c51d8a1b0d7e20149b194090f7e3a2251dc377147307b42f64a358f7e3bc2519c5790a9e247c3d48a33061228d44f3c593118a231c9b188072812279a51ac309123e15e42a79645146928ce48f85791466361c50b81a50d4a390a519c5790a9e28cc2c949a79936162c446868b134d270682d8657138128de37886bf181d28d60d289a29467231c40386f1118a4d8ca048a3306123a32519c7f51463069472149a38de21afc69944a7918a231c9b1880728121bc46fe40fd83da4f6c2d285ed000603f214fc25303ce0e6c21a86a32bbd04de2538137053e162c1d3940d0f3250043a089a31b421efc3da8dd31baa1abc4ea888d06a6363c6e6883516f528be3df8b84934704dc253829f146228bc2de856f281a264c4d181391465268e2a785791346164a519c7bf184928c6517829f094e16442604a2f894e0a7c09b854f281a04e42a889ed8f6a10ac6d649a3918a231c9b18807281227b22a8c7b5184d0a7e09b85510a9e0a7a2a8c7a91bad14763df8994853f04dc2538139027e1ea45c48c290af2164c35288c51b364d8c0d289a2826f129c14f851d0a9614642a78551145e1e342c594010b7a280434d813718ea085c77e4a2f894e04fc14f854f0aa628b63d48bd294571efc70e4a278f6a31d2512c7b517a127fe3df8bd893fb1efc6b749fb8f7e30524f8c6612b1926763da8bda88731efc6c2429f894e164421c829f133a16f4a06856f098226c44fa839513e2129c2c884c10f7e27f24fac7bf179d27c62bc858b111a27963df80cd144e3c124d8c7bf1cd1267614f87a9133a26b63df8f18933b1ea414f84a713f61ea421c829f094e04e463b85790736106c484899d034a39b4066830b0fc9267671086f1100a4d8ca038efe88370df444b85cf0ace38846b2878701461bc437f9667101239b4426870b2bc633ca1e6c1a51cd90a7e2538439079a106c2de856f133a0a7c3df813916910a7e4ce841b094e10e41e687bf135a162c1d387990e8216f429a940106fa1dcc125948b0ca6590c1b1829f02ed26b62c5940d111a04e44d3cc87186e20d4625499d894e106c1e6858b28021a6c4f8839b281a1efc4d3468b8b160e9c3cc87410e7616f429a868b0e6607c44ce49a793620a8a4c9c58b074e1e643a0873b0b7a14d4a00940d111a0df439989932c852356051966688370f3425387a9083604e44d2441b879a1ea4253841b027e1d763df8bf488370e6c3ae81a508361fce3df8e8a8ebb15e435285238f7e39021e6c439094e16441e684c18b160e9ca0089ad281a16f444681770d661d742f885e30a5e2754195847b03ba145c46a43cd894e10e409c87a90982062460c89f502721afc03b880b101220cc44a884d114e0f3461d88971912029420485230a42112c3f9865713fd0f361b8837d0146269c644856727461e1c32b86ff2bee24c41e649a78e1a20d4af183cd989e1c2c605418982720f342e782b50d061bfc4d38b4d191230ec0c485210d49130625387a9098215e409c813f03762792260c39b0af2129c21c87a9144a130444b81a514565024066830b10261f9440380a50d7e35ca515c5791a82102473d4a25894e10e43d48a250981289e1858a20944b1a0c4d34a239c62288605287e4898315e426081bb280e38aa260c5790d4910e626087a9094e26842c583a7027e5004a06879902721a6c39487b517a23bf47358c75280e02241ca80cd08720c2c33888151c3e1ff442c83770202044c1e181b5064a33c2107c6bf00ee083a507c3730cca1dac35f8077100a202c7f8885d1066560a260c4a70982283c50fc13910c9286e3da87bf1b05283e25384c11352162c1d387990e5250344c583770af21ed43df8e8928120334185881507862164192811302fe342a4c5c5790f6a1efc4c58e888983129c2608a0f027e04e43da8b4b18fe1afc508c5752c89283e26084a71422162ca0089ad141e04e44ee87b5182d28663da8c4c941f04fc50789f3143628643da85751ad5286e3da8b6e94331ed43528d30942304e44314a0f8272503443149f18af2114a260c4a70f52284450789f1027e) (ReplayFast.packedGroup 6 0x2ddc3788d8a91ff272449986a511fd1da62a7899d13161da4322c6b71f2623cc322498b8a9e0b44b22854f0f6a262a4d1c7b51e5126762a786030dfa1da62b98593118a231c9b188070ed2222ca0387b5170e1a946cc488b8f6a30e43788b4a8ed315cc4ce89f70d4a102c1cd8d908dfb153c16889ad0ed2164a2e2c1e7049e082a253c69b047906262538135026e58e425387a9027e279c0c48a51026e2a442e284a70dfa383c44b8ebf0b3e1bfc2d593788dfb153c18a86fd1d7e029c4a08fcf28691bf62cf86ff2b9a19bc2a78129062a0db406782a3052e0e6c0ab8dbf0d6a295a14bc5930546231c19c8296894f129c09b81890b8a2a242b9813913c1129e2c88145026e06242e286fd0f5217142c884a7112e06942888a770e9a222c5a68be311d22e92445c54f11161afc402880926c61ff445389a31912313c05289349347033c461928d1cf61d54826488b94b635cc4748d40894f1714b1c84a68f470c54a1a44a786fa153c2c988c71192201c3fe888b1346033c2538b970e160c545af810100ca11ec5e246fd8a9e2a441be87a91af62fac64883710d7e01dc402880b10124d8c419884d08ba3a043858d03063a069471b815701464db414d833f0dfe084432b96428b8b28c451e86fd2c722a1c43185910d22281c2e281a5142d17163d185c525be28ca503c54f150a281c3528a08950b1e8c1cf8a332c7e2a1237ec7b50df9062609b8189151228c425b8567056a1bfc34195cd02721ea45db8ebf014a4de2544c139152128c62c88a2382721a420c4ca310d06573409b8591151e05143d48189026e58e42a78a23061206ec5444a23819e12dc2b386832b9a0e1c3fa83a1034a0f0c17b8a2317c62e245cb839b014e1f92511c0cf14460cc41cd96691bc1288e067963f14452a3e5478a918f523b1a547c6832b9a58e42a783090f522fac6488de707360a8c35280cd1c6e06947404a31826e28c2253c5930546129c1cb8ba4951b033c545c39b05452a26a049617081528c63da8a3114662a1e2c8813f0d2128c643187b50dfa033c2c886912c72153c5184a858f522822518c2a30d4a0e7c1cb8a311d192a0e181811295031ec441e867b274529fe89e963a94fb09645b6409d9692027464340ed8766043c3ba81ed1efe4dcc11080ed048529ee2f8821c93af275c1104a798012001c4db44a381a2128a53bc37701d600bc13b831f0e1647d253ad6531e7929ce37f85672821262e4c58be88ed323144639363100e1da205bca5f016d269e40387b5134d0cde1ca833694e30ad43d892c50f36184c0a74a6f813a3112536c2b50ada1ec40a7852d0d665002531c0d10e62294e97288bf072a2dda301c1ed06f20e9c3ba86b70c061ce43cb870511c5291e59d86f11855269e71f92e517e51da65239407134d02de3ba837f11fa07bc1d68277021e3e0c05b82b70e2a1c743b482890d66267a05bc0b714a5297e3ba837f11fa07bc0b68a5381b2088208dc1f105110276083848320e6046c052809c800b001403349418e1a53923c2d2e511fe0e1c3d8868312821e142b386ff29ca2eb2524c6ff2821291e5ea86f11c4921a65d786f11c0d0efe1c483ff0d6a07d41f842a790d2291a0c9c32102c24df415381ef077e064cadf488b969a1bc461d449f8e520a4a19bc3071115027624f8337013928061b6825d0622055c105833f14a5083612e820c937b369ca048c20894f231c40386f1094e30ea4d6cd930d4a2e024d3cb450de230ca313c8c7134e189a497c47b0a2922ee2ba88ba86a70c3c1a94909869215a4524812288371bc47004353860637d209bc41b06a604dc00e858b2be215de3e189bc883704e409f87a908360d4c2bb881f8f7e31ca2bbc3531402106c2bb842b136115dea0689ac883704fc09c83530f52280409b891f17a631dc2bc85770f6a39b478d830b072e033420d89090fc915de09b891f06a631dc2bc87b5034a3c6c710837d0612106c37880a30e163594783880919e61c3442695e289e32d043788c2e86a70d4c09b8a5f0aee0ebc85c8135050e164449289db258a1e6c508873b09da13c415287bf14c6299449789c50cae299c40f8a6b8f862eca533c7c31d6524be3e1892e94cb1f0c6a54a638ace587406b4a5f82720d4a4e5c203052915de09b8353026a04e448f8a5f0f521f0c0fc854f0aee59144e54a5f82721ea43e1891f0b22353c184869094bb0c2c1b68271014e502a2bbc5750aee3ada523ca470b3d26963d489a494b71ea460c4a59864a4eba35ac6b52225295e3e18cde94a31ea43e18d4e88731ea421c4a3d8f52361a448cc150cca32623dcc3a9286d1cfe3dc8a510813225c3dc8191833606441954353826e16442048a3d0e7e162c1d8891f200e1e644ed86b90d760d4a39fc73f0812279c2bc854f0b251cfe2048925147a10244f387c3118a4d8c2bc94090e7e1ea472a473f826e164434895cd0dc6573432b859f0dfe231c4528891118a4d8c52b8a4b08f61cfa52bc3a92b9a19bc33d83890ade478c061824712d657fc0cd8a4f065e0144177419d833a091a51cc385147129561d4810d070a07b49c085ed0c56098c0e58f8e94a751c414e4005800a1f7a528c6b5048d060e1d4810d070a07b40c193aa905b15bcae680d50cd91cfe75f882d1d3911de39f815308ed293e3b9810d07120ea413b836303e6)))) (q (q (ReplayFast.packedGroup 6 0xe6c9f683631b760b8c12642b38f7e014c04e80f1027e04dc761854f019e0a8c1cd83971b761fd47284297805e511a078c09d00a6164409f89da813b0624029859101e2051409b809d0f7e04dc159829708550cc617b8176852f033c2bc810906fa153c2c982a3118a27ac198833d08d62db44ff843510c2120c3858be102ee06945ae856705ee2e540ab829688d7153c2c988c7100e11ac83986bf112e27f2215c13705661efc2bc854f17ce0bac6bb42b3856602763e787bf169215cc2a785930d4a23144638c37100e229444b809c85671efc2a781770856033c2bc82f70b260a8c463833107360e5c4038575069a0accb34880c8aeb0c7c3fa89f888571efc215441d883a1172215cbe70a9e15e42c986a5118a38d49b181a528121f6a078c0532a0603c409b842b041d11ae2a78593118e201c35286bf1a5d10ae50d842b10c9111e3da8bf28857033c2b9854f0b260a8c4638397100e1afc50e81a50f7e269a159c34d0de237ea078c137041e2194067854f05460e6c0788990841f1ed4223418980a6062409f8924831304dc029963903121f2c2a7820f0b26231c403875d0d7e10e2107c54f134a033c1cf82a2831304dc0298189135107de05190ee83131f2c4d2854f019e0a8c1cd839f072e1fcc3fa851c829319941b9820e80a705240c4805303d204dc0c480530272052488592c50f361acc35784590a9e0acc3a7806b070607dc2b98593118a231c42a8807138623b45318b8a8567153c39e828902a61d2c4e281f70ae6164c4638807114a270c5c58941175907de7578575139907a63cd86b30d5e4b1434182b514e21d2c3798a7b0e4905260c48053027204dc96287290f361acc22c854f127615d42c988c5118e232442a8807114a1ff411080c3026a26e40a4874f13a21bcc37d8a5312660dfc3b481e90566026c49a41e986fe030c17b94a101fe05847e341498f361abc962828913ba21a43c2893280d71e6c3578459258a0ecc08787750de61bec15a806b06c501ce1ba866503ce083a035c9d703ed019e1bc909680a7062409b859100ce04fc0a4838100e607a43d8856f2b9a167c44b83cf0cda19ec02986b30b3203ac035904520924a0421585730a9e315462b8c3d0e6210d424194d90f8d10ae235847b124107a609b818900ce0524039813f03d21adc1668381021a1dd42a78945019e0a8c1cb89d10f7209dc35681f311e6448c4da41e9826e062403381e900e704fc2a78c5900e610ac726427d872e0a8a0a4c1370312019c09f814904fa15cc3ef81e9059a1ca449989d105fe25123efc13f00d6116e07585910b3e04fc45b832924f64fac14e41e9827e07a213ec13f029215cc2a7859104fa1adc166883d0e5224ec4a280cf0b2623149b188ad0ede1374230824705d224bc944427d875a04343ba81e91f5e1ec41c495cd0cf602fe2cc86b304fa0fc40a9862b017e07da0f4c54f126e2a344a2414998b2381c2bc80731c9a0bfc39482cd12ed01ce3b4883d12ed019e0c4859108b6019c0a2813701d616441d38377212e0bdc192807303d2225c28882d10ae6153c7e98149086a164c46288c711924d8c40388a50ffa1f7c3f080d1208a412493992690202217c0da848318011f865378b3a8fbf230ca0394351b4a02945ba41498292310c60f8bff0dfb0344313c17f24d105262b9854f019e05221fdc39b144107a60398377212e0c9409b81e906ee425c19283a701d616447e983fb0aa2266c50c817f01a224bc93443fb8a9e033c151839b072e1ed46d641498b260a8c462839b26c6253a039c377212e0c941d381370b22052444b851100e60b46af886b7059a14b4a088187a8a6091a039c2f71fa601cc5a28c471842300c641817f014a4b2c91c91a32aae4a5a039c2d10a9e01cc5ea8e6f147e3c720a4c13705a2268c0c3814903d3180c35b82cd227a282c34b86e908f651e20c3c7b5191d05262a780738376501c4de406788b606242c88067028901ae06880cf1879019e09b862702ee262c37e857305ee153c19581a912f610d42c988c5118e2324467936310aa22b440387fd1116291c398893501a2136426e8113020212241fc83fb07ee052401480670fc21f7c2a286c5030e0e540f48083117e01ac0398b3892f726745a18c43183e30c439880d112f526764ce8b9d0a662e424cec0cf133a0e5ca04963f0fca204c05288071c46173c4ef499d9bee17fc6d1498b82ee0df43d895f1059a14b419586b500a1222e2b99409280e36243528b748c4f04dc4c585730a9e26742c988c5118e189c9b18807143a230c445498b933a262a22dc189026e164422d89ad834a05124bbc9c90a9e316475786471b6d1da63da8ec488b7153c3b4845b139227344d6883d8f621adcaf8883d0a5a19ec4bb86e8939b2ebc3528e0688b70df438588ff139a279ca8b845a93bf028c35f8d2a88b715cc0bb82f70a9e16442c988c5118e4d8c40389df086a27dc22d8a37166d116e2a785730b26231c40388c526c60424067840b0ede0cc419e88610906281c5b986bf08b5281e3528b6116fe2d440ab8567052f292414b49f7a80e28dc59c8b33166a055c127892f2545277e4638807118a4d8c4ef957113ed279e3d8856d0d060ad44f0c0ef14f60a224e6c6fd11ff0df4af8852d15011da63b488fe935b164c46288c726c6201c4e6840b0736) (q (ReplayFast.packedGroup 6 0x11c29d8f5b17da1ca40d8882d0ca64fb2380c10d221e20b20d9cfa7076e0494012899b050611043b981b307621f041a68bed0d3a04341c495cd0b3e227c7a180d50bd21c44803894b0e0123b6284879883670c3c14187c11afa37a40d988ec934739f472c8f2491db04241a694c911d926866f18e7d1aea03ac65f903b083d266e1c8899b0aba58fc4cec7df1f4d266e7d3830f281a1f045f68f430ade0e242e9897b8136048a4bbd4a905e905ee1c4856f2ba605ea3efc7c121910c060f4841b186905961c386830f6212dc15a852d0ace05940a786b30fbd05961b58df91c4e38b4a0388e926c638cc435830102ca33324a7d09f27fa2832443ce87110e3cea4a4c7bb1ce111a61fa846882cb087410f816506a216ea43fc4b70ace0a0c15a952d0d06278213dc35704f621fa4a0c8e91ad9241e4838e3c889311ec77784491e5d24ee35b82cd1276186c123493b8f620b34af8852d00a11fde21a87f692671eac6c041fb84aa07ea497c00f17ad2486402936327cd1f7e3ef879491ff2d1c5cf8bdf11d22f9246cc7631ad920363d8874b025219ec40681528ebb1d7471347438366501a235c8d913a9106e3d8846b01de1d0c20d48f392d23be2476cde91afa38e420f8e82919f1c9c75848c99b720c361e58eb083f70dac186411f8aba01dc08f8809109a1f6417c8271052a07ec25a48c797062dac14f8bd6913f5734989859e8633095418c83bc838b071444f48bb98261c9c63d48699ace3c944348e70914b229426187271bb122966b383cb1a3d222e292812a84c3098412c8cc28d3b23a429986599e6e225c71c44378ec63ae213ac7631e6d07ae21b869d0cb207ac13a4869aafa1afa41bcd4900ee2ec2406c2892a111d8e24187628943120c25044718d52022423847f78af657ca224c555086a11223f0c38309cd17262bd84350b911f7e30686e8853f160c14f47dd83ce283a3e5c56109910c061c782550601156e40d855a8f8f1abc144430186020ef2278c4f105711e7635a83a9031a57fc1ff86b106ae0d2402882f4861b4dd4186937e8f0b428420f4603923e180a3b4c07721361afa20fc38f05f209c420f80f08413157403b820909691d763dd86be8e4f157433080770d7e55e4ae542d587661e6c962810f20661c9c15082d48c970a243ce452383c229a419444f18c2a1034123445b8c2a519c12344278716007402981370aea0fec88588bb017e10ac291845b112e109c278864b11d23a8222dc053003a0e2c1fd80bf221604dc2ba842b0a46116a05fd5cd0cf63ebc2b787b1071204343ba83ad08d62a0405f43fb80a60fec2bac13f071508de04482368717014c19885770662014c1c587c317510e2e198801d00a604dc2ba879b0d661d741c58769070601aa3b4c5530856109c06886f30f863802213c7c31c8d0e2e3ae81370aea00742a9833100a6109c215838b0ae659123aec33100a60fea39ec30304aa4e6450246fb906e193e42c8a048aeb0cc4a81438b8f860e2a278c7c318a510ae3e18ea287f71f0c4a443cf819e07da035d2c500d61d3a198c1370c9e04e402983cf13ea154c1fd8573103e033c198842b1456225c4d8839713c90cc609b8053079e0fec00e864f0272207c4fa8553066206945154331819e0cc40fb43fb8f7e3c2a1e7c137003a193c09c8053117605dc17b82d1079e2f2c5a08bc716f6033c1cd94070fca204c41883fb173615d44748b8f112e2f221fdc37d034a279c3858b8f16ce2d5c053836d03ce055c1278bc927fe082a1e7c137003a193c168817705ee014c09c88bb074e164427880eb0df6225c1e783250e7a148c1fd927285a30b440bb43fb8a463f4c93483fb0eba06d48b8475d97fa23a467643fb988236841fd8e628e7b31bc7328a3f1e011bee2a9801d02ee0bdc09b813900a6262c37d852303ee30bc13e8df489e3154c0bb82f706fa06944f388ff0e16545c37d84f1019e07dc5458d8e89e305dc17b8c11183a30bc2788bfd06da028c4048157049e2134916829b14e602f237dcc6f1b9e3bdc70c94a3280d193e09c864e8d270c440fb464f8d2604dc029864f28ea069429186fb0f6a09f463a423d867e1ca43fb823c8df71ed473546f385fa07da349c13700a61a4c32741f783ee1bc2349d475144a289c06787b51c3e10ae21586f08c9f1ed4786464b86060a7405a809b0fce03fc63687f90e6222b49bb45d18a361f722bac0a30a662e6a291c0d1019e3102235c7b10cda0f362d683cc884f1ec43cd92c50d66106e39e828902a627121e6c6b30b310cf61cb8731084d007619e8053027e007219ec33d00a604e400e438b88362ea219ec33d00a600741c58a2d0a4611ac44b87a91e0e23a41e645238f5231da235c0cf0f523884972842b81460c54877438b8f52268219ec13700a61ea478742e3acd238ba159c30f06ce0ef2029c7c300a506ce9b280f186d20e3c0d940ed861e1742029c053026a0272029c7bf01da03c4029854f026e2ecc7618d4b0ae60baa076c7bf056603c404e8053026e249476189290ace3aec241879b258a0ecc5d9810f0ec6382c07682d4856703c40298926849b1ea429141898f521d72078c139013b014c04e813f01e21efc62e40f180a6062404e80f1027e57342cf85e90712043409b82b30d26193c32587bf1d86033c2bc87750a9e164c15189eb0716) (ReplayFast.packedGroup 6 0x5dc4e282f7064a195c19d837105321c9c73882af1e3d0cee5cf8bd716b6160c12e86250dbe4514a04429f913e23ca14cce671e060a4e066830b2cd1081e04880eb197e00940748897027e23fc288817705ee0c941b8966924e6097467d40e9812200940768c5b1c9e0e5c06680e91b72081c752856b089a453475882150cb23b0440a88e90e62553c9cd833d1d72026c26e84810e360fdc26683e31d2d081e0768207041b233c5d8420781da393c0668397229a3ac42c185ab0fc903a60768c5b12d23ac2048c02501220c7c0bb4091804a03b40748eb1028a316c4b48db9089a3b040678583075a0e0c08680b51ee60f4404881b11d72026c0568cd920d607cc241802304ba189407f81990ff21ffc9b188ad11de1dbc9bb84d708c21ca49f186df05561c82074c0ed18b6009413b83ad07063a94758829f0e4e36e43808bb0812315bc1c182930642063435685092b22448c0b4809101d10096076820d0ad600946a48c131a5a04fc006941116d615c46b386ff040e34ec2da9408840f04fc5b580a306de15aca0886ff0b7a35d41be870b19560c441038d1f0b862362103d40704ae4294409833f298d0096106856b01da00941038e09186a37e41be85bd2822033447d80eb1c6626e437f88150faa0c2c47487311c5a1d9c4e486dd0da249da103c56b053204fc2de94110dfe081c5a38c49014624c4400899a840f15aca0886ff001a15c42de813f067619a4103853a8cd3268c73e85b59026212c498453b9ce214cc792433b973e2f9439882fe8533316c727814507120f4404d842d1d610096106856b01da00947048c350b6a0df42de83710e1623ec7198ccd0b86033c7168245863a59a2012c20d0ad60db4122802506fa579ca08870b0cae1bfca8b8299180a028c12e831102ae0a6c427885110661f64105862f03ce32142e18c22853315aca0886ff2bce195c1be870b0b7a045405182990b8602f4ab08cff040e33d214cc0a306da26d44de825d0622055c14d8849109e4d8c419840b0676082a103c583062a028c1b680cf2a9e07dc07f83390a361fe43fd87ff26c622b4403884b11de1dbc26c84d702320a5414c84610402081c3ab86de848b08342b580ed0a76091409f837d0b7a1c2c4e18b5b2a2e170c12e81570a224a8a122c0ed0a7608345d8817b1d6225a46dc940d062a0e241e8809b06da3b0406780ff0ff620c4425878119b2063412381dd08de1aec334420d81da08346a48d5f182634b409f8b6b278e15740bb86f105ee20149b194091a7650341e78d74841b03b412286bd041a1ae41d38705108e1cd417e8e668e6b028c1b888471df2399c2c1839704e2502440988071096244439a8118908f157439388691ce2162c1cb80cd2bde19c2106c20d0d791c1645d8c708d7b386c3938e26841b0eb407686b9281a0df43859517041a3c246778763271e3c0c4bf8fdc841b198435f80770e4e202c67a883304191ae64678ea4848b03b429d85b5048a1af45d88bcd173e0e9c44f8bd70b060bfc39485410f321ae429695e72ada504235ec0ed0a7609142da813f1d4a393cab78eb1053e160c6dc82ff0e5258ea122c0ed048a16d6aba8e088a77316c09f8b46848b03b429d824517622f341be86610e16545c5ad825d02ae4e3c953887325450916a0683ad0ee604341c4956f2b9a167cb1d80d50bd24c4c38886bd0dda1c14122453b938604fc0d9c8c91d4903b63e0853b13a21f046be81b31e2203b474183050b6a324c09a822117da030c40189531c71200e083838d06d209c405192c50e5222fc338885710b2147c403884b108e540408c43bd871a0da41de891110d916d6795858307621a747a1858b089a1e644018e3881db1f040d98f111e5635f41b488f7192604d4143822117da0c6c7a180c30af659a479b85b5239a11bc71c8eeb01da27340fb48f78f8206cc78889d113ae1f7c4d380a511ed275e3e081b31e222fb41c483d10136269c3ef48f79e6e170e47b85c30cea1a1c38882a50b31275644b8f3693a33e9c3e089d1192637a46be81b31e2204d44a98bed063603c443787fd1c7243fc076407d80fa1d9a4e8c7c11afa37a418d8d8d01e127363fc851b07ee53fa488c10712210d4e5e6810706a5268611083ab22064b141a482e90485254e1c191029223028c13881fc86a72f3470d83531cce028c15982711221252e1db8329229a2684719491183fa21b2479cc7111e6374247dc94b186923de48885c30e961c5c35d85988b6b26c4962444d8b6a19d434388f70a161c4c22645b58ad658d448888fb0e321aec2da41fd9096201c08e8119052a0a6428f820703fa254a4e4c6b90d760fc210ac57f0429270e5c1896917ad26f6661896919e926e6ab98df8936b378c4b48f24936319d43438288934f0c6c2e947819402055c3c0499b989224d4645436386c608fc17a494b9b2a25a4713411f820e0da4051811e918f003c79547818f020a6a452c86b0a4a56d244fc8a5118d196620589a28ca70ca40bd81e28a771eac7a841b39f4e06cc3e08d7d19260da418d813517da157411080c303ee59a432c41b39f4e0edc220853b229a06cc3e08d7d1d0638e479585832812204c9b1880710d61a7435f80f11e862fb46f490070d7220b229dcfa703660e44220940d0f8235f47958e391e860da418d8383112e033c79b85112cd2))) (q (ReplayFast.packedGroup 6 0x1e1c32b86ff04fe028c14d884f10a220cc3ec86bf0b8a374213fc13917062fc45a3824f125d084605e82a7049e2e0c0558ddc817f0df4385813f2c7a04e46618c05053220149b1940719e9021605f80851c1209fc66c8025042211d47524211976235240558eb90ace028c0ab831106da1afc41b855d101620249b68833109a0cfc10887eb2bc5021605f8d491c1209fc66c815706220094042817b065e292c95782e588f6145a05fc025010a20f405f8932854f515450140bf804a021441e943104fe0cbc83580bf004a021441e87ed04b60d847b594cb074902fe0128085107a09fc0bd906b065e1fb41b09430810b021405f8bb11a92382413f8cd91b72009405581451d7208e41f18ecc84731ec41e6880c817f02146a4827f1b72009405f8ecd19b2093c09a8c5b001e3ac2104c25b04a2330a0fdcd9506c2330a042c7ab054e08e413f832f20d6082401287b1079a20340fd940d010907ee6968d1f19562dac6b6838f03f502162888085199a096c97540858a2202141108f5f203e0cec5ad4085817a4d641b0808524950a9e0a2823984fe009405f81350f5608e214acc0506c230d211cd06b1bda360411c8c9684ff009414a818d054e09fc1a582470d6a0ffc14386b106920fc4172434b804a0a54153814504ff20f47668eb10b0206341df883d1d9a04d462d839f071215bc704953f07523ae405387e50186167cae6952d2c06054c028827e854f1eac1538295031a009441e8e3d17e20d2c12386b507fe0a1c35883491e8e1d8c1f88f3a86970514153c2952a7e1eac012883d026a55dc64b883d1c7a16ac46683890ade0ea40c6859f2b9a1bfc337834b1026212ca83826f053a0a9cb0180511f7e1f921a5c12b01861e72189c585069504865d888370aba048214ac313028a0a5401287ab1a9236e41f1c2871c122ec41ce8ec10afa1cb475886a90f22244c48a880727361afc37884d51d4a0fdc2368e9683fb028c07f81fd03ed0c4e09a8295004a0c4c6dc8c5b0b0a3ac4354805f08a63a92189c7ab05290b967048ec1086e2ec214ac025052a0bdc1728ecd1bda36041c782510472325c09a8bf1096a0f8a172c0bf028a4b141728220852b00941898ecd063608266f68d8103ce3b34128838f1c7a009414a8c97026a42845f8820907c711d478a43138f6202fc0a292c5051218ccad08220852b00940928145017e37b46c082399d9a03b63a18f2e81d30e7411c402581d2009414a8f511afa03b47648313004a03a407681a51d910c4e741813f02722fb46498fbb1026201c31789d481d303a40128e831c720a547a880ed07c63b22074c0ed004a3b241d083131a0a38e418a8d7d052a3d441be8773027e04e45f68c93014602ac1cf85852a9e3cdc7a1856707ce37a41e1941f0f0e579c37f85e90e22578c42493630256030c4a6896b01d21bb21f3c24f118d0c4e07680251d9238e414a8f5106263a0c1f1c93d0272324a189c0ed004a3b241be870a852b00941f18d051afa03b4764813f17da0dc414a88971e6e04e418e8c932cd2033406790ce852b00941f18d051afa03b4764813f17da0dc471c9529062605dc09c832b192650340518f43019e553c19c80ff10020a521f1c02501da3b2409f8bed06fa1c2c0bb81391d060c94649869d1c723d0c41a94150b79094e666827119a9091617e829e8123122c16b402581da009404881391a9102460128139012107566ec817f19e9038e5cf8cd51cee0dc412240db9bda3a1c0bf8d08812341c401280910706440c07140d38e62034449c885710b61fa445a852909b10246012813901da382418a80d3065e336412e81570c4a0242069c0ed1c120c5401280d3065204d41438bb11d821ae475890710af6028c11080c301fe07dc3fc851b115a135c1fb846f1d2d034e0768e09004a034c0719071026a2ec405183af062a0db408787730b1e088475880c32cd23ae44d08e4f04e2083476090fb01c2036c21e802308de0f9c74b89550b463f8422880ff11ce1fec0ea884b223e272c1bd420d814624d4398857b0de607f62e887f881c700940768ea5026a0832069d07101da38240128db907c604d45d880a3020e094c18a836d01a6393c138839503fa1fec46940d3804a163c0768e09026a2ec42b58315021e1dcc0718ec10ec63ae4962879b1362034c3c1843b09524baa1f1c02501da3a94261813517610ac62ac82772a160ac404d86ff0ba902ae38680ab26ea0cf69c995e2867733ec3b18cfe81234bb49ac929c804b009404890d481d31d1c44140918122009486c40918f4e024419d802501d23a1c066830b027e2fc41b89669112e3cea19dc0e9012200943d38e871c7a04fc5f880a3119a599a18fcda9127a365214fc3151bf103a604881a501d1081e31786bf1e0503a6048802501d21e9c103429999de1afc5ad420786fa2fc471e80a3040e3c542b593fb0f0e1c2caec8d092ac209740ab80bd09764a8a103c7271e5d03a609f809181da419c012c0ed004a02446a48c13027e0e9c5b588971ada02940748d3b072e03344748d750b161e64394830b2aa103a644b813f18260e0c18f940d0e1614446ba8a771956033c18e927a8123009404880e9027e225c1038b47190a18bc05288090ffa266c2c5800d0e09081e01280e9112e0e9c09f8091040e162caf2800d0f321a6c39d829f054a) (q (ReplayFast.packedGroup 6 0x3ae42b7810d004a106c766827707061dcc0768ec1001e36e41d48a4f0f72443c0f980c505ea1d1c23b40c581ca26da007c025000a106c766859f2b9a1c4c0a98eb1018a003c1278cd881db0e7c3968046817f001401280ed229a02fc3d58b4f06d2225c0e08b47192e32142358cbf2cd107060e08e8717e20abc79d41c188d623fc32c9485040d02fe076914d017e1eac0e041cb8b3e1c4cae686b502a507062b78b4f000a0e0c01281b70b3e1c6438981cb0382325c74380cd119a25ec3f241c19286091a0dbcc231bda36a423588971bc623a46ee40bf8f5645340028025112e167c38c8713017e24fc65f8b4f01e221ac9b188ad0cb2312463d8c85191615ec398937681db051407680050b3e1c6438987ab004a001420d8ded149e291208fcf1517e20c6c25a40ed804a001420d87ab017d031619081950c5a078205fcc97063603b2042ce87106a3cea002c025017e04e40028c13010a34ec69680c5023e24f46c040c5800a02fc0428d3b0272304c0668d2d05fa35b4062868d16d50466a4291e2800b001401280bf2c7a0df409c8085027e04642b387870dfe047c0db8b93186a386c9738e3c836f06dc0a58931109221449b187d91f761afc63841b797e207049c98930823f159caf3866f06fa1e1c0948177111a16f4359832b0a6e1504316861b08f614540ee85471a72131a08cc13f2c7a04e408c811f036e2e4c61a8e2d03cb0dc414941b78296081c402880926c621347dd89310e1a32120a5c93d168d047e71e82fd0295046609f80bd02720a14b1e817713160bdc26088ff228203ac1b88207036e1f64138821128aa079c1ca8ffd0685001601280bf010a0012065d4071ce1031609f80be800b37e4b1e8e67027231241be813f173e028c35f880510124d8c42680050ace579c3c3866f0dfe04a4af18cd51ce2501c35a8da8800b2e7c35f8809114e21344029363053e37e41b68a611cee59a4a2880ab1306032c06283390a42001409680811ce102fe0428025017e046408f8d4916d634ec6968145126609fc6b38d7503930344106411f823234b405f8b6b010a34ec41a8d6c823302fc04280250232047a0dbce2d0bf638ca08fce09172637e408f8e2d028a1eac0928b931bf20e341b48e3d120e07ec6ca86570d0209444c48352823f0c0c1b496690c5e033440387ab10da241c0788d948233047c05f8bb10146041c0428e4f04e20bf40f2836d004a0ca441a8eb9023211641d78ecd0eda0e6439781b72172030c45f8857039224420dbce4f1d9a1cbc1cc876d04e20bf43a68ec125e606dc0e4885682332ec405181071c9e09c417e836d004a36e40f38395290e05540ab8cd904123b343b6885d100a048408c8ea504021a0488f42098f3607ec37081e2823f079405f8085004a0ca410487ab061e094c14a8299077a028c08383af08b20e3415390b901860aec23a811e857709c41a0851f291219c43aa8930854f09c43a693351e8e437c49a81c90ff50a6622c8f6a852b09c41878295077a09443d58ded100609fc9b44295871a2e0c078886b10aa24e45f28f6b04ff1ec496280d70cf6142a129c30f173e094c22c926684a728a46d48251096a399c34081fb24cd082618780bd28aa402c8078209071a09c420f821108b248fc7b589570f563cea108cb83106a3772104d455017a0db45cf8e770e1a4dd4a2880ab249620241298517109a18dc45e829a83f71ec4962879b0c261d2a0f2c0bf028907261b6884b2bb61fa208fcbf1023e3c520e0cbf10d7e3c5205fc389017e07046a480250f5624ec6c041c1817e021401281351a7634b46a48c1302121eac2998d811296237c9e3861d1ad902fe042817b0712009405f8135039224ec0e08389229a0ca409a893b03f60794727893d1d9907961b087ec839302fc0428329229a05ec0e481fb021207946dc8cd9049e59620fdc29518b507961b0820903f61e1466a41c9817e02147048ccd1b2a30d451483690632084443541c1a8ba38f20a5cf3b192e3a1c05380cd14ba200407f40bf804a021405f859f2b9a1c5c388866f006618b432940bf804a05ec042914d0652078c31b851725d64abc10091e6810b00943b9808502720df4b1e83a1027e1c2ca8b83c305ee02fc41e814b13d234b46558c131abe2dac6c0941f0aba0dbc05186f1100a20249b187fd109a229c3ea884123c6359c06180cb018a02044a681f50e7e02f46b6870d0b720b1414d85f71aa600dc0e481c10a8a49143b39593110218c4a9a834f2481052e41e837d07420f0c17b8139027e0a14385963d05761dcc13f8a41199a2e4c61a8e1b1c7a507c1b886bf0aba1db41cf8585100a4d8c42091e3019603144a68e2703ca07d421a808110ba1cfc43086ef1c5a052c2df80630bed09fe1be83a1078609fc2b395e70f0e17a433787110812291213fc27f02ae04fc05e945505ca48c213fc36d107a0df41d083c305ee1c2c09f963d027226bc6028b5b19de0a64684880510120e7c2c29363109a229c095812d0196031467a8081000a33ec2b395e70cde1cfa002c0a30e1a42d44e9829b0bee00dc00240bf804a02141be81392c7a1c2ca8b813f017e34b468f8c131abe2dac2ae89210de102fe09f963d027202fc6ca8b93186a1d7470d4211a6c6501c71340bf86fa0e841e182f7027e58f41b680bf02ae08442b382392bce) (ReplayFast.packedGroup 6 0x4fc5088cbf00fa02146248c7b0392322a042c2150146599c0128e6680fb2e7c5a3853317c9003e007802080c736a408f8c488043001400d813f00c601f42e78139004202146ca8df91c7a2e4c7168c3521520c2c05280cd0b0a1f92042c0050b9e008409f8139048a02140658097215200142e78139027e02143b6856d0a961a0c1c380c904e20472064c54b189225243784097800a04fc2e78139012e02160428bf0804315b429683870d06263415a89f3074e008203ec07d27d2018c00d80c90272038e3d38e83127a324a065c31f18450326031824500fa006c09f8ded17e23c5474390a90aba04e41388bf106de325c37880cd100a4d8c4458230812f052c5cf407d80c6001400d813f02ee04e44c982f7197e025c03e80a3004a03b2031c00500360e1c03180c90d06173c15a898d0e1654b436382b5204611eca3040c9803604e403193e900c6032478887a71e2903260319027003604fc04b855d0de220149b180c90f4e35646f440c980c60482043c0070171020e002838726da055410c4063800a006c09f838702ee04e4a06870b13ce0bdc04b806300fb386c6ca80cb1c71018e05180ed0aba038c3788c931846260463d8c051916201440484350d4618942bd889b03d61ff43ea846708c607dc081808701060fe40db80c900c6188c03e40ed9ba231c4aa58f0881c715741e780be812f2f345f68b83168e0f2c5eb401b800a038c18490710036038c1d8800503da0e1c3b981450b1e025a00dc0e320e2001414e81ed11d600e451c8179021a0e1c26783b10035038e07180ed1b723a940a981b3176215747048e4f03662ec4002868304e20e5417e838702ca3b343b6811d81460dbc083936d023a0554402935b043505960028683070e07a401a415381c603b46dc8ea502ca393c7648bb10aba38245d882fd0f4e3b340a9814482cb3b2409a830d18b503b607180ed285606cc5c98d95286200140f481651869032e0658c34823f3a0c73383cb1ce103b618780e3000a0ca40768faf056a12dc37f856703821eac4438bf081db038c194830f000a03b408f8fa71f6224a42b381c1800a02f4a2a81450542144492541b789a603fa08fd51101db047c002829d013615bc09a80e306520c3c1c380ed03823e9cae6859f0cee12c425d81290e22269c0db858b03890706344871712f906de6f18f4304b203ac65f8e7d1bc640ec39b40edab9a00140718135053a238404d856f061e0e1c7d3859f2c060144a4587950fde15c465f87e681c7001407181c1036e36e47048ea518b604d40f48bb11d9a3ac42ae86f10d5216041ce8805121e1e4439680ec836f1eac0e080e3000a06dc1808e3c836f0d9c07181b3000a12dc2a5856703963c545f88f3b1166202423d88a7036d072e43f80048383038c0d99510836f274c77741b39f5e0012071d42701c504866f68f511e5e0f2c78a40e3aa7e038c0908ecd1c123a9462d8135176215740a9d0ff03ed04860718005023e3e9c3e087df1c72324c5f689290ace09d208fc1351f61038e07181b31d91038e1c880e31f4e1f043ef8f111c720eec5f640e3853a026c4d3899c81970f2c71340bf9e4a08546f18f43078e3c22012c55d03ed003e3fa8005804a00141c18f9f000a009400780bf112e04e46b68c13034a04fc69d8b6b014a03341cb88e906161f946ba858508d6360205fc00f1a9200940028933083611ac03588971a7635d44a08c12801f02fc002800f034a04e444b80e306e2032c7818e77190a157403b92d51f75032e0128005001e038c1b88897027202fc1c18207100a4d8c065830b0e5e3eec2fb811f275e0c94602847b2acd047e05f8399121e003c09c8c2302a631ea065c0e3000a00940078897040e20141b88139034a0e0c62480cb1b524ebc17b83250bee3354032847b1cb5032e9b180ca81c700140078897027202fc09f828507062d1c5e68bdf034a2e7c39780cd06160e7c2c2876d23c61f9440a881b0ffa21643ea81010226038c9d7832517ae2d6c1fe81bd09321d9a071cb83218a2f5a062c78d200203ac65f85110e9a4a3205fc005001e009409f81a50272225c05f846b192e3cec74381e517e102fe002800f034a04e444b80eb197e144405f8e870e9a4cd494640bf804a001400781a5027232fc44b813f02ee0b4417b8325036e23fc10380e3072a0dc4402966926c63cd42058c84801f0014012800f017e3a9403588971d720314727914d023e04d45d88371014a59a40618005026a2ec41b88121100a243c012806b1d9a1cbc1cc90b9075e36e475881538b02222208fcecd1c9e1cbc75c85550eda1d3476085110afa0344241912726ee22bc5fd885e818b001444b8eb9004a01ac76681351762041c1b880a50242203c06280ed850e3b02062c76d2a5501ae20d806a817f1eac002889706d2003c01280bf229a04d403594431e763a1c5f8811f04a237b41d796690186034485c8f4680d70e0c3cd846b0d6601aa05fc005112e009409a841b17e23c5479d80770d7e202c44a8448801f02fc0768db9001e393c62d80c51d9a1cbc7528005004a45340668fbb1026205440387fd10b21f5435f81131762072c2cf810119b21bfc0de876681db02fc0078e4f18b60314766872f218a3ac2062c0050706009423588971d823ae44a78eb1011224ec6dc400f817e316c0a28005016a))))) (q (q (q (ReplayFast.packedGroup 6 0x6761bf81ed07463e8c2d2897880fb01bc03e84268193282ca3c407d88ea01be03783fb00de0a0c0908383003a032413b83b100fa443c416838a819301bc00e8137050604841c5882d2ade29fa037c0c9050604842c8846f00de21944ed8377074607ec1e181a5130a0bdc10680cd08ba20543fe810100ca1ed451a406f850604841c193fb0ad619d4336806f041204fc49289b70d760672104c28302420e0c9fd856b08de164444b85170f0e03240a281fb0ea619041d183c305520aac1048a772b26089422b84f12c56318c8ec928524c21b740e1420981920a0c090844d134a06242bc85530412164a106c7bf13550826462936308ba07ce3d487f280df07cc21e806e81bf037c1559134840f3f2c10386cf0da64d0a103d3490db24d120fdc37714b107960f6837f12c506ce2ad80ac83571aac8b841218366069406d8165029e06cc09083fb08ea0794067813f0736047c2a982a28243053c06d8165036606ac0f2839b081620549cd8573151a146c2a987bf024107960d281fb09a2164407581e510c621941d383f31fa6081c2368514840f1ed462686fd181107960fd88972c7a07944d241fb884e014c40f41e5874e0ddc26885910a2203acb1e9097064a3f4c0fd91ff24d208ac0f241fb81a207063df8c4a836f1cc450241b38366036c0b2814f0f8606dc0e0839b019e109c335961f054507060e0842683d7014c2bb41e58b22144493941d58f7e28ea06dc0db037711d421340db8376036c0ea81e5041d0276220809c83cb04fc167838a83ab053c0b281bb01b61f3c09f81d50aa61efc0f58f2683ab2f9c5b4896917a9036e0dd81d503ca036a0f5c5790c8d036e0b28137027e07ac06d88971351036e2bc89a90312036c2a981fb2c8a18ba0fdc1fb12d2246a0fdcf210f5a3c8a0f5c137027e15e42c5800d281a28549b188c5023e154c2c941e9849e13aa0e5c1cb0d521a8c64d41cb839632020eac1bb029e07540f2c475026d075643281370ad616f44d241cb8d4231f20ddc7c30396153c0ea8165029e31642bc81bb0ca9072e0ea81cb0855075609b81cb88ea06ca0e2c1e7049e57520e0c66b0f8625120dbc59125a106ce0b2814f0f7e28ec3e1859113b6225c75d854d0af2191c533410b8e06121439582730215064e1d686c10f2d05960c981650f6a1efc6cc8d97035758f42ba419382ca1f0c6c54165829e05940c981a5027e0e2cb1e85510356154c4f641ab8f6a2e1a0c9c9910a3a225c09f8a2f0716154c167856b0b7a504437f87bf1bbe34846f28fdb0c5d05960b287c3123905e65b0825f170905960b2866b0f8624da0b2c7c300a636ca0a7c139029d054e0298e1c829f03243e1814b0f86032423a80531c01052e3df8e0a8193032409a838b027216440a5895313b5052e09a812788ea0e2a08ec53f023904861a680d10e62136208fc7bf088d04762b2849d0999040e35489ba81db1cb438f40e38d463ada064ca31070604e4064801c81b70e0c1678f9f087103661db89da8197094453e40c9a2063e7c49240c5821203341138127045608a4aeb40bf87220f4a058c4590d2102b61cd95a4812f16141cf87550f2102161b6855d0ed20cfc9b6408392ca0b6c2f486e8804357649ac86e8801f00ec1f74005800a0b3c007401ba642495407c91c0801f006c09c8083000a006c00783870ee641ac44b80210d0607a415a84b720de14b44df8097065a0214a8a810f11ea04cc0f781aa810b1d3428880851cfa51149924097937e23f40f783ab0a5a036409940858e9a4cd428893248107001400780210d063ed2010c00f000a006c16a90708037003c00287730042006c0f68fa30746270200dc005001e0084042801b0106003c00d8021012e00140428897027e02c42b6852f0a5a02fc0568b471846325c6028c8518f642a439785810d521e444898915100e21648398333059102b646694091032245c40a8859019a535c056872f02260b2c3c88f6303aa0ccc35496691bb902fe5cf8da91cce312473b8e871ce242a446680a5018a1aa48628089280e10d43f28729102e030c3eb84690a0502c6813903120aa0334a6b80ad1f761e9c39788150c9e37a2056cbf11e76036c052966901fe0ccc81b87f8812f0014042889720660e1c0bb83a70d1629b403e8fd31fba24b428880972bea301467d88e919fd025e28895f519a902161c3832507860d449be4083863a40fa010c005001e00840f681450ade167c9be8946804300840a2406386a21822010c08500360cb469180050ade12dc041802120e2001400d859f001e57342b790690cee40cc03188eb24e20d442dd80ea810b0014007801b028a058414e8a792b9a167c05688eb0cee23740a785cb032e56fa031c0050d06006c06680628037003c00287f5034a006a041c08504c237a412a8d048037006c0418144810b36e4764825719b1020e007800520e21a0c14e819312da167a00dc01b028901f629a853d11da1ce200dc00f083600141c3829d032641ac04d80b1003600867d88c5a803702fc4d3954f073636e2007c01b0272006c002802106120e1c007807d1bf238e461a830b0f4e38f45088e330e6223a49b08e2d04de223429e88e280fb01f4007801b00420014184813f010a038c1228021000a07b478a8e870aba09c40414085973e052c5f8407d801e091401080050036) (ReplayFast.packedGroup 6 0x36f46a681ed0b4a534410e8177270217c49d582430372219a0eac00d03d23af42458ecb0ac2161c0e0847308fa4f5c0ea8657000253420f4c1c1092e54cc31d81d5809208746a641c1801a11e476541bb801a04ec76541b38dba1b6c36a932d265e4cc40c9c5e129d900ce3bb8779006506261b5937f20ed061e1d8925a82f7239c3204177868a54520b2c37b040608148ee4153801a0014348414f8afe501c21a83f701124f1209bc00d026d052ea068690826f51bc64b413191ae00ca093c00d0f6e37aa090c00d0f6e325208fc7b70f661e7c768410382061e9c3d58ece82073b4c3e08f5481b7594c32f865d1ab5024e04983b4813b0034797407d820636ec34f8db480bf037427e4053821206ca00ec4b90a1d005617c8367228d003600a805300fa06ec00e829d049a04fc1c5800d0b1604c200ec1bb00a6048402f89a9003a0df409f856b0e1606243c381f306de4b9405186ff04e20bf49a9405f80a6017c04e85bd0ad604da04ec0530242017c09c837d0e1604fc0dd809d01b61074093405f80a60e9c09f81bb00be052c08f858b041a4b943cc88050e5221544958a1e82631efc71a412180a606ec0a781311246007409f82cf0622062421c81210aa617d40f94131829e04c40bb8052829f06ec09880531352261402f814b074e162c106879904e20bec3a0873b026e04fc08f855326da17d40aa8a1b0cf2417a098c283002a0bdc0dd832b0242248ca0681308243014c0a5837d0242007409f82cf0ad6062421c878706de4b9405181570dfe5372090c14b00a6503409f80db06624b9405182cf0ad620241578120829726a4a06805e82631efc6804127802a1f6a090c0150fa1036e00a8844813b00543e7405f802a083a029c7c300be1644029825e80bf1f0c2c8805f13b60054090809d0422052c22680da813b005402f8121281a027409381d50af21efc53588d5105d049e04e859100be276c1088283002a0484a0692c5065222dc09380d7017a064c92584ed0441049e34386750a150276108859100be276c1678283002a0484a068135071257340ea83d10d0e19d42bc809b0b760ec404e41218f7e3b0a02fc7c300a7005423a813700a63a8a00ac59100be049c090801504be06244d483a30aa60df41e1813905ee01f44d283cf049900563df80150242049c02f8131027201f45ca8153186e0a7406782cf02ee34bc17b837105c6154c2e1827d1bf504c600a812700fa1f0c70540158f7e048400a8139076213440b28131029e0df40bb85670f0e4e8c2f48711054a061c2a0414f8aa60484093805f054221940678693130a1c2c0c694a4826305942a980150272049c0bd837d02ee0bdc0a7870b079e04c20a7c553079e053a0bdc763131d0596090801502720a0c093805f09a2164408f82a306fa14cc1a6838b0fea170c3858b6d2a2e02f42888be116ba029c0ab9230802b0484093805f0f7e16444ed81eb059e29ac532817b105e170c2c889db076215cc14485770ad6059421186ff0f061e1c34389b127da1e641528537002905963e1829e829f05ec62541218f7e053c093805f0312048412682990aa626542ff81391349053e0908299024e017c0a781c106fa04e438582a702ca0e2c16793fb1362150434d87bf186e34bc71481e9199d0a9e3df805f024e0a640a781c102720df438582a70aa604c42ff80cf0d263312098c131180e4b9405182cf0ad620244fd82afa822213429842a786fa28bc151838b059e4fec4d889ff0a821a6c3df8b5d03d22db20e0c2990242049c02f811f13220a742a985ff143d053e090812700be07040b2814f054e1efc2a98a8d186d0a763df829c854f1efc5ca41c18532049c02f8139054e4b94051817b10121ff43d181c0854f0a8c3df882a85471efc5a442a1841a047c0bdc55302f50a763da8e3e85331efc3e18121024e017c2b98e0b0d4a2eca14ac31503f90a262a982ea85031cb43988e548327028c0538bac824f017c093417b81a21bca037c4a52589017e09f805f0b22097c14c910b00de048402f95cd0b3e17a41c4857309a2164414482cf07a219d40bd809b03aa4fac06782a1136216640c994b902ce10bcb0695f512160a043f2409d813a0a5470196671c910a5614a96671a4e25a47054295907625a469a428983d6017e14c805f084d04c60298c72813b0594b338d9c80df1f0c14a8299053a57342cf85e907120ec43ba8135027e04342688591013a0b3c1e8867500de07549f580cf0542170c14485990e4a209c3cc86f702620d8a150c0eb116e0ca493d429f8f7e3aea04ec29d026a04fc04e8576853b0e2449d4299827e06ec4934295827e1644348801d027e164402f825e850b4f2c113c6412c55072e0e582271849038e08180e284ff159c264878b098909ee37388b881db1e3407642758af65622058c0b113b509ce2ab84a084c30e3c18c42178b06085a0e2c3950389097e492907084b316dc1e6425382ca3652090c2830241036e14180da80a711040294111822222a2122c5470cfa57648c7422783962662024c0490437479410291de80934b04024930482f3096c66240cb819605e210acd770ca235e20cec70f0dd101f60ce807d06fe0a0c09081ed0b220844167959b13b5084621381ea833b01f4141819d024108261d8837f04121694471420986fe07b410f85ed04f5)) (q (ReplayFast.packedGroup 6 0x1f543f085bb075a0ec437f8e791bbe1cc439e825115061d9c67e81c102fa07f21a6c0d9069a04ec6438b490b261eac83b80a50ab2326c3b18809075a053c45387e104e632621a6c1150197032c06cc00501b1032e2df80cb069a170c0a08b488b8714cc474814f0282047c44b8be0819716fc0a08b4906361eac5fa80cb023d139e0a780a717c1032e1d684e707920d941a48371017e032c12d83ff16b916fe09d81350589146600284d883fb188453441f783fa14640fb45bd818a00522ddc5630fc516e600286c90272276a1e2c3c523410a068d092fd082e4c0a076c0ed05023b1a2dac73108cd16ae3e087a71d39167e40888988b270dac3f84591800a0f1a2bec47d1a950dc61b8857d16c90dc61b88590802b033400a88a50e6d16463e08b6c86e311f41b8458d861e029c2e9457d82860dc206dc0db1ae115e63d982c48aef028c44b814e8aeb15d469086651ba515d632f865d1a3115ce2ce81ab835649ea2b7cb670cbe2f422b5c9ef1822197c63a4567912231ca2adcb6d13e22f3a2acc0cf01a2312a28ec315079d143e15384390112094a276c43b0112133a0efc31505ee425c1bb814306161312056c153000a276c28e850f06360c541f882f70eb6503417a845303be10dc0678793059e02b440a939b04ea11ec21141dfa58a1e6c3e38633198105a6962879b02721adc35782790a16077c194832d0c6605a40ee440f878e1edc1da41df8d5e142c35b82790766163409984ed081e04e400285590bca17cc80f81df0aa9156635b827908f61b94b1581e1203e0c62134c04924d24a2413492728993404c264455586f6154e3db83828aa30b3c0bf84ba8a9f1e7c1a5454d89ae1e941444545800a0dbe1b784d48a7b4d8c29dd4070619103615c840d2d0913263a484d688170b54a03830886df1edc1b743e7800a276a16bc2cf280e0bd20eac7ef0571070660a8d6f11d235da0dcc1431d663aec7538e990aaa0f64adb8893114e42d40a08bb2829f0f9c0a7813b186d053e1f3859d0376382c20581bb1c1607545ca814f1c5e41dc4029363276e38d4a068dfb038250220a7c3e70376382c0ea8b950ac2053c71a848b08f211cc70e8e290b0614ec720940d1bf6502440988070d7e1d24697809b0b4a131c26482d70bde273c0dc84868a7706ec3d58e0a829f06ec705814f08171eac720414f8376382c1c883e70816205c3eb847908e6385470e8e290b92053c34d95ed1b2d00360068e168a6b0034a2a4005801a0012298c00d289900f6006803c8a5f0034a944529801a32fa28fc00d19511476006914c8a370034691450f801a41aa281c00d1f3513f60068d1e89e3003461144eb801a37aa26cc00d1e9d135e0068f1289ab00345f744d3801a3be2267c00d1b5113360068b9e898b00346fc44c3801a399a260c00d1cb512ee0068e4e8973003474244b7801a3a1a254c00d1dc112960068c848943003473b449d801a3ae224cc00d1bb912160068f3888ef003479d446d801a35d2234c00d1e49119e0068ee688bb00345f24457801a3c22229c00d1d8111460068f42889b00347a24449801a3192223c00d168d10f60068c70887700346244439801a30d221bc00d18b510be0068c92885700347654427801a3a92211c00d1d2d107e0068ec8883b00346964409801a386a1fec00d1c590fee0068e3287e3003470443e7801a38e21f1c00d1c750f4e0068e3c879b003469d43c7801a35fa1dfc00d18250ef60068d66877700346af43b5801a35221d7c00d1af90eae0068cfe874b003466643a1801a330a1ccc00d19550e2e0068c048713003466a4383801a33621bdc00d1a0d0dc60068b6a86df00345d8436d801a2fc21b0c00d177d0d4e0068bcc869f00345c9434b801a34221a1c00d19f50cee0068b5a86630034677431f801a341218cc00d19c90c360068f2c861300347954301801a2f5a17dc00d1e3d0be60068e7085eb003475842eb801a33d2172c00d1ba10b8e0068b8285b700346f142d5801a37a2168c00d1bb10b3e0068db88593003478842c5801a2fb215dc00d1e6d0ad60068e82855f003463d42a7801a389a151c00d19290a860068eec853f0034766429d801a325a14cc00d1ea10a260068f1484fb00347a9426d801a37b212fc00d1b0109360068eea84230034777420f801a3b6a106c00d1da907ce0068e1283d700346e241e9801a354a0eac00d028238e20e0c5831c5106ee00681431c7102563d58094836719fca59411f8f6e1f045f94103823e040a04ac7b71de901d60f694b1270100e60068ecb0b3a00340e08e9b1d9600e47628eb507ee06ec62f80951d9e033c23981b300ea46e40328cdc836745bc15c868f0c2a183c94392890d964a1204ac00d08fa3b2a03ac00d1d9604ec62f8ecf1d6a01d46de83cb08e63aa203ac00d1d6a3b2c09d8c5f02822ed476781c11d3601d476284f107ee033c04a928308e603ac75489d90e4e353204ac00d0b3a3b2a03ac00d1d96167401cc00d1d96161c0e08e9b02822ed40ea81e91d7a02940f58ea907b247ac928807700ea02f49078039281e025427d94f109f900e614181c11d363af475483d9007246dc95b806502b2208442192f704da1b240d941eb801a11cc765405f8e8a017a0f4c00d1d9607541ee848b0ac205045da813b18be161c239847d1d523ad476783cb0e4e) (q (ReplayFast.packedGroup 6 0x5cc07e8117036103f607e83de822f1c243cf80a30696045c12f41738042000c3a9841c82af008400181198f661e7c14c40218232000c010875302721d1409f86450af2157c3d98151885e053c1e7845082331d4c05580e5862a0c741d240ab8e160d241ff40978c6a05ea001c0050ea60f8c18a800500060dec09f84d50ea60f8c010872902720a8c7dc827d0e8a113406781f68007001409f84d50ea60f8c01081a901460c44055800305160f1cab495d926b2532c0ba88f1012e14c49dc84d91486135a001c00303320b7c02180e5078e0de40f682e681cb06a40fc95d926b2532c0e791d3040a48fa055c753000a0f8c188813f09aa028c09c82a3004202ac17482df01ca0f1c0ab925f245e033c05e844d0b6645ec2838065054103961bc93da81570014055828b078d02ae3a9800507c604fc26a80a302720a8c0d4802103f2055c04b84d904ba0464170925d019e1e9c2e2844c812f1d4c00283e3027e135405181390546091c322869b04fa025c35f808588ea135a01ec96112b206d44ae4021828600140cd8021027e1352010c143000a066c3a9803d0646008426c8085078e063404fc7a704f9021626c837b07c60bdc0fc825d02ae02ac042848509ae09149c792ad276a1d549554021828600f4002819b06460dec3a983e305ee0e8c09c813f07820a8c26a82cd014609f41cf954f089a039407e83c702e60b740c882d300421a6c11f80970d7e135c021809f0c56054204bc8051012243c42680972bc5027e021809f06c50086002837b07c60f1c0ab802108ea11ec26b82a100ee01948a94173800a0f8c05182cd04fa0e7c2c2818301861f9207ec3c1074603f2072c0e502e506ee2b1800483371d4c01e81bb083a066c2af837506460bdc051852b1012203c426890d0f3e1c241a595e305361dfc12f81550cae09920ddc19b007a0b340c6832305ee1d4c0dd80a30e1206fa0ddc7b3037506fe1ba9013101221343d9814f0a5e0a6a0cdc143027e066c16681b18f3e0db20cdc13f0af106360f683790b4a00f43ba894c82e700f43a995dd030504661bd83c706220974aad9658807b00f41d483c30692562a08bc33d0a5500f61d4813f0ea608ec19a83df078604e40a1834706fa0bb4177818d0186045c01e81730d6e066c0df845f036210e41a7840907a6046435f445f92ce0c7422f8157256a1d64958445f87c610763cf83d2837f0f1c1b883bf083a097c9e3839f138d05960b2911e8337151caec935908f653bc18e81cf0b460a840f48665041905ce0a18139033605cc0ba802f281a4e1a0cdc6950a3e06fa08bc0c306f60cec1d2838b0a5620149b191e3069619143d9831e807b0ea41e1834705da066c0c683df04760cd43a9847507860d1c17782ed06fa050c09c813f022e55a49ac952508de00f208bc117289e50349de85c8822f171ca0687990a6e172c1888117078e0dc41df846d0abe0f3a08bc31108be055cb2c86672892045c917825d0c02139a2e5c3e30f66053a2e3d3bd0b8e117c1f1814f0f420f4a22fc31102ae59640df922f0db6117a2e4c1bf0b8e06c41f1865f029d171e1e383af0f42097a0d8c3110361117e05182c486cb0d9422f964919e1117e32f865d194d0d9602d8cad0cca342a19ac3a92b51073e9779327039e46ca11dc23f29e900f62988517007a4d1a0d8c1652cb1060e1d489768237247c166844d0e5202fc199836b06d24d8426a83c7030612e2074c39109d60224a038743102e4d8c1e3883910d60acc11d83e3066a0d941b580e908be08d426a827d0d36140c08693ed0362277408d45c5a81a09f2268c77309a100ee43b83dd00764d9a273c14f0146139a222d1ed2672111499545c387d620443b84095812a3a6c3cf8e9c8b7f39745e08e991dc60e340c445bb8f5637c22d9d261255e03dc8bf457786060c3c262439387260b3c1ce829e87270e4c1c7826c8ab307cc38482a08a0b145c99143fd814a0ff226fc76d0ed609f20e2c6fb0389074619081d08397072c26f8cbd0d4233e226fc0890d3e3322268c7750205038e6628cf70d52343203ec0e300fa3b421a6c31b11610b2619685b3065d09a61d6864a8447240c9b182d683fb17bc31f40e781b23ba2071c07d01c636fa070c35d09bd017e18a954e80b70b2402d81431d4d016e164805b01c2017c7828505069a3c2a02fc0e1059241dc402936301ce3c2c9db805e81cf03841b587ab1e320b2409d940d18e60a4c73440e1979e0504164405b80b61eac78c405f827631ca02dc2c908f20b2426881fd1e0a3b5c77d831b091615842c4877501ce0044003804100b2017c39487410e7639a41c680e12b3e016c1108c730b0603343f282ff208e49ec8b8809b029e1524265806526ce171c9fc826881c30e34003848b0592158406180e118e6160c3f282ff0136053c9b39609098d039e16484d103fa3c142b085890eea1564acf82230e8a04ec24580e728b64ec408884c70b5e0fba2acc5610b121dd4a7793c912be16dc3a08111133e039c15f41fd83fa31cc26882c9281a05047348bcf06d60a4a268cf0b019603641a6c1fd18e6269c3db85771e2d07f609d82c8838316241a881ed03e2232c92d40d9819603640e081fd0f563cfa0fec34d014a269a0e0c0cb069a0e4409284d106d6269c052831b019e4edc05f80a30f6e20540a78f3d10b2) (ReplayFast.packedGroup 6 0x4d8c0018139281a07ac224957108cd03a600280fd0541034e07486c9034a009c07e80e901ce06940b7813908920e5c066806b0d92009c2af837503be0fcc10783190b0650244098815106224143fe885901a61dfc3aa81010596044c3b2833f036a06bc0f5820b1f2e07a2069c0e700d603a436481a5004e05bc1bb81390892083c2c19409102a21641cb80cd2c82026c1ba829309520fcc18c865701e207a47cb80d3043e07ac03185b5140903c6073806b01d206940b781390892083c2c194091026201c35f8475041903a600280e90541039e09f80150282108a04ac48b29a100563e08191012a1eac0c6801501ce372c772838f0282062403540e7831a005423e80e7281a05bc1828191076e05042df4015825e064404a818d0336162444b831b08fa11cc6e3813b029e319c02d8edd06ce02fc00a828f01e23ba20cdc18d0f5611f47794189863606220c8c0950f56063423e84731b8e3bcc02d8edd04a216246aa812f0792158c1c3813d07664e8c0b78c670d1219dc147850b01ce3ba444b8533029d04be0c6847d025d03c63a2816e812b1f040c6814100d6025446881911dba160c04a83b1031a23440788e150fc204ba078c095076206342c487990e5223440c880a305fe269c0b7940d1dd1025604a819b036e1eac7798ed9031a3b7c39380f0836f11f40c6419b88e606320c8c7ab032217f40c64191831a04ec0c688d10f82319a04ac7ab0322355c1db8095031a1eacad987c11de506460c688d103221f046aa41918f6e06341d883c911a21f04778418d800a1edc150417ba796004400988da82eb05d418b831107e105d61c1830f074905ce29a83fd069d03c60a0806a818353ec002406b86c205cc0bd817517860d840608ba70f822f0446895b316f20dc4128818d02de01ac5de846b171a005409d8b3e80d706340b7836102ea2f0c0608ba70f822f04ad98371063623445bc80f110d621549b187311186128c59f806b171906361b08175178603045d387c1178256cc1b888d116f20944a06841b0472175c05e8513248505ee3d58bc482eb0d843db817382862e9a0b7c16f1c8a05cc3db8e5e82e705bc72284c1027630fc0b981751cba56cc4688d371b3e50743a18e5682eb05bc3e08e4482e705bc72287ab1cc105be0a184c082d710d410b415187de59bc1f6412f8f6e3bc2095c13b0b7201d43a28168823b0474014c12b099e1c2409f82e30abe00a2095c0d1027213c409f940d05c60b6c2af851c823b1edc167411b869e13342998446821f568c0bb41098f3e12da07fc79f0f4e009a074c7b300e9034e33f816f0e3a2402068c79f04d90316266817f05c502060f6888502ee090a013c005010210ac01382a300ea031409a84d501a21eac13e40d186d612e422680d1021e0c0c1c6858f0f364b1422c82790d5e1acc186872909d61cf41bd80e909460b2c1f1826f02120f1c069816106fe22b407f410986d612e41c6844d01a21dd41819669090a094407884b510de135c3fe856514161d3c49a84110e2a026c08e40e986d60e34068873d06f60c0c42d8859116a21bc07883c701a607241f140d382c2230413a82a0818b009c151808100ea05a43484081804e001409c82a2805351dc498402780ea009c00284b9005200141f1813f09aa0c34051842c8053001425c802906f600140668307061a160ca0488150ffa58c423d82a08053001425c81fb07e613ac13e872f218a0c32013c0750256001434880050972033401c8303071a03141128f972be2247c166811b078e15c42268729061a096ca04954f0df24d8440b88150a4e122419f87fd10b24e6c0808a8309ba09d401483f902d6009c0408750818b001401c84b9060613ac069886b01e203141e3836b09aa02d44ee848511d21134031830d26fa0dec12a80e8818b001401c84b9060613ac069886b01e203341c680c5067e09bc130853b06f6103c40b881502c20dfc41c885901fe1ca439882c3089a0c343f78089094d03fe47c87f906062a0c0be80ff01360adc0ee86ff2b71034e002853c818b001427584b90072034c0668303071a0314118886b025d034e00284eb0972033401c8303071a04241a085252812034c40a9363089a2164435858b058e0b2c078817d0a061ca420781610fde1e642ca84208257001401c84b906060e3403a83e304e20d9c194893d0a6609f4226891f0b1613ac00a80c504a2149420782ff0e521d643f7879921a2059c0bb40758a32054415a8175085e03341cb812b00ea0c242c189c702e505d609c812b8a321edc20f4075829e054415a83e702560c7c183807482570ddc28c832507860e9c08c407582a20ad409c842f072e146409f82c506ea05d41bb831f02f60e8c1e181192cd20aec18485830256204c40a88070ffa2164b18824d00ea03ac0c64075800a401c06f807500b61afc1d7418d863e054415a84510e62044c08081b5037a060e93c87c924e905ee18f8139085e05d40a882b505aa05ec2289571102a21640db417b85aa054415a8139085e14640ba8119074e162c3cc87290eca216c40c840a82eb054415a80cd02e90546002815082eb04e4217415193b606940a784d902a205ce09f82c482a30c54141855f0232503409c815082af1e7c12f41178f3e027207ec79f042102ae0f195c103b500860a18003827e055c01080ab0006)))) (q (q (ReplayFast.packedGroup 6 0xce21f80328393167406991b682534574094915e83831e9413640298052094a0dfc0190d1d0076951801d01f311e423d8092803b03e4952917902d24a840df80f9254a45e4001929f02d24a844ac90630382113c22a84e101e648b42ce801c838303e4952917900064a7caaf81c0837f59fc92e40f9a2f206fc9508431027a4a7ca3d922d23b6019407c80f3253a49749f8920314264a4c20192a8838303cc91641bf8b3a024c214860f0dca4aa490185a728ce4ab40ea9293048e1e3c119826c837b06fc3db81bd0032135a0dfc3bb037b1f0423e805a83730e6c02f41b7933e176c3f793ed0a5206d60da81b7045e08ac93641b7a3f208b490041b5a4ca49dc11991fa80b301649e44053819e014a0d7c0a504e505c61bc8170835713b417c40ff81fe0a720d1c0650bed06560ca8c8703461f0462b41a3828612920cac47d094902ae09a80aa83271edc21b419186ea0dcc1b8418d86d202fa0c1c0770cca112a0bdc177275501162b08044821f0d441a2810e80071064001416d87b6000a030c061000505a620b8002827b105400141298826000a088c1070fb9037e2c180de81eb15f41da40f1827605a2029c58300a503b6370819281c706ecb1a40e182ee074a06fc39d08e100ce019841081b3179400740878026021a05cc003078a4fd414040ab85ae10da04fc0df00e902669d182bd0f05024e04f807480fb15ac2b3403fa90a0b5a00dc385043d00660d7800508f2000c23981412b6606ec1c38019003606dc04c813b27461e1c44b8677025202ac01f802f01d6063409e87f52c561b0c308807c807f00140a084790032006c0db8099112e11cc055838703761e1c9d1867702521c4434485a50276165c0d780032b661dcc01f878b096258ac07086430c22182c12382f10f2a024a055d3cb22de004c00380b9007d0266002859703760e1c3c381bb000a11e41c384730b8606dc00d801900060504ad987732746195c33b86890276000404c803f017a0ab490780ab0509026604c843f00224f8201fc1ab01ea15ca00dc0050b3a00142c3801908f211ccad981bb070e1dcc00d848b04fe0384076848709d200fc4aa952e807f000c27c86432c55006e0dd8387000a4e8c34486770b4a1e1c23c84730b86161c00c8003028256cc3b9801b0022483c21f854928261244472895b080a089a00dc00508e606ec2c38773070e4e8c33b81110d1216943c3813b08f2170c00c81af000656cc0fc801b0a9212440c1816d03ca02ac10c864106a258ac125946705b253d4078819125a5006e4e78219104a00fc4aa9467279e53bc3de93c908b6407c00d80e303964ca201fc003295618f4b15401983760e1c3c380050b2e00fc06c871b036e001423c8473028206ec1c3877301c2121c26381a30cae19dc0008549087e002400c80b881db06ec1c386892745036600285970376001423c838708e6170c01f81b700061dcc07085a50a924e8c33b843f0432002400882a912ea07640da962a807f06ec1c393a30a8606bc00295b3007e04f40e082c926fa0ca201fc005037606dc37a87330d1219dc0d795b3070e1dcc01f889706520cbc3fa81950d8601f690480d9299d00fe23985370cae1bd42a186ff08f2000c0a0863b0e4a0aac154803f043207b4361807d03061014b1586430c2213fc061920901b206e45c285931bbd03663e087a71b7d01f6001817b2c561904321861103a21b0c904807d0f8203646f2407d8d8601f4076934e836f167400241b5ac064f220d5c9710355068e0dd81a2835f050c0024191a63e4bac908804d264103de18e819081eb03d407b916883230c6c66d418da53207f41f741838a7e124c4a840df8b72051204fc6c9000a276c0c687b30306037c04f80050b720a8c00282f7027e13541f180a306560084a0684eb2a9611320c1c5b9000a1ecc15180df061a160c09f84d507c6028c0c68323030506362dc80050f660a8c04f83a701be04fc26a83e301460c342c183c306f216440c880210307599c25c40df813e0e9c1bb8ff7000a1ecc18685b9000a1ecc151809f074e069425c80cd027e13541bb83c306f6160ca048817102a20e442c80df031a08242758257046d037e002837b063a16e415184b9019a160ca0488150ffa58c40018813100e1894364825d0e4e18bc26b848501be113407587310305066e1fb800283230c344b484ea8233028c1cb80cd119a590204fc6c9000a046404f418d8f661642014c02909d505be2a5855f0aba15b426b412f8a2e03f634c80bd0a6205cc92b40f1863a0d32032c065000503a60748382816304ec0028139016103a63d2834a81cf58ac00140d387b2000a035c4dd0a42136a00ac27107220c3c1b385bc80070054001842300d611f4272406b802a000c211813b002a000c07488971bfe039c03580f11d1e1574378880526c63144069816f1cb23a42074c01500063a4c00a800301e23a3c21180e91d3a03f46ff87e107620ecc6d88c5108fa3a441e58e9881fb005400180e91d3a039c03588350ec605bca068e9481e300540018473084503a600180150f1a108c23e85ab1d31034e00a80030846039c035847d08e63a4474c8e8f07961c9c6d887f51a85017e051805e8007050c073806b01a607cc00282a10a562024426800302de1564498400381d2034c0f980e700d60014150852b100a) (q (ReplayFast.packedGroup 6 0x1d4aa6801d0b9a00dc00f934b251e4b0c2d38241005608048f9401f80f606a42e686350bc617842f3804f00ea553400e808f00be00dc016801f07c221d443e86c50fa6192430382410b4e4b042d491f0803f18d42f0804f00ea553424b801f20ba4a1a00fc07b0936125c0d485cd0c6a178c2f085e7009e01d4aa6801d00be16b49e48037005a007c05292c1246652fc907401f903a1b14025801f00d209042d391f0814b00b42e680a4806f460c8b991cb237e00dc2d38241003e20a49d093d507c20296386815c80eb01ec047863301261b6c00e847300b5017e03d808f0bce178c31981a900ea017c90f80e3240901d62f08075243501ee027808f0c6618d4049859d0bc2178ca7d85e70bca16b423981412c2a4f244b783dd241e4cbc95b81130406036c0529250809f18cc04985e10bca013c03d859d265d01ee31985e30bc217942f3808f009e53ec2ce92b72c9a1b6c101896f1b05013e31980930b3a18d4027813d011e179c95c81a90bc2049403d882110a6080c2f180cb2679013e02791b90bce013c8be808f035217848dd807b104621ec01b80558b3a18d42e680c6809f023c0eb85e70bc218d42e681a900aa013c8c89177232a00dc03d882310f61674063c517092e031a02ac81d011e179c2f086330b9a06a402a807b2a4e455a02ac07522fd013e0d486350c66178c2f085e7011e013c02a86c50d4e14041128d51230a023c2f08633035235448e480e3840601ec41088530197007436d85a0809f015402791cb006e056c40e86c50d4e14041128d51239d031e00e83e0811f179431a805f00725534ac9805f0c6a179401c86330bc616b49e480932c2a0f74003801302bd01d62ce809280bf1674099403983b64bf200ec05f064a178c2f080e3003a1ecc3e0803880bf017c31a84410bc218cc2d785ad00ea07140b680c708fe4f24008843f03a20794065808e83cb1fbc0a1810283a3161c27781430b3613442a4416d8c6a11040e2805f003a034c2f285e30cba19840b641c58bc2178c06040758bc2178c060801d0882017c03a86610cba18d406985e50bc605b60b683dd12de35c20b6c6330c6a11fa03ac5e10c6618d403a809280bf17842f180c10bc218d4099805f2c2a01d62ce812480bf04cc0a08075003a18cc099813b0cba00e44b78661088215ac0e2842506e20e4402f4125824a46fa099c633012501d622086330c6a050c23f401d8c6601d431a80d30bca17842f185ad0b6253ec0fb83dd03ca040c00e874f023f0f54065c1871aa1007631980750c6a178c2f281fb0bc253ec0f281030b1204ec0b685e703520c84179814f1aa2089400e804f019604f48d487c52395032e99f87c52601013e95e813d230d0076220807529f6276406981f707ba013c00e80cb230604f495d40cb8efa01f401c8f4907720744065404f80ea53ec4ec822507ba06a414880750282167408f81fd02664694027915683fb1df403e81d11e9107ee31980750c6a034c2f285e10bc616b4a7d81fa83ef01d479e814303ed07ee03a814305720f740fb8f3c823f047c5d941f78f6e3aea0e2c6c9038907ce08d8011279100ee245858700760f742d6811b00224f2427d84f90e8a4ec20f5d1cd0e3655020e8c0cf0afe017c051831513c60a5419c87fb0eaa531a0c6c31b03190716330821483634d0c99c8169237d06be2c394b7130e0a320c4d1bf265e000c9a1417d80b63cc43328d6882cf46fc099d32f024b04f499c411b8b5e0f9421f41138ab60dc4330856e816f0e0410987cd2b91027e24e80d3084d02163db830c80df13ac12a837a807f00fc0588144807f02b41d680e500de00fc0a2858f000a0f8ca0692c5089a1ca40fb80c3026500fe04280e500de1edc21b83f1007e14aa042c0e500de1edc1f8852b10121ff487f89e280df027c07280b700de1edc00283c709d609441c784b5010901be0a280b7000a10ac1da828700de0bd4080879b08a6199423d86e30336145499c410188ea109a05bc00501ca041c080842b0ed6157ca888437050e297c05b84530d0a127421381af11461fdc17a4101800a049c072836b000a1edc08982a3000a503422680bf134e09540804113800a0e3c1b5837f050e297c05b844d090a0624241825505620c842aa41018aaa026c0e840e58a8a031607284cd000a135406282e30162111c066830b0f3e0db40809409102a216404986b72c761ca4089817d048d04062b895f10125031609c80e5088e001406284d481cb039404940c58736049426681eb0f3e0c2c1b683a7060202242c19407102e205441c8859018a0cec1f9834f02360bfc7fa845c818b133411280c50eca08f419b40e582ce0dc401082e30272111c00284d50f3e06940e9836d06760394a06830108ba501c06788150ffa040423d806482cf059c23a835282cf008400284d5036204e4171800509aa199422381f3120618140b3800509aa1ca40e28709069d07161808089034a0fcc266833b019a07120b3c2e3000a13542a087550ebe1c24120834f02ce0fcc987824f067507ce1809363280e111a0c1c55d0d7e55e40c141eb899a033422341e98d3205cc05e9256807b00f4203840080d7580403541e5828601d20edd1a1027a4bda0ecc345294906f60de84268263098c09841d58aee12ec17e83f083a70de438541cf8ad229320e5c7a5096d) (ReplayFast.packedGroup 6 0xfea01bc0e500ca0c4401b816f014641ec378403780de039401f8393009e025a019c47d01020014038847d01020b4400b847b00ca00cc18e8139034a13c42678583019a405ca04403388fa0204002801f824e0b3a00bc47d002a11d419882eb086a02041d0847b003e1b9400b896f28f206da00fc47508fa005419882eb086a02041d0801708ea11f400a833105d610d404083a108f6007c1c58583042e0224a03869b102e1ba40db87d70cfe19cc285846503360eaa00fc47d08ea0cc4175843508f601bc3cd92c5044203c434d872901860eac0cd857b00d6118a00bc00506f60d2c3548217071604e4074401588f611d401986e3043a4f5c0d9847d006e0e1410f801500c6017200ac0330dc600dc1c2821f03e207bc1ab81350c9a01ec23a821d02c611ec9eb81771f6a06cc00b86e508fa00143649469012e22ac2e086150c26078402a801501c2037428a401589be009c09b8047003e00540e0403780f611d401986e3043a05547da847d0d9203940a2806f004e07546528037016211f4037807b00661b9402b407b88ea11ec01986e3043a4f5c7da81b308fa1b241bc81d3027204fc10f81f100ea265c02ed4f70a2a015202bc2790a4500ce041847d000a1a44041807b08ea11f401680a1016a04d42b48871036600cc2cc82f30ce63d9a019c02d015e0e14056847b065200cc0f086e702ee01742ef4033ab8a00b40d9856901660434052801100ae065c019858b0a52145493d4033a77e1e540bb8673006502964a889190a721e52050c79b08fa0514041c47d000a11d423d80a106460c9409f812f014a180ca008541027201c429b852d0b16020c07585290a2a55040da80a983ae1ba2052c0a1064a0c8c23e86c9027201d2050c0a104f605c2050c47d00ce1b240e98139027e01d203dc47d000a11d423d946700f656fc37581e1081a12ac373862d014205c4348407580ea009a050c02d0fde169c041873b2caa04c204bc2cf053e0bd42138313086d00de00f85dd006d01ee03d847b28ce11f4002809714d20584373961508424f04348409780f611f400280970142096434840a188f6052c15c409780f60ca2047c47d02a501ee23d847d0d920c8c09c8325004e01ec09f807480f75794aca854080eb039407f841d02320422015c47b08fa11d40168075000a00ac06987a5090900ae0168075000a00aa03ac47701a60a22025c005027e027c02580d30a99012e025848480df04e40378135007d01c6275811d04a501be0028a2280a70f1c12884ea809f028c264880710da0acc391806f04aa0702025c7a508ed011e1f1803787a61e941f84031857253dcb0a819c805b11d401b807508f614340258047005a09dc2ec803f064202dc2a9806500e246da016c03700ea11ec286804b0062011c01680530a5203ac09f832522e203940c88065009d01d6025847b08ea5884b2780370a1a011c056931700e31edc04f4053806e00b402381930f6e127422988e90975012e023804b027e00dc016877b0a621a6428887b7086e127422983f1019e029c945829724ad012e023877b006e14c428881e8806300b4025803701d614a402385110062180c1d3813f03be039443c83752cd205cc24c84a107e6013c7e98626806300dc016804b0a52144407580ad24f60ca4196816124c206a4141804724e607e436491d90062056422188208097011c3bd80370a22012c01f85d901f9012e038804b03f2011c01b802d027e0e1452a83d1086e127422982f5059e06f4241805280e301c401f85d9017901c601b85110096011c3bd802d027e295421b849d015a0bd416780890e0e487cacc921080ab1b94073404b8f6e011e00286c9004e012c016803700aa0edc01f844d090a0a8c1c889a7008e026c39480ef10e1012e01b802d0096015202fd2f70f124bf202ac005089a0a8c364802708561764010813f07c600a40dc80e4809700dc002844d090a00b4151859100960e44364802704a2096c275837b0b1a011c24f83e2809706342c840378d9200dca068026806f1edc48f803700aa017c0728381005a10dc24e82cf0aae1c1c03889dd05ae01d432b804a80eb205442c8813120a1dfc199940d00c612ec9be80cd066e0e0a038c055123e00b421b83b50446127438386050201017e02f8055006e00b40c98115007e157c1ba858b0f6e12ec17a83970e0e01d440988171032201c482883902160d64809877f014202a432b95f1059e022403883b506fe2774025407180e20814331865b03fe060411a4075abe20b5a02fc0550f6e127202ac0370b1600b41d395f1281a0ddc1f983c305ee04fc0728375009e11ec02a819509320bec0329407102a128406684f480ab0dd40d1404f87160e241498342806f1dec01b813f08f604ba025c063043d00de3bd85310d3202b4a06832908f61412016d2c502721b2409a812b01ca00fc0138375015a1edc24e84bb0bf6114a015c7a509ad007e0e584ba803b18cc049859d0c6a00b4a33801d0bca178c00f8761005500b631985ad003a025a015d1af262e04f498d401fa6664cf409e91c2803b017c047801f0456007200fc04f0c6a55342d693c92c2a178403a807b03ae179c31985cd03524654971926b253600b4079923b003e0a0c0ae882310f6015200fc5e50bc6209c1ee8092803b06a431a85e30bc2179c047804f00f6))) (q (ReplayFast.packedGroup 6 0x13204ec0970c3e00141238ddb009e00dc02d80f9013a37940cd9337088a4ce490b933b25ba4bf49eb821b0099027600280311b7616dc2d6850b0b75025e018800500be1834308802700d6091c90494ce80bf001407c801e80b34c0c1eb91a100aa05a485690af00be4bf402b84f300b1025606992db045a4cc2049d303234205a497e403f807e4c0a047c057011d005602b801f002a26ca03ac48b00e9023e02a8094811315d46f74085a60e1b34982403b9d76034c02d401b8076006a041c1af0035020608f801a80f7072400d4045808a006a03ad4d5003501ce3e5801a80e3054400d406f830e006a035c3d50035019e15f801a80c70f7400d405da6ce006a02bc587003501562b0801a80a7162400d404f88e6006a025c59b0035011e2cb801a807f4bdc00191a0806f06fc06a40338c16007a018c143003500b609d801a8057090c12493870b8100a60a0801a804f167400d40218866039a00fc641003a18e200dc0050125005e3e683ef023612fa00ac641003a190a006c01d0c81001600d801708fa001423a800d0d22103c0168015003e00841b780b5004e109c1f887090c0a240c9b180aa804f00140428005026a02b43a18120804311f400b801b000a003420784750f6e0bd40138426803700a400d801708fa11d408b879f051210d40c180208053006c00b847d001a055a00dc47d027e031400a801708ea003400d84fd05a20b94013c4350305006e00d847508fa003423d802700520eec1de83cd086a02240b580cd0d360414af28036805311f409f80c508ea009c1cd801b002e329400681910ed6079c014802b0306044421a82a68057041c2049473098500a623e813f018a0e9c00a801708ea0fcc7e9802909a6130c1988089049e3032014c1e70306052421a824f05d5009e23e813f018a005c23a800d004e0fcc09c838b087a0efc1278072804f11f401381390871009e00d847508fa04fc0628107002e329400681910ed604e421d843d077e0abc1ca827100ee19940f3843510ba223c225401b88ea11f400b813f194a031400a878d000a003423d806f034a00a4015803f014600cc1df870906b5005e23e800508ea1b2426b802700de006c15184eb006210ac0d2813f07c603142ae85ff089a503400b4031801a11f400283c70d92009c00d84eb00de0a8c186808908ea135c21a847b00a6037c13e940d089a00c40cd920a806f066c23640338de220149b1847d280e17fc04e940d08d100ae23e80c508ea001426b8ca502721764a06843d081217fc22b4021827e039200dc021011e005635b83b108fa0034002847508f63e4c12381f528ce005434b86e70bd64f0428a80e6802b3e4c1a486b7048e0ec4b05847d005a02c4006847b002a063c00d81cf0289006e7c983490d6e091c0549096802b1adc00a80212bca150406486e8802b0d241d886b72c1600b40588145016a15a44848175064e56ac0918165029a0efc1cc83cd225201947f3400d8066006c00686b702f5003623d800d28ce11d4019821d27ae005401b80e708fa006c016802b008e09e49689584808f11eca068514803700cc10e800d002a006c01bc47b2a75006e23e802b006600dc0068015003500de058864d0289006e37481a10c2e1b1c03781f100360512019c67f001a005423e802b0dc619cc0a9802d2b8a1e6c2cc8fd3033e001c968810e805700ac00a847508f611f409f81390d9200cc195806700e900ce09f80e502de04e4002802100e200fc01b86f105d61eec1c5402b88fa11ec006801508ea04e40d285a50066519c36480272b5e57a42a0811701fe153c032802a80670de40f68fa30746071c9ed402b8d92009cabf819f01a206840038089253204a48b1401784fa135c186831309d50036019813f006604d41c2801708f60194040847d000a00ac27582d109e20b3c2c18317001a094c05a802d03810036278800d008e03ec04d80a7024615a424c404789e2033c06682db099e50340e0402b8066005c23d847500ca11f4023802b231209541f880b50b3e027c8c6402b808e00cc09a801708f611d4032808108fa013c025850f016a00b42cf809700564672025c47d08f611d400b8033008e019402a80b5005a167c025404f84aa0bd402784368097012c8ae4055826a11ec23a806508fa0a9c21c804f22b5011e00a801708f601941418311065e011a027c255084e10d41168216808f407c8cd918b0dca08b48da4033802e11ec23a80650102005423e80050066011c0278283062201541938fd72336095425d405588fa11ec23a8005002a020400b8033008e015c23a847d01ca013c00b86c908f6001400a80810066011c0138375194a1dac0838065231204e48ac822928e606aa027c47d08f611d400280150102005c019804700ca013c18e805700aa462a02bc47b00ca11d423e817f09860be421a8139087613b410b822d22b5015600b847b08ea01948c4805708fa1b240028015010200cc023802722b208bc8cb86e3232a08743be805480af013c23e847b08ea001400a8081002e00cc0238065098a05fc09c850f22b101561549198809f11f4040801708f611d40328033000a0054023851b009e0954196919a809f146c23d80650aa20cb48c5404780de00dc4d6803f80de1024153850f087210d41cd8583025a085c40b86a90fae0f4c232940d0336) (q (ReplayFast.packedGroup 6 0xbc36d91bf24a603cc9434001804e003c07c8001007a024c36d86dd0daa06c49a285eb002500060148047004e000c02a804f000a03e4a33801729ee022ca77848b0022001c02293f9010e152425981eb000216944b981dd06c9005e023802700060154007804f000a03e400b801b000200dc9e482b90022023c24595fd0ee61522001c0f900060014019800301f2013c0028019003f00dc00f4019801e009c042800d8db61b549a4400b8db6059a001c02701f2013c00583eb001a000c07c804f00160fac00780f90db60622001c0f9009e002c1f58003001b03e4013803e8007002c0098003001e009c36a9344800703e4027800b07d6003c00686570006004e027800529da0064a48400d81f200340138188801b1b5c007400b801e001400593870026005c07c800d00071b7436893110c764bec00191a6801b003c002800b270e004c00b800d00424d449ab85e90eaa4d52010c6d5261e4c242f487552619005e36686db0dae4c2a009c5ad00bd0036002800b270e003c02780f9001a18ec0138016801b004c07c8005001a00f2009c0f9000a003400593870b5a003c2d393c909ee00a400980070176564c36a86dd2689002e2d785ad000a014c0058081277e0d1401081bb00a10086002800b00a64efc1a883450bda03e4006800f009e1a5400dc027040d005e9fa82068017012c07c80051aa2005c027801127f202041d887750016519ca7b824306ba13ca00bc0f929de002e013800b000a0082005c0530eea013c07c83ed0012001c9fc804329de002c0258548801703e402783ed001616c40028495002e138c040401781f2013c9fa863b001e02e436d81b0801f013c00280f9002e009401d803507ae4f5c10e8027008e00a4025800f27ea0fac1f687af0b5a4e1c004800727921dd49fc8043036215240898a750902062a007c04b008e00d400b804f000a03e400785ef095a0fbc004800727f2010c25e961928261dd41aa835f00561b0a007c03b018200b4013804f01f200d49eb821d002e1a6c018800500b6284c007805d00e61e2424681b102fa01f40818435042e006c15280888037001401d80c10062009c07c8017006a284c027800f00ba1e2408181b100e6123c246963727ae08742d68d5107d20204314874f00460cd40cc95cf03ba0cbc0d68364801f001407c803109a2012c0238027006a005c027800f095e4e1c6a883b10102006c2a485f906ba090c19a818f0106282a00dc017000a03e40278035001e3544112938701020ec42d68a1300760304016802727ae087401881f30036046c03681b11416004412183ff06ca513c16f80f700ca16cc8f3931f0386466a01ac027002e001401a802181f200cc01040358076009400b869b009e001407c83f529ee022ca778057002200b4014804b27f200d436194b91aa200cc0c48049008216940bb84f30f31012606b8098806b001400b804f01f200a401694f728ce0fd401d80250d3600c40ec80352702010401981888083016c089817d00fa10d42c18463113a201c83b874914ea026c03a403b802e013c00280f9006e522c9de83b100de00eca608695194606ec2848349004e5974010403b81f2013c0028017006e522c9de83b1003203b4a7685eb007600f601380208077519ca124025802e013c00280250076328c2f5801929d900ee07c8031009e00949eb8027043a012407a4025800a00c4759804f00b610d400b869b005a317410b8029004e160c07c8033004200fc1fa946729ee53bc8d1826b08c6010466d883f11420774362881b007a502401d818525b5005e0128097009e001402d80f9004e00a400b93d7004200fca3393c9048e010402680d3012a4cc499692db23d62e1403b8146809b009c0148017009e03e49eb8025012e008415c93c9007a519c12380052412377a01ec07500c60ab40434017800a009c01280970062013c02d80f9002e008401f94670572091c0ee9209198a013403289730032087403d808f1bbd005e002804b008e009c01280970062013c07c8017007a0894049805900ca01840339219266e4d148f792bf08c201a4100808d00fe099a033c16900d64ae202cd15522fe070c8de403d81f200140278031012e009401380470096005c01e809300b2019c0b49219045e4d12033d161045e470202cd33b045e485a01ec0f9000a013c0188097004e00b401280470096005c01e83d70052376c6dd8b85184a0dac02c8cc503c60bdc0338de5033602fc95c933700d7070c8f64067834e1204245818b1bbd01660328078807b0774904921d1989005ea3382b92792091c0ee8011000e0fbc1f6929900e216bc08d8059043a1d2c0269549012200f400b404d9b7605e46904025804e001402780370b6e16b404b803101f20094a33861b008e012c035802107d60fbc0048007087e010c0818773097a1e0a012d209004900f601e82c0804b091c0028097004a331402780f92bea4f5c8d1803e804b091c0028097009e016c07c809d009a019c6f2840d03ba00b401482f7099630945c2814f019e0092033c0550c3200146ed80311b7616dc02780f900ae1014021848b00ce030c2688549063610fc00480450136027c6f885810fce00b4612409f8b6e16b44cf8269276101361238005009e00dc2d6809700b603e41f58ddf01a64854996932f25b64cc48f592f7040a) (ReplayFast.packedGroup 2 0x7c80050006009c000800700125852003c001000a00b40138003009e03e4003803901b25254ac9802f0013122c00a400780020014013800f009e03e4003801f0019001e0008005005a011c013800300aa003c02780f90c82073400e801300160364a4a8009000e4fe402185490916)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40120 : (runProg 6 (evenMask 217) (s40120,get4 s40120 0) p40120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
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
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h44 h60 h64 h72 h80 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40120 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,Z6178,(R u1 Z5 1)⟩,⟨Z1107,Z4374,(R Z7064 u71 71),Z1107⟩,⟨Z1789,Z5201,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z5599,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z315,Z3644,Z6408,Z315⟩,⟨Z1304,(R Z4523 u103 103),(R Z7355 u44 44),Z1304⟩,⟨Z2083,(R Z5291 u103 103),Z2083,Z2083⟩,⟨Z2774,Z5697,Z2774,Z2774⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3868,(R Z6576 u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1418,Z4675,(R Z7657 u88 88),Z1418⟩,⟨Z2240,Z5404,Z2240,Z2240⟩,⟨(R u60 Z2947 60),Z5796,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z953,Z4233,(R Z6800 u68 68),Z953⟩,⟨(R u93 Z1532 93),Z5109,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2396 45),Z5502,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3202,(R Z5992 u68 68),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z6212,(R u65 Z32 65)⟩,⟨(R Z1146 u70 70),Z4407,(R Z7165 u71 71),(R Z1146 u70 70)⟩,⟨Z1846,Z5229,Z1846,Z1846⟩,⟨Z2628,Z5624,Z2628,Z2628⟩⟩,⟨⟨Z466,Z3688,(R Z6451 u88 88),Z466⟩,⟨Z1342,Z4551,(R Z7503 u88 88),Z1342⟩,⟨(R Z2159 u44 44),Z5314,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2796,Z5718,Z2796,Z2796⟩⟩,⟨⟨Z696,Z4126,(R Z6640 u44 44),Z696⟩,⟨Z1441,Z4714,(R Z7714 u44 44),Z1441⟩,⟨(R u45 Z2302 45),Z5427,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2994 u124 124),(R Z5819 u103 103),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z984,Z4270,(R (R (R Z6822 u44 44) u68 68) u88 88),Z984⟩,⟨(R u93 Z1580 93),Z5134,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z5523,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3266 64),(R (R Z6032 u70 70) u71 71),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨Z88,Z3546,Z6258,Z88⟩,⟨Z1192,Z4449,(R Z7229 u88 88),Z1192⟩,⟨Z1924,Z5249,Z1924,Z1924⟩,⟨(R Z2679 u124 124),Z5649,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),Z3741,(R Z6486 u88 88),(R Z511 u76 76)⟩,⟨Z1370,Z4602,(R Z7547 u44 44),Z1370⟩,⟨Z2181,Z5334,Z2181,Z2181⟩,⟨(R Z2836 u103 103),Z5738,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4164,Z6678,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1481 29),Z5064,Z7789,(R u29 Z1481 29)⟩,⟨(R u109 Z2323 109),Z5453,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3042,Z5852,Z3042,Z3042⟩⟩,⟨⟨Z1001,Z4314,(R (R Z6865 u44 44) u68 68),Z1001⟩,⟨(R u80 Z1644 80),Z5153,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2516 113),Z5542,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R (R Z6076 u44 44) u70 70),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3593,Z6352,(R u12 Z150 12)⟩,⟨Z1219,Z4493,(R Z7313 u44 44),Z1219⟩,⟨Z1996,Z5267,Z1996,Z1996⟩,⟨Z2750,Z5671,Z2750,Z2750⟩⟩,⟨⟨Z556,Z3800,Z6528,Z556⟩,⟨Z1396,(R Z4636 u103 103),(R Z7612 u44 44),Z1396⟩,⟨Z2217,Z5373,Z2217,Z2217⟩,⟨Z2867,Z5769,Z2867,Z2867⟩⟩,⟨⟨Z920,Z4194,(R (R (R Z6741 u44 44) u68 68) u71 71),Z920⟩,⟨(R u93 Z1498 93),Z5088,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z5477,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z5956 u68 68) u70 70),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4342,(R Z6960 u70 70),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1737,Z5174,Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z5571,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R (R Z6122 u71 71) u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R Z6187 u88 88),(R u65 Z20 65)⟩,⟨Z1116,Z4381,(R (R Z7100 u44 44) u71 71),Z1116⟩,⟨(R Z1813 u103 103),Z5206,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z5603,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z320,Z3653,Z6416,Z320⟩,⟨Z1316,Z4530,(R Z7379 u44 44),Z1316⟩,⟨(R u45 Z2096 45),Z5297,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2778,Z5703,Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3876,Z6584,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1422 60),Z4686,(R Z7673 u88 88),(R u60 Z1422 60)⟩,⟨Z2273,Z5411,Z2273,Z2273⟩,⟨(R u60 Z2959 60),Z5802,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z960,Z4238,(R (R Z6806 u68 68) u88 88),Z960⟩,⟨(R u93 Z1536 93),Z5114,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2411 109),Z5509,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3208 u128 128),(R (R Z6004 u44 44) u68 68),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z6220,(R u1 Z37 1)⟩,⟨Z1151,Z4416,Z7177,Z1151⟩,⟨Z1852,Z5234,Z1852,Z1852⟩,⟨Z2651,(R Z5628 u103 103),Z2651,Z2651⟩⟩,⟨⟨Z477,Z3712,(R Z6458 u88 88),Z477⟩,⟨Z1348,Z4568,(R Z7508 u88 88),Z1348⟩,⟨Z2165,(R Z5319 u103 103),Z2165,Z2165⟩,⟨Z2807,Z5723,Z2807,Z2807⟩⟩,⟨⟨(R Z746 u16 16),Z4138,(R Z6646 u44 44),(R Z746 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z4719,Z7725,(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2307 45),Z5434,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2999,(R Z5826 u103 103),Z2999,Z2999⟩⟩,⟨⟨Z989,Z4276,(R (R Z6826 u68 68) u88 88),Z989⟩,⟨(R u93 Z1590 93),Z5139,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2503 49),Z5527,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z6040 u70 70),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,(R Z6267 u44 44),(R u1 Z92 1)⟩,⟨(R (R Z1198 u71 71) u88 88),Z4454,Z7238,(R (R Z1198 u71 71) u88 88)⟩,⟨(R Z1946 u40 40),Z5253,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2705,(R Z5655 u103 103),Z2705,Z2705⟩⟩,⟨⟨(R u12 Z516 12),Z3760,Z6498,(R u12 Z516 12)⟩,⟨Z1382,Z4608,(R Z7568 u88 88),Z1382⟩,⟨Z2185,Z5339,Z2185,Z2185⟩,⟨Z2840,Z5743,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4171,Z6690,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),Z5069,(R Z7823 u44 44),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z5459,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3046 u124 124),Z5858,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z1005,Z4319,(R Z6874 u68 68),Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5158,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2520 113),Z5549,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3318,(R Z6084 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3613,Z6362,(R u1 Z195 1)⟩,⟨(R Z1225 u8 8),Z4497,(R Z7325 u44 44),(R Z1225 u8 8)⟩,⟨Z2003,Z5276,Z2003,Z2003⟩,⟨Z2757,Z5676,Z2757,Z2757⟩⟩,⟨⟨(R Z560 u76 76),Z3816,(R Z6544 u44 44),(R Z560 u76 76)⟩,⟨Z1406,(R Z4648 u103 103),(R Z7633 u88 88),Z1406⟩,⟨Z2223,Z5380,Z2223,Z2223⟩,⟨(R (R Z2888 u88 88) u128 128),Z5775,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z924,Z4204,(R (R Z6757 u44 44) u68 68),Z924⟩,⟨(R u29 Z1502 29),Z5096,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R Z5484 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3105,(R Z5964 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u29 Z1056 29),Z4349,(R Z6987 u70 70),(R u29 Z1056 29)⟩,⟨Z1758,Z5181,Z1758,Z1758⟩,⟨(R u113 Z2553 113),Z5577,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3366,(R Z6132 u71 71),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z6192,(R u65 Z24 65)⟩,⟨Z1120,Z4387,(R (R Z7121 u44 44) u71 71),Z1120⟩,⟨Z1818,Z5213,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z5610,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3672,Z6430,(R u65 Z434 65)⟩,⟨Z1325,Z4536,Z7390,Z1325⟩,⟨(R u109 Z2121 109),Z5302,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,(R Z5709 u103 103),Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3881,Z6592,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1427 12),Z4695,(R Z7678 u88 88),(R u12 Z1427 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5418,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2978,Z5807,Z2978,Z2978⟩⟩,⟨⟨Z969,Z4247,(R (R Z6811 u44 44) u68 68),Z969⟩,⟨(R u29 Z1556 29),(R Z5119 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R Z5513 u103 103),Z2435,Z2435⟩,⟨Z3237,(R Z6012 u68 68),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,Z6238,(R u1 Z41 1)⟩,⟨Z1160,Z4426,(R Z7208 u44 44),Z1160⟩,⟨(R u104 Z1861 104),(R Z5239 u103 103),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2666,Z5637,Z2666,Z2666⟩⟩,⟨⟨Z502,Z3719,(R Z6470 u88 88),Z502⟩,⟨Z1355,Z4587,Z7516,Z1355⟩,⟨Z2172,Z5326,Z2172,Z2172⟩,⟨Z2817,(R Z5727 u103 103),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z757 80),Z4146,Z6658,(R u80 Z757 80)⟩,⟨(R u29 Z1468 29),Z4732,(R Z7750 u44 44),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z5441,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3009 60),(R Z5833 u103 103),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z993,Z4294,(R Z6833 u68 68),Z993⟩,⟨(R u93 Z1594 93),Z5143,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z5532,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3274 64),(R (R Z6054 u70 70) u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3569,Z6274,(R u1 Z102 1)⟩,⟨Z1203,Z4466,(R Z7250 u44 44),Z1203⟩,⟨(R u104 Z1953 104),Z5258,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2719 113),Z5659,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3765,Z6511,(R u12 Z522 12)⟩,⟨Z1386,(R Z4623 u103 103),Z7578,Z1386⟩,⟨Z2189,Z5352,Z2189,Z2189⟩,⟨(R u64 Z2845 64),Z5749,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4176,Z6704,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z5074,Z7833,(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z5464,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3050 u124 124),Z5865,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z1009,Z4327,(R Z6903 u70 70),Z1009⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5163,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z5554,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R Z6092 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z255,Z3619,Z6378,Z255⟩,⟨(R u29 Z1255 29),Z4510,(R Z7332 u88 88),(R u29 Z1255 29)⟩,⟨(R u104 Z2070 104),Z5280,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2763,(R Z5682 u103 103),Z2763,Z2763⟩⟩,⟨⟨Z564,Z3830,Z6552,Z564⟩,⟨Z1410,Z4656,(R Z7640 u88 88),Z1410⟩,⟨Z2231,Z5388,Z2231,Z2231⟩,⟨Z2916,Z5784,Z2916,Z2916⟩⟩,⟨⟨Z929,Z4212,(R (R Z6772 u44 44) u68 68),Z929⟩,⟨(R u29 Z1508 29),Z5101,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z5492,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z5976 u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u93 Z1077 93),Z4355,(R (R Z7017 u44 44) u70 70),(R u93 Z1077 93)⟩,⟨Z1762,Z5186,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z5583,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3375,(R Z6146 u71 71),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,Z6200,(R u65 Z28 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4398,(R (R Z7152 u44 44) u71 71),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1834,Z5221,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z5619,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3679,Z6440,(R u65 Z447 65)⟩,⟨Z1330,Z4546,Z7495,Z1330⟩,⟨Z2146,Z5308,Z2146,Z2146⟩,⟨Z2786,Z5713,Z2786,Z2786⟩⟩,⟨⟨(R Z692 u16 16),Z3886,(R Z6632 u44 44),(R Z692 u16 16)⟩,⟨(R u60 Z1431 60),Z4704,Z7691,(R u60 Z1431 60)⟩,⟨(R u45 Z2297 45),Z5422,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,Z5813,Z2990,Z2990⟩⟩,⟨⟨Z979,Z4255,(R Z6815 u68 68),Z979⟩,⟨(R u29 Z1566 29),Z5127,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2474 80),Z5519,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3260 u128 128),(R Z6020 u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R Z6248 u88 88),(R u65 Z69 65)⟩,⟨Z1172,Z4436,(R Z7220 u44 44),Z1172⟩,⟨Z1894,Z5245,Z1894,Z1894⟩,⟨(R Z2675 u124 124),Z5643,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z506 u76 76),Z3733,(R Z6478 u88 88),(R Z506 u76 76)⟩,⟨Z1359,Z4595,(R Z7532 u44 44),Z1359⟩,⟨Z2177,Z5330,Z2177,Z2177⟩,⟨Z2828,Z5733,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4156,Z6666,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1473 29),Z5060,(R Z7777 u44 44),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z5445,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3025,Z5845,Z3025,Z3025⟩⟩,⟨⟨Z997,Z4306,(R (R Z6849 u44 44) u68 68),Z997⟩,⟨(R u64 Z1621 64),Z5148,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2512 113),Z5537,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3278 64),(R Z6062 u70 70),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,Z6284,(R u65 Z129 65)⟩,⟨Z1210,Z4472,Z7280,Z1210⟩,⟨Z1967,Z5262,Z1967,Z1967⟩,⟨Z2737,Z5666,Z2737,Z2737⟩⟩,⟨⟨Z550,Z3793,Z6518,Z550⟩,⟨Z1392,(R Z4628 u103 103),Z7586,Z1392⟩,⟨(R Z2212 u44 44),Z5368,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2853,Z5760,Z2853,Z2853⟩⟩,⟨⟨Z904,Z4186,(R (R Z6735 u68 68) u71 71),Z904⟩,⟨(R u93 Z1494 93),(R Z5080 u103 103),Z7844,(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R Z5473 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z5879 u70 70),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z1030,Z4334,(R (R Z6925 u44 44) u70 70),Z1030⟩,⟨Z1723,(R Z5168 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2529 49),(R Z5561 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3337,(R Z6106 u71 71),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3635,Z6390,(R Z268 u8 8)⟩,⟨(R u93 Z1286 93),Z4518,(R Z7341 u88 88),(R u93 Z1286 93)⟩,⟨(R u104 (R u72 Z2074 72) 104),(R Z5286 u103 103),(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨Z2770,Z5689,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z579 12),Z3858,Z6560,(R u12 Z579 12)⟩,⟨Z1414,Z4666,(R Z7646 u88 88),Z1414⟩,⟨Z2236,(R Z5396 u103 103),Z2236,Z2236⟩,⟨(R u113 Z2933 113),(R Z5791 u103 103),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z933,Z4219,(R (R Z6794 u68 68) u88 88),Z933⟩,⟨(R u93 Z1528 93),Z5105,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z5497,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z5984 u68 68) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1095,Z4366,(R Z7055 u71 71),Z1095⟩,⟨Z1782,Z5193,Z1782,Z1782⟩,⟨(R u49 Z2577 49),Z5593,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3432,(R Z6156 u71 71),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3439,Z6179,(R u1 Z8 1)⟩,⟨Z1108,Z4378,(R (R Z7083 u71 71) u88 88),Z1108⟩,⟨Z1791,Z5202,Z1791,Z1791⟩,⟨(R u49 Z2588 49),(R Z5600 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z316,Z3645,Z6410,Z316⟩,⟨Z1307,(R Z4524 u103 103),(R Z7363 u44 44),Z1307⟩,⟨(R u45 Z2084 45),Z5292,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2775,Z5698,Z2775,Z2775⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3873,Z6578,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u12 Z1419 12),Z4676,(R (R Z7667 u44 44) u88 88),(R u12 Z1419 12)⟩,⟨Z2241,Z5407,Z2241,Z2241⟩,⟨(R u60 Z2949 60),Z5797,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z954,Z4234,(R Z6801 u68 68),Z954⟩,⟨(R u93 Z1533 93),Z5110,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2397 45),Z5504,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3205 u128 128),(R Z5994 u68 68),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z6214,(R u65 Z34 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4408,Z7174,(R (R Z1147 u70 70) u88 88)⟩,⟨Z1847,Z5230,Z1847,Z1847⟩,⟨(R u60 Z2645 60),(R Z5625 u103 103),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u12 Z471 12),Z3707,(R Z6452 u88 88),(R u12 Z471 12)⟩,⟨Z1344,Z4552,(R (R Z7505 u44 44) u88 88),Z1344⟩,⟨(R Z2160 u44 44),Z5316,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2797,Z5719,Z2797,Z2797⟩⟩,⟨⟨(R Z722 u70 70),Z4130,(R Z6642 u44 44),(R Z722 u70 70)⟩,⟨Z1444,Z4715,(R Z7715 u44 44),Z1444⟩,⟨(R u45 Z2303 45),Z5430,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2995 u124 124),(R Z5822 u103 103),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z985,Z4271,(R (R Z6823 u68 68) u88 88),Z985⟩,⟨(R u93 Z1581 93),Z5136,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),(R Z5524 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3267 64),(R Z6034 u70 70),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,Z6260,(R u1 Z89 1)⟩,⟨(R (R Z1195 u71 71) u88 88),Z4450,(R (R Z7231 u44 44) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z1931,(R Z5250 u103 103),Z1931,Z1931⟩,⟨(R Z2680 u124 124),Z5652,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z512,Z3756,(R Z6488 u88 88),Z512⟩,⟨Z1375,Z4603,Z7558,Z1375⟩,⟨Z2182,Z5335,Z2182,Z2182⟩,⟨(R Z2837 u103 103),Z5739,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4166,Z6680,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1483 29),(R Z5065 u103 103),(R Z7818 u44 44),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z5454,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3043,Z5853,Z3043,Z3043⟩⟩,⟨⟨Z1002,Z4315,(R (R Z6866 u44 44) u68 68),Z1002⟩,⟨(R (R Z1654 u88 88) u128 128),Z5155,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2517 113),(R Z5543 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z6078 u70 70),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3594,(R Z6354 u88 88),(R u12 Z155 12)⟩,⟨(R Z1222 u8 8),Z4494,Z7318,(R Z1222 u8 8)⟩,⟨(R Z1998 u40 40),Z5271,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2752,Z5673,Z2752,Z2752⟩⟩,⟨⟨Z557,Z3801,Z6534,Z557⟩,⟨Z1401,(R Z4642 u103 103),(R Z7613 u44 44),Z1401⟩,⟨Z2218,Z5376,Z2218,Z2218⟩,⟨(R u104 Z2869 104),Z5770,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z921,Z4196,(R (R Z6742 u68 68) u71 71),Z921⟩,⟨(R u93 Z1499 93),Z5089,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z5479,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u60 Z3067 60),(R (R Z5958 u68 68) u71 71),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z4344,(R (R Z6971 u70 70) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1749,Z5177,Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z5572,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,(R (R Z6124 u71 71) u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,Z6189,(R u65 Z21 65)⟩,⟨Z1117,Z4382,(R (R Z7109 u71 71) u88 88),Z1117⟩,⟨(R Z1814 u103 103),Z5207,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z5604,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3656,(R Z6424 u44 44),(R Z321 u8 8)⟩,⟨Z1321,Z4531,(R Z7380 u44 44),Z1321⟩,⟨(R u109 Z2110 109),Z5298,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,Z5704,Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3878,Z6586,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z4687,(R Z7674 u88 88),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2279,Z5413,Z2279,Z2279⟩,⟨(R u60 Z2961 60),Z5803,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z962,Z4239,(R Z6807 u68 68),Z962⟩,⟨Z1553,Z5116,Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z5510,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3209,(R Z6006 u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,Z6222,(R u1 Z38 1)⟩,⟨Z1154,Z4418,(R Z7181 u44 44),Z1154⟩,⟨(R u104 Z1855 104),Z5235,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2660,(R Z5631 u103 103),Z2660,Z2660⟩⟩,⟨⟨Z478,Z3715,(R Z6460 u88 88),Z478⟩,⟨Z1349,Z4572,(R Z7509 u88 88),Z1349⟩,⟨Z2166,Z5322,Z2166,Z2166⟩,⟨Z2809,Z5724,Z2809,Z2809⟩⟩,⟨⟨(R Z747 u16 16),Z4140,(R Z6648 u44 44),(R Z747 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z4720,(R Z7734 u44 44),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2312 45),(R Z5435 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3003 60),(R Z5828 u103 103),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z990,Z4278,(R Z6829 u68 68),Z990⟩,⟨(R u93 Z1591 93),(R Z5140 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z5528,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z6046 u70 70),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R Z6268 u44 44),(R u1 Z99 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4455,(R Z7241 u44 44),(R (R Z1199 u71 71) u88 88)⟩,⟨(R Z1948 u40 40),Z5254,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2708 113),Z5656,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z517 12),Z3761,Z6500,(R u12 Z517 12)⟩,⟨Z1383,Z4616,(R (R Z7571 u44 44) u88 88),Z1383⟩,⟨Z2186,Z5341,Z2186,Z2186⟩,⟨Z2841,Z5745,Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4172,Z6692,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1487 93),Z5071,(R Z7824 u44 44),(R u93 Z1487 93)⟩,⟨Z2329,Z5460,Z2329,Z2329⟩,⟨(R Z3047 u124 124),Z5859,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1006,Z4320,(R Z6875 u68 68),Z1006⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5159,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z5550,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3319,(R Z6086 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z218,Z3614,Z6366,Z218⟩,⟨(R Z1226 u8 8),Z4499,Z7327,(R Z1226 u8 8)⟩,⟨(R u104 Z2067 104),(R Z5277 u103 103),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2758,Z5678,Z2758,Z2758⟩⟩,⟨⟨(R Z561 u76 76),Z3818,Z6546,(R Z561 u76 76)⟩,⟨Z1407,Z4650,(R (R Z7636 u44 44) u88 88),Z1407⟩,⟨Z2224,Z5381,Z2224,Z2224⟩,⟨Z2893,Z5779,Z2893,Z2893⟩⟩,⟨⟨Z925,Z4206,(R Z6766 u68 68),Z925⟩,⟨(R u29 Z1503 29),Z5097,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),(R Z5486 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5966 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u29 Z1057 29),Z4350,(R (R Z6994 u44 44) u70 70),(R u29 Z1057 29)⟩,⟨Z1759,Z5182,Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z5579,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3370,(R Z6134 u71 71),Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z6194,(R u65 Z25 65)⟩,⟨Z1121,Z4388,(R Z7126 u71 71),Z1121⟩,⟨Z1821,Z5217,Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z5612,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3674,Z6434,(R u65 Z440 65)⟩,⟨Z1327,Z4538,(R Z7489 u88 88),Z1327⟩,⟨(R u109 Z2122 109),Z5303,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,Z5710,Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3882,Z6594,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1428 60),Z4696,(R Z7680 u88 88),(R u60 Z1428 60)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5419,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2979,Z5809,Z2979,Z2979⟩⟩,⟨⟨Z970,Z4248,(R Z6812 u68 68),Z970⟩,⟨(R u29 Z1557 29),Z5122,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5515,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3255,(R Z6014 u68 68),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,Z6242,(R u1 Z42 1)⟩,⟨Z1167,Z4427,Z7210,Z1167⟩,⟨(R Z1868 u68 68),Z5241,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2667,Z5638,Z2667,Z2667⟩⟩,⟨⟨Z503,Z3721,(R Z6472 u88 88),Z503⟩,⟨Z1356,Z4588,Z7517,Z1356⟩,⟨Z2174,Z5327,Z2174,Z2174⟩,⟨Z2818,(R Z5728 u103 103),Z2818,Z2818⟩⟩,⟨⟨(R Z776 u71 71),Z4147,Z6660,(R Z776 u71 71)⟩,⟨(R u29 Z1469 29),Z5057,(R Z7751 u44 44),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z5442,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3011,(R Z5837 u103 103),Z3011,Z3011⟩⟩,⟨⟨Z994,Z4296,(R Z6834 u68 68),Z994⟩,⟨(R u93 Z1595 93),Z5144,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),Z5533,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z6056 u70 70) u88 88),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,Z6276,(R u1 Z103 1)⟩,⟨Z1205,Z4467,(R Z7273 u44 44),Z1205⟩,⟨Z1956,Z5259,Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z5661,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z524,Z3767,Z6512,Z524⟩,⟨Z1388,(R Z4624 u103 103),(R Z7581 u44 44),Z1388⟩,⟨Z2209,Z5353,Z2209,Z2209⟩,⟨Z2847,Z5752,Z2847,Z2847⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4182,(R (R Z6717 u68 68) u70 70),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),Z5077,Z7835,(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z5468,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3051,Z5868,Z3051,Z3051⟩⟩,⟨⟨Z1017,Z4328,(R Z6906 u70 70),Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z5555,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,(R Z6094 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z256,Z3620,Z6382,Z256⟩,⟨(R u29 Z1267 29),Z4512,(R (R Z7336 u44 44) u88 88),(R u29 Z1267 29)⟩,⟨(R u104 (R u72 Z2071 72) 104),Z5281,(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨Z2764,(R Z5683 u103 103),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z567 12),Z3840,Z6554,(R u12 Z567 12)⟩,⟨Z1411,Z4658,(R Z7641 u88 88),Z1411⟩,⟨Z2232,Z5389,Z2232,Z2232⟩,⟨(R u113 Z2921 113),Z5785,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z930,Z4213,(R Z6774 u68 68),Z930⟩,⟨(R u29 Z1509 29),Z5102,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z5493,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z5978 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),Z4356,(R Z7028 u70 70),(R u93 Z1082 93)⟩,⟨Z1763,Z5188,Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z5587,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3382,(R Z6148 u71 71),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R Z6206 u44 44),(R u65 Z29 65)⟩,⟨(R Z1143 u88 88),Z4402,(R (R Z7153 u44 44) u71 71),(R Z1143 u88 88)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5224,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2616 113),Z5620,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3680,Z6442,Z459⟩,⟨Z1333,Z4547,Z7496,Z1333⟩,⟨Z2156,Z5309,Z2156,Z2156⟩,⟨Z2787,Z5715,Z2787,Z2787⟩⟩,⟨⟨(R Z693 u16 16),Z4122,(R Z6634 u44 44),(R Z693 u16 16)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z4706,(R Z7698 u44 44),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2298 45),(R Z5423 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2991,Z5816,Z2991,Z2991⟩⟩,⟨⟨Z980,Z4258,(R (R Z6818 u68 68) u88 88),Z980⟩,⟨(R u29 Z1567 29),Z5129,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5520,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R Z3261 u128 128),(R Z6022 u68 68),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,Z6251,(R u65 Z70 65)⟩,⟨Z1173,(R Z4439 u103 103),Z7222,Z1173⟩,⟨(R u109 Z1905 109),Z5246,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2676 u124 124),Z5645,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),Z3735,(R Z6480 u88 88),(R Z507 u76 76)⟩,⟨Z1360,Z4596,Z7534,Z1360⟩,⟨Z2178,Z5331,Z2178,Z2178⟩,⟨Z2831,Z5734,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4159 u103 103),Z6668,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1474 29),Z5061,(R Z7778 u44 44),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z5449,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3037,Z5846,Z3037,Z3037⟩⟩,⟨⟨Z998,Z4310,(R Z6851 u68 68),Z998⟩,⟨(R u64 Z1624 64),Z5150,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2513 113),Z5538,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3279 64),(R Z6066 u70 70),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,Z6286,(R u65 Z130 65)⟩,⟨Z1212,Z4476,Z7285,Z1212⟩,⟨(R Z1975 u70 70),Z5263,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2743,Z5667,Z2743,Z2743⟩⟩,⟨⟨Z551,Z3794,Z6520,Z551⟩,⟨Z1393,(R Z4631 u103 103),(R Z7590 u44 44),Z1393⟩,⟨(R Z2213 u44 44),Z5369,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u64 Z2855 64),(R Z5763 u103 103),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z906,Z4187,(R (R (R Z6736 u68 68) u71 71) u88 88),Z906⟩,⟨(R u93 Z1495 93),Z5083,Z7846,(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z5474,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z5927 u44 44),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4336,(R (R Z6947 u70 70) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1725,(R Z5170 u103 103),Z1725,Z1725⟩,⟨(R u49 Z2530 49),(R Z5562 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3339,(R Z6114 u71 71),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3639,(R Z6402 u88 88),(R Z269 u8 8)⟩,⟨(R u93 Z1287 93),Z4519,(R Z7346 u44 44),(R u93 Z1287 93)⟩,⟨(R u104 (R u72 Z2075 72) 104),(R Z5287 u103 103),(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨Z2771,Z5692,Z2771,Z2771⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3860,Z6562,(R (R u12 Z586 12) u16 16)⟩,⟨Z1415,Z4668,(R Z7648 u88 88),Z1415⟩,⟨Z2237,Z5398,Z2237,Z2237⟩,⟨(R u113 Z2934 113),(R Z5792 u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z934,(R Z4223 u103 103),(R Z6795 u68 68),Z934⟩,⟨(R u93 Z1529 93),Z5106,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2393 45),Z5498,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3158,(R Z5986 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z1096,Z4367,(R (R Z7056 u71 71) u88 88),Z1096⟩,⟨Z1783,Z5194,Z1783,Z1783⟩,⟨(R u49 Z2578 49),Z5594,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3433,Z6170,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z6182,(R u1 Z18 1)⟩,⟨Z1111,Z4379,(R (R Z7088 u44 44) u71 71),Z1111⟩,⟨Z1811,Z5203,Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z5601,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z317,Z3649,Z6412,Z317⟩,⟨Z1309,Z4526,(R Z7377 u44 44),Z1309⟩,⟨(R u45 Z2089 45),Z5293,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2776,Z5700,Z2776,Z2776⟩⟩,⟨⟨Z618,Z3874,Z6580,Z618⟩,⟨(R u60 Z1420 60),Z4678,(R (R Z7668 u44 44) u88 88),(R u60 Z1420 60)⟩,⟨Z2269,Z5408,Z2269,Z2269⟩,⟨(R u60 Z2950 60),Z5798,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z957,Z4235,(R Z6802 u68 68),Z957⟩,⟨(R u93 Z1534 93),Z5111,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2398 45),Z5505,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3206 u128 128),(R Z5996 u68 68),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z6216,Z35⟩,⟨Z1148,Z4414,Z7175,Z1148⟩,⟨(R u104 Z1849 104),Z5231,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u60 Z2646 60),(R Z5626 u103 103),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u12 Z472 12),Z3708,(R Z6454 u88 88),(R u12 Z472 12)⟩,⟨Z1346,Z4553,(R Z7506 u88 88),Z1346⟩,⟨Z2161,Z5317,Z2161,Z2161⟩,⟨Z2803,Z5720,Z2803,Z2803⟩⟩,⟨⟨Z724,Z4134,(R Z6644 u44 44),Z724⟩,⟨Z1450,Z4716,(R Z7716 u44 44),Z1450⟩,⟨(R u45 Z2304 45),Z5431,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2996 u124 124),(R Z5823 u103 103),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z986,Z4273,(R (R Z6824 u68 68) u88 88),Z986⟩,⟨(R u93 Z1582 93),Z5137,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),Z5525,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 Z3268 64),(R Z6036 u70 70),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,(R Z6265 u44 44),(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),Z4451,(R Z7232 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,Z5251,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z5653,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3758,Z6494,(R u12 Z513 12)⟩,⟨Z1380,Z4604,Z7559,Z1380⟩,⟨Z2183,Z5336,Z2183,Z2183⟩,⟨(R Z2838 u103 103),Z5741,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4167,Z6682,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1484 93),Z5067,(R Z7819 u44 44),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z5455,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3044,Z5855,Z3044,Z3044⟩⟩,⟨⟨Z1003,Z4316,(R (R Z6867 u44 44) u68 68),Z1003⟩,⟨Z1659,Z5156,Z1659,Z1659⟩,⟨(R u113 Z2518 113),Z5546,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3284 64),(R Z6080 u70 70),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3595,(R Z6356 u88 88),(R u12 Z161 12)⟩,⟨Z1223,Z4495,(R Z7320 u88 88),Z1223⟩,⟨(R Z1999 u40 40),Z5272,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2754,Z5674,Z2754,Z2754⟩⟩,⟨⟨Z558,Z3810,Z6536,Z558⟩,⟨Z1402,(R Z4643 u103 103),(R Z7614 u44 44),Z1402⟩,⟨Z2220,Z5377,Z2220,Z2220⟩,⟨(R u104 Z2872 104),Z5773,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z922,Z4198,(R Z6748 u68 68),Z922⟩,⟨Z1500,Z5091,Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z5480,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z5960 u68 68) u71 71),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z1042,Z4346,(R (R (R Z6975 u44 44) u70 70) u88 88),Z1042⟩,⟨Z1755,Z5178,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z5573,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,(R Z6126 u71 71),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z6190,(R u65 Z22 65)⟩,⟨Z1118,Z4383,(R (R (R Z7111 u44 44) u71 71) u88 88),Z1118⟩,⟨Z1815,Z5208,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z5606,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3661,Z6426,(R Z323 u8 8)⟩,⟨Z1322,Z4534,(R Z7381 u44 44),Z1322⟩,⟨(R u109 Z2115 109),Z5299,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,Z5707,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3879,Z6588,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1424,Z4690,(R Z7675 u88 88),Z1424⟩,⟨(R Z2289 u124 124),Z5414,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u60 Z2962 60),Z5805,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z967,Z4240,(R Z6808 u68 68),Z967⟩,⟨(R u29 Z1554 29),Z5117,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z5511,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3211,(R Z6008 u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z6226,(R u1 Z39 1)⟩,⟨Z1155,Z4420,(R Z7203 u88 88),Z1155⟩,⟨(R u104 Z1856 104),Z5236,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2661,Z5633,Z2661,Z2661⟩⟩,⟨⟨Z491,Z3716,(R (R Z6466 u44 44) u88 88),Z491⟩,⟨Z1353,Z4576,(R Z7510 u88 88),Z1353⟩,⟨Z2170,Z5323,Z2170,Z2170⟩,⟨Z2810,(R Z5725 u103 103),Z2810,Z2810⟩⟩,⟨⟨(R Z748 u16 16),Z4142,Z6654,(R Z748 u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),Z4730,(R Z7748 u44 44),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2313 109),Z5438,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3005 60),(R Z5830 u103 103),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z991,Z4290,(R Z6830 u68 68),Z991⟩,⟨(R u93 Z1592 93),Z5141,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z5530,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3272 64),(R Z6048 u70 70),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,Z6270,(R u1 Z100 1)⟩,⟨(R Z1200 u71 71),Z4456,Z7243,(R Z1200 u71 71)⟩,⟨Z1949,Z5256,Z1949,Z1949⟩,⟨(R u113 Z2713 113),Z5657,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3763,(R Z6508 u44 44),(R u12 Z518 12)⟩,⟨Z1384,Z4619,(R Z7572 u88 88),Z1384⟩,⟨Z2187,Z5347,Z2187,Z2187⟩,⟨(R u64 Z2842 64),Z5746,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4174,Z6694,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1488 93),Z5072,(R Z7825 u44 44),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z5462,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3048 u124 124),Z5862,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z1007,Z4322,(R Z6876 u68 68),Z1007⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5160,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z5552,Z2522,Z2522⟩,⟨Z3320,(R Z6088 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3615,Z6368,(R u65 Z239 65)⟩,⟨(R Z1227 u8 8),Z4506,Z7328,(R Z1227 u8 8)⟩,⟨(R u104 Z2068 104),Z5278,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2760,Z5679,Z2760,Z2760⟩⟩,⟨⟨(R Z562 u76 76),Z3821,Z6548,(R Z562 u76 76)⟩,⟨Z1408,Z4654,(R Z7637 u88 88),Z1408⟩,⟨Z2225,Z5383,Z2225,Z2225⟩,⟨(R u49 Z2895 49),Z5781,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z926,Z4210,(R Z6768 u68 68),Z926⟩,⟨(R u29 Z1505 29),Z5098,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z5489,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5968 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u93 Z1070 93),Z4351,(R (R Z7002 u44 44) u70 70),(R u93 Z1070 93)⟩,⟨Z1760,Z5183,Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z5580,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3372,(R Z6136 u71 71),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z6196,(R u65 Z26 65)⟩,⟨Z1128,(R Z4392 u103 103),(R (R Z7130 u44 44) u71 71),Z1128⟩,⟨Z1822,Z5218,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z5613,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3675,Z6436,(R u65 Z441 65)⟩,⟨Z1328,Z4539,Z7490,Z1328⟩,⟨Z2133,Z5305,Z2133,Z2133⟩,⟨Z2784,Z5711,Z2784,Z2784⟩⟩,⟨⟨Z671,Z3883,Z6596,Z671⟩,⟨(R u60 (R u12 Z1429 12) 60),Z4702,Z7688,(R u60 (R u12 Z1429 12) 60)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5420,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2982,Z5810,Z2982,Z2982⟩⟩,⟨⟨Z971,Z4250,(R Z6813 u68 68),Z971⟩,⟨(R u29 Z1564 29),Z5123,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2468 80),Z5516,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3258 u128 128),(R Z6016 u68 68),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,Z6244,(R u1 Z44 1)⟩,⟨Z1169,Z4432,Z7212,Z1169⟩,⟨(R u45 Z1873 45),Z5242,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2670,Z5639,Z2670,Z2670⟩⟩,⟨⟨Z504,Z3722,(R Z6474 u88 88),Z504⟩,⟨Z1357,(R Z4591 u103 103),Z7520,Z1357⟩,⟨Z2175,Z5328,Z2175,Z2175⟩,⟨Z2820,(R Z5730 u103 103),Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4152,Z6662,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1470 29),Z5058,Z7761,(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z5443,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3012,Z5838,Z3012,Z3012⟩⟩,⟨⟨Z995,Z4298,(R Z6835 u68 68),Z995⟩,⟨Z1604,Z5146,Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R Z5534 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z6058 u70 70),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z6278,(R u1 Z104 1)⟩,⟨Z1206,Z4470,(R Z7274 u44 44),Z1206⟩,⟨(R u104 Z1961 104),(R Z5260 u103 103),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2731,Z5662,Z2731,Z2731⟩⟩,⟨⟨Z525,Z3773,Z6514,Z525⟩,⟨Z1390,(R Z4626 u103 103),Z7582,Z1390⟩,⟨(R Z2210 u44 44),Z5358,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 Z2849 64),Z5756,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z883,Z4183,(R (R (R Z6724 u44 44) u68 68) u70 70),Z883⟩,⟨(R u93 Z1492 93),Z5078,Z7837,(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z5469,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z5871,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z1019,Z4332,(R Z6907 u70 70),Z1019⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5166 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z5557,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3333,(R Z6096 u70 70),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z265,Z3632,Z6384,Z265⟩,⟨Z1278,Z4515,(R Z7337 u88 88),Z1278⟩,⟨(R u104 (R u72 Z2072 72) 104),Z5283,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨Z2768,(R Z5685 u103 103),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z568 12),Z3854,Z6556,(R u12 Z568 12)⟩,⟨Z1412,Z4659,(R Z7643 u88 88),Z1412⟩,⟨Z2234,(R Z5392 u103 103),Z2234,Z2234⟩,⟨(R u113 Z2927 113),Z5788,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z931,Z4216,(R Z6777 u68 68),Z931⟩,⟨(R u29 Z1510 29),Z5103,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2384 45),Z5494,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5980 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u93 Z1083 93),Z4362,(R Z7029 u70 70),(R u93 Z1083 93)⟩,⟨Z1765,Z5189,Z1765,Z1765⟩,⟨Z2575,Z5589,Z2575,Z2575⟩,⟨Z3385,(R Z6150 u71 71),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,(R Z6208 u44 44),(R u65 Z30 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4403,(R (R Z7154 u44 44) u71 71),(R (R Z1144 u70 70) u88 88)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5226,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2617 113),Z5621,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3682,Z6444,(R u12 Z460 12)⟩,⟨Z1335,Z4548,(R Z7501 u88 88),Z1335⟩,⟨(R Z2157 u44 44),Z5312,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2791,Z5716,Z2791,Z2791⟩⟩,⟨⟨(R Z694 u16 16),Z4123,(R Z6636 u44 44),(R Z694 u16 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z4707,Z7699,(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2299 45),Z5424,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,(R Z5817 u103 103),Z2992,Z2992⟩⟩,⟨⟨Z981,Z4260,(R (R Z6819 u68 68) u88 88),Z981⟩,⟨(R u29 Z1568 29),(R Z5130 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5521,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3263,(R Z6024 u68 68),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3543,Z6252,(R u65 Z71 65)⟩,⟨Z1174,Z4442,Z7224,Z1174⟩,⟨(R u109 Z1906 109),Z5247,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2677,Z5646,Z2677,Z2677⟩⟩,⟨⟨(R Z508 u76 76),Z3737,(R Z6482 u88 88),(R Z508 u76 76)⟩,⟨Z1368,Z4598,Z7536,Z1368⟩,⟨Z2179,(R Z5332 u103 103),Z2179,Z2179⟩,⟨(R Z2834 u103 103),Z5736,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z813 80),Z4162,Z6674,(R u80 Z813 80)⟩,⟨(R u29 Z1476 29),Z5062,(R Z7779 u44 44),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),Z5450,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3038,Z5848,Z3038,Z3038⟩⟩,⟨⟨Z999,Z4312,(R (R Z6863 u44 44) u68 68),Z999⟩,⟨(R Z1627 u16 16),Z5151,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2514 113),Z5540,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3280 64),(R Z6068 u70 70),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3589,Z6288,(R (R Z139 u68 68) u71 71)⟩,⟨Z1214,(R Z4484 u103 103),(R Z7308 u88 88),Z1214⟩,⟨Z1990,Z5264,Z1990,Z1990⟩,⟨Z2748,Z5668,Z2748,Z2748⟩⟩,⟨⟨Z554,Z3795,Z6524,Z554⟩,⟨Z1394,(R Z4632 u103 103),(R Z7598 u44 44),Z1394⟩,⟨(R Z2214 u44 44),Z5371,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u64 Z2858 64),(R Z5764 u103 103),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z907,Z4188,(R (R Z6738 u68 68) u71 71),Z907⟩,⟨(R u93 Z1496 93),Z5084,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z5475,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u60 Z3061 60),Z5942,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4338 u103 103),(R Z6948 u70 70),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1735,(R Z5171 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z5567,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3341,(R Z6118 u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3641,(R Z6404 u88 88),(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),Z4520,Z7350,(R u93 Z1292 93)⟩,⟨(R u104 (R u72 Z2076 72) 104),(R Z5288 u103 103),(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨Z2772,Z5693,Z2772,Z2772⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3861,Z6564,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u12 Z1416 12),Z4670,(R (R Z7653 u44 44) u88 88),(R u12 Z1416 12)⟩,⟨Z2238,Z5399,Z2238,Z2238⟩,⟨Z2942,(R Z5794 u103 103),Z2942,Z2942⟩⟩,⟨⟨Z936,(R Z4224 u103 103),(R Z6797 u68 68),Z936⟩,⟨(R u93 Z1530 93),(R Z5107 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2394 45),Z5499,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3169 64),(R Z5988 u68 68),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z1101,Z4368,(R Z7057 u71 71),Z1101⟩,⟨Z1787,Z5199,Z1787,Z1787⟩,⟨(R u49 Z2579 49),Z5597,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3434,Z6171,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R Z6186 u88 88),(R u65 Z19 65)⟩,⟨Z1114,Z4380,(R (R Z7095 u71 71) u88 88),Z1114⟩,⟨(R Z1812 u103 103),Z5204,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z5602,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z319,Z3651,Z6414,Z319⟩,⟨Z1310,Z4527,(R Z7378 u44 44),Z1310⟩,⟨(R u45 Z2090 45),Z5294,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2777,Z5701,Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3875,Z6582,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1421 12),Z4679,(R (R Z7669 u44 44) u88 88),(R u12 Z1421 12)⟩,⟨Z2270,Z5410,Z2270,Z2270⟩,⟨(R u60 Z2958 60),Z5801,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z959,Z4236,(R Z6803 u68 68),Z959⟩,⟨(R u93 Z1535 93),Z5113,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),Z5508,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3207 u128 128),(R (R Z6002 u44 44) u68 68),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z6218,(R u1 Z36 1)⟩,⟨Z1149,Z4415,(R Z7176 u88 88),Z1149⟩,⟨(R u104 Z1850 104),Z5233,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u60 Z2648 60),(R Z5627 u103 103),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u12 Z475 12),Z3710,(R Z6456 u88 88),(R u12 Z475 12)⟩,⟨Z1347,Z4564,(R Z7507 u88 88),Z1347⟩,⟨(R Z2162 u44 44),Z5318,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2805,Z5721,Z2805,Z2805⟩⟩,⟨⟨(R Z745 u16 16),Z4136,(R Z6645 u44 44),(R Z745 u16 16)⟩,⟨(R Z1460 u76 76),Z4718,Z7718,(R Z1460 u76 76)⟩,⟨(R u45 Z2306 45),Z5432,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2998 u124 124),(R Z5824 u103 103),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z988,Z4274,(R (R Z6825 u68 68) u88 88),Z988⟩,⟨(R u93 Z1583 93),Z5138,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2498 49),Z5526,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z6038 u70 70),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,(R Z6266 u44 44),(R u1 Z91 1)⟩,⟨(R (R Z1197 u71 71) u88 88),Z4452,(R Z7235 u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R Z1945 u40 40),Z5252,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2687 49),Z5654,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u12 Z515 12),Z3759,Z6496,(R u12 Z515 12)⟩,⟨Z1381,Z4607,(R Z7567 u88 88),Z1381⟩,⟨Z2184,Z5338,Z2184,Z2184⟩,⟨(R Z2839 u103 103),Z5742,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4170,Z6684,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z5068,(R Z7820 u44 44),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z5457,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3045,Z5856,Z3045,Z3045⟩⟩,⟨⟨Z1004,Z4318,(R Z6869 u68 68),Z1004⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5157 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z5547,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,(R Z6082 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3596,Z6358,(R Z164 u8 8)⟩,⟨(R Z1224 u8 8),Z4496,Z7323,(R Z1224 u8 8)⟩,⟨(R Z2001 u40 40),Z5273,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2756,Z5675,Z2756,Z2756⟩⟩,⟨⟨(R Z559 u76 76),Z3813,(R Z6542 u44 44),(R Z559 u76 76)⟩,⟨Z1404,(R Z4647 u103 103),Z7625,Z1404⟩,⟨Z2222,Z5378,Z2222,Z2222⟩,⟨(R u104 Z2878 104),Z5774,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z923,Z4202,(R Z6751 u68 68),Z923⟩,⟨(R u29 Z1501 29),Z5093,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R Z5483 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u60 (R Z3076 u44 44) 60),(R Z5962 u68 68),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨(R u29 Z1044 29),Z4347,(R (R Z6985 u44 44) u70 70),(R u29 Z1044 29)⟩,⟨Z1756,Z5179,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z5576,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,(R Z6130 u71 71),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,Z6191,(R u65 Z23 65)⟩,⟨Z1119,Z4384,(R (R Z7113 u71 71) u88 88),Z1119⟩,⟨(R Z1817 u103 103),Z5209,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z5607,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3671,Z6428,(R u1 Z408 1)⟩,⟨Z1323,Z4535,Z7389,Z1323⟩,⟨(R u109 Z2116 109),Z5301,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,Z5708,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3880,Z6590,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u12 Z1425 12),Z4694,(R Z7676 u88 88),(R u12 Z1425 12)⟩,⟨(R Z2290 u76 76),Z5417,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2965,Z5806,Z2965,Z2965⟩⟩,⟨⟨Z968,Z4246,(R Z6809 u68 68),Z968⟩,⟨(R u29 Z1555 29),Z5118,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),Z5512,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3216 64),(R Z6010 u68 68),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z6228,(R u1 Z40 1)⟩,⟨Z1158,Z4422,Z7204,Z1158⟩,⟨Z1858,Z5238,Z1858,Z1858⟩,⟨Z2664,Z5634,Z2664,Z2664⟩⟩,⟨⟨Z492,Z3718,(R (R Z6468 u44 44) u88 88),Z492⟩,⟨Z1354,Z4584,(R Z7515 u44 44),Z1354⟩,⟨Z2171,Z5325,Z2171,Z2171⟩,⟨Z2815,(R Z5726 u103 103),Z2815,Z2815⟩⟩,⟨⟨Z750,Z4144,Z6656,Z750⟩,⟨(R (R Z1465 u76 76) u124 124),Z4731,(R Z7749 u44 44),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),Z5439,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3006 60),(R Z5831 u103 103),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z992,Z4293,(R (R Z6832 u44 44) u68 68),Z992⟩,⟨(R u93 Z1593 93),Z5142,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z5531,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3273 64),(R Z6050 u70 70),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3568,Z6272,(R u1 Z101 1)⟩,⟨Z1202,Z4462,Z7244,Z1202⟩,⟨(R u104 Z1951 104),Z5257,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2714 113),Z5658,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3764,Z6510,(R u12 Z519 12)⟩,⟨Z1385,Z4620,(R Z7576 u88 88),Z1385⟩,⟨Z2188,Z5348,Z2188,Z2188⟩,⟨Z2844,Z5748,Z2844,Z2844⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4175,Z6696,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),Z5073,(R Z7828 u44 44),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z5463,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3049 u124 124),Z5864,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z1008,Z4326,(R Z6878 u68 68),Z1008⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5161,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z5553,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,(R Z6090 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3616,(R Z6374 u44 44),(R (R Z244 u70 70) u71 71)⟩,⟨Z1254,Z4508,Z7330,Z1254⟩,⟨(R u104 (R u72 Z2069 72) 104),Z5279,(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨Z2762,(R Z5681 u103 103),Z2762,Z2762⟩⟩,⟨⟨(R Z563 u76 76),Z3829,Z6550,(R Z563 u76 76)⟩,⟨Z1409,Z4655,(R Z7638 u88 88),Z1409⟩,⟨Z2229,Z5385,Z2229,Z2229⟩,⟨(R u49 Z2913 49),Z5782,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z927,Z4211,(R Z6770 u68 68),Z927⟩,⟨(R u29 Z1506 29),Z5100,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),Z5490,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z5974 u68 68),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u93 Z1076 93),Z4352,(R (R Z7016 u44 44) u70 70),(R u93 Z1076 93)⟩,⟨Z1761,Z5185,Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z5582,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3373,(R (R Z6142 u44 44) u71 71),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,Z6198,(R u65 Z27 65)⟩,⟨Z1139,Z4394,(R (R Z7138 u44 44) u71 71),Z1139⟩,⟨Z1828,Z5220,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z5618,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3677,Z6438,(R u65 Z446 65)⟩,⟨Z1329,Z4540,(R Z7494 u44 44),Z1329⟩,⟨Z2136,Z5306,Z2136,Z2136⟩,⟨Z2785,Z5712,Z2785,Z2785⟩⟩,⟨⟨Z689,Z3885,(R Z6630 u44 44),Z689⟩,⟨(R u12 Z1430 12),Z4703,(R Z7690 u44 44),(R u12 Z1430 12)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5421,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2989,Z5812,Z2989,Z2989⟩⟩,⟨⟨Z972,Z4254,(R Z6814 u68 68),Z972⟩,⟨(R u29 Z1565 29),Z5126,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5517,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R Z3259 u128 128),(R Z6018 u68 68),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3539,(R Z6246 u88 88),(R u1 Z45 1)⟩,⟨Z1171,Z4434,Z7216,Z1171⟩,⟨(R u45 Z1879 45),Z5243,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2673,Z5642,Z2673,Z2673⟩⟩,⟨⟨Z505,Z3724,(R Z6476 u88 88),Z505⟩,⟨Z1358,Z4594,(R Z7524 u44 44),Z1358⟩,⟨Z2176,Z5329,Z2176,Z2176⟩,⟨Z2822,(R Z5731 u103 103),Z2822,Z2822⟩⟩,⟨⟨(R u80 Z806 80),Z4155,Z6664,(R u80 Z806 80)⟩,⟨(R u29 Z1472 29),Z5059,(R Z7776 u44 44),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z5444,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3018,Z5843,Z3018,Z3018⟩⟩,⟨⟨Z996,Z4300,(R (R Z6841 u44 44) u68 68),Z996⟩,⟨Z1606,Z5147,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z5536,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z6060 u70 70),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,Z6280,(R u65 Z128 65)⟩,⟨Z1208,Z4471,(R Z7275 u44 44),Z1208⟩,⟨(R u104 Z1962 104),Z5261,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2734,(R Z5664 u103 103),Z2734,Z2734⟩⟩,⟨⟨Z531,Z3774,Z6516,Z531⟩,⟨Z1391,(R Z4627 u103 103),Z7583,Z1391⟩,⟨(R Z2211 u44 44),Z5363,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 Z2851 64),Z5757,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z894,Z4184,(R (R Z6726 u68 68) u70 70),Z894⟩,⟨(R u93 Z1493 93),Z5079,Z7838,(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z5472,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 Z3054 60),(R Z5875 u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z1024,Z4333,(R Z6914 u70 70),Z1024⟩,⟨Z1712,(R Z5167 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z5558,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3335,(R Z6102 u71 71),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z267,Z3633,Z6386,Z267⟩,⟨(R u93 Z1281 93),Z4516,(R Z7339 u88 88),(R u93 Z1281 93)⟩,⟨(R u104 Z2073 104),Z5284,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2769,Z5688,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z573 12),Z3856,Z6558,(R u12 Z573 12)⟩,⟨Z1413,Z4660,(R (R Z7645 u44 44) u88 88),Z1413⟩,⟨Z2235,(R Z5393 u103 103),Z2235,Z2235⟩,⟨(R u113 Z2928 113),(R Z5790 u103 103),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z932,Z4218,(R Z6793 u68 68),Z932⟩,⟨(R u93 Z1527 93),Z5104,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z5495,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z5982 u68 68) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1091,Z4364,(R Z7050 u71 71),Z1091⟩,⟨Z1770,Z5192,Z1770,Z1770⟩,⟨(R u49 Z2576 49),(R Z5590 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3388,(R Z6154 u71 71),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3489,Z6210,(R u65 Z31 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4404,(R (R Z7155 u44 44) u71 71),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u104 Z1845 104),(R Z5227 u103 103),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2626,Z5623,Z2626,Z2626⟩⟩,⟨⟨Z465,Z3684,(R Z6450 u88 88),Z465⟩,⟨Z1337,Z4550,(R Z7502 u88 88),Z1337⟩,⟨(R Z2158 u44 44),Z5313,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2795,(R Z5717 u103 103),Z2795,Z2795⟩⟩,⟨⟨(R Z695 u16 16),Z4124,(R Z6638 u44 44),(R Z695 u16 16)⟩,⟨Z1440,Z4708,(R Z7712 u44 44),Z1440⟩,⟨(R u45 Z2300 45),Z5426,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2993 u124 124),(R Z5818 u103 103),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z983,Z4265,(R (R Z6820 u68 68) u88 88),Z983⟩,⟨(R u29 Z1569 29),Z5133,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z5522,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z6030 u70 70) u71 71),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3545,Z6254,(R (R Z87 u68 68) u70 70)⟩,⟨Z1187,Z4446,(R Z7227 u88 88),Z1187⟩,⟨(R Z1920 u103 103),Z5248,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2678 u124 124),Z5648,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z3738,(R Z6484 u88 88),(R Z509 u76 76)⟩,⟨Z1369,Z4599,(R Z7546 u44 44),Z1369⟩,⟨Z2180,Z5333,Z2180,Z2180⟩,⟨Z2835,Z5737,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4163,Z6676,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1477 29),Z5063,Z7788,(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z5452,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3041,Z5849,Z3041,Z3041⟩⟩,⟨⟨Z1000,Z4313,(R (R Z6864 u44 44) u68 68),Z1000⟩,⟨(R u80 Z1638 80),Z5152,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2515 113),Z5541,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R (R Z6074 u44 44) u70 70),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3591,Z6350,(R u12 Z149 12)⟩,⟨Z1216,Z4492,Z7309,Z1216⟩,⟨Z1995,Z5266,Z1995,Z1995⟩,⟨Z2749,Z5670,Z2749,Z2749⟩⟩,⟨⟨Z555,Z3799,Z6527,Z555⟩,⟨Z1395,(R Z4635 u103 103),Z7599,Z1395⟩,⟨Z2215,Z5372,Z2215,Z2215⟩,⟨(R Z2863 u40 40),(R Z5767 u103 103),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z908,Z4190,(R (R Z6739 u68 68) u71 71),Z908⟩,⟨(R u93 Z1497 93),Z5087,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z5476,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z5954 u68 68) u70 70),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R Z1039 u68 68),(R Z4340 u103 103),(R (R Z6952 u44 44) u70 70),(R Z1039 u68 68)⟩,⟨Z1736,Z5173,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z5568,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,(R Z6120 u71 71),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z314,Z3642,Z6406,Z314⟩,⟨(R u93 Z1293 93),(R Z4522 u103 103),Z7351,(R u93 Z1293 93)⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z5290 u103 103),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z2773,Z5694,Z2773,Z2773⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3866,(R Z6574 u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u60 Z1417 60),Z4671,(R Z7654 u88 88),(R u60 Z1417 60)⟩,⟨Z2239,Z5403,Z2239,Z2239⟩,⟨Z2946,(R Z5795 u103 103),Z2946,Z2946⟩⟩,⟨⟨Z941,Z4228,(R (R Z6799 u44 44) u68 68),Z941⟩,⟨(R u93 Z1531 93),Z5108,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z5501,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3183,(R Z5990 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z1105,Z4372,(R (R Z7061 u44 44) u71 71),Z1105⟩,⟨Z1788,(R Z5200 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2586 49),Z5598,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3436,Z6172,Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40120 ok40120)

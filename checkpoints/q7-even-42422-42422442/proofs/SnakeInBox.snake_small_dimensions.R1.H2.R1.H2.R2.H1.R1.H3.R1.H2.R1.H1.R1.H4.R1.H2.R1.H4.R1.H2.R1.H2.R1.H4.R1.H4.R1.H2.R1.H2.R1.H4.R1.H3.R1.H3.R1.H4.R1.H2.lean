import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s19435 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913531800387648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716705222821) (lf 7822284277342989189172) (lf 101716705222821) (lf 101716705222821)) (node (lf 1071978770662473870) (lf 9076770944255903072278) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 140204310323415)) (node (node (lf 900812293645844612) (lf 819734304535265296) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416622097) (lf 1144024264971518024) (lf 35737416622097) (lf 35737416622097)) (node (lf 5973401685) (lf 9003074054247129382960) (lf 5973401685) (lf 5973401685)) (lf 3482023)) (node (node (lf 954848892909928580) (lf 9371864809538799108124) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543157) (lf 8560036922513145774088) (lf 4362543157) (lf 4362543157)) (lf 1843417) (lf 3350935)) (node (node (lf 123155906789520) (lf 9298167911833444024360) (lf 123155906789520) (lf 123155906789520)) (node (lf 8412670172895966150788) (lf 8707836057283482812428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108407095464) (lf 89619862257680))) (node (node (node (lf 872488965) (lf 116561319690324) (lf 872488965) (lf 872488965)) (node (lf 3154468875) (lf 9371954894725486215220) (lf 3154468875) (lf 3154468875)) (node (lf 1744981) (lf 7231952429390097743908) (lf 1744981) (lf 1744981)) (lf 7852597305)) (node (node (lf 7527046286980976582794) (lf 9298113855443775946768) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783081) (lf 9372081014206750490710) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311374647496) (lf 7969885260326791331908) (lf 119311374647496) (lf 119311374647496)) (lf 3522833)) (node (node (lf 118209782210711) (lf 774706004842872862) (lf 118209782210711) (lf 118209782210711)) (node (lf 11585104751532353863706) (lf 8707745983091911983112) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 1990819) (lf 3375437)) (node (node (lf 99517413531813) (lf 7896071249239915102252) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 9002893891570336563214) (lf 57729259970569) (lf 57729259970569)) (lf 139104127590605) (lf 89620667564060))) (node (node (node (lf 11074183301) (lf 139651063988336) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 9371954895824997842998) (lf 11611185293) (lf 11611185293)) (node (lf 119311307415701) (lf 7969786164642314584102) (lf 119311307415701) (lf 119311307415701)) (lf 2089087)) (node (node (lf 9346855575561) (lf 9297870667660967264284) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622757) (lf 6789041405042750504968) (lf 12416622757) (lf 12416622757)) (node (lf 6241820701) (lf 9003074066341757288518) (lf 6241820701) (lf 6241820701)) (lf 3473695)) (node (node (lf 1261056277933637652) (lf 918821192918990878) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4228309039) (lf 6051198665889813790732) (lf 4228309039) (lf 4228309039)) (lf 15906676901) (lf 3309923)) (node (node (lf 8486322021408760414342) (lf 1135001672419770412) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012101) (lf 8707538824106122330132) (lf 15638012101) (lf 15638012101)) (lf 1144045712696983726) (lf 810740302842593320))) (node (node (node (lf 11208302727) (lf 8264898028930557345808) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 954868681635692608) (lf 97318524477583) (lf 97318524477583)) (node (lf 122610110881991) (lf 7969822198936891752496) (lf 122610110881991) (lf 122610110881991)) (lf 8523620417)) (node (node (lf 1187981) (lf 9297969746852769595420) (lf 1187981) (lf 1187981)) (node (lf 93696104703966975552176150) (lf 6789077433839769534472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8523603999) (lf 3457325)) (node (node (lf 10551960965571011592206) (lf 8264925063722461151272) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 7305703363693911605260) (lf 1614019) (lf 1614019)) (lf 16040911047) (lf 3187075)) (node (node (lf 31338833158153) (lf 900815590502498350) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249052438445024641036) (lf 8707836061681529323540) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 68727329169461) (lf 864790095440904244)))) (node (node (node (node (lf 1335429) (lf 1135012670153392192) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 9371810779537410097204) (lf 128105521160357) (lf 128105521160357)) (node (lf 1843401) (lf 6789149506826970382372) (lf 1843401) (lf 1843401)) (lf 1144050111280365750)) (node (node (lf 9597722763) (lf 7896071233846752313360) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672361) (lf 9371900864724097204300) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288981) (lf 8560172056890246201400) (lf 6510288981) (lf 6510288981)) (lf 3211529)) (node (node (lf 954862087519248516) (lf 9298122869240100470812) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 532537) (lf 6789194527430081380360) (lf 532537) (lf 532537)) (lf 106994141370981130044981282) (lf 3178821)) (node (node (lf 123158188490896) (lf 8264925065921484406828) (lf 123158188490896) (lf 123158188490896)) (node (lf 98531217821732469624815622) (lf 9003083041655174840332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 130857723322570) (lf 1134986279256612880))) (node (node (node (lf 2483134469) (lf 123158389456992) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 7379562420672666271798) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 8707691955289546227748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 729145)) (node (node (lf 25839664226311) (lf 9298167898639304491024) (lf 25839664226311) (lf 25839664226311)) (node (lf 797232803100295312) (lf 1144052852273938544) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 761939) (lf 8560262135479863541828) (lf 761939) (lf 761939)) (lf 3424537)) (node (node (lf 963870385950048390) (lf 810734801861902366) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2072769) (lf 8707754990291166740488) (lf 2072769) (lf 2072769)) (lf 7047258181) (lf 3375445)) (node (node (lf 8412490009117514285188) (lf 9371810775139363586092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532535098123517960) (lf 8560262105793049591822) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1067481769849749676) (lf 1134992876326379548))) (node (node (node (lf 1105927) (lf 7084252365015470014480) (lf 1105927) (lf 1105927)) (node (lf 26941189349391) (lf 7822320312737077985344) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470204565) (lf 8560118003799113007142) (lf 134704470204565) (lf 134704470204565)) (lf 17114775774)) (node (node (lf 1224988445433233416) (lf 7084324429206577840156) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025317) (lf 8781289765007005958152) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101305045) (lf 8781713147352444665944) (lf 15101305045) (lf 15101305045)) (lf 3195173)) (node (node (lf 253979) (lf 963857189192777758) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 7969660049559096819724) (lf 8523341871) (lf 8523341871)) (lf 1892455) (lf 3309929)) (node (node (lf 31338833174565) (lf 8264952088618760306734) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 7969786154746709934100) (lf 128106595131529) (lf 128106595131529)) (lf 7584210993) (lf 1134999476013858856))) (node (node (node (lf 11208417415) (lf 7822194185559232315408) (lf 11208417415) (lf 11208417415)) (node (lf 96768768655502) (lf 9298122889031309770816) (lf 96768768655502) (lf 96768768655502)) (node (lf 118211661586583) (lf 9002839867066505691184) (lf 118211661586583) (lf 118211661586583)) (lf 8389533793)) (node (node (lf 11879456905) (lf 7527136358968959959068) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 6493992579054663139336) (lf 135801968320663) (lf 135801968320663)) (lf 15101321375) (lf 3391797)) (node (node (lf 122056462221454) (lf 8264961092519480180776) (lf 122056462221454) (lf 122056462221454)) (node (lf 1613893) (lf 9002803818478277361676) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 3506557)) (node (node (lf 57728186064937) (lf 9298077843139431333934) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758931085) (lf 9076861015148939018260) (lf 13758931085) (lf 13758931085)) (lf 139104664330421) (lf 1135006073083625524)))) (node (node (node (node (lf 1335431) (lf 963880282359513160) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 9298077846437966217268) (lf 128104984289417) (lf 128104984289417)) (node (lf 15101173905) (lf 6789194542823244169252) (lf 15101173905) (lf 15101173905)) (lf 974965)) (node (node (lf 42333143965709) (lf 9371810759746200797200) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416572945) (lf 1135019264605814860) (lf 35737416572945) (lf 35737416572945)) (node (lf 794713) (lf 8560181064089500958776) (lf 794713) (lf 794713)) (lf 3178765)) (node (node (lf 5838659603) (lf 1134992876326748188) (lf 5838659603) (lf 5838659603)) (node (lf 106115288719529) (lf 7231952413996934955016) (lf 106115288719529) (lf 106115288719529)) (lf 1876163) (lf 3162439)) (node (node (lf 1368227) (lf 7084360466799689891884) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 7969786151448175050766) (lf 48933166964805) (lf 48933166964805)) (lf 62129722466349) (lf 756694358065217564))) (node (node (node (lf 4630814725) (lf 1135030264486920288) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 900819988549009462) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771155) (lf 8560181053094384680996) (lf 134704738771155) (lf 134704738771155)) (lf 1040507)) (node (node (lf 96217938927759) (lf 6198817663272125448220) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 1108015258624950299) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 8707908145663846449220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3391773)) (node (node (lf 5972877333) (lf 9297978755151535980574) (lf 5972877333) (lf 5972877333)) (node (lf 1417373) (lf 8707836055084459556872) (lf 1417373) (lf 1417373)) (lf 7852564517) (lf 3424599)) (node (node (lf 56628540203047) (lf 9298077842039919706156) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 8707908115977032499214) (lf 110514274869385) (lf 110514274869385)) (lf 62129856929839) (lf 864780749256523806))) (node (node (node (lf 1543626759) (lf 6420178585559972954128) (lf 1543626759) (lf 1543626759)) (node (lf 25841409253391) (lf 9298059838636526469184) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 7969885243834116915238) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523849841)) (node (node (lf 9731956877) (lf 9297933718055750565916) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296204436) (lf 6124985639985762959368) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832804045) (lf 9003074085033454960744) (lf 14832804045) (lf 14832804045)) (lf 3326245)) (node (node (lf 10478164980977407000588) (lf 9298167906335885885470) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047669808) (lf 6493992581253686394892) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7449927751) (lf 3285391)) (node (node (lf 26940786663433) (lf 8264961095818015064110) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906121) (lf 8707691946493453205524) (lf 128107668906121) (lf 128107668906121)) (lf 16577880275) (lf 94568939651116))) (node (node (node (lf 2751602697) (lf 7527055287578597376016) (lf 2751602697) (lf 2751602697)) (node (lf 130853629116558) (lf 9371954901322555981888) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804116066455) (lf 7969885249331675054128) (lf 135804116066455) (lf 135804116066455)) (lf 794689)) (node (node (lf 14161191059) (lf 864776897878818844) (lf 14161191059) (lf 14161191059)) (node (lf 135252212498582) (lf 8560027915313891016712) (lf 135252212498582) (lf 135252212498582)) (lf 2089183) (lf 3408183)) (node (node (lf 12953313425) (lf 9298023796645367906344) (lf 12953313425) (lf 12953313425)) (node (lf 97926681115941660810297348) (lf 8781478918390379118604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047028777) (lf 734172510832263184)) (node (node (lf 101716168335525) (lf 9298167915131978907694) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663119) (lf 7969786155846221561878) (lf 1663119) (lf 1663119)) (lf 1103514964915290292) (lf 900825483422752832)))) (node (node (node (node (lf 1597579) (lf 1135017065582231619) (lf 1597579) (lf 1597579)) (node (lf 8560081976655523119240) (lf 963869283820683316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5839167571) (lf 8560081973902582349860) (lf 5839167571) (lf 5839167571)) (lf 958569)) (node (node (lf 81000834017446539126980612) (lf 9298059812248247402512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 1008923971792142422) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509769) (lf 8707836081472738623544) (lf 123709622509769) (lf 123709622509769)) (lf 3244303)) (node (node (lf 47832447049751) (lf 7895963155152276619294) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897448) (lf 9002839845076273135624) (lf 105565532897448) (lf 105565532897448)) (lf 1892515) (lf 3342663)) (node (node (lf 55528894341157) (lf 9297969755648862617644) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 8707691943194918322190) (lf 48933166964745) (lf 48933166964745)) (lf 110016824881924623630434348) (lf 864776894858919964))) (node (node (node (lf 13221568645) (lf 138546787516483) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786243596) (lf 963870383332311094) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510599237829) (lf 8707836070477622345764) (lf 121510599237829) (lf 121510599237829)) (lf 8389566573)) (node (node (lf 10671480967) (lf 7084261378811794538524) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 7969624018563054534664) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321741) (lf 8707836089169320017990) (lf 6510321741) (lf 6510321741)) (lf 3522845)) (node (node (lf 3825377289) (lf 864777997390446622) (lf 3825377289) (lf 3825377289)) (node (lf 4362592311) (lf 9003074032256896827400) (lf 4362592311) (lf 4362592311)) (lf 15638241477) (lf 3318163)) (node (node (lf 100617059377319) (lf 963864885774172204) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906183) (lf 6051207677487115059220) (lf 128107668906183) (lf 128107668906183)) (lf 140203773485231) (lf 86868935335966))) (node (node (node (lf 4764917767) (lf 7895918111459421437968) (lf 4764917767) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 8265060184905422045248) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 65426915254295) (lf 8781713119864653971494) (lf 65426915254295) (lf 65426915254295)) (lf 1040481)) (node (node (lf 1187983) (lf 7084360458003596869660) (lf 1187983) (lf 1187983)) (node (lf 34638307581975) (lf 7969660047360073564168) (lf 34638307581975) (lf 34638307581975)) (lf 6510338135) (lf 3309863)) (node (node (lf 1286293) (lf 7084324435803647606824) (lf 1286293) (lf 1286293)) (node (lf 565315) (lf 9002749775282748817420) (lf 565315) (lf 565315)) (lf 16577798375) (lf 3375481)) (node (node (lf 57727112241161) (lf 8265006131814288850990) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925323) (lf 8560172037099036901396) (lf 1925323) (lf 1925323)) (lf 8389566549) (lf 1008901984982138926))) (node (node (node (lf 110512261177481) (lf 7379508356586416799760) (lf 110512261177481) (lf 110512261177481)) (node (lf 62125695688749) (lf 9298077857433082495048) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076770979996205891734) (lf 8707836077074692112432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293443)) (node (node (lf 5704491029) (lf 9298059818845317169180) (lf 5704491029) (lf 5704491029)) (node (lf 3825655861) (lf 6789149491433807593480) (lf 3825655861) (lf 3825655861)) (lf 1585320401457348696) (lf 3391803)) (node (node (lf 15100780689) (lf 954855487496159272) (lf 15100780689) (lf 15100780689)) (node (lf 8412670172896167502018) (lf 7969885229540465754124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108541542568) (lf 810737552788455440)) (node (node (lf 128104984289447) (lf 819754095744565300) (lf 128104984289447) (lf 128104984289447)) (node (lf 1826959) (lf 7969876227838769135638) (lf 1826959) (lf 1826959)) (lf 8523800631) (lf 963875884313002048))))) (node (node (node (node (node (lf 1106053) (lf 105564055928896) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 8265006135112823734324) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679561) (lf 9003074039953478221846) (lf 1679561) (lf 1679561)) (lf 140204310323383)) (node (node (lf 900812294115631238) (lf 9297978747454954586128) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 62126769446959) (lf 9372081006510169096264) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288983) (lf 9076861030542101807152) (lf 6510288983) (lf 6510288983)) (lf 3514795)) (node (node (lf 954862087519248530) (lf 954848890426392604) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362543157) (lf 8707610875103090622472) (lf 4362543157) (lf 4362543157)) (lf 876645) (lf 3375425)) (node (node (lf 123158188507292) (lf 1134999473396514856) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630279) (lf 9076770938758344933388) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 79172353941520))) (node (node (node (lf 1409359877) (lf 117658683834454) (lf 1409359877) (lf 1409359877)) (node (lf 7181033515) (lf 1135006070466281524) (lf 7181033515) (lf 7181033515)) (node (lf 64327403610181) (lf 7305739405685070168100) (lf 64327403610181) (lf 64327403610181)) (lf 7852466233)) (node (node (lf 7527046286980976582788) (lf 963849492611383312) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524493969) (lf 1135030259722092640) (lf 97318524493969) (lf 97318524493969)) (node (lf 123159866687688) (lf 8560181070686570725444) (lf 123159866687688) (lf 123159866687688)) (lf 3358995)) (node (node (lf 819742003734659206) (lf 9297933719155262193694) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581237) (lf 9002893888271801679880) (lf 1581237) (lf 1581237)) (lf 8929278100447367282850) (lf 3440973)) (node (node (lf 125906229469349) (lf 8265006130714777223212) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745161) (lf 7969885230639977381902) (lf 57730333745161) (lf 57730333745161)) (lf 130307497500845) (lf 85769423708188))) (node (node (node (lf 13221666949) (lf 1144052852273938499) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 1135007169977909302) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134704738771093) (lf 8560081975002093977638) (lf 134704738771093) (lf 134704738771093)) (lf 8523800687)) (node (node (lf 26939175854093) (lf 7084306414808068325404) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622741) (lf 7305550239107557474312) (lf 12416622741) (lf 12416622741)) (node (lf 8389369933) (lf 9076861042636729712710) (lf 8389369933) (lf 8389369933)) (lf 3490079)) (node (node (lf 1261056277933637640) (lf 9298077834343338311710) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4228309023) (lf 6124985642184786214924) (lf 4228309023) (lf 4228309023)) (lf 16443547845) (lf 3342691)) (node (node (lf 8486322024707295297670) (lf 1144008871808729132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 6493992585651732906004) (lf 13490495625) (lf 13490495625)) (lf 62129856946225) (lf 864783498371137576))) (node (node (node (lf 13355786375) (lf 6420241635954756255760) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221927) (lf 9298113881832055013440) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441649815) (lf 8560118009296671146032) (lf 119311441649815) (lf 119311441649815)) (lf 1024113)) (node (node (lf 11879456909) (lf 8264961085922410414108) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407757334) (lf 7969669054559328321544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15101321431) (lf 3359023)) (node (node (lf 10551960982613777399830) (lf 783718701655769128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 7969786150348663422988) (lf 1630403) (lf 1630403)) (lf 16040911015) (lf 3219847)) (node (node (lf 57728185999397) (lf 9298059828740921819182) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980293) (lf 9002983966861419020308) (lf 13758980293) (lf 13758980293)) (lf 112434676543674628493180980) (lf 954862087988478004)))) (node (node (node (node (lf 1597573) (lf 1144019869408149568) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 7527172400960118521908) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646737) (lf 8560036937906308562980) (lf 1646737) (lf 1646737)) (lf 1144050111280234678)) (node (node (lf 13624254603) (lf 8265006115321614434320) (lf 13624254603) (lf 13624254603)) (node (lf 35737416605713) (lf 963882477960216652) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973385289) (lf 8707746009480191049784) (lf 5973385289) (lf 5973385289)) (lf 3227913)) (node (node (lf 1237015) (lf 1008892085954936860) (lf 1237015) (lf 1237015)) (node (lf 466985) (lf 7969786148149640167432) (lf 466985) (lf 466985)) (lf 1892581) (lf 3195205)) (node (node (lf 303139) (lf 783720900679024684) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 9076897039547911536652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1941613) (lf 1144003925214478352))) (node (node (node (lf 4630618117) (lf 1135030259721961507) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 8265006136212335362102) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974708232082422267924) (lf 7969876235535350530084) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7047159865)) (node (node (lf 25840603766799) (lf 1134986279256981520) (lf 25840603766799) (lf 25840603766799)) (node (lf 864788446912544912) (lf 666609718919331852) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1007709) (lf 8707836088069808390212) (lf 1007709) (lf 1007709)) (lf 3473689)) (node (node (lf 963870386419851398) (lf 9297969747952281223198) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1482925) (lf 8781541966586139164680) (lf 1482925) (lf 1482925)) (lf 7047258149) (lf 3424597)) (node (node (lf 8412526037914533249156) (lf 900814490990870572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 8707836058382994440206) (lf 13490512069) (lf 13490512069)) (lf 1135037413930401964) (lf 1144000075715338268))) (node (node (node (lf 1006706695) (lf 7822122127965194256400) (lf 1006706695) (lf 1006706695)) (node (lf 26941189316623) (lf 7896107289032050409536) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406084) (lf 8707691956389057855526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114710238)) (node (node (lf 1225005488064806924) (lf 7527046286976412385308) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 134702591025301) (lf 9002650693891923230728) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101305037) (lf 9003074076237361938520) (lf 15101305037) (lf 15101305037)) (lf 3227941)) (node (node (lf 221203) (lf 9298122870339612098590) (lf 221203) (lf 221203)) (node (lf 8523341855) (lf 6493929530858903093260) (lf 8523341855) (lf 8523341855)) (lf 7449944167) (lf 3244397)) (node (node (lf 22542605918217) (lf 810743597954924590) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638143177) (lf 8707655917696434176020) (lf 15638143177) (lf 15638143177)) (lf 7584194609) (lf 810742501865848876))) (node (node (node (lf 13355901063) (lf 774698308261478416) (lf 13355901063) (lf 13355901063)) (node (lf 130853696299174) (lf 9371909865326282195008) (lf 130853696299174) (lf 130853696299174)) (node (lf 135804116164759) (lf 7305793455477668479024) (lf 135804116164759) (lf 135804116164759)) (lf 8389533761)) (node (node (lf 1450129) (lf 7822284264148849655836) (lf 1450129) (lf 1450129)) (node (lf 101167352037526) (lf 6789140484234552836104) (lf 101167352037526) (lf 101167352037526)) (lf 1827031) (lf 3424565)) (node (node (lf 10671595665) (lf 7822284270745919422504) (lf 10671595665) (lf 10671595665)) (node (lf 46734412161093) (lf 7969822179145682452492) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 3539325)) (node (node (lf 57727649128457) (lf 963865985285799982) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854107422429315212) (lf 6493992586751244533782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 134705544077493) (lf 864791194952532022)))) (node (node (node (node (lf 1597575) (lf 109958679560259) (lf 1597575) (lf 1597575)) (node (lf 128105521160329) (lf 9371864822732938641460) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101141137) (lf 7231916400593078714404) (lf 15101141137) (lf 15101141137)) (lf 7986913369)) (node (node (lf 42334217707533) (lf 7896107262643771342864) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695639569) (lf 1144026463994773580) (lf 62125695639569) (lf 62125695639569)) (node (lf 729161) (lf 8707755016679445807160) (lf 729161) (lf 729161)) (lf 3195149)) (node (node (lf 3691241495) (lf 1144000075715706908) (lf 3691241495) (lf 3691241495)) (node (lf 106115288703145) (lf 7969822176946659196936) (lf 106115288703145) (lf 106115288703145)) (lf 1876131) (lf 3211591)) (node (node (lf 1351717) (lf 7527082324569524437036) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 9002803819577788989454) (lf 57729259987013) (lf 57729259987013)) (lf 68726792233005) (lf 774708756574732316))) (node (node (node (lf 9463472261) (lf 1144037461594194016) (lf 9463472261) (lf 9463472261)) (node (lf 11068262641749675245580) (lf 9298059833138968330294) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 119311307530389) (lf 8707755005684329529380) (lf 119311307530389) (lf 119311307530389)) (lf 1007731)) (node (node (lf 10671497359) (lf 6346391615862070296604) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412517) (lf 1108015258960576620) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827027) (lf 9003074065242245660740) (lf 1827027) (lf 1827027)) (lf 3440925)) (node (node (lf 3825393673) (lf 9371765731446508404766) (lf 3825393673) (lf 3825393673)) (node (lf 2072749) (lf 8781623031379431981064) (lf 2072749) (lf 2072749)) (lf 6778560549) (lf 3539287)) (node (node (lf 88859811084653856798556166) (lf 9371864818334892130348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 9076861011850404134926) (lf 14564270279) (lf 14564270279)) (lf 13503521126143666995246) (lf 864777994370547742))) (node (node (node (lf 2617368583) (lf 6715326490739862650896) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810447) (lf 9371846814931498893376) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761367) (lf 8560262118987189125158) (lf 1761367) (lf 1761367)) (lf 8523849825)) (node (node (lf 97316511015053) (lf 8264925057125391384604) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 6493920521460625080328) (lf 1499191) (lf 1499191)) (node (lf 16980353237) (lf 9076861061328427384936) (lf 16980353237) (lf 16980353237)) (lf 3162407)) (node (node (lf 1279072873654468628) (lf 1134993975838375966) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1581241) (lf 6789140486433576091660) (lf 1581241) (lf 1581241)) (lf 7449927719) (lf 3482023)) (node (node (lf 57727649128487) (lf 819750797209681966) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 9002839851673342902292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 135256306770130) (lf 1135001675037114412))) (node (node (node (lf 4899086345) (lf 8264925050528321617936) (lf 4899086345) (lf 4899086345)) (node (lf 1450033) (lf 1135012667536048192) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 8560181059691454447664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7584096321)) (node (node (lf 1220629) (lf 9298023790048298139676) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 8707601867903835865096) (lf 1515577) (lf 1515577)) (lf 1826975) (lf 3424567)) (node (node (lf 15100797073) (lf 7896107275837910876200) (lf 15100797073) (lf 15100797073)) (node (lf 97926681115943859833552900) (lf 7305793435686459179020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 108807456308923179341512744) (lf 756694357259911184)) (node (node (lf 128104447402149) (lf 1135002771931398190) (lf 128104447402149) (lf 128104447402149)) (node (lf 1827015) (lf 9076590800270807924758) (lf 1827015) (lf 1827015)) (lf 1135041811574325428) (lf 918839888039215168)))) (node (node (node (node (lf 1335443) (lf 112157702848579) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 9298122882434240004148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430150867) (lf 8707655926492527198244) (lf 14430150867) (lf 14430150867)) (lf 958553)) (node (node (lf 6346382602072256233604) (lf 7822338300747308433424) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645491159056) (lf 9298167937122211463254) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709622493385) (lf 9002983986652628320312) (lf 123709622493385) (lf 123709622493385)) (lf 3408145)) (node (node (lf 118208171532435) (lf 756691606333358110) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532881064) (lf 7305793433487435923464) (lf 105565532881064) (lf 105565532881064)) (lf 1925315) (lf 3424585)) (node (node (lf 88255274378863047984037892) (lf 8264961094718503436332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 7305793436785970806798) (lf 57729259986953) (lf 57729259986953)) (lf 110016824881924623227781164) (lf 918820090991370268))) (node (node (node (lf 10000375941) (lf 138551552344176) (lf 10000375941) (lf 10000375941)) (node (lf 11879686309) (lf 9371909859828724056118) (lf 11879686309) (lf 11879686309)) (node (lf 134705007239381) (lf 8707908128071660404772) (lf 134705007239381) (lf 134705007239381)) (lf 14020088513050675347548)) (node (node (lf 11745353871) (lf 7526983236581629083676) (lf 11745353871) (lf 11745353871)) (node (lf 11363446580124630417428) (lf 8707493781512778776584) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8389402717) (lf 8781623065464292442182) (lf 8389402717) (lf 8389402717)) (lf 3359007)) (node (node (lf 5972860937) (lf 9298023791147809767454) (lf 5972860937) (lf 5972860937)) (node (lf 4362592303) (lf 9076861008551869251592) (lf 4362592303) (lf 4362592303)) (lf 15638241445) (lf 3375457)) (node (node (lf 6715398561535624495238) (lf 1008900882047959084) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119310502125705) (lf 6493929535256949604372) (lf 119310502125705) (lf 119310502125705)) (lf 17114718439) (lf 107212987826206))) (node (node (node (lf 4765048839) (lf 711647913478176784) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 918839884616663104) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103366625961301253300994070) (lf 9076861025044543668262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1040449)) (node (node (lf 11879456911) (lf 7527082315773431414812) (lf 11879456911) (lf 11879456911)) (node (lf 93694038668630720082395158) (lf 8707529810309797806088) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8523620447) (lf 3326247)) (node (node (lf 14832345229) (lf 8264916056523206393896) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 6494001588452941152268) (lf 581699) (lf 581699)) (lf 15638257863) (lf 3408249)) (node (node (lf 31339370061861) (lf 864786793483468846) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663115) (lf 7969885233938512265236) (lf 1663115) (lf 1663115)) (lf 8389566517) (lf 95665028358190))) (node (node (node (lf 756683911430455428) (lf 7822230214356251344912) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416622121) (lf 9371864833728054919240) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061472918) (lf 8781623053369664536624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326211)) (node (node (lf 5704687637) (lf 7822338307344378200092) (lf 5704687637) (lf 5704687637)) (node (lf 3825655861) (lf 7231871349203642138632) (lf 3825655861) (lf 3825655861)) (lf 1843423) (lf 3440955)) (node (node (lf 15101075613) (lf 9298113868637915480104) (lf 15101075613) (lf 15101075613)) (node (lf 7822338331541218279556) (lf 8560181039900245147660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1049465172316979368) (lf 864780748316999696)) (node (node (lf 101716168335497) (lf 9297978767246163886132) (lf 101716168335497) (lf 101716168335497)) (node (lf 1958031) (lf 8707745990788493377558) (lf 1958031) (lf 1958031)) (lf 7986667575) (lf 963875879145463872))))) (node (node (node (node (node (lf 1138821) (lf 105560633008192) (lf 1138821) (lf 1138821)) (node (lf 128104984289445) (lf 864790092018352180) (lf 128104984289445) (lf 128104984289445)) (node (lf 1843405) (lf 9076861016248450646038) (lf 1843405) (lf 1843405)) (lf 140204310192311)) (node (node (lf 900812294115631236) (lf 7379562399781945344016) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 62125695688721) (lf 954875278705459276) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973401673) (lf 7305793459875714990136) (lf 5973401673) (lf 5973401673)) (lf 3383707)) (node (node (lf 954862087049461892) (lf 9298113862040845713436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639465) (lf 8781397851398063046664) (lf 3825639465) (lf 3825639465)) (lf 876647) (lf 3408193)) (node (node (lf 1008911880251736208) (lf 7084333445201925619756) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 47833655336967) (lf 8707908114877520871436) (lf 47833655336967) (lf 47833655336967)) (lf 15906726091) (lf 107212048302096))) (node (node (node (lf 2483101701) (lf 123156241973344) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1144013269855240244) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 7969822192339821985828) (lf 48933972254741) (lf 48933972254741)) (lf 860249)) (node (node (lf 1171471) (lf 9298122862643030704144) (lf 1171471) (lf 1171471)) (node (lf 106114751766697) (lf 1144037459111051360) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159866671304) (lf 8707755023276515573828) (lf 123159866671304) (lf 123159866671304)) (lf 3375385)) (node (node (lf 963857191810515078) (lf 7084333437505344225310) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581229) (lf 7969885227341442498568) (lf 1581229) (lf 1581229)) (lf 1876069) (lf 3457357)) (node (node (lf 6641602578041397330052) (lf 864785693971841068) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12101460469257547055112) (lf 8560181040999756775438) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1135037413930598604) (lf 107212853608476))) (node (node (node (lf 13221798021) (lf 1144052856904466556) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1144014369366868022) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 9002803832771928522790) (lf 134705007206597) (lf 134705007206597)) (lf 140204243271902)) (node (node (lf 26939175854089) (lf 8264898035527627112476) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443187381) (lf 7969633025762309292040) (lf 16443187381) (lf 16443187381)) (node (lf 6241755165) (lf 8707908156658962727000) (lf 6241755165) (lf 6241755165)) (lf 3522847)) (node (node (lf 1261056277933621256) (lf 954849989938020382) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8523341879) (lf 6493920523659648335884) (lf 8523341879) (lf 8523341879)) (lf 16443547813) (lf 3178857)) (node (node (lf 1384489) (lf 9372080991117006307372) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 8707601874500905631764) (lf 128107668906181) (lf 128107668906181)) (lf 7584211049) (lf 1008898686447255592))) (node (node (node (lf 10134610055) (lf 7084324422609508073488) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 9371900858127027437632) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415255) (lf 8707691961886615994416) (lf 135804250415255) (lf 135804250415255)) (lf 1024097)) (node (node (lf 11879456905) (lf 819740901605031964) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 8707538817509052563464) (lf 101717107859607) (lf 101717107859607)) (lf 1843423) (lf 3457327)) (node (node (lf 10551960982613777399822) (lf 8264952085320225423400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 8560081960708442816524) (lf 1663171) (lf 1663171)) (lf 16577781959) (lf 3416479)) (node (node (lf 57727112224777) (lf 8265060175009817395246) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980237) (lf 8707908119275567382548) (lf 13758980237) (lf 13758980237)) (lf 139104664576213) (lf 1008905283517022260)))) (node (node (node (node (lf 1138823) (lf 1144019866924638272) (lf 1138823) (lf 1138823)) (node (lf 101716705222793) (lf 7822338320538517733428) (lf 101716705222793) (lf 101716705222793)) (node (lf 1843345) (lf 8707610890496253411364) (lf 1843345) (lf 1843345)) (lf 1112522164304265398)) (node (node (lf 1155085) (lf 864770300809052176) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 9298122895628379537484) (lf 62126769446957) (lf 62126769446957)) (node (lf 729173) (lf 9002893914660080746552) (lf 729173) (lf 729173)) (lf 3293449)) (node (node (lf 2080563219) (lf 9298167905236374257692) (lf 2080563219) (lf 2080563219)) (node (lf 106115288719541) (lf 8781442887394336833544) (lf 106115288719541) (lf 106115288719541)) (lf 1925349) (lf 3293509)) (node (node (lf 319523) (lf 9297942734051098345516) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 7969741115451901263886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727060930637) (lf 1143993478645571600))) (node (node (node (lf 2483200005) (lf 1135030262339436640) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 864791191529979958) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400518164) (lf 8560172045895129923620) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 13872483031964266987576)) (node (node (lf 81604190059559036492267526) (lf 1143993478645940240) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 864788446778294416) (lf 792714906532446228) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1007711) (lf 9002983993249698086980) (lf 1007711) (lf 1007711)) (lf 3490073)) (node (node (lf 1543675913) (lf 7896026205547059920926) (lf 1543675913) (lf 1543675913)) (node (lf 1482909) (lf 9002902895471056437256) (lf 1482909) (lf 1482909)) (lf 7315693605) (lf 3539285)) (node (node (lf 8412526040113556504708) (lf 7822338316140471222316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 8781623034677966864398) (lf 119310502125765) (lf 119310502125765)) (lf 1135037413527748780) (lf 774708756708950046))) (node (node (node (lf 2617319431) (lf 702640714223419408) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060967) (lf 8265042170506912530496) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117540287063797563540) (lf 7305793449980110340134) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204243271902)) (node (node (lf 1225005488064806920) (lf 8264916049926136627228) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12148056213) (lf 5534689829625983565832) (lf 12148056213) (lf 12148056213)) (node (lf 16980386013) (lf 9076861052532334362712) (lf 16980386013) (lf 16980386013)) (lf 3260709)) (node (node (lf 1286173) (lf 9371909846634584522782) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 7969669056758351577100) (lf 1581121) (lf 1581121)) (lf 7047274567) (lf 3162479)) (node (node (lf 57727112241189) (lf 9297969756748374245422) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564270217) (lf 9002803822876323872788) (lf 14564270217) (lf 14564270217)) (lf 7584161841) (lf 864785697394393132))) (node (node (node (lf 13356032135) (lf 9297933711458680799248) (lf 13356032135) (lf 13356032135)) (node (lf 130853696299150) (lf 1008911877164236864) (lf 130853696299150) (lf 130853696299150)) (node (lf 135804653068487) (lf 7969876242132420296752) (lf 135804653068487) (lf 135804653068487)) (lf 925793)) (node (node (lf 82814444134824463330082835) (lf 7896071240443822080028) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135252279746726) (lf 7305649318299359805448) (lf 135252279746726) (lf 135252279746726)) (lf 17114587351) (lf 3506485)) (node (node (lf 12953313437) (lf 8265006128515753967656) (lf 12953313437) (lf 12953313437)) (node (lf 42336097181701) (lf 8560117989505461846028) (lf 42336097181701) (lf 42336097181701)) (lf 7584161865) (lf 3383707)) (node (node (lf 57728185999369) (lf 9298122879135705120814) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663175) (lf 9076536757075279380502) (lf 1663175) (lf 1663175)) (lf 1135041812513980596) (lf 864791188510081078)))) (node (node (node (node (lf 1204363) (lf 109964249923656) (lf 1204363) (lf 1204363)) (node (lf 6789194545579406164104) (lf 954862084565925940) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 123158994157712) (lf 7305703376888051138596) (lf 123158994157712) (lf 123158994157712)) (lf 974937)) (node (node (lf 42334217805837) (lf 8265042144118633463824) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446929) (lf 9372081008709192351820) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709622509781) (lf 9002902921859335503928) (lf 123709622509781) (lf 123709622509781)) (lf 3162383)) (node (node (lf 5838725143) (lf 9372080982320913285148) (lf 5838725143) (lf 5838725143)) (node (lf 105565532897460) (lf 8560117987306438590472) (lf 105565532897460) (lf 105565532897460)) (lf 1990887) (lf 3227975)) (node (node (lf 29140078370853) (lf 8264952087519248678956) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 7969822180245194080270) (lf 40136939708425) (lf 40136939708425)) (lf 110016824881924623630630956) (lf 810737553593761820))) (node (node (node (lf 10000343173) (lf 1144037463741677664) (lf 10000343173) (lf 10000343173)) (node (lf 11068532859376786292772) (lf 918834387058524214) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 134704470319301) (lf 9002902910864219226148) (lf 134704470319301) (lf 134704470319301)) (lf 1007723)) (node (node (lf 11745239183) (lf 6641539521041959993372) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 6493884492663606050824) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728715) (lf 9076861041537218084932) (lf 1728715) (lf 1728715)) (lf 3473693)) (node (node (lf 5972877321) (lf 7822284265248361283614) (lf 5972877321) (lf 5972877321)) (node (lf 2072733) (lf 9002983960264349253640) (lf 2072733) (lf 2072733)) (lf 15906709733) (lf 3359067)) (node (node (lf 88859811120682653817520134) (lf 954857686519414828) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 9003083042754686468110) (lf 15638012103) (lf 15638012103)) (lf 13503584176538450182190) (lf 963859941058854942))) (node (node (node (lf 4764852231) (lf 7084261372214724771856) (lf 4764852231) (lf 4764852231)) (node (lf 34637770711055) (lf 7822338327135587500096) (lf 34637770711055) (lf 34637770711055)) (node (lf 65426915254343) (lf 8781623047872106397734) (lf 65426915254343) (lf 65426915254343)) (lf 8523849793)) (node (node (lf 9731956873) (lf 783712104586002460) (lf 9731956873) (lf 9731956873)) (node (lf 31339772698647) (lf 6789068426640514777096) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803997) (lf 9076870070726705397868) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 1279072873654468620) (lf 1144001175227334686) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1581233) (lf 7305649320498383061004) (lf 1581233) (lf 1581233)) (lf 6912794663) (lf 3277173)) (node (node (lf 31338833174537) (lf 7527136368864564609070) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679563) (lf 7305793440084505690132) (lf 1679563) (lf 1679563)) (lf 2007157) (lf 864786796906020910))) (node (node (node (lf 40134926016521) (lf 783705507516235792) (lf 40134926016521) (lf 40134926016521)) (node (lf 35737416622125) (lf 1144019866925006912) (lf 35737416622125) (lf 35737416622125)) (node (lf 8191327264458147414166) (lf 8707755012281399296048) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14167666970339222224960)) (node (node (lf 29139004465171) (lf 9371810766343270563868) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558581) (lf 8781388844198808289288) (lf 35737953558581) (lf 35737953558581)) (lf 17114587295) (lf 3506487)) (node (node (lf 15101075615) (lf 900812291967615016) (lf 15101075615) (lf 15101075615)) (node (lf 117111747322053) (lf 7969876222341210996748) (lf 117111747322053) (lf 117111747322053)) (lf 128108474212521) (lf 774708755769425936)) (node (node (lf 101716705222823) (lf 7084369478396991160372) (lf 101716705222823) (lf 101716705222823)) (node (lf 1958087) (lf 7969822184643240591382) (lf 1958087) (lf 1958087)) (lf 2023543) (lf 918839882200670272)))) (node (node (node (node (lf 7158066364012550996100) (lf 112163273179212) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123400) (lf 1008905280094470196) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16309199059) (lf 9002803831672416895012) (lf 16309199059) (lf 16309199059)) (lf 958521)) (node (node (lf 7526974222789667537028) (lf 918813496337596432) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318524526761) (lf 1135024762163953750) (lf 97318524526761) (lf 97318524526761)) (node (lf 1008925627905638600) (lf 9003074058645175894072) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3440913)) (node (node (lf 100615985488007) (lf 6715389548831227346974) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 7969876220142187741192) (lf 516147) (lf 516147)) (lf 1925283) (lf 3457353)) (node (node (lf 88255274414891845003001860) (lf 7379562415175108132908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745221) (lf 7969876223440722624526) (lf 57730333745221) (lf 57730333745221)) (lf 139104127639757) (lf 954852741669879836))) (node (node (node (lf 11074117765) (lf 139648916504688) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1008906379606097974) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 9076861023945032040484) (lf 121510599237781) (lf 121510599237781)) (lf 16980549869)) (node (node (lf 6420178585566483398790) (lf 8264852999531353325596) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363716797751741530148) (lf 5460875831733246869512) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510321693) (lf 9002983994349209714758) (lf 6510321693) (lf 6510321693)) (lf 3408159)) (node (node (lf 5973155861) (lf 900806794409476126) (lf 5973155861) (lf 5973155861)) (node (lf 4362592287) (lf 9003083039456151584776) (lf 4362592287) (lf 4362592287)) (lf 16443613413) (lf 3408225)) (node (node (lf 8486322024707362447522) (lf 9298167914032467279916) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595147913) (lf 6789077440436839301140) (lf 128106595147913) (lf 128106595147913)) (lf 140203773452463) (lf 1134993975838007326))) (node (node (node (lf 9597689991) (lf 9297870661063897497616) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 9298077853035035983936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038939215151126) (lf 7231952435987167510576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8523751521)) (node (node (lf 9731940489) (lf 8264952078723155656732) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 8781316786604770230280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510338079) (lf 3375405)) (node (node (lf 1302559) (lf 774711502401011752) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 6789194529629104635916) (lf 614467) (lf 614467)) (lf 15638257831) (lf 3424633)) (node (node (lf 26940786647049) (lf 9298023799943902789678) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 8560181044298291658772) (lf 1679437) (lf 1679437)) (lf 7852564533) (lf 107214061568046))) (node (node (node (lf 900799099506311300) (lf 810727105280507920) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941189333009) (lf 9298167929425630068808) (lf 26941189333009) (lf 26941189333009)) (node (lf 1777753) (lf 9002983982254581809200) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 46732801187861) (lf 918820093407363100) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655849) (lf 7305658325498614562824) (lf 3825655849) (lf 3825655849)) (lf 15101305049) (lf 3473723)) (node (node (lf 15101075601) (lf 963862686750916648) (lf 15101075601) (lf 15101075601)) (node (lf 8412634141899923931268) (lf 8707754992490189996044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1049465172316979368) (lf 864770297789153296)) (node (node (lf 128105521160359) (lf 7379562419573154644020) (lf 128105521160359) (lf 128105521160359)) (node (lf 16040681615) (lf 7969885235038023893014) (lf 16040681615) (lf 16040681615)) (lf 140204310421719) (lf 1008911880586788928))))) (node (node (node (node (node (lf 1204357) (lf 107215269527616) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 9298023803242437673012) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679505) (lf 6494001601647080685604) (lf 1679505) (lf 1679505)) (lf 1144050111280365782)) (node (node (lf 1006739467) (lf 7527136352371890192400) (lf 1006739467) (lf 1006739467)) (node (lf 26941055115281) (lf 9298113888429124780108) (lf 26941055115281) (lf 26941055115281)) (node (lf 729175) (lf 7969876246530466807864) (lf 729175) (lf 729175)) (lf 3178761)) (node (node (lf 7822230220957683957892) (lf 963856089681149980) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466997) (lf 9002758780282980319240) (lf 466997) (lf 466997)) (lf 942183) (lf 3547567)) (node (node (lf 123158188507280) (lf 7527055302971760164908) (lf 123158188507280) (lf 123158188507280)) (node (lf 12027736542807803314182) (lf 9076861010750892507148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040943819) (lf 1134996725959720976))) (node (node (node (lf 4630585349) (lf 123152819290179) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 9372080995515052818484) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135043605) (lf 8560118002699601379364) (lf 64327135043605) (lf 64327135043605)) (lf 860217)) (node (node (lf 25839664226315) (lf 1008885488885170192) (lf 25839664226315) (lf 25839664226315)) (node (lf 106114751733905) (lf 9372081019704308629600) (lf 106114751733905) (lf 106114751733905)) (node (lf 778333) (lf 9002902928456405270596) (lf 778333) (lf 778333)) (lf 3408153)) (node (node (lf 963870386419851410) (lf 7822230222052832739358) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581213) (lf 8560181037701221892104) (lf 1581213) (lf 1581213)) (lf 7852597349) (lf 3539277)) (node (node (lf 8412526040113757855906) (lf 9298023798844391161900) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12101532535098123534344) (lf 9002902898769591320590) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1135037413930598572) (lf 1134996726765027356))) (node (node (node (lf 7231862348606289805445) (lf 6641530507245635469328) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941189349415) (lf 7527172407557188288576) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330671253) (lf 7969822193439333613606) (lf 121510330671253) (lf 121510330671253)) (lf 17114775790)) (node (node (lf 26939175837705) (lf 756690506821730332) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 8707502788712033533960) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369885) (lf 9003056061838852423768) (lf 8389369885) (lf 8389369885)) (lf 3178789)) (node (node (lf 237595) (lf 9298113863140357341214) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 6789068428839538032652) (lf 4228243487) (lf 4228243487)) (lf 15369543845) (lf 3211625)) (node (node (lf 26940786663461) (lf 7084360467899201519662) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 6789194534027151147028) (lf 119310502109321) (lf 119310502109321)) (lf 62129856913457) (lf 92369916395560))) (node (node (node (lf 11208351879) (lf 7527046280379342618640) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 963875880890449984) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164807) (lf 8781478938181588418608) (lf 135804116164807) (lf 135804116164807)) (lf 1024065)) (node (node (lf 1187977) (lf 7379562406379015110684) (lf 1187977) (lf 1187977)) (node (lf 135802102669463) (lf 6125057697579801018376) (lf 135802102669463) (lf 135802102669463)) (lf 17114603743) (lf 3244337)) (node (node (lf 10671546511) (lf 7084369471799921393704) (lf 10671546511) (lf 10671546511)) (node (lf 1728707) (lf 8707655913298387664908) (lf 1728707) (lf 1728707)) (lf 16577781927) (lf 3441021)) (node (node (lf 31339370061833) (lf 918829989012013102) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832738501) (lf 9003074038853966594068) (lf 14832738501) (lf 14832738501)) (lf 139104664461525) (lf 98966986162228)))) (node (node (node (node (lf 1204359) (lf 1144021520621748288) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 918833287546896436) (lf 128105521225897) (lf 128105521225897)) (node (lf 15101173961) (lf 9002758795676143108132) (lf 15101173961) (lf 15101173961)) (lf 1144050110474928310)) (node (node (lf 24740957921293) (lf 9298023783451228373008) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695672337) (lf 1008918474234003532) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510288969) (lf 7969885253729721565240) (lf 6510288969) (lf 6510288969)) (lf 3326217)) (node (node (lf 3691175955) (lf 9371954881531346681884) (lf 3691175955) (lf 3691175955)) (node (lf 101717107974313) (lf 9002803816279254106120) (lf 101717107974313) (lf 101717107974313)) (lf 1990885) (lf 3342661)) (node (node (lf 1351843) (lf 9371729710346070769708) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 6789194530728616263694) (lf 1646665) (lf 1646665)) (lf 68727060930605) (lf 734173611149213724))) (node (node (node (lf 4630683653) (lf 1135030259721961539) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 9298023804341949300790) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530437) (lf 7969885242734605287460) (lf 119311307530437) (lf 119311307530437)) (lf 1024123)) (node (node (lf 9961448974183116652550) (lf 9372080975723843518480) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 828759092217905179) (lf 3691421747) (lf 3691421747)) (node (lf 1007699) (lf 9076770969544670511172) (lf 1007699) (lf 1007699)) (lf 3375389)) (node (node (lf 3825393685) (lf 819742001116659742) (lf 3825393685) (lf 3825393685)) (node (lf 2072757) (lf 8560262102494514708488) (lf 2072757) (lf 2072757)) (lf 7852564549) (lf 3359063)) (node (node (lf 30239724216359) (lf 918828889500385324) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 9002983963562884136974) (lf 128106595147973) (lf 128106595147973)) (lf 1957999) (lf 810737553727979550))) (node (node (node (lf 4764803079) (lf 9297861653864642740240) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060943) (lf 900825486107148352) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002018649834406036) (lf 7969876236634862157862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1040509)) (node (node (lf 1225005488064790536) (lf 774704905331245084) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 134702322458773) (lf 6051198663690790535176) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101304989) (lf 8781713156148537688168) (lf 15101304989) (lf 15101304989)) (lf 3309861)) (node (node (lf 1279038238836817932) (lf 1008893185466564638) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362543153) (lf 6125057699778824273932) (lf 4362543153) (lf 4362543153)) (lf 7047274535) (lf 3244399)) (node (node (lf 31339370061863) (lf 7084369475098456277038) (lf 31339370061863) (lf 31339370061863)) (node (lf 15638012041) (lf 7969822183543728963604) (lf 15638012041) (lf 15638012041)) (lf 16577896691) (lf 1008900885470511148))) (node (node (node (lf 1122313) (lf 7084333429808762830864) (lf 1122313) (lf 1122313)) (node (lf 1071953480082833550) (lf 9298167925027583557696) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609976533143) (lf 8560172052492199690288) (lf 122609976533143) (lf 122609976533143)) (lf 925761)) (node (node (lf 10134659219) (lf 8265006121918684200988) (lf 10134659219) (lf 10134659219)) (node (lf 135252279746710) (lf 7969732104954111623176) (lf 135252279746710) (lf 135252279746710)) (lf 14967038111) (lf 3359031)) (node (node (lf 15100797085) (lf 864783494948585512) (lf 15100797085) (lf 15100797085)) (node (lf 97926681079912863791333380) (lf 8707691942095406694412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584161833) (lf 3244417)) (node (node (lf 97318121824421) (lf 1008901981559586862) (lf 97318121824421) (lf 97318121824421)) (node (lf 1958091) (lf 6789194535126662774806) (lf 1958091) (lf 1958091)) (lf 1135041812513849524) (lf 900825489529700416)))) (node (node (node (node (lf 1335435) (lf 1135017068199903304) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123428) (lf 9298113875234985246772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728595) (lf 7969786163542802956324) (lf 1728595) (lf 1728595)) (lf 974905)) (node (node (lf 81000833945388945089052676) (lf 900799097828081680) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191848) (lf 1135023662652325972) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 119311441764553) (lf 8560262128882793775160) (lf 119311441764553) (lf 119311441764553)) (lf 3211535)) (node (node (lf 5838921751) (lf 6641584558137745408030) (lf 5838921751) (lf 5838921751)) (node (lf 101717040857256) (lf 8707691939896383438856) (lf 101717040857256) (lf 101717040857256)) (lf 1892547) (lf 3293511)) (node (node (lf 29140078338053) (lf 810742498443296812) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745223) (lf 8560117990604973473806) (lf 57730333745223) (lf 57730333745223)) (lf 110016382146554406048989228) (lf 864780749122306076))) (node (node (node (lf 11074084997) (lf 138549404860528) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292748) (lf 9298113876334496874550) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 117112149942421) (lf 8560262117887677497380) (lf 117112149942421) (lf 117112149942421)) (lf 2072701)) (node (node (lf 10671480971) (lf 6715326497336932417564) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864357) (lf 6789032397843495747592) (lf 64325255864357) (lf 64325255864357)) (node (lf 122060556353738) (lf 8560262136579375169606) (lf 122060556353738) (lf 122060556353738)) (lf 3490077)) (node (node (lf 5973155863) (lf 8265006123018195828766) (lf 5973155863) (lf 5973155863)) (node (lf 1135012671294636188) (lf 8707908112678497615880) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 16443580645) (lf 3473755)) (node (node (lf 88859811120685952352403462) (lf 9298113870836938735660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 9076897040647423164430) (lf 13490512009) (lf 13490512009)) (lf 17114718443) (lf 89620801781790))) (node (node (node (lf 2617434119) (lf 7379409277394614468624) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 7896125303430559924288) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 8707908129171172032550) (lf 48934106488855) (lf 48934106488855)) (lf 1040497)) (node (node (lf 9731956873) (lf 9297942725255005323292) (lf 9731956873) (lf 9731956873)) (node (lf 30239992635415) (lf 7305577260705321746440) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353181) (lf 9076897092324469669996) (lf 16980353181) (lf 16980353181)) (lf 3227943)) (node (node (lf 10537312397) (lf 9372080983420424912926) (lf 10537312397) (lf 10537312397)) (node (lf 12953526449) (lf 7969732107153134878732) (lf 12953526449) (lf 12953526449)) (lf 16040927463) (lf 3252619)) (node (node (lf 57728185999399) (lf 7896071250339426730030) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 7969876226739257507860) (lf 15772262603) (lf 15772262603)) (lf 7852679221) (lf 864786790463569966))) (node (node (node (lf 79791760605864921497911300) (lf 9297942718657935556624) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189365777) (lf 9372081002112122585152) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798002144061571222) (lf 8560262124484747264048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195139)) (node (node (lf 3557007381) (lf 900805694897848348) (lf 3557007381) (lf 3557007381)) (node (lf 31339772813353) (lf 9002749773083725561864) (lf 31339772813353) (lf 31339772813353)) (lf 1843297) (lf 3359035)) (node (node (lf 12953297041) (lf 9298077839840896450600) (lf 12953297041) (lf 12953297041)) (node (lf 117111478853765) (lf 8560172032700990390284) (lf 117111478853765) (lf 117111478853765)) (lf 128108541542600) (lf 783715955024183312)) (node (node (lf 97318121824393) (lf 8264961099116549947444) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630351) (lf 8707691947592964833302) (lf 1630351) (lf 1630351)) (lf 8523800663) (lf 954868685058244672)))) (node (node (node (node (lf 1089541) (lf 1135019264605519939) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 9298167918430513791028) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 9076590807967389319204) (lf 14430134419) (lf 14430134419)) (lf 7852597337)) (node (node (lf 7527046280383705464964) (lf 9298077826646756917264) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 1144031961552912470) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159866687700) (lf 9076861034940148318264) (lf 123159866687700) (lf 123159866687700)) (lf 3457297)) (node (node (lf 118208171532423) (lf 7527046288075924013086) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 8560172030501967134728) (lf 417835) (lf 417835)) (lf 1990851) (lf 3539273)) (node (node (lf 88255274414894044026257412) (lf 7527136367765052981292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 8560172033800502018062) (lf 48933166948361) (lf 48933166948361)) (lf 130307900154029) (lf 1008895937198424092))) (node (node (node (lf 13221601413) (lf 139646433361987) (lf 13221601413) (lf 13221601413)) (node (lf 11879686285) (lf 9298167919530025418806) (lf 11879686285) (lf 11879686285)) (node (lf 134704738771141) (lf 6789194543922755797030) (lf 134704738771141) (lf 134704738771141)) (lf 139104597410012)) (node (node (lf 1187857) (lf 711654510547943452) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530132) (lf 6051171642093026263048) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8389369941) (lf 8707908146763358076998) (lf 8389369941) (lf 8389369941)) (lf 3440927)) (node (node (lf 5973155849) (lf 9298059819944828796958) (lf 5973155849) (lf 5973155849)) (node (lf 8523358271) (lf 7969633027961332547596) (lf 8523358271) (lf 8523358271)) (lf 15906676933) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 9371954890327439704108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 7969669061156398088212) (lf 14564270277) (lf 14564270277)) (lf 17114718383) (lf 774711505823563816))) (node (node (node (lf 10134560903) (lf 7084306408210998558736) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 9371864829330008408128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311441748167) (lf 7305739412282139934768) (lf 119311441748167) (lf 119311441748167)) (lf 8523751489)) (node (node (lf 9731940489) (lf 810733702350274588) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 6493929528659879837704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6376054815) (lf 3391789)) (node (node (lf 10551816850382935736334) (lf 7084333443002902364200) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 7231916387398939181068) (lf 680003) (lf 680003)) (lf 16577847527) (lf 3449251)) (node (node (lf 57727649128485) (lf 9371810776238875213870) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 8560262109091584475156) (lf 59928551661581) (lf 59928551661581)) (lf 7852433461) (lf 1135002771931029550))) (node (node (node (lf 7379454313395251101828) (lf 9297969740255699828752) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62125695688745) (lf 1135017065582559304) (lf 62125695688745) (lf 62125695688745)) (node (lf 5973401685) (lf 8781695110963702595632) (lf 5973401685) (lf 5973401685)) (lf 3449251)) (node (node (lf 810733704834072708) (lf 9298077833243826683932) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 466999) (lf 7969741112153366380552) (lf 466999) (lf 466999)) (lf 1843421) (lf 3506491)) (node (node (lf 105563720745104) (lf 1008898683024703528) (lf 105563720745104) (lf 105563720745104)) (node (lf 8412670170696942895236) (lf 8560262104693537964044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108541313192) (lf 1008895936393117712)) (node (node (lf 128104447402121) (lf 7527136372163099492404) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040648847) (lf 8560262110191096102934) (lf 16040648847) (lf 16040648847)) (lf 140204310421687) (lf 1008911876090257472))))))
set_option maxRecDepth 524288 in
private def p19435 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c763a987248e371d4c38e469f8ea61a7a37fc75f0e351bae3af86ea8cf31d9433c46fb8eda1bea076c76d01d91bbe3b686ee8d271d8c34945098e86142237ec7410a1112c639b84b08df71cd425843218dfe0c8237cc6fb06411a8e37e83208cf31be419040ed8d4603b2000c679000119ee33d800080ab01546b94d6980b635a26a9c3631aa506b60c781ac8d9b016c3664d2383c6348a1f2c36107c934661b08d18888b01ac22241bf832206fa0dec191037906ae0c781aa834f063c0d341a9831e06a20ddc19103750dee1b0837a87030d841c0438d86c60e320d2c18f03490df61b0837c86f30d841bc42e980d20ba2236c4f108d91d862b287609a2f01a468b4d7780ce35da67fc06d19fd34161b08d049b370fa41be4317862e0c8c18c4d99883611ca6aec0ef1ab933be1ce8cee9b2f00bc6774d9582ae03fc6c9c015013534360e98d0c8d6f1adc190873f0dfd364615881048db71c0436d436f8056024c1b74d2f81ca020a686c18d049a171c69745cd8b9a15ca174c19105d234326aac68f0ae5056620d84eb08ed04261618159021133be1ac85291aa9111e6778350886f111c21b4d8f831a095c0d9437186b20dc26c6c5c50ae506d60c681b49ab306346b982571ab1362e0608076838701a40c882e9038536262a6838699f7064467d452f831a14ba67dc2e519f5361e2a78d649ae3173c2a18d708b0b161425b446d8b7e1932233c46d08cd0ee603583b8886710cc25b476186c601ac238838c86ff010c1bf837d088e1d826c2c34d02fd1d861ea84b68eaf03946b046958ec21a523a7c7570e9d0f1629c844107891bde3b686f70641360e1ab82ac9acb06340e88d649a9335246b94d8185aa35a26a8c21301051c5601a807c8d33064467d46979a9602ba33bc03500f502b638a87570d3202b20dbc55500b606341ad80870496354433d86790cee1c0439c87630e321b6434b8389036e04640564d6f86c20dfa6a4c0af1a921c52385c70b0ec6016c6b74d7f8066037403d4d7d806635ee06e807c896b12d42394d7986ae0b0c18d4d4782ae02721dcc55b06c60ee46a34d7784c23452233c467096d35d627584b69ae715441c341c1832207026b8c449059617c26b7c7130d9935b622982d302510f161b083c49ad71ac435e43c580860f126b4c18d0aaa06d268bc55d1a2d0a6e1a7829a878b0f141bf4d6780461d426b2c24b0365356638b8d590365358e0ab803b1a41358610680829abf33f43894d5d859604126adc60b0c1a157c68d4d598e721b62347c3871a4e1d12297c24d036512ce1ac852f08460dc223dc68f0e021c641c3447988f212cc23d4d578b9e150c2914d55884a0dc21e3c543087e0f1a671c36119c51a3639c868c9aa71594031838c8afb14dc2be4d5180a2021c0004d238316348a6a7c129024e001c059807c9a9b063412581b3015a352e36b8d498eae1a626a3c4630719351600380030245350e00181249a83084c1e8808299f701b467d412b878214e42bb41278256003c09345f3831e00f40d245ef81de03fa2d6c5f30a1e17ba2d5c5ad0a1a16aa370c7530dc134fe2ed85df14c534f610f825c835b151c0d64d3b85d20b9c10b4437886e12da69cc089013534de2e785ec9a6b173c2a185ec9a5b03bc09247118c4e2ea2307c7610e220e1a305c60b0a2a183a0e1c56703851bce3af86f28eab182430382e908e9174e20e85d28ea3013c69646cd8aaa0e1e1ad83868bc7013402d8b2c833f14c40cf85e30d9a1d443aa4d338da61a1a698cd3110fe176443d4d318bb6177c45046e78eae1b9a697c57303661b4c3a24d2d86b60e1c03b87110ec21a1a395c75f0e550f1e1b083c700720dfa695c5570af11d7619087030eda1bda33fc67f0eb934a61ac836e9a4f1d84388419b8316066a692c05f00f9348e15a852b005a0672690c0ef0201028e27a864a8143028400280a28c0b13b430286489a3f05241a1811302c534762f385e50a45346e273864a8e63117439886be8cd7198c3278aa48cbf198c48546558caa29c4536865114dd195632f8aa50caa2a8a32fc65f0cd62a9a081c4f10b6e192a042c103000e0422041c0850006020a1f2c04306f5022e04583e5013d1aa63af86a89a3314e41bc4d1783220b940fe81c08da314ac0cd444586c61b4221ac435088a12da68ac1910aba07e40df4d13808611240824d11883612da3a6c7610e990fce1f683f308d212da682c547008a0df2386c7390e191b263b186c88da3118c1d9838c8cfb19f4368426b8ac215a413546bb9a0a1aea687c1c30ac6159c3264d0d8ace0702685c191038534260778122853b0a741364d078b7e02ec1364d058eda1cea681c4d10899340627885bf0c9533fe0c8856903851d2e3ab874a8edf1d5c3b74cfd8ec61c2a67dc56903811cbe3b6872e99f31ac439e46df8eca1b7a398c67f0e6133de38687390d9d33d6375875f0d651d9e375875f0ecd33ce2ac85768b03142c304457f8afe142c2c04cf18d061da2340c0a50d021a7c0654cef8e0a1ac63b286b08dd31d943744ced86ca0d9c25b4ceb855e0afa674c47f083210a2673c58f046d33960a384c702a51a16342872f08b9338e2a1837e99c31b1c369c7610da51b963a986e48dc71db43714cdf8836113a66ec76d0d751b0e39f86c28d071a0c35b4cdb8196336635887650d35) (ReplayFast.packedGroup 6 0xfb46028db1025e2fa2237c0e5190611a462d81cf0056374c1e8842507ee0fec6618cd500b609340d986d90e2e0e2c22984a288d300ac6e983d103fe157423444259ba600ac1e88549084a316c0ff84698afa187466b44258aaa154c6ea8cc2856b00a4115819a80cb00bc15a819c806f016c02f80e5190601f400f8037006630f45c3822b03361b1c3698d271ad20b4c032845307150b5602b82d503690f1e01585290a4e32d41e38cd68787039c03e4389879a00aa120c50b0351020603080808057039c015410d883635d202cc70f0cfa0672015cccd01ca320c0158059198609042348c3d0712007c01c8035006632d45f48b8707221094115810c871300ac02f8dbd199a00ac02c8cc308d20f0c6698c3d00be0e24299846e87130f0c6698c3d0482017c3868701071232d4077803117d21d0c387867d033a0ad46f0807a8e1b0f0c6698c3d05621c323a1c42506e11c36120805f00f601f40ff83c918b632d4018819d1b461b1a1c4c24100be1c3436a871300f607fc62d805b0aaa35a46b683888e1b017c67e870d08df11bc65a470d80620dc42108425020a2fa2380c05f08df0f2403e43c3987a11bc1e18db488df0394641801f007200d40198cb517d22e1c21283b784560eda1e1c3970a9a090402f80e5190636a403e81fb18b6016c30f8cd708de0f0c65a446f88de10842128d5d17d111be018852b076e0dc43848cfd0da61d1c0d982790ae511a60158ccd006e11a4669862b193e081c6d44469806e00ac1058da88483039464181c5048230f401b8da88483077c0e381db19a6316c056cd17193d0166015805f199a039464180ad003e00e401b8035006632d461e8be9170e090c212822b04820edc669876308d211bc6af822b0a6604340cd80590d9e2ecc38683ed01860dcc25b886907ba132420a43b783be0e74086424181ca320c1c783bd021a077c66940ad80560edc692405184820692015c0511986018c0158b8700663722028cc05015a2ecc0158b8700663334380805118b601846ca807f0e86334a028c45700a200cc0728c83049615543b68cd319ee1c6436d8d9d1abf07140414cf788ae0e241c88859996a14e439c476d8aaa0e5c0e9876d07111c066028457176601440728c83071e0f3c669854d07121c6436d870118b6074c6ce4701871e301422b8bb300a20f3c669854d07121c4c67e8061078632d43808be90cee1d0e0fd8db4815b00ac5c3803300ba01ec6028ccd10b202b462d81fb03fe3742056c38f00ae02b461e80e5190637141098cd30a561d0c677c3fb19a921660158b8700ba1d7e019807c815b081c6e2402b980a33340568bb300561d7a42bc03700f91d7e02e8dd8821b14cc0cd8cf706e101661c88dba8057333460280ad17660174086838f076e37041e78677198632d46698be900b2115c015854d1abe33ba086cccd038a0e3c60280e51906358462d8137193e081c1098c3d19a600a411586d11b7e1b1a056cc05199a039464180870186215c1c7810d02ba21640568677038a1d7c62d8d6183f637123afc0e519061d7c2aa854f19860ef466940ad80a20394641806300c2330c62d84570aaa092c056838890b3358460241b78a7606ac19581a8821b215c1c780e51906030c6028ccd076e330c23c8457026e216464f8131021a2fa46ef81b718b601840fd86769bbf00d4014802b187a32d410382c71127151c0d5485781ca320c06180a5180a33346cf8ddf180a124c449811510ad37861098c9e9bbf11e40318dd980fa00d46b0c13117d103960728dd919a60f3c6b04dd99bb2370a6eec61f19ad37661e68dd89bb7089411e8c3d039a1b426ecc0e51ac1375e01b81a49bab0fd466a4d61810635841088c9f1ba7189c6694dd19b6a334a6e7c4eb08e53736364819c9b97018c6e4c3b700f9371e3128cd29b8b04dc64f4dc38c4a33326e0c03900f536fe6d183b7198536f61c7807c9b770fdc6614db98b8a33526dbc3e9082936d63158c9e9b2300c41b8819d084236426d9c54f03b206ca6a6c55500b6342e1268d4c84cf099c2b18d0a9b6310f42194daf856202126d5c5031b5536b61ea83db1a8d36ae12785b29b53017c03d4da7899a18fa6d2c4c90899368e69386cc9b4305fc152809a88b3305c22c8c1e9b3f13cc0b44d9d849606ca6cdc0391b2f14e41be4d0d84963432697c2111a5d36560ff806100fd07a60f48c271812074c6084d5f9abe0e226c3c44919c5360603187629ae713d40b44d659aae14a4017874719fa0dc26acc0530496153c0d94d578a5215ca6a7c561071935363b686cc9a9704f45e14d0f84ae34360578d4b03651db638c86db036507a60f48c19039e302a0f4c1d703d2301a3b2c56907191d8e2ad838c86ff0d841bf41b7818606da3aac5670ea91d7e0298d4c80cb01946a7419f8316067a3a9c03b1b291d0e2a78d0c86df0d641b747418aa2356239fc1911a1d1ce61b08d9a8e6f012c6c34735809a3592392c3611aad1c1e02d8d808da3062c3684153828e054a0afc14902bd05960a481648c7718bc31d419d831606720aac14702a9053e0a3814e82a3051c0a8437386b20dca0b1c14902c505860a4816087130d6c1c441b3831a06ca1c5c35b07151c061ce8d968d8b1c1c36246b98e0e1ae2350c7070d411ab639f86ac8cf71c0433d40018e72000238bc7390e2d)) (q (ReplayFast.packedGroup 6 0x9c04c83f719860f3405f805701b600f401d8c3d17d214cc056874306e233342108501094902b601e8c3d079a1c243878da30cfa02b462d40db80522cec0288c8301b2031c5c3809907ee330c1e68cd50aa2013c05f805701b6342c62d40db80522cec1028cb507ee330c1e6804f01b630f4056860f0d8d02b629980291676009c0ce819b056208943a98be9025a01940568c04840b14e41e084b081b302640148b3b040a330c2378399072a333465a83c517d200a459d812d180a03640b3850103020c9c0c3446f99aa081466180511906015c2378d4d18b511be2378cb519aa0814661855100522cec02b852f187a00943a8452f808a036a258c03f0e7111be66a8205198615440148b3b00ae11a6013875085371c74258420587ee026206dc1f3036d02be2a9852e813301446418cd500522cec5d9804b049e031406d8c9f01321b4c6938695040a316c2ae81fd015e021c5c3829b198601b413681be8133036c64f836f00522cec0288c83018a012c02b8cd50d0e1a44363807707722e1c043809917d20b040968cc3180a154468b8d0d18b502661dc8b87071e00a459d8099196a0e541cf8cc3199a140425284a308c20fb46d8409986de14e402182c706fa30f41ee822b01310ee61c7836f079a330c1608be900760b1c61e8859079a330c1608be90a6606740cd82b1076b0894070875286df00a459d801f004a008c61e8be9058f082429d82c70355036e0148b3b01b6009c0118cb517d20f14130429b879a0152102c5530e69039615b83b481b701446418cd500ae093c0148b3b018a012c069868b0dce172414d40d380522cec03b813f026604e46668c0517d20ee41e28cc3072a32d2028c05719aa00a459d80d300a22e1c1b7820f03f2327c62d855301b603945d980870182343a072cdbb00522cec1cc839501c9036e66a836f03f2316c2a9820f193e081461e8029167601445c3802101a6015c0408bb301b60fdc661860f0e1204fc09c8ccd17d20f2c28083c5082a32d41ee85331a5102062a9802101820202212c139193d0ed6298819c86df15fc1c78425187a00a459d8051170e0084069805719aa0f041da8cb5198614cc2a884690c1e1b1c384836f033510960148b3b00a22e1c01080d30a76082c2128cb508de15242ad8cc30afe0f2c666860f0e1204ec259813f17d2335c64f8041059606aa237c53b0af111a666a855100522cec0288b870042015c3a84425878215fa1e8c3d70b11038e05f807681a700a459d804d0096316c6bb8bb280a3014407180d3193e0d5c11f82ac81a700a459d8133027e04e46028ccd17d2140401d81571ac636b40c084f31b61014602b8cd500522cec10781f9193e316c0268133027e04e40698c05199a2fa45d983b90076330c0288740879b00a459d8051072a00fc65a40d38112034c0148b3b026604e46028be902ce00ec0ab8da0847704e45f440e5827232d466683c517d1020612b80771a6606ca02bccd500522cec0e280e50476334c1e68057170e00f404043cd838a082a02bc23b19a600a459d8057190607440f381dd18b6327c61e8d1700820f1e01b8c0480af08ec6698003038a00a459d805718b6072c61e804117d200a459d8389077704ec6664389879615fa16ac3f717650b060148b3b025a04ec60283b91999015e0148b3b1aee34545d982450096021c0608d49198600a459d82c1180a04cc0968057193d0b060148b3b1a2e0ee464f8261827e333211dc003038a00a459d81d903da07ac0f28c5b193e320c61e8045008200f465a8be9170e0e8411d8cc3009e0b0460282e5037609141308bb3010e03046a442c1805204b459d423b80522cec0f68c9f03b2316c0e28cfb025a3012105c38f0afd03960148b3b038a03946698207010330f40e581dd03c2316c6418c9f1a2e02046024207838a06da0e9c029167604cc0968c9f058e2fa2072c029167607140f681eb03ca327c6418c3d04760b040d240df858206aa040c12d00af35e45f4405180522cec1c7839510b100de0968be880570b0402840298056015c0148037038a039464183d119a6074c62d80611afd015e01b81c5005203740414037805600a401b8cc300c60eec6be4037805200cc015820b193e00dc2a6855519a6316c1e88213010100de014802b0416327c01b8cd301ba350201bc029006600ac1058c9f01ca320c01b800d00c2017462d8bb31ab21b5436483cd01be020c1038c3d00ae0e4c65a83e906f6027c220822517d200b4368405781ca320c1e3803700c2316c02e8bb31ab21b4c3a285cc806f00a401983891af500a616a81c50416327c0fd8c5b01ca320c01b8c0500ae084c669854f040e30f45c3802904561b4436386d31b3a2ecc0d9824d19dd0b5601583cd01ad00de01583cd170e00dc06bc0e7010500de1058c9f01ca320c0e28207042607ec61e8cd318b614ac2a782b50d8e1b4c6ac8bb300560f3406b80371b75082e0728c8308d2316c0e7802b1ba60f44212820b0092018c02f8cc3180a0b5436c87170716114c28084a284170394641846918b6073c0158dd307a210942378405081a366c38a857f196a2fa430e820b19ae30f429b85330aee01942ad85570d8e330c66a86d300b614ba237c0e5190611a462d81cf0056374c1e8842508de2ecc0298d9d0db21c5c25184a508a613ac1c58cc30772) (ReplayFast.packedGroup 6 0x7e08480e300522cec5d9802b190603140258c05011206a406f801f004a009c61e88931969037e0148b3b1766012c0158c83018a04246028089035207ac03b86890d9206ac61e80df0da20ed45c341ab821200a459d8bb3009600ac64181eb018a01dc3448cfd01c6301404481a919ae149c02081a50356151c65a837108420cc404241a999ae149c0148b3b03d60ac40e986890d9206b40ce81a8835b00a40d68b3a83a700a459d8077035b00940d4c1d3187904260148b3b07360362044cc0500522cec08482cb011104265d9802b1906038c0d48c3d037e04240d641bf80522cec0f5803b00862e1c65a80df07421b3c3468098835b00a459d8025020a03fc21084490886055c65a8ccd076e2e1a0d4c0410a8a0b3c0d54109980a038c0148b3b007e158c003800f03820bbc08484430101038e01f805100522cec0158c8303d62ecc062839b0a9a038c66681ad196a06fc0128021187a2e1c1f481a8837f15340148b3b073600ac64181eb176603143a841ad8a9a00a459d839b0056320c0f58bb3018a11a2071c02916760e6c2a68bb3009600ac64180c508f6038a0d4c029167601142208d6717d1038e0e28029167601dc012813f035a30f206fc52b056901162a380450701036666180ad87ea00fa02bc207187900ae015803f04c6158c02b803f04c6158c0e281bf000600a459d80ad19a607b40f28c9f01be30f2056c1c51a5600fa040c135199900ae01f82630ac600ac66981f9010234aa044c133193d020601f80578a1a1704027c4f10c9100ae01f8bb300522cec027802b007b0e6c028402b807e098c0148b3b009602645c3802b187a009403b80bf047e0d54155402b807e098c2b18029167607bc01e81bf005601a464f805582663012027c03f00522cec5d9804b009e01461fa8cc2809f1a1c693802916760e6c6c4403f80a2334c66a805700aa020461e852b0a96363402a803f170e015c0148b3b0e921a3404c8bb30112013c6dd408980522cec02b803f170e01543a4868d01322ecc0448744813300840258d8a810333540288cd30b8a020466680e30d1a1d24056408180522cec66a805701b2316c0268055007e2e1c04080991765036607180d901c61a343a4805519aa0144669854b00ae355c2b98cb50a4a149c315804519ae327c16481f10355026604c80e380522cec071804b009e36ec5d940e380aa00a459d803f170e00840288cd300ae335403b80c1176617140448745015a370a06cc05119a633542e38c8301c6036465a40e38d1233f402a8029167600fc5c3802100a2334c294874309662fa43158cd700820b3c64f8545040206aa06cc05119a633542e38c830a8e0114315861f193e335c10082c9035502b602a8cd500a2334c2a580570ae6355c2928527196a335c1df843f008a35ba04cc6870113349c02a8cd500a2334c2a583f7070e330a02ac0550112301202ac03f170e0144669802916760e6c66183a3199a015466a84450ad20fdc62d8bb3009a095c043869701b102261c7805119a600a459d839b19860e8c66683a1196a04b45f484410a020f9424e83e307ce0166230845f096d01560148b3b01820b5201fc05119a600a459d8055071e0e6c1d183a11986333465a803f07d202241bd850b088211141e3405580a2334c0568c3d0a5633542a5805700b2015434687491b1901660148b3b009606a202ac09900aa330c02b8029167601dc02c8c83018a0b5202cc0bf00a2334c0568c3d0a56026402a8cc319aa152c02b8029167607d460280e3011232d402c8be9027633341d9850108c6127421085c51ac9016601d81571ac617bc21082b100b20dc20fac029167604b409a813317d2333464f81570a020d5c0c440e38a1600a459d8445199a04ec09f8be9193e00ec0ab80db81de0b0c07f40ad81320154661805700522cec01e80db17d2038c5d9804b015a04ec03b812d027233340628c05193e320c1008445047a0902056c0e3176633540288cd30a96015c343868d015a1d343a48c830b8e36ac2b941ad83e2327a06dc0db03532ecc071c0551b75036e01e809900ae00a459d804b0352320c05680e301b506a60148b3b009633540288cd30a96015c2e3824f018a01dc345868d0dce1d2414c8d570ae6089465a8527035a0b3c66b40db847a0b343a940ad80522cec025803d00a2334c66a86870da602b462d80d984ae36ca04cc055198600a459d8025004e30f465a854701130eac258405599aa0144669854b00ae00a459d8055017e1d4400f809880ab00a459d804f19aa0144669854b00ae015401f8cb50a5235540288db919a501560148b3b009e33540288cd30a96015c0448bb30e82015462d87130d9202643a880c5190602b461e852b0da206741128307193e0d5c0fa82ac815b0144669823d03de06a40158545193e188466b409980a2334c0148b3b004a009c0118c3d196a2fa42a383e909620e041df84491bba3332044c08900522cec04c8cb507d202b46a38ccd02762fa2056c3bf07d20dec21c842f07e20fe425b409980a2334c29480291676013c66a854b00ae1a3c6c6405180ae00a459d80511906026406c80bf018e2e1c1fb80891986081465a80db07963334056813b17d2100c6a340ad80522cec01383cd007a00ec0568c3d17d214cc3a140db80522cec0288c8301b2031c5c38205196a))) (q (q (ReplayFast.packedGroup 6 0x12764c483c711a502e624e899a803b02e400e4165868e05920e9cb8f03a630fa1e6c0ab068e0f32259c6e10d6912c60528d72893b0f1c471449798ca18e4634447b8dc61aba170c10b05c1007605b801c80cf070c39f80671ae5008e011873f00d205a2237c117028111a641288290a45118e1fc829d81760ebc14e82e904e10f9630183e488c3019c0e0445f8a1e142c306444985220a044b044458ba2148a221c4f10c8910e602e8d728863198c53644259a0227620ddc06103750fe627a864c87d316f429143e58bfe148a1e8cce103690f3626f8164879716e41e841198232137c0b143c7898e07d21e2c093040d01161a3804485cb14c417242678502099a0b0c4df02c1052e0298d9c81db052c076402780b6009a014c53500510efe02f8d2c875f13cc1d743bd8792366a036c06d0ec906ae0d58232847b131411e43bb898a111c11e43b9897e0ede07c8152876b06e417543b385160d421d8c4c103e90b8e26282e2875f02ec0b443ad8242367a1c5c73102c50e260b28037806e03321c3c4df022a058a1c0c4f50c910dc6263815486df239c0488a4685df198c52842e381220552170c2e3063a0b82176c4d107aa0432172c2b903390b560188533033501962998064859f03ec07c8846859b0f3c69742c9817e020a163cce103350b063828350855b0f7c4c342998aaa0e2a131c26304ce219413c888c84cf09d4141886a84c7218c43a828d10dd098602185ee84ab14dc2bb412b8aae04aa122c0bf1b0909061d883af0431058608a8160847b02540aa423b8a7e14f4225420b8b0e12da08fc4bd0181046e08d811f0039082620d84970899081e1438071019d080628a850b0be107e625e81f5811e05520f9caf31876076460641f18b7e09ba0f5c5670379074e03381ba837f1d843b282ec836f13c432541a78a82069a0d9c6790de20b6a0d6c1a519e205420d5c31f057906a610f8279046d06962c984c30c75042620c847f08b903962fa856b0c59038e2b181bc81bf1ae439640db883611d206cc1af05b9034e15781af0d461b9412d40c181ee054a056c767057d02662c98910812f10c425b408985661bda040c2af0ded01de1f0871d0d69015e2a281a680ab1ac43534051837209a2025c3110afd011604980ab04ee00fe0b2803d819600de34f86c080570ef46c040298a6e14e465940278aaa06ca011c06704cd00862738648803f00fc1fd80291676007c62d80230042072c01e804118790086015802916762ecc0258021196a009c02280770d0e349c00f8c5b007e0fd401b4045976600a459d80c1170e008c0ab803b00a2327c06d8029167601146668135180901460148b3b04c201165d98029167603045c38023018a320c0ab80bf0a020d540c4402b804232d401f802916760e5402840218046007c62d802916762ecc0258ab11566010c0108b87007a00ac66683c50882334c0228c3d004a015402b8077071e0fa41f24057817e140404440558a5600942a7804b0d121a1c36486d30da2067439b8db3036a0abc12882550dee1b7411b4045804600ac666844100422e1c1f48044807b008c00f8c5b00522cec0e581d503b230f464f82c719a500ae6e38021040a2e1a010c023008600ac66980551b0e335c010861f199900860158cd30046010c02a8d8719ae149c00f8c5b00522cec0ec8bb30182021c010804b007e11046b7837b0a8e0f7461e80570d1200f403b405780522cec01086930d92025c0ce814d1b5d015600f8c5b00522cec0158cd303b22ecc1c780990d0e349c02a8ccd075a00da02acdc700572ecc0148b3b018200840118043003e316c1e28ccd015a330c2aa83990ea2072c02b402380522cec5f4842500522cec5f483bb0056334c02a8c8300522cec011801f18b62ecc0258081017e03045c383570a02022465a83a10a52034c1d98cc30d9a1c4c38c86c90db6376c6d982450555034e01f841507ea0f74661870b1a5102261df8db6810300ac669801f18b6153c0148b3b03b204246b380d880ab007c62d8029167607640118bb3009600fc0628d590db21a3403b812d02760e6c6028ccd19861584222402b80522cec011801f18b62ecc025803f0aae00ac61e81cb0582330c2aa8055190603146ce86d90d1a01dc1ca812b196901560148b3b027633341078388806f1b34661402b807e14ec1048d2a803f00a459d801f19a6015464f8d17180a00dc00f8cd300aa327c68b802b190600a459d80d3187a077404480811969034e02082c6810330140148b3b078a0202044c01f19a6015464f81fd06de00a459d8bb30056320c062804b01121b3c346820b00ed022601f801f19a6015464f808919ae14c41b7802916762ecc0158c83018a012c15a819d170e0ac41dc807702ae1a240428cfd08420dc202ac029167601540148b3b0056320c0f380df187a009400f8cd31766012c06280d30d121b240728cd7027e04e46668be9078a110c65a8d630a660ad45c340df80522cec00f8cd303e606dc020823a811314dc0fe8d2a803f038c0148b3b007e158c00f8be901be022421240df80522cec00f83c6811301a417281c0803f04240718029167600ac64181eb1766031401f85630096007c03480ef03820b9464f8089187a009429581bf00ee1a2467e86c91b2203940ce8cb519ae0ac4689408980820b340d283310bdd) (ReplayFast.packedGroup 6 0x1cc06741a7878e1acc37586a90d6a1b8435786e3011e0c7c13b821f19ce1a1c2ed866b0c0a028c54c85af060e03dc24382bf02820c7408584b104b9038e15083b502ce014205cc0d301c602e434a81a71392237413b821f011e0f1c35a86e119ce28720d3c0b90356238c18381a6835702e417c81aa817302e4071c695132a266c17d80e281731d0c68080b90d1d074e35686ec817302e417c82dc81730a8406c83c70d06023c0a3862f0d2a02fc07b80b9051e28f455282af068a1be40d7c2270641036634380d905e60c440d5c65f034f038c04783c70d6a1acc37086eb063e09dc10f80f719ce08dc51e863919d50366179831101b2038e34a88cd133626540e080f7055e1d1a06ccd010d2a15f434783c70d661bac3278a41055e176c07b82be81a7097c4c040578d2a0c9402b8a1f121a26f434580f7029e1ad434f820680af06bc02b8273064a1d0c182865f03821ad435986e10dd61a4c0ca808f0e8a06aa02bc3250d2a038c192869501a6015c38088cd060a0a1c0ca80d880af015c19280d30d2a0c140e98605034d034e34a8995050e034a0e9c5630d1a15f40478750835f015c34a85610b1206bc50f890d0d460c1407b82230c0a0e0454d85f5090e051435286a70d561cbc358869f0182129c254845d02161d020d7c65f00ae1a5433586050c8a069e263830b0cc61c5c54c80f70182121c02a40d38d2a237418580d2830b14ec12140e3943e0c1438640d99612375c60840d3817e265404780710ad22d7202bc54100ae23144c0869512ca02fc192835512b614a4047897f0ac6163c2b9864d05720adc5e38b5d007614aa05ccb5d0ea62f1a02bc695017e02e402b8185066e118c32a40578d2a0c941aa80d306aa0c9434a80d911ba238c46682f7050e06546088057034e125a06cc32501b2266c143867a81b302e4192835501b21a5405f82f7055e038c0e086b30dd606bc36e8b0901ee19dc5e341c1898e03020d7c1950c9a18e415e40e3864a158a06cc695017e2654143808f05fa2d742f9852b1822000c01981c1161207940e58c63187e157423040b98a821a5419283550172034e50f8a3f05ee1c3205cc3250c560d5434a80b911ba234c47188cd068206bc17b821f03a630fc55780d30a62149a05cc3250c560bf40a383550b1207ac07189d11336036405c40e38c5612741a081af03a630fc071853104a6034a0f5c62b0d2a27dc4e48259035e07ac61f4765898203f40a9470d943e1c344de868b0ea306545ae85f3182104661a181188e93142c2f647478d661bac2ed82be8df31be41e3464d811e19341e34745811e0f1c31c864c8e871a543a1467b8d2a27dc4718a3d133602e42c781950cf51d0e50e86511a02288212cc49d035e18ac34a88dd132a288412c83c6893b1a544e4898911a6127415781950df303dc35986eb057519de33b8035001e03fa343c6950c8b198c50e45298d2a25944ad8961130225a446282af043e0f1c1a0862f0d0d03660ca864481a718bc15786f90642034c379868301b2190c29442fd8d2a0bf418289f68e8335cc05280cc8e7f33d415f47398ed21a0c060457d9442194450e4573898e15cc1b845618ac215f44b043e98b720fa239bcb6b0c4a2db2398cb130c4e2cba396c00d0006027a38ec2ff061228aa38cc33906a11c5e038897e8443340411047138d521afa1bac3751a051c364de828713011c2e6328c1104622d722b4c569161101a605d83af038201a413445638ac6256c147897e8ac70a1c14989ba8a5734e404d800d038309b41348563038110c6295843089a31344688470180e223122b4c5690066003404d46dd80e2256a368c43900f9096612c86ae8d9f1afc366c6a902811a561968694886310c453746b780d604a22ccc4df09021662351c07113011a5e259823689e70d340c4425986821b8c37784f304b10c7e18f89f08b9b14bc2e6469586461502349c66313751a4633582228d1f243c328890a8d1b26fc32889ba83c7078c62145738d7215ca345c9bd011e2432344caf915ce078c5804687828e1ada33dc08f0c9b1ad437082388c8b1ad4047821f0dc208ca315c62b04ee09f44ad462b92c20a1c4c4452f8cb614ba310c4f519d90e2e26f838a8c1f3364067405580aa05121dbc4c1076d174602e806104d117362e38a6c889311244b6827d13b1171e32b8a708b630fec6b941bd81f233a20ddc4f10c9619242db83e481c706f407181bb0aba2c3463381ed18fd166e04881508afb09f42be45878b0e1afa2ccc4190715162605f81808b0f1aa40a1443980be10e22bec29313dd15ce3b5863a8ad300cc03d4561850a09f44bf4549898e0ee407c85488aa3198c4a740bd800a02f22a5c5af036d0b7616e8a3c8a93037c67445478ca220d218fc66313dd0b8637786ae85bb1944520425f8cc625fa01bc03702bd088e5538657154507ae07181eb0c8d088632b8aa6821f042c0878169014a088c12e8509044219ea0c3c0bf030d096612f831f04b2096c052864305c205a212fc2db05ba042c3218169014a097a2a2c11305bd150605f81888a57199c295402389ea008a29ec447029d140e2cd85030b3111b62ac821a80cf17d4236402380ce008c1fc453189ea038c03383f88a5f19bc552452b8cde2a8a111c2230b620972231c5bf08c514a64df83c7121d149e45e80ab11a5)) (q (ReplayFast.packedGroup 6 0x1a1c34986f10026100c38083fb0b7e13c428d851106c2002c0b684d719da1b741b185a502b62e7459f83df1755002e3438693001619b43d2400b8df202fc00984030032002c04e86f10d0e1a4c38083fb0b7e13c404886f70cca20ec38883630c42081c26984891042348438647118d0e1a4c59f848919d91c06336881c8de31c04378470d81f22d22380c6870cb21a4a37cc0130dee102c3c246f78d0e1bd633686928de31a1c349866d10811bae14f826889131994244866d1042134c41d43638d0e1a4c009840b0cda0d8c3c246df8ce219b440346dd8d0e124434940138d0e1a4c009866d10291b3e09c8bbe8d8712f436146cd876e03e402a46c389f233e408f46bb868e0ed219bc347066d10a63b280df08511a8e2be81150d9d1a4e41486930cde2002349c32304451a465a38b4516820adc116863a8d1f1834324445189a6114233bcc1d181e074457b44d789ae33b2186c30d05d50e3e267867686c71eec05587dc8027004c005838f07860d8a296cc75182a08c45b0419b8a5a066a346c22d05a91a2e116864c8ce733846914661872631b22a3c22b170115162a288070cc221022a2c6730d190d8e1b083630a8a14fc1c785110d1514fe29f839907460e7c651451f87220e5c58f45178a36145c288851f0d1e11a42a388308d1f1a3c32e865310751a3e420866910891a3632e880e8d17145c2bb45458a22145c1c7868b06c20d8c2a28577165d1a2e2888517071e0d8c3458391073a15dc593468b86c20d8c1c785170a222c6c58e83970aee2c7a344c39d164d1a1e1b2836709fe13ec25b467b85c601de04880768cef139c676466b829a060a309c613003d197e1778a4e8c9b15540e3814b19c20b520cdc22d033513f61168b5680b313f402c46458c8a22ac2c9889c8c8b16442c7889e8c570fb40864251867a0abc1a882510e050af607c82bc8be7017c1e145dd936a164c54245d789c6036a2cdccad0c7232aa2c4cb310c722cd22c3ccf909f11616264849519bd13ce11d85850b49058e6728d6b02c50ed60608d6b070d0b961ea84f50206028c1c085a10b3a16ec1da41bf898a166a016c02d05c901ae03581be89ab13545c68bad049a2e4226ac4f309aa310226dc4db09ba13644a6457d867a0e1a0b2c0ab02c911d627584748ad301ac1c64563801a000c04d42e985d211ca2a0c53f163a150459745318a6211422b0c50b0719157613b89a88aa30a04145898e896b12d4200410197c208bc5a440f181e2040229fc53f19520e5465b45458a7e2c742a0c393164914fe1cd83a11941070e0e184728a4f063c29345319a0a0b42295c091116514a61be80090a45046608c87f8887700e41be40978876025a293c191042907b629f837883c31aec0b141d98126023c45d41d783c2075c0ec81cd03ca1a220ebc1e103da075c34441d995d6076460441e18a4e14a40e481e10d1114a662481cb1629149e6138c0b03aa2bc2284c091119113ce127824b18a9135612b8c7a89672d8c1188c16893b118c5858139179111be5f88b0b025a2f22231cc61161204ec5e3444580e60e92128c34702920942081c4d309e2040c31f8d1d0b76192a0d3c0950b22069a12fc347070d088e237817704460c1c12f42238446097e194825e857b050435386b1076d088e237817108c613c43248d01088a0ca42fa849d0446243451f89f106820b7c15e86f5094e1b0c68f42238bea198c11142bd857a0b7a24ec55112a1111668084f10c9217d41118329093a111430283470cc6243454d80f70963121c08a86cf070d127633189508447242c4a789ef068e127451e82df0de21ac41948222893b181454c8329070e35ac111446f80ae11bc45344978bbe0802237c663065222a216dccdd1a3d094666e86ef0dee057c12882da88c70ca43484461822a161a222c66313e1015e2228187064e015a17bc34305ed117622e8b970c4a2e5222ec6290e2102f602e80bd00f9111602b833502da10c21dacced088a12da02bc541064a015a1d9c4f107130fd4325405780ae150205ccc170c4a306202bc329017e13cc02b8a6f14da23bc4d1869501720e245014057817207141a9805687130a4c0ca858f0c990d16048860f05c50cde0558388864304841d740ad815a18ea18fc4d502190bf6396875e848f091c16d42f78d7e1bcc16fc2af05f215120e9c1d3057d005617c82be800b001400a8104846b1b7c33c82b304690806100876485bb0be416f42bd8de21ac406040818682020212fc645143d09762b5806f04310966243846e84a733d40604237802a001c04e4227802a0272111c1c11545032e14280ca817302e42a04221831e064410b420787f6367a100c0fd0e7d02e619280b883d71ac40a740f58b9e1822076c0f501d906a62eb85dd0a1102e62a083290171069e0d484b30479043e2e782010c11038e0508b5c817302e42c440d98d9a1aca05cc0b90a81034e19c83b2817302e40698a3f121a1a2c4de8695143e0abc07b82fb029e1acc37582bb032e0afc2eb85dd0d5e1bbc3718aa301b2088418f40d9851e20bc415821f0682195c55384f501460e042d785f504ba096c16f80a90362043a069c90d0d162a8c4de828f0d2a287c07b8307029e1ad4359869f0d52195c55380cb09ea181405281691536042c24381408173034c05c865f0d26036407181a68357) (q (ReplayFast.packedGroup 6 0x3dc3fb848d0bbe14045f141198f620bcc008801b0fd60c54091811302321fdc120c48d057904663f581130a2606440c784c905b203cc08c81db09c6125420d80db04820dfa08cc7eb0ff20464389825885b31fac28c8521031e1614197860d0ff2046440485fb0d7a131c5f98bed0d6208ac0aa41cf89ee073c0c142d782e61ff4336880285870c5419784ba83cf06440f342b7811e053a0d7c1af065e0ada0d7c195035d071e2498810835f01e415b81c7017e00643e683270ffa06bc23e848d090e124c3fb87f90fde106c161858506ea17542f487f310120cb404985930ae61e5a0d7c2c3003202fc3f583270ffa1f3417981910012063c00b838f0fee11a40b7809b0f2e051c04780f9057a0ec45a08b4315562d1416c82d70d0606ba234c019017e11a21c7c019017e0e3c234c32d02fd0e3e00c80bf064e1ff43e68009002e05bc04d8797011e0e3c3f585190a42182440585f90a022e0a1c7c4e90a32148416285850d1d0c9e27b832d03110ade0e3807900320c520eac6710cce20b20e7c3350975071e03c830f038e073c00c8335101200643318802839f00643f087cd017e002400d801701361e5c07f808f01ee01ec5a241c780f20c3c0e381cf03a909a65e18b4504622f2a110c5230b761f8a0e7c1cf01b9075633787d081bb02fc28e85190a26002400d8521002e19bc33887e708d205bc04d80ff0f42023c06e41cf817e006403d41c7803202fc0bf8335032b19bc333883681bb03dc5a240798a4e088428c851301ba01e42bb40dd8a4e088400480110c4101ee03d85a50eea0a343c0407b8ef6200c14787cc80330ca41a9801906461f4c28985210bda144403d409d8322063c04e407b86461f2c19386650f9e1664278830717a500661938323003201ec06e85130a42063c2f6815b032a071c116861d16a5071e2c5818f0c3a1c2a0cac18f046208bc30e8c1082b7056c118822f18390376004801701ba026a0adcb59045a2da200cc07b06460d4c29381cf02b60c8c1a98527039e144c29085ed064e0644004818f002e071c1348019013605f40ca86010cca1fa20e7c5130a4217b40c8818f0f7e144413441c78322063c118822f038d00660c8818f03aa08b400c81cf169d07560c8818f16b62ad40e58b5082b70c9c1918009002e1e443e48645098e026c3b981f509ae1ae43b58791098e1f04004801b031e03fc0ad407b80f60752134c6770b7e31140e58b0e83cf02c413441dd985231941158b6e83ab0adc0ea80e7038a0e3a0eac323056e065434941c795d200640ea8c06832b0d4c19383230322063c0ca830500322c240e58c3e832b06440c781950032073c0f38ae6832b006c00480ff032206540e381dd09e22b4215bc6870c8e0c9c19185130a420d4c2f682b6891f131c34b42b780de1a4434982b70b4e1e1c4168079097a205c07b80c1091e0c1c02a45a78d260adc33286dc856f1474289818f0b3203dc2d382b68dbb131c30086978e7218ea349c7790fd205f433287e4856f2f445f382b717891a463b887a702fa19943cf46878322063c34386478ee61f24322c17d0cca1f1203dc3270646002400d818f002e02fc04d864500f603fc323869309ae1e443e087c90f7e0dc426380f70d721dac1a986908d2701ec0c8818f0d0f0d4c10a46478036002407f8191031e0a1c2788071159e071c568407b817e0024008807b001202fc00883530c420882322c51d0a26169c19185130a420d4c63285ed0c3a3202310c3cf00f918063f285db105916fe0ee81c7160d16ee07b879c8b4b0a2c14a87d0896b0fcc25a45998012006c0bd80fe8a8b05740bf43b5898e0ed2294c4050fe50d9e264851d0a32144c290841b089a104420983668a4703e407d87948a37002400b83330135145e20285a8823304643f545118f96176c3e944f18f9603dc3c944d78f7e023c3c844bb8ce2199440442dd855e0b7224fc3630c8d1226322886710d61634436440b8a3e2c6a04ec21700261efa006c00d00060272201c403066a290a201c4030cce28b2201c40302f628f2201c4030cb22912201c177110205b449784dd0922100c66e873b081613e2228c6010bfa08e2225c4dd02c910a6047869703f1102e25d8a43097a0cd44724261889e0984225440382ca34044e940fd898203f421443e9822a16621f2c5bb0b6e08e2163c0250396013416381b4871f0024008807a83a3074405742e589c636620f0c4dd03c213e2005c00b05c90d9e00585288207002c081436580160fa20ddc00b03750076005801c86c7002c1f2411b8016046a1b0c00b1a3908e60058522840f00e41bd41e983d2081c4c9858d132d081e2c9858f141d07a650889990b22288a0f1c0e10141077e01a8d2483b7106c24a844a82a303e40a841ad812a06b20e4c1950471025e0038d4280171a1c349800b036e025a0c0c0f302a5056e07b8690802707a400981db03be071c6244013802607240f140978cda19644204019981230440e88aea802730fc0e68c628017004c00584f1071e1a4c26b86650cda20ea005c00b0a021bd40ad8019002613c434986651076002c0c08207012e127c23286488033056c00984f108161a4c332883b0032002a0adc5010015004e005850100260ca428b409786ca0d841b38db1012e114200ccced09a61292009c5450d25002e34386930dbe) (ReplayFast.packedGroup 6 0x201203bc0fb038d00de03b81e503d61ecc03b840903ca1fc401b87fb090a05cc3be81f3080a1fd20f5c03700ee07943fd84df0442203420487f1090a07ac39986c5070e0d1c68087d6806f103403b81e50efa10143fa8221101a10243f880730c0a340440287ed0fae0a1401b87b3092607ca01bc341022602ac01b422183ca01dc32b880483e701dc20487f106b20d740b78799098a024414d825d07c107960bd81f303ca05f43c683290f1219443c141e583e60acc0ba822107ba0ca40f2826907ba07941ac835f06ba18c43d1814701220f8439087270df61ae427083710f79088619483dd06b20d7c1ae81e505861ea442187bd028e024431884e104410b0e328826985861eaa0f9c2b308120ca40be817b05ae07cc68086630f5220643ef809109260a1413442d786520f740f287830f460b0e1ac835d0cf50ace2028329103e198c40d423984360d5c10c41f380ee08e4331878883cb07cc3d484c5103d071e2ef81e4819b138c0e3407780ee19bc202881a80ef01dc0bc866f058610243c1881306b20d6c15987b91a0201cc24987db074a02ac140871f0d42033203bc66f0f4601dc2068782858b0df406a42c38cde196c41f42b38cde05bc0b987a300ee1e0a14dc35906b61112146c37b06f2000c2b0426980e60d641ad80cf074a1bfc34e425d8dfe1c8a12ac301088e030207ec5df01f9037e06f83b6848b1cbc394423986521df203bc35906ba0b8c262807684430a6c1f041f3898e130c3cd41eb86be0d6c08a845a83cf01c4182814483cb10ac254842c82cb195433886550cca196453b403d8122059405582850079076e06082e105b9075633188f281a30b9c06883290629022602e8d7c8013002404441cd8012127a0e5c00907c9002e004800a8207002408141bb80120d920c8c00903750076004801c831f00241b1411b8012046a028c0090e49005e0048360802708e4004c017001207140e580510a32144c0c8818f0af2004c197831a832b04c409e8bee803304c409d8ade8013005c00c8009066601460e581948033005c02880190f85072e00b801881d707cc0758c5703962cda075c1e5039a2c0a00bc0eb002d07462468be2802f0d5400b8195832a200c3318808838f106c24a8476802f005c3c083550cde1dea0d7c69905d106b626981518a6e14d431f412987ce0f8c21784b6800f001c001812882332f3c0968b12820313040a840e7898a06b2072c3990a3d013602681d081bb125417240d58992076a068c5371a6d027620188e481370d0c16f408989da11443244019864a006200bc017017e0ca403dc3350311011626e8044802f0cd400b401b85960c5200bc5190a26005c2048576802f140400b83290f2e200c05f851b00360ccc3e6808f00f216442944079970a18945c0401b866614742898516802f005c68080bf00360d3428c8513048a0ccc19782ab035e15e418d80dd0139014633787c680370ca4199807a802f196c337883c8013002404485130a42026c04482c500f1004613a83508013022403c85130a42002416285ec801301e400c800900360394028801701a20c3c0c180ff00221eb43c787af0f6a03dc24382210a022f22008c05100f2034400b80e501121754179801b002204940c8818f05e217d433788230afa045424386bf0d5219fc0a1825d0c590346044807900320b1418a401781ca005c04480790032060c16281d480a3039400b808900f200643e6818300a2124c20987ee80a3060c3cb87b105e6146428981910012006c290818f03ce1f842f8831501fe03dc07387d500a2035406882190c7a09a4080849b04a9039e3cb85d50232039c0ea81c683cf0bcc18785e90fd61fdc08982bc83ab144c004801b0a4217c407f81ea838f17d43fc85f70042202a073c191031e18b42b580e7043104661a387590eb633743588387076e08f43fc87f705da1fca072c0170112175403c82f3003206440c7817302321e5c3fe849105860c3c3f0811f01ee1acc354867f02820514085806f05e2039410c4119802e022403c8019023213d41628649062a0b9c05981688233005c0b986710cb620ca00bc08900f20b1404485130a42005c04dc3350bd9005e0d780890ee2002400b809b0ef21dd400c8513003614840c780ff01ee17b431e807b04d102260d7807905e6002400d80170232071c14682d703aa079c04d87710ef203dc07f8089067e0cec3c58d070eed02260a387750032063c03d8351168a2f0c5568bcd0e0608a404441e78012006c0c7817303ce1f3c3f2879f01fe1f6407b8147067609d410f8bc3155a2f341a882b30eb907560d781c702320b640b9832f03a90b66333832f0f0d0b5e0b5816f0efd0a363388118838f04640e3866f0f6d096619d83ba84430a343db41eb892a0d9a0e3c1c7023206bc0f58119066a07520f5c1790cce0cd43c341c78232071c333866f065e20da0e7c1130481071e0e3807905e6046411081eb00320c540e781190cb619bc302883c83d7121c35141c78232006c00480ff003205fc0c1807905e6071c33787a0838f161412c80f703d6121c20981c684b319bc3f341eb8b0a1a8c0e7c66f104504660d7807905e6006400480110036063c3e6877b05ae1ec40e787fd02f21e5c08c830f0fc203fc07b82590b0a1fe40928115090e2eec5dc8141045607ac35342598f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x35cc08582dd081510a632d8aa4884b14bc20c86050cde26ec4a78a99061205ac243890b098a08f43588705002227bc0588d73021603642054419869a0574335841884eb0a0c13a89ba883319bc19a890a8477106c11d441391de268c0d3842488170cbc50e44039346025447740fd883211fc07e43e7892a036a1e2c4c9089d0d963408d7286370fb423342f78a8214fc20542e9894e00fa170c4d90d85036606c80c0830712a434240e781ce236c07d88fa81cf03dc07c8a0c80230cec00840238ce2008c19a8182804719b417080e70972008c4788a67134a136424182e885c30ccc0c1c36701cf0ca4073816d0cda039c01183250306136424184b908b60ba4151418382e2032a073c183066a039a16cc3471a0227720c1c4f701ce0ca40c141e19a02272a073c0e700460b640f083268547199448841e1822a120c25c81e1068e07ce68083e481cf039c19a842c81cf008c17b84db088a0b8425c81f309f21cf4358842b047a039a0f9c4b9054607ca06cc0f701b10bde24182e085d3161c11e42a3822a0d2c0f0428985060a044554263843a098a134c30f05d507c608b811510a502d605a82a3037207c20e4c289039109762fd893284a319c4234402384a2008c68080788477134c11d825c84a3008c680819284730be417441f38cb2104a0c9c3290859039e32c825080f724842c9895280f319c41b2404584962c12011c07b06520f9403d802306521242011c07b065201ec13480e705ee18141bd845b008a0c9c011819302da0114193837b0b5609dc04984ed0c9213dc050809916ce10541af82a903e611942ba80788133164404c419384ee024c10f81a7047a10a435a85930d3e1b841e280cf046607cc4c1806f07ce064c2ba823885ef0ca419f40e780f60ca407342518cda270a073c659080609a41bd865900f613dc17b8251092e0c6c24e84b50862039c0b68912896b087c0d38429093f164c554449d938a039c4e14497808a271433489c284d301ec1948268892319943368a9084d301ec134847d82e20c9a22dc6650cda2702134c07b085a13b432485f50c0a0c8c26e86650cda09a4521443182da24521bac0930a550b0e2c685911245094613b82851385087622d80bf043907ce0f981b680ef123403b41cb86ce10c2081c4eb096902ce17a82508017134c005407b8ce2040c03d89d5124a12e40598605139e0d0c16141038ce20d9423481cb02050b0e24882c28397124425c8605068e0784089866d1459040e03d866d127101ee1b3867100f502ce32c89de80f701ec1b280b302d6072c1c08d7308ca11ac197837509a608ec0814375875a19b41ba4477812a2192239c0f9140111a63368a5a80f713dc03d836688c7270c2c689c488b7116c4ed828f1309116e14282771349099e2ae89de843b0a54133828b1315085e10b88570439070e2758cff038611d2228c55b08e5070e67f81c2888f19945214445866610b633686590cca2aa2104cd35041110ae3368912882719b44aa44038cca2a521f3c66d0cca01cc53f43e58cca19b44f943e18c9e2a4a1bdc32506f509a61348a228763177c4a341858a6a06121d2c50f0b01017e20d836100be01f21b0c039006a113202fc05f00c6036a113ccff042a156c10e4215843a0d8410a41239a8a00341138122871f1274231813f027a2b4a1c3c00d0ebd0dfe5e48c61025e2fc200ac2af01ee00521b3c67106cd0dee338833306cd0dd65028a6111e2079451643678cda199453943658cb219b453a41cb81460e042fe81ca86c70a54140829112c50d8629d857686bf16c405142cf859e212c07b887a86bb0c2417f830713e90d6e69f8a070bb228021acc2ff12cd0d562d1859f00250cfe332866d11550c9e332866d12a50c6e332895685ef0bdc457866911590bde329865d11550bb6007800302090b960cc832901950b863368659153d0b7e18080f70a790b0618183b1092e1ac418e82c08333066420282e4833306641708d0105be0bb2170c19901960a6c17082df151627ac19d8335120e0b8c358870506a20c0c1978a1885db196c54f42df8cde06660cc8a671a020b7a0ccca6713ae032c0cc8a5685bf195c5354199866a0ccc47681a71341065e0cb819905bd0ba607d814085cb062419a80ca85c30b844eb829513d50b86140828514cd0b7e00082e085670acc4a640e78cd2015a065c0cb080a0b7a065c0e7019629a43378a9c83af0c241a840cb81ce2a3416f829b05d2252c0658aa10cae2a72065c17b1212032c68089ec8197024405581d701962a720ebc69b0d620b8a0d4c08303ad00de01b81a885c300dc37e4001806e0002073c66705ca039c17041259b260492073c2df080a0bb417b86630646286407b85db01ce0c944dc42f78cc62a2a178c4bf0bc218ea176c663120d0ba60ba82de85cb0b7c0bd82e18cc6299a16fc2d900ae0a6a16cc66505af19b454e42c382260782159c5f912590a6e45186630cde22941948888848f1af435f86790de6091a134c2f71a3d0026276800884bb13b420d84d30c7e179c004c0090416192a110c54306f107ce2db8008802f134c00b863e83d7134c31f85a10b3a063c0e685d30375079615782fb092d071e277811b02d100de01b81e5038e20bc01b83290ffe19bc41341c78cda079441c8329038d079633280370cc6209a0e3c6710cda) (ReplayFast.packedGroup 6 0x17d40fcc48703f1076e0b1829b084a22ac193834b03b60ed442641db82f6100a0b1c403054e223416d83c91102044c1a1842511560c9c20184c701ee076c0b185f509c2008445643c9884a22ac30283c8854f0a9c212c32902ba106619a817e8793193c45643c7864600421dbc65b11590d460ae8d84864f0044193832311190c9e008832f054d0b6e0bd884c8587199c44642bb82ea100a153c667115509d644b89e10502293a11ec66f0cae294a0d5c56d0ade25ca054c0f70152339208fc11f1192233c194866311a1047e33788ce8167044c08f8275016506960d289c10c9e270a0d2c6570cc6271209cc663064d015e15082a700ae0a840d282a706520aec152827302f6101446b813910ee27a411e86b508121a7c0d589e28577069415282a1065226320d2c66305420a94153817b11aa0ca44f9898b10ea0d5c1e386b90ed610144f9898b10ea235404780a113ce0aec2d58b6f0c3a069215dc2bb1316164c4f342bb8b1e16344c3413990ee235c047898c825b04b45e08bf702722b92096c2bb17a204b458b42bb826604bc56d42498576092409f813d15990aee5708bf502762ef2151c2a30586164415d42c3893e2a4a12ac8cb0b1e23fa123c2c3123e163c4a1407b80f6250204cc8cf013223f2119c329091108a608a8117125d02b617c82af0bc202b20fac6950cde100a053c091098a029a0f0c285066d055601181ca81d3008c0b881ca81a703a40ef4017879200e46b7401186a207d44948229001708cc0fa892906a2091c51181e1141e05bc46f8011076e002c50a401183ea24a41c08247144607845078333132e0d44184816f11be05cc43e84cd0d661ac4395870501a600444fc89cb0c0a0b6c00b8a190c7e055450a41e183ea24a41a8830902de237c0b9887d048e288c17186b10cb61c145128333132e00440f0424786a207d44948667045305d450241f5848e07d41148544848f10341a841f586a207d40be887c83eb08a446f835104aa28941948d1b144616bc2638d011396019c192899680cf02ac1a381f508f6091a011c02300cd088e01182228827008c224440b804621ca201c023114d0f960118aa287b7008c44543cb804619d21ddc02315310ec6011894e86f7008c526435f804629b21a8c02314390d06011896c867f008c4304327804622a218fc02313c90c3e01189ee85eb008c54742e18046242a16bc023147909fe0118a7c84ef008c552425b8046225212ac64f0652288a119c65b144908a619a8023143a05ec50286671445087e479809114b90736333866f122106c60e681b083f30c1c05841818bd60c3c0d1818105a107ce011840d14dd07ae13f827b1119077613981dd045a08bc5a94165804605920f3c1e7124e176449541e78bb60ec20e6c6670cc6193c53a4197832e06ce333866312dd06c60d886570cb629ca0d8ca770cde2aa20cbc9830cde25c20c9c5dd0b1e16344d640578046015c439418d8046015a0c4c02300ae222a0aac5d50379020618f82e480f3042c1af40238046073419481eb010213dc03c80810325051e284899e823f0bd438c40ed8ac61d7a054c6b30d52079a053ccdb02a90206040802389ee072c19a8023031102061948d01023e05b40d98023067e028c2d783e503e60954040837b08b502061a082af028e07e4047821f04ee1abc35a80810dc61b8425786330c6a091c12d8233014a029c054818d036235cc0cb810b01d907ce08f816d0366008c30280cb09060b8208fc32906f60c9c22d81f300460cfc22580ab068e1b04372854b048d008e01181cd0452008c0c980230652008c0bb82d706a206cc2768255023e192435785f50dde026c23e4351885a181416bc66506a20b5a011c40700450d4627b8351032601e21a8cd0107760ca41dd81cd06a206cc1f281eb097a1aec23e43bb8cda19c40e6835109b2281447884830d850dd6239836781ee03ec4754351866a05dc1b342678aa2099a0dec4c1037901e603c85cc85bb0b7417bc4b3045e13f216ecc390a8e31e215dc58f152909762fb825c8547118c4d941d986ea076448f42558cda111a072c54105ee14fc072868884a30a2c4ae42498d9e2b8a0e6c3230399008e0118250848f09dc69e42358a2a1d22114c32903d719943368a22839b13dc19781ca836719b415141498292044c123815f049609240d94183898e09520b2c06702c9054e021837c80cf0ccc033401988de00645dd813515a5004e2af801281ff000c07f40b181ee05040c180d880cf019c058832914d9019e0338171080e054a0c1c1830d49054e03380b114b217340b5841280cf019c19181528393185460f41538446019e05885c7065e101c05880670446268a05ac115090e0362033c0b102a6072405a8223126e296451584c5034e0d0c08981db00ce276205ac0b1016a07261118a02816b088c0a68a590b22100c11e81a70d6a276437080b5039225b20a9c0b1066a088c477414f86720d440a78704802f005c0f5859d0b4217940dd81cc816319bc0588407151d053e0a380f7055e053a00bc3cb03d6005c2f385bd0399053e37486b102a6053c15d82bf095608c4114823485b716742d0818e857b120415e41c787b6071a13ac703095a0b6a058c66f085210943378a3d067226ec20c894f069a1c740b5890b047a0eec35782750dde27bc1c080b10bea)) (q (ReplayFast.packedGroup 6 0x4e419481f48017002c010865f001600840ee8a5306f6036419789fd016e05cc1c08333110a00242fa899d149602c41478a4e816f00840a780b702fd0366005802114920cbc4fe800b00420774529814f032a079407e81710c0a292a058c14f032a00840058885011e0774529817f01ee0c1c24382b70162036435a4021865200840a7819502aa070406084c502ee29e20aac32302aa060c191814f032a0084171817714150086194802082bf195c008402183ae1abc66e802102ca198c49e86af19ba00840eb81650cc6055468089e102fa057c03c416582aa24fc68089e302fa057c44c4021804205920ebc17502a905de2028155831a096c011815504fd008601081ec82cb0084540414f82ca053c0058a4e82cb05ec0b2414f829e05960b2800b02ee0dea0d4c41b09e5053e19a800b02f60bba010c6570cc62a0a005c66f029e1014010800b032a07bc0a7402183ae196c54081a90041075e10c80788017088c005866714fd002e199821903ae0d34197800b04ea27844d5830304b1088e32d802114f5075e680865b03ad0866206814e83df05bc49e41dd83ba0ca432b81ed8c9e29fa0eec65b0c8208f4527418382fa21e20afc0ab068e0f340af80cb0226060a0ebc66f1501071e63684d505ba0ab463c41af812623ec04789ac8353199c3378a7f03520cd40ca41a98cde196c5408d01035219bc4f041a985c61ac4382833d0502075a0cac19511f20ca4473866f11ed065633188f6830718140b8c1711452060c1948a328307198c51841718cde28c20b2c18d04b50146671854300a210d41eb837c82ab198c059414f8cde02ca0a4c66300f1051e3b28cf105e1040e0858121057a032a074c103002103660858364802b094c00a40b3816605c41588222816703a40b2835f0166051c1d840b382e202d416b833905f20abc0598281029201e431780d8828f0d7c0a3828102a9051e1af8147016a0b5c19c817101b2060c0a7417180220c8c008869502ab055403c41659a020c3a05ac18d00f2008c05a40e9831a059403c40b583960c8c00883e5016a065417040b5860e0ac426380e9031a181403c8171016906560bb8147831a01e208dc6570cc6255a087c17d01cd040e2ed85df152d03a6331864f04ed02d61d88011016a0eea073c323044502ee0ee870a816f1034011404786960b12020c5531b1d007632b88f4803703a400d8041016e007408d841f0a0211d2020c01b09de071c200401b81d205d4051801b066606c200dc047008203a4280840902de05cc0ba801b080a078c13182ab05ea03a40b7817302ea1014197808501ce059c08781470032020c01c821301760dbc44240e781d210141d680e68177021418082bb062a0b3c24582a6808f040c074850109fe10240b7801b080a13bc1d780bb064209c4136829d08d610040d7856703de07dc0f183d905ea0cbc042804703da014431f410f86fe06545dd8137178d040e074850109fe0b6c23c404185ea006c197833301d210140b781e3010a028c28084ff02e605d427780410242059c200810307b20e9408785a90c7d01061d782630556051c0208326828f2d8c5a2813116950106049804081b7024c0a3808f11d1010e1ba836711b1010632d8a1304ce2a244d982c11201006e07480dd0696173c26484ef092a036c090817308360d84202817502ce102405180f50eaa1564138801b089a341402082630556086418b838e80830cac199823480370d2c24a84c908360d8406e80430082006c1a180e503520cea1a5c0d5008616120b1c01101ee058a180c30117aa2f741ce8bda86030c045ef839117b10c061cb830086870d8422680d50036010407a856708d90cfe264810c867708f44ba432780f219bc32b889085eb03a40ba82f4862b31dc3308c7086030e4c5eb42f5814606c216fc62717fd06a60e281a881cf0284042835d062a2f1c5ae82cf0126039a16dc167020503a60c680e881270244049811e81d303a40e5802301d207d613283da81d3088c074802305b607d40c442db865203a634a80e9027304e403c42c38cae01e215dcb6516c60e745af42a794aa0244475427b88260f6c205827b067d09963378078831303a40c442459222199c478423b86120d620fcc66302d1076e331893882d719bc333895282d305a452d816b00420f820b5c3291521042618384b0804305a452d82f502ea008204dc2450211008617a816914b605ec47e80210bea0ca4548894102d600440e086af0dde026c51a86051516137c08a81f882d705a41918a5a82d305a447e8667066a2a420b4c16b0cce2a440b482f50c0a28d40048a8503ca0cbc0084009899a125420d823b001105a6545865b15260a9c4a082f509ce121c184814d03b601e433380a307022a442fa8333065e26bc0508011011e0a2c07b80fd01620b7c542810b067605a44f3826507fa2d8c6d88b44854f05341a881db881a0bd20b5c65b1525058e00880fb1205053e0b582e081b3008c1f240798806058c42d8175111a0edc20181db1156058c42d832906660cbc446816f10d60044426830100f222040a78d0104c501e6201816310b613a40ed88ab065222341978011060205bc42686490bea181414d848700f202c605884a701b1076e16181630576216a0b1c42511560b0c0b1829b022a137c193840303b622b40bd8021109a) (q (ReplayFast.packedGroup 6 0x824229819f0946128427281af15920fc46d841af87de36c20cfc23b158900be03f81fd042614ec29a85370aea07140e3802f033e06bc5968b071672066c34585e30d8e2b2c36980af07f62cf20e3cad715a22b3c56d805b0062066c34586c7157a1b4c05783fb15b9067e0e38427005e01fc0fe82130a7614d40e28aed15fa2ca401682b9045a1b1c369874d049a2cac1fd8ac30296141c31c819e849b170c2c1824d0aa616ca0e3c427005e01fc0fe82130a7614940e281c706e61c2438786d30cfa00b4573805b0aaa052c0578abf07f62bd20e3c57503d60f7401b8415038e084c29d850115dd071e1ee8575006e10540f5807f03fa084c29d8535038a00b436386d30a02048457f822d00b602bc0e3823b87f62cca104c05b053101fe01185750a72084c107820907ee1404117807f18e1082629d820f002e07f410985390a6a14dc2ba8525038a008c280822f161631b401281ef04120fd4638422b80f207242c681f88393072403c40358aea0f7401a8414838f2b1457f8aef0c9a2c9201ac03707ba07f4107857507ee0fd401a83350666140405081c6806b07f41078575006e08ac109853b0a6a14dc29281c50069071e137853b0a7214d40c28263045e071c5b1403587ea0fdc280826f045e135411d807315fe2cc45998ac5166a00d4577423b80f2087e33188768413005c1178b9118fa310463d803518f102e605c8d30839319bc0c141b3958e08f45d5412182422ca40f58b30835f30d40f78af6832b061c54b418984e2267a0c3c66714c105960b2818703ea087c59841879652077465c4165966e331410c8cbe8287050c5988b21046a2cda0a1c143195607746584143847608f4662413f827e2ca459881eb164104fe0908cab04323292090c23d03de32e204cc099023e164412a411d81f203ec45a40f7920a03dc081ca1701f22382072c22301a301cc0a1403f811e00fa060c3e3086d02d61ff87611ae502a616e8219018101fe58581ef18d901f612c819503da08d4638406980fe059414880a902de04fc0c3832b00fa18dc0b2829301a201a405f8011060a040c1d740a980d202d4148818880fb0594148818900fa034403f81af09d20594034827308120474054812107cd02a619580bf0332088c149829101ca02a4008411d84d60ebc190811d071906be03f818782ca0a4c148833314e505960d9816512e20ccc03f4165852a06cc03f8333130502d61a082950169055626482090b0903960b7813e80d303942048068827f230c14988f080d302fc13d827300d1039618c80e48277140409d40e5827e0b2428080e500e608bc589413f827e02fc20a413f817e09cc202827b00d301a40c3413b82ca02c458e40ef81de2e745d181ed175103be0778b9b046a2e92077c1eb03ea2e7a074c0e916fe2dec0f58b7681d303a45ba81ed16f103a60fa823516e5034605f836302a902e6074829506b501fe03f829105260a1c4d2407f80fe0a3c14a895880ff09444b7407d80fa0a54148897880fb2984149896a806f103401140358316154c02085830daa1b6c01b8dcc802f09dc60b822f04ee305c0e4807d002e2ba413b8c17027e304409d8bc300fe30641e9861f006901fe00b8ae904ee305c09f8c11026a2fac09d8bc300fe307416580d080ff09dc30d8c1680fb09dc60b801715d204d45f5813b178603bc09f8c1100fa307c23882e70d6d01f613b8615182d00d66b88c1c802f005c1e782770171005e0118277182e00d460a81f5183207ac60983bd002e0f8c208807f00fa0b9203fc4e309a101f613b8c17006a30540f58c130072095c13e403584ee305c0318023080a103413f8c13046a30642ad807f0af6084c608807d04ee305c01a8d4a80ff0fb40118277182e101413f8c13046a3064015833f081a14d429b8c1b183a108c03f803316a2090c1ef819311362a1c19a81ae80ff09dc60b8023080a09fc6098235183214dc60e840d00c601fc1098623182109fe01c837d040e142c073425788a609dc12b8c1684fb17cc5f542778a02008a13ac6570cde297a138c66f02d1049604b8563024909b613689350cde2512136c26d0652251a136c6631289004e2e78012835706ac0eb897c84cf30dc61881eb1859096e0eb81cb123509666378c7303d631da0cacc6d03ea31aa0aac25902aa217c0ca886e82ab0554142895e84b325bc0aa807884af115c22c8d531829094e64d8c8d03d63252005c3a7001509261d4800a847b0e7c005423b8742002a11ac39d001501d603a800a845f124c005422b86da002a111c4850015087e1cd800a84330e6400541f5872e002a0f7c395001507b61c9800a83d70e4400541e5870a002a0eec3a30015075e2b8800a839715b400541c1843e060a0cac27d03d501060298040830707cc44740178a72005a0bec405004505de02980410dae1d3c12b85530b0616d20a9c53902a503fe00780fe82e3025c2f741658916002a099c01106562692039c073001501ee123807a82330464099824882ab0a44149827d13b504c62438309028504661248119026204d456a414f927204545334133825e04dc0998ad882730c1c00840e780c60fb419f838c80470634010802301ce072a060c52d01822d541168b7c818308ac1178c3280ab030407b805481cb0c2c11d40d981ca002a05bc18d004102c61b5800a8043) (ReplayFast.packedGroup 6 0x386273802281b305bc01140cf82ea008a062c40f004502fe27f8022817713ec01140b9899a008a05bc4cb004502be2ad805a813f05cc011409582f2008a045c409004502261e980d880f705ec011405b8afe00142bb404d85a20efc175403f8ec6000c6cb40138bd6004a01dc073019d00d608d89550c9e254a019c60f06e100be3318a62805315fc0028cf2804f099444383290292227a012c26510ca008603c83290cc621b200bc89f109e0254436400f822a2b8a006c4c909361104217843f0a61001629a800f002e0014006810f016e140430e861b1931003e007853b000a003408780b7080a14d41948575004209cc152805704660a8c0ba807b09c201cc19b4021816e0ca4192850102f602840d282f70c5202ea00bc00f0a6e14ec006810f016e10141948021002e0c940bd80a102b6069200bc021001e14dc006810f016e101419485390aea1434285850f04e608441528057054208cc15185c1069200940d28017004e05b400d80a10132181c0478b8b0c862e22013c0a5046601ec270817b007e026200bc17500f602ac5d3801717410096285800f0a1a003415085c10a6e0ca408780b7080a008415282a30466015c13985390aea143c1fb83ed02ea01ec055805b176a01643218607176d008629b8005001a043c05b85350aea142c64e802909fe00840f58137198202bc601400f8a6e003408780b70a6a15d41d9800f004a00a466081eb00410096007800d0a6e001408780b70766101429c85750a020ca41298323064a0c1c0f4400f836e0fec1d980050a7614e42ba80230c3a003c30d8027004a140464340278a02323a012c501006a2e54612821103fe00943458c46801f0ecc00285390a6a15d46458c9303d6140464c400d8a6a14dc2ba800d0046369c0d8800f042200bc30e8026805f13941c44027804614dc29c85010099005e0f78aca801f14d429b80231b4e06c400680050a7215d4285800f042a34040118027044e005a013c0230c0a01b400bc0270c4600ba007c5370046103400b800d000a14ec2ba81ff0076003c0448033004502262e581388077005c29a85370046369c0d88d01081a003401d85cb069e098c516822505f604ca01dc0230a6e00ce30e86290a0231f200bc5370a6a0034011861d0c520082007c2d103be09a2006c575000a14ec29c85350a6e142c0118da7081a06c4680800d193a322c614800f042207fc6328c4b04c608941958185017202240738b990c9a324a007cc8b09ca2c5c0f783891925003629a85370046369c0d884e50aea001429d8539001a003c00b8c2104220e24045400f8a6a14dc0118da7080a103411581b11a02001429c8575001e0844155807316322c4431c803307be08fc55b403384e22972007c023080a003429a85371b4e06c420684e50aea001429c8c5d18d218e40e480731612027c1958185017e00cc3af81b700760ae46e5800f07de133c5e380250866041204fc09f05fa2d7205fc0110cde281a01dc2b10a7214dc62e8c6905722f1c01d809f01c500ee29c8185046e00ec0db810707ea0fbc6d88024801b14d429b80231b4e06c4680840d04e6098c0db83f50a6e0014011840d030a101429c8575045e009c3af8331001902ce69880ab03cd02be1f98568813f0f7c118818881172bac0f78c2280ff140458540278a0200d430e802680b72e4c5d78ba1042208f4565404d805e009a022c0971a4900d65898c8703de323a017c02f164607ac596402f843208f46534027995a32f40f78b34804b317462f81eb18c100862808cca800b14d429b821300fe00940178005018a2ce40c685010c362cc2002c02f004a001403f81fd0a6a0fd4010824f04963162010c00507ee07f410783f504de009c0108037006a01e4194821e80430084202840d10e100860108407063d00be13b82130a7614dc026802f017e0114577861b15ed011603f85cb004a009c0fe82130a6e14940e2868d045a1b1c36586d30e961b9c02285030b2e14140a58639160d01160128027000a01fc0fe8213038a00d41a683f5052e093c022404d804a01fc062802e804b009c002807f042615d4026802507ee14d413b81b2809b00141fb82130a6e0134565818d0a02186c562404d8aea01ca013c5390a6a008c28080271956186c014402780fe00141fb80230a0214dc29c8213004e00bc0628b9d0c362e82017c07f004b008c20685cb00f100160118005042614e429b8027004a329c30d85011941009e591861b0a022c72012c5750a6a14e40028219004a140465540258aea086429b85350a7214ec03f8005005e15546d3820f0a4a07142808c2b195a166c2e58025045a066c16389c10d8e1b2c30882d3030a1b4c3b78caf01c2009c1d282890c820f2a017c1fd04262bec626821904ee313a002c2770aea001411e81ef03fa314403f853b185e071429a821302421a3436386d3009a32ec365874b045a14dc65e85250b9618e42ca850507f61cd45d14005842614dc0028b2d04ee186c592400583fa084c2ba81eb000a016c13b8afe800b00bc03f82130a7614d42ba86c7000a2bcc57785010166129425185c3087a04341f78af4800b01fc10985350a4a071401882d50d1a067415a822516620ac455d80230076103420284e50116027c6d8800480b707142ba821300fe07ac01786d30aaa052c02d80af1a4e)))) (q (q (ReplayFast.packedGroup 6 0xc1c09c88d91322271c0d3840713fd00160068087065e054c070864b009e18a430e861705e60c2c184819700520cb4002866303e605fa002c005065a0cbc5398a67029e23c44ed84c7005900162ff85b9037606e400981a3009a0012016c0e301c20d1c12f838b0d7a105c358820b0302063a014c1530052198c0c38a67029e137c024832d11e100a65348a6305b201f2006c0870c52187431382f301360cbc06c8309001a0164014866311e602e4531402994e623c42a48a60801b00a404f80790116013c30180e100b60032014c32f01c2013c33181830052022c006c02d00e6000401f8129001900fe027860301c2331c01f803900a100a6045802881370c1c04380890c52187431380110cde026a05cc0df0379026e19a80b904ee064404d8151010a010c5ef409b835a179c663408986120c1c09c8663140d021e1948307064600f60088663007901f61f4893a80cb017432b830700a6004202ec309060e2824029c32f0361012604d81bc800f1c4c098400184ee00dc1728223006e02240038045000206140838049025e0d4c0bc4049806e02240038045020e05fc08a8031866a054a003c0cf006e05f404480d9070e052c07440018112000401b8715000e00c404481df0446041c08a80d90e2a0174077827300f6055c07480c300f221542e8819e8063022401b871501fe0cbc19181b1087205fa003c09501960cbc07f4001806e01f413b8089027a066400380d7038a080c111803701121d5c0bc80d30c4e022438a805d01de01840248267196e32a45ff8c53031614cc01887070daa1b6467e86c905aa067411282b105da10841b983dd05fa044407480870001001e01b813d033209dc044807d0446035c3ab81c5040607dc0bc813f02be01142f98167000e03bc169805317ae07b45ed405382ca32846178c5100ca153c02983d082cb07b42a681e51856313c33981b4827f022406b81c5196e30dc654819b18a6019409786c717fe1b4c2f98d6905a6001a09ec277011201f401b875702f204fc0678045027a057c5ff812f033504f609e817a82bf057c0f68bdb025e2ff20afcbf9025e2f5a09fc277011201f406980cf006e1c543ab817901ae0a940fb807b01da03fc074832f04d2032c111813f05bd01f613b807c82a705ac0b9414b829605a403c809301220ccc122414b8296009c0a1866f0105052e0a081438cde198c19981c0828319bc06d40a982d202a4008413f822a045c0f8891d011e22da09ac6630391034611780d0807b057c513803710fe01ec4708011019e24ac09a8a1b09be05f46808a11007a273209ac15f144e06dc070810f0836038c1f784b6821f01ec13b80110082021450b85ad091a2f8c087813510fe0a145e483570c3a2f3a09ac9cd0cae3404513410d81c60fbc086406784ee05040b48037004e04fc0fc8067064a005c4d880a1051e2d8c045822e80cf04fc01b802703f205a409a81b704ee019c4bb80710616050c14f89e9006e009c067835712860fec0558ac1059a11720a1c1f900ce25dc1858037004e01c40a082771b06005c0508175059a2ada033c273027e00dc013814103f223fc0b48135036e16bc1528057002e26c4067894301560d1c1748066828301ec09fc1690cde07e452e41358cae198c54a412d852604ae048860f037d040e014818d088503de1d58dce81d7050418e81d28153131402a4095812a0b9200bc0170152024c04788fe817f186459a40a9802e024c4d84097806e05fa02fc10500bd020e23b884880eb01d40eb8b2e80db056c01b816d03be0222035c41d0b9e052a031c2291472044c4a44059813e0662015c08300c600ac03682168083040c15880fb01ed00fe1178730805b01b403582ea804b131c02a401f8356045412d40038006007c13b8164803f000c00f8277027d007e0be8003003e09dc0958205006e34140a98d971a3201cc012857f0052083c22180dd025a0c9c0678096804b02a41218024803f05f4001827702ca04fc5988b29006e3464014801f01ba1154172400380060da405782770285000e0be81a907da000c0e3802d0266016468c8cc50312184c668402d838e34141fb83f500da0a3401f80eb035e00b2001c037000601cc13b8cab026a088c5fd80bf053500b661d8bb1199e315c6688be500823384016400383522c8459b853902fa0de41be80e3000618ac3b141a983522c840d98b3902fa071e11080bb07da10d20d9c2770c3e2cc20d7c0bb07da10da0d4c27700e6077401b83f500f2171466440bf817e0fca078c41b01e106362ab805a82f305e40c6410797fa2fe40f68bfe804b01cc012405f820e038c02f419f852a0a0c428419b82f62f7a0bcc179192e07ac6444179870607b40bc418d9922321411a8c8e831302fc18d418597b62f5c0f68bde82f705ec0f5823517b905ee5ec81f517a905e664381f5190905d60ba86290e6d05d65bf862716d500160d18005043501fe083807e82e7076c49d416f820e016c014845082b7106c0ad407f81c606a2011c07f004500360068022827704ec011416d8bae008a0adcda5004505560aa802282970f1401141378696008a023c047004504ce19f80228013002401140cd819a008a06ec0dd0045035606a802282431614011405980b2008a08dcd5b0045041e2718022820b125401140e78932008a071c4c90045) (ReplayFast.packedGroup 6 0xc00a8011001a198c0a981b1134e028c1c0808f0042022c0e5822f00e600ec08180b50d3a01b437f8088802b000c008800d002a05f4002866302a600bc0338241034e042c1d789dc802b00440068663134d0046337800c801f08bc059400d811601cc117800d061205340be81690152020c04c86b50d661a7c3548079006e029408580971ae6014a006c17d011601cc11780a900a6000c0be81690106022c039822f015224e4680832f020629cc04c80330d6a1acc139806901561a7c35481a100f202946b9810b070200dc69d804c8017022c039400384ee000a003c245039a0752001c08b000603341948055000608bc039800d001603340028b1306220c4c003817d001e016403f841b00ba05bc06489110b1234d4036400f82ba049c00780a0801b001c039822f000603340be800502ba031c06b805f008a0ca4050800d022a0c4c5fa400d800a01540ae8067014200f408a802d001a2fd45a680a5010e198c0fd80930dd62352003c003019a0ca400180cd02fa00541918006801715fc06881cb165d001e08786630021000e03d8003066a06c2001c08b013e09dc039822f00f600140818d0100060454003802d017e030c04383690d56276c036871b03960e0c00540039a02040c320817d00e608bc04a8081001201fc20d805f021a18141f88003038601d403240bf80e608bc08a8007005a030c04386ab13b61c6c0e58248813f09dc19a808b00f605f40d880e100ce08bc0398103013e081c11080b1817e036a04fc02f016206c4081822f02ba037c04f8ca9173a072c04380d313b500be0ca866f005d037e0d8810300e608bc06d813b0396065206ec27502d1034646380d70afe075c06d4007822a001c2be40b380e6051202ac0df011605f4068805500e608bc06e80730cae198c19480b31529039613b8b7e80ab01cc117814d03c60ca42d58103000a019c262808300aa039400881e903962e12072c10304ee05d455c831301ad038e0a6809681c334040d840df864a034206ec323015304e405440db84ee2cba069c66f0cce27ca068c14d019b057404b4035819e181401a40cb80e604ea064c3ed026502ce0d28019804202ca006c0190019005600a800c80b30164006403781a20032009c0370025011601b80448183050400640bb8176030202fc03700bd00ae01b802a80eb01d4006403380660032063c037070d00ee01d800c8187039400640bd806e0492034c069001902e601b80ec80e701cc00640b7806e0b92049c093001902ce1a2800c810300dc04040ad83b20032055c21d0019029e01b8198814300dc065409f806e02f204ec1bf00190266171800c811f023c006409185160032043c0ab0019020e048800c80f303240064071818e0032024c0710019009e01b82aa80430a3c00640178526003601b82c3006e005c0068087065222ba00bc00d1a020c9401b800d004e01ec19480790042198c01b817d014216ac244807910ee005c13c8b67000a0aa41888b6e804f00dc0068079004e022c08181cb019e02ec045864b04ee04340414027801a00dc194807b0092033c043803705fe213c45081cf10b9003601b8099112200dc00680991a0221bc01b809902fa009c03c83351092069c1998864801b00dc006409b806e1062036c06d0001026601b826481130da41244087806e0522041c0370536049c0f8822317fd017602e80cc80ff041403f406d820a01b203bc10502b5015e05b83ea80a300dc06d8083004d010609080d5020a0ddc1d585ef00a1006601b801501c60ac448888c100ae032c082841b00b2010407980190baa04dc06a82610756014202bc65709be24540458d0100e6078446b40419222041420d805902b6055407b4019806e244400a80cf11820064065808b00b100661838109090e04540754015802a0ac403b80410b5a02142ef827703a100561588077008216b40428a87152e241418384c5010e25ec00c801517a60c4451b4019806e0ac40208a87120a021c4bd8307010a0224053801900ae033c0594089851e0c944db4019806e02440958bc7168a01bc18880cf04ee048c00c408780e204b203bc077010e022419281928113176c247408780ee198c48140778bc203ec15885ad010a01dc5f383250b5501de03b8325013101de01b80770bc2051c05c80670196164c3028325034901de01b85e101f60ac42d68085019e022404383b901721acc03380cb0e56123403b8be301ce02c2044c4bf0bc203ec05682f9055e019c10082bf0b1a1bb445f86ad0226123411c40878cc6027203ecd530001018e03e80870112044c0318a3a8113018c4a6408780fa045c08a893300c7195c031407d824e182c045822f04ee3002032cac515fe05dc599405d81c60fcc06e405b806e354202cc03708360414039822f0396017c0b78b2e80a303c423a404d85fe0c24516402d88c20582009c0390da1003609a8078800b0014006860505fe0c1c0168329002501260a48882807f24c4331892e805b0bfc1848005001a1814516835d0cc60cbc517400d801a0192014c329006900160028029036200b41978138805b0014014865700b900a6002800d860e0f1c331865706520c8c5134005800a003419482ff060e004e1e38663064627ea006c00506ba0cbc18482ff145e198c51640059a020014006808701120ccc19a817f0612)) (q (ReplayFast.packedGroup 5 0x3c5f1401b8002002413b8ad8802f000c003800100f6002445f88b10092005c569400d800a001c00683570033000c1368015091a000413b8bce802b000c003807b0239003619180068003001c0678003001a005407f80850012001c00c81710036004c19481b7016e121c04580730206353c01f8001022e1104571401b8116003400a801902e209dc0028073045e00240038ae316260c44025801f01b50066001800700320ca401a4019801a0054042810501fe34240b681590aca0ecc04280f5074a035402080bb008d005603d8006802315fc12d80da801b022c13b8073045e0024003800516260c4c165857f016100260458003001a001c0048028801f0ca42d6400d8006001c00680d7001e08440fb820d00f608bc004806f06521814022830d007a001400888bf004a254a008c1cb0021003600480d7001e084400a80030012017c1368007001e01ec06b82a5017208441178329001a072c0be85ab048e02b45c2401580260064027400f8012003c02f80150026013c081801988be01f40be843a802b0024007805f008a035c003831100560bac06b806103fe0f0c01c80008027018c001825d0565003e003807b000e0ca40028003045e0024136800d001e198c460400f80060024136822f00de1b32006c003001201bc00a88be8013033c003c01d01b2022c00e801900360034117807302060024009800711e2072c06d40078036007400c8009002601cc117800d000e0ccc08f8091001e008a009c103002610e40368d4f1aa60fe2004c0190036003400480068033007406c8018803b000c00e8021001a0cd445c40218006054a00ec66f0006003401888be8037000c00d81530036003406c800680370cbc04d80d902fa0034042833303c60074337890302c605a42468093003500760f18085001a23ac0218051091a006e13b8b488033003400c801d11e1006632d866f1225003e6808026801b022c00d80a7090e003c00681cb00e6008406d86570cde040c0be80dd00320ccc4d4402180360034053848702fa0534063802d1a5e016c0a6802d031a00140108b710b922d72016c1cb005d006e006814d02fa022c0e5822f005a031c00d802f80420392016c00d01160164039822f039605f406d86570cde040c68c8a5f0196299200dc08b01c602bc0c6801a8043050c0604015800a1b32008c277192d003e006866f0116000c00a893b001a072c11780730362040c0518381001e02d4000801301b5003e001800d0022005449d822f00e606c41c080a30abe00140e580590bfa298c07c800f0d4e1aac358871b013a04041248067011a0da41aa83d500ad0056331800c8023) (q (ReplayFast.packedGroup 3 0xc13b8007019e00340008013009e01ac08d40038006001c067826d000a022c2468277000e033c000800900e600440078ad8800b123413b8009000a002c589400f86260052006c007064a0034003800f06ae000c00380cf00f6002413b8005002e2c4c03980c503c602b45b5401780060004003807b090e08bc05b80c500ee078c05683c102e9003e003800f0622022c008c003000e033c004822f00e60042007c2770006001c19480cf000201ec004838f0232001401a80b7017a121c5b580711625003600380cf000e0c8c001800d000a09b42468001000e005400c8311002e006c0398049122e177c07e891901ce) (ReplayFast.packedGroup 1 0x6000400280770242150c13b8007019e00340be808b01920df46a2816c800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19435 : (runProg 6 (evenMask 217) (s19435,get4 s19435 0) p19435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h76 h80 h94 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19435 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4536,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1026,Z5601,Z1026,Z1026⟩,⟨(R u103 Z2029 103),Z7381,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3042⟩,⟨⟨(R Z191 u76 76),(R Z4845 u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1209,(R Z5785 u120 120),Z1209,Z1209⟩,⟨(R u12 Z2246 12),Z7679,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3335⟩,⟨⟨(R Z507 u76 76),Z5164,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1425 12),Z6812,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u104 (R u80 Z2479 80) 104),Z3613⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z5410,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1763,Z7017,Z1763,Z1763⟩,(R (R Z2680 u120 120) u124 124),(R Z4034 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4660 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1056 29),Z5646,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2136,Z7512,Z2136,Z2136⟩,(R u60 Z3067 60)⟩,⟨⟨Z297,Z4887,Z297,Z297⟩,⟨Z1232,Z5862,Z1232,Z1232⟩,⟨(R (R Z2292 u76 76) u124 124),Z7734,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3399⟩,⟨⟨Z557,(R Z5218 u120 120),Z557,Z557⟩,⟨(R (R u29 Z1483 29) u30 30),Z6843,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u113 Z2519 113),Z3671⟩,⟨⟨Z920,Z5458,Z920,Z920⟩,⟨Z1834,Z7134,Z1834,Z1834⟩,Z2777,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4720 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1138 94),Z5701,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2177,Z7571,Z2177,Z2177⟩,Z3211⟩,⟨⟨Z354,Z5071,Z354,Z354⟩,⟨(R u94 Z1344 94),Z6737,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u45 Z2336 45),Z7788,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3464⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5281 u120 120),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1564 29),Z6903,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2555 113),Z3773⟩,⟨⟨Z986,(R Z5504 u120 120),Z986,Z986⟩,⟨(R u104 Z1856 104),Z7183,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R Z2835 u120 120),Z4262⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,(R Z5734 u120 120),Z1180,Z1180⟩,⟨Z2220,Z7636,Z2220,Z2220⟩,(R u64 Z3274 64)⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z5125,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1384,Z6768,Z1384,Z1384⟩,(R u45 Z2398 45),Z3531⟩,⟨⟨(R Z746 u16 16),Z5335,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6973,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2613 113),Z3866⟩,⟨⟨Z1003,(R Z5547 u120 120),Z1003,Z1003⟩,⟨(R Z1946 u40 40),Z7273,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2965,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1030,Z5607,Z1030,Z1030⟩,⟨(R u104 (R u103 Z2061 103) 104),Z7490,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z221 65),Z4853,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1214,Z5801,Z1214,Z1214⟩,⟨(R u60 Z2254 60),Z7691,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3352⟩,⟨⟨(R Z511 u76 76),Z5181,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z6818,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R u49 Z2505 49),Z3632⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z5426,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1789,Z7031,Z1789,Z1789⟩,(R (R Z2731 u85 85) u125 125),Z4043⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4696 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,Z5653,Z1101,Z1101⟩,⟨Z2159,Z7517,Z2159,Z2159⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z306,Z4896,Z306,Z306⟩,⟨(R Z1250 u120 120),(R Z5871 u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u45 Z2298 45),Z7748,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3434⟩,⟨⟨(R Z562 u76 76),(R Z5243 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z6851,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u49 Z2525 49),Z3707⟩,⟨⟨Z932,Z5463,Z932,Z932⟩,⟨(R Z1844 u40 40),Z7152,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R Z2783 u120 120),Z4183⟩⟩,⟨⟨⟨Z88,Z4757,Z88,Z88⟩,⟨Z1151,Z5710,Z1151,Z1151⟩,⟨Z2182,Z7582,Z2182,Z2182⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5091,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1348,Z6744,Z1348,Z1348⟩,⟨(R u109 Z2356 109),Z7823,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5299 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),Z6910,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2575,Z3799⟩,⟨⟨Z991,Z5516,Z991,Z991⟩,⟨Z1860,Z7231,Z1860,Z1860⟩,(R u64 Z2849 64),Z4306⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4806,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1195 u85 85) u95 95),Z5741,(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨Z2230,Z7640,Z2230,Z2230⟩,(R u64 Z3278 64)⟩,⟨⟨(R u104 Z398 104),Z5139,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1406,Z6794,Z1406,Z1406⟩,(R u109 Z2412 109),Z3564⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5358,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1712,Z6979,Z1712,Z1712⟩,(R u113 Z2617 113),Z3878⟩,⟨⟨Z1007,Z5557,Z1007,Z1007⟩,⟨(R u104 Z1963 104),Z7285,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2991,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,Z5623,Z1034,Z1034⟩,⟨(R u104 Z2071 104),Z7501,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨Z262,Z4858,Z262,Z262⟩,⟨Z1218,(R Z5812 u120 120),Z1218,Z1218⟩,⟨(R u60 (R u12 Z2261 12) 60),Z7699,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3372⟩,⟨⟨(R u12 Z516 12),(R Z5188 u120 120),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1444,Z6829,Z1444,Z1444⟩,(R u113 Z2509 113),Z3642⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5432,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z7111,Z1820,Z1820⟩,Z2750,Z4126⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4704,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5668 u120 120),Z1114,Z1114⟩,⟨Z2165,Z7533,Z2165,Z2165⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z334,Z5057,Z334,Z334⟩,⟨Z1307,Z6681,Z1307,Z1307⟩,⟨(R u45 Z2312 45),Z7754,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3452⟩,⟨⟨(R u12 Z569 12),Z5256,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z6864,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u49 Z2531 49),Z3719⟩,⟨⟨Z954,Z5479,Z954,Z954⟩,⟨Z1848,Z7158,Z1848,Z1848⟩,Z2791,Z4210⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4770,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1160,Z5715,Z1160,Z1160⟩,⟨Z2187,Z7598,Z2187,Z2187⟩,(R u64 Z3266 64)⟩,⟨⟨(R u80 Z381 80),Z5100,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1357 u89 89),Z6751,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u109 Z2360 109),Z7834,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3496⟩,⟨⟨(R Z693 u16 16),Z5305,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1627 u16 16) u30 30),Z6947,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,(R u49 Z2587 49),Z3823⟩,⟨⟨Z995,Z5527,Z995,Z995⟩,⟨Z1864,Z7243,Z1864,Z1864⟩,(R u113 Z2933 113),(R Z4354 u120 120)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4817,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1200 u85 85) u95 95),Z5746,(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨Z2235,Z7653,Z2235,Z2235⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R u65 Z441 65),(R Z5144 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1412 u89 89) u95 95),Z6800,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,(R u109 (R u103 Z2422 103) 109),Z3574⟩,⟨⟨(R u80 Z811 80),Z5371,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1736,Z6988,Z1736,Z1736⟩,(R u60 Z2648 60),Z3978⟩,⟨⟨Z1017,Z5579,Z1017,Z1017⟩,⟨(R u104 (R u103 Z2007 103) 104),Z7336,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R Z2996 u124 124),Z4515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4583,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R Z5639 u120 120),Z1038,Z1038⟩,⟨(R u45 Z2084 45),Z7506,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨Z270,Z4866,Z270,Z270⟩,⟨Z1224,(R Z5853 u120 120),Z1224,Z1224⟩,⟨Z2273,Z7713,Z2273,Z2273⟩,Z3385⟩,⟨⟨Z531,Z5202,Z531,Z531⟩,⟨(R (R Z1464 u76 76) u124 124),Z6836,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u113 Z2514 113),Z3651⟩,⟨⟨Z901,Z5441,Z901,Z901⟩,⟨Z1827,Z7123,Z1827,Z1827⟩,Z2758,Z4147⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4715 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1121 u30 30),(R Z5694 u120 120),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2173,Z7547,Z2173,Z2173⟩,(R u64 Z3169 64)⟩,⟨⟨(R u103 Z344 103),Z5062,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1327,Z6724,Z1327,Z1327⟩,⟨(R u45 Z2331 45),Z7777,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3458⟩,⟨⟨(R u12 Z579 12),(R Z5264 u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1554 29),Z6875,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2551 113),Z3756⟩,⟨⟨Z967,(R Z5495 u120 120),Z967,Z967⟩,⟨Z1852,Z7174,Z1852,Z1852⟩,Z2828,(R Z4239 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4778,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1169,Z5720,Z1169,Z1169⟩,⟨Z2199,Z7623,Z2199,Z2199⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z5116,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1377,Z6757,Z1377,Z1377⟩,(R u45 Z2383 45),Z3505⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z5316,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6956,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2603 113),Z3858⟩,⟨⟨Z999,Z5537,Z999,Z999⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7251,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z2958 60),Z4402⟩⟩,⟨⟨⟨Z186,Z4828,Z186,Z186⟩,⟨Z1205,Z5759,Z1205,Z1205⟩,⟨Z2239,Z7668,Z2239,Z2239⟩,Z3325⟩,⟨⟨(R u12 Z472 12),Z5155,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1416 12),Z6807,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R (R Z2457 u16 16) u40 40),Z3591⟩,⟨⟨(R u80 Z818 80),(R Z5399 u120 120),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1759,Z7002,Z1759,Z1759⟩,(R (R Z2676 u120 120) u124 124),Z3998⟩,⟨⟨Z1022,(R Z5594 u120 120),Z1022,Z1022⟩,⟨(R u104 (R u103 Z2012 103) 104),Z7355,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R u60 Z3006 60),Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4538 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,Z5603,Z1027,Z1027⟩,⟨(R u104 (R u103 Z2057 103) 104),Z7389,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z3043⟩,⟨⟨(R Z192 u76 76),Z4847,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1210,Z5788,Z1210,Z1210⟩,⟨(R u12 Z2249 12),Z7680,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3337⟩,⟨⟨(R Z508 u76 76),(R Z5174 u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u60 Z1426 60),Z6813,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 Z2491 49),Z3614⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5413 u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1765,Z7020,Z1765,Z1765⟩,(R u49 Z2682 49),(R Z4035 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4678 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1057 29),(R Z5648 u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2150,Z7513,Z2150,Z2150⟩,(R u60 Z3068 60)⟩,⟨⟨Z299,(R Z4890 u120 120),Z299,Z299⟩,⟨Z1233,(R Z5864 u120 120),Z1233,Z1233⟩,⟨(R (R Z2293 u76 76) u124 124),Z7735,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3401⟩,⟨⟨(R Z559 u76 76),Z5220,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z6845,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u113 Z2521 113),Z3674⟩,⟨⟨Z924,Z5459,Z924,Z924⟩,⟨Z1838,Z7138,Z1838,Z1838⟩,Z2779,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4731,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u85 85),(R Z5703 u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2178,Z7572,Z2178,Z2178⟩,(R u64 Z3216 64)⟩,⟨⟨Z356,Z5077,Z356,Z356⟩,⟨(R u94 Z1345 94),Z6739,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u45 Z2337 45),Z7789,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3465⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5283,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1565 29),Z6904,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2556 113),Z3774⟩,⟨⟨Z988,(R Z5505 u120 120),Z988,Z988⟩,⟨(R u104 Z1857 104),Z7203,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2844,Z4270⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,Z5736,Z1181,Z1181⟩,⟨Z2224,Z7637,Z2224,Z2224⟩,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R u104 Z395 104),Z5133,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1385,Z6772,Z1385,Z1385⟩,(R u109 Z2409 109),Z3536⟩,⟨⟨(R Z747 u16 16),(R Z5336 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6975,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2614 113),Z3868⟩,⟨⟨Z1004,Z5549,Z1004,Z1004⟩,⟨(R u104 Z1951 104),Z7275,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2971,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,Z5608,Z1031,Z1031⟩,⟨(R u104 (R u103 Z2063 103) 104),Z7495,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u65 Z227 65),Z4854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1215,(R Z5803 u120 120),Z1215,Z1215⟩,⟨(R u12 Z2257 12),Z7692,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3353⟩,⟨⟨Z512,(R Z5183 u120 120),Z512,Z512⟩,⟨(R u60 (R u12 Z1433 12) 60),Z6822,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,(R u113 Z2506 113),Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5427 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1791 u39 39),Z7034,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2734,Z4046⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4701,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z5658,Z1107,Z1107⟩,⟨Z2160,Z7524,Z2160,Z2160⟩,(R u60 Z3072 60)⟩,⟨⟨Z308,(R Z4899 u120 120),Z308,Z308⟩,⟨(R Z1251 u120 120),Z6035,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u45 Z2300 45),Z7749,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3436⟩,⟨⟨(R Z563 u76 76),Z5245,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z6852,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u49 Z2526 49),Z3710⟩,⟨⟨Z933,(R Z5469 u120 120),Z933,Z933⟩,⟨(R u104 Z1845 104),Z7153,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z2784 u120 120),Z4187⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1154,Z5711,Z1154,Z1154⟩,⟨Z2183,Z7583,Z2183,Z2183⟩,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5093,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1349,Z6745,Z1349,Z1349⟩,⟨(R u109 Z2357 109),Z7824,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3491⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5301,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1569 29),Z6920,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2576 49),Z3813⟩,⟨⟨Z992,(R Z5517 u120 120),Z992,Z992⟩,⟨(R u104 Z1861 104),Z7233,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u64 Z2855 64),Z4318⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4809 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1196 u85 85) u95 95),Z5742,(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨Z2231,Z7643,Z2231,Z2231⟩,(R u64 Z3279 64)⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z5141,(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨(R (R Z1407 u89 89) u95 95),Z6795,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u109 (R u103 Z2419 103) 109),Z3566⟩,⟨⟨(R u80 Z805 80),Z5366,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1723,Z6985,Z1723,Z1723⟩,Z2628,Z3879⟩,⟨⟨Z1008,(R Z5573 u120 120),Z1008,Z1008⟩,⟨Z1975,Z7308,Z1975,Z1975⟩,Z2992,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4575 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,Z5624,Z1035,Z1035⟩,⟨(R u104 Z2074 104),Z7502,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u60 Z3055 60)⟩,⟨⟨Z263,Z4862,Z263,Z263⟩,⟨Z1220,(R Z5813 u120 120),Z1220,Z1220⟩,⟨(R u60 (R u12 Z2262 12) 60),Z7700,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,Z3373⟩,⟨⟨(R u12 Z518 12),(R Z5189 u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1450,Z6832,Z1450,Z1450⟩,(R u113 Z2510 113),Z3644⟩,⟨⟨Z883,Z5434,Z883,Z883⟩,⟨Z1821,Z7115,Z1821,Z1821⟩,Z2754,Z4130⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4706,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1116 u30 30),Z5670,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2166,Z7534,Z2166,Z2166⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u103 Z335 103),Z5058,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1316,Z6683,Z1316,Z1316⟩,⟨(R u109 Z2318 109),Z7760,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3454⟩,⟨⟨(R u12 Z573 12),Z5257,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z6865,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u49 Z2532 49),Z3724⟩,⟨⟨Z959,Z5480,Z959,Z959⟩,⟨(R u104 Z1849 104),Z7165,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R Z2810 u39 39),Z4211⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4772,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1164,Z5716,Z1164,Z1164⟩,⟨Z2189,Z7612,Z2189,Z2189⟩,(R u64 Z3267 64)⟩,⟨⟨Z382,Z5110,Z382,Z382⟩,⟨Z1360,Z6752,Z1360,Z1360⟩,⟨(R u109 Z2361 109),Z7835,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3498⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5308 u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 (R u80 Z1644 80) 94),Z6948,(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,(R u49 Z2588 49),Z3830⟩,⟨⟨Z996,(R Z5528 u120 120),Z996,Z996⟩,⟨Z1868,Z7245,Z1868,Z1868⟩,(R (R Z2942 u89 89) u125 125),Z4362⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4821,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1201,(R Z5748 u120 120),Z1201,Z1201⟩,⟨Z2236,Z7654,Z2236,Z2236⟩,(R u64 Z3284 64)⟩,⟨⟨Z459,Z5146,Z459,Z459⟩,⟨Z1413,Z6801,Z1413,Z1413⟩,(R u109 (R u103 Z2423 103) 109),Z3575⟩,⟨⟨(R u80 Z812 80),Z5376,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1737,Z6992,Z1737,Z1737⟩,Z2651,Z3986⟩,⟨⟨Z1019,(R Z5582 u120 120),Z1019,Z1019⟩,⟨(R u104 (R u103 Z2008 103) 104),Z7341,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R Z2998 u124 124),Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4607 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1039,Z5641,Z1039,Z1039⟩,⟨(R u109 Z2110 109),Z7507,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨Z294,Z4869,Z294,Z294⟩,⟨Z1226,Z5855,Z1226,Z1226⟩,⟨Z2279,Z7715,Z2279,Z2279⟩,Z3393⟩,⟨⟨Z551,(R Z5204 u120 120),Z551,Z551⟩,⟨(R (R Z1465 u76 76) u124 124),Z6839,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u113 Z2516 113),Z3654⟩,⟨⟨Z906,Z5449,Z906,Z906⟩,⟨Z1828,Z7128,Z1828,Z1828⟩,Z2760,Z4155⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4716 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1132 94),Z5697,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2174,Z7552,Z2174,Z2174⟩,(R Z3183 u30 30)⟩,⟨⟨(R u103 Z346 103),Z5064,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1328 u30 30),Z6726,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 Z2332 45),Z7778,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3460⟩,⟨⟨(R u12 Z580 12),Z5266,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1555 29),Z6876,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2552 113),Z3758⟩,⟨⟨Z983,(R Z5499 u120 120),Z983,Z983⟩,⟨Z1853,Z7176,Z1853,Z1853⟩,(R u103 Z2830 103),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4780 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1170,(R Z5721 u120 120),Z1170,Z1170⟩,⟨Z2211,Z7625,Z2211,Z2211⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R u104 Z389 104),Z5118,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1381,Z6759,Z1381,Z1381⟩,(R u45 Z2385 45),Z3506⟩,⟨⟨(R u80 Z712 80),Z5322,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6959,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2604 113),Z3859⟩,⟨⟨Z1000,(R Z5538 u120 120),Z1000,Z1000⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7258,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u60 Z2959 60),(R Z4407 u120 120)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4831,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1206,Z5760,Z1206,Z1206⟩,⟨Z2240,Z7669,Z2240,Z2240⟩,Z3327⟩,⟨⟨(R u12 Z475 12),Z5158,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u60 Z1417 60),Z6808,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u104 (R u80 Z2470 80) 104),Z3593⟩,⟨⟨(R u80 Z819 80),Z5401,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1760,Z7003,Z1760,Z1760⟩,(R Z2677 u120 120),Z4006⟩,⟨⟨Z1023,Z5596,Z1023,Z1023⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7357,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u60 Z3009 60),Z4531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4539 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1028,(R Z5604 u120 120),Z1028,Z1028⟩,⟨(R u104 (R u103 Z2058 103) 104),Z7390,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3044⟩,⟨⟨(R Z193 u76 76),Z4849,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1211,(R Z5798 u120 120),Z1211,Z1211⟩,⟨(R u12 Z2251 12),Z7688,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3341⟩,⟨⟨(R Z509 u76 76),Z5176,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1427 12),Z6814,(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u49 Z2495 49),Z3615⟩,⟨⟨(R u80 Z827 80),Z5420,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1774,Z7022,Z1774,Z1774⟩,(R u113 Z2713 113),(R Z4036 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4694 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R Z5649 u120 120),Z1095,Z1095⟩,⟨Z2151,Z7515,Z2151,Z2151⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z300,Z4892,Z300,Z300⟩,⟨Z1238,(R Z5865 u120 120),Z1238,Z1238⟩,⟨(R (R Z2294 u76 76) u124 124),Z7736,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3432⟩,⟨⟨(R Z560 u76 76),Z5224,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z6849,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,Z2522,Z3675⟩,⟨⟨Z930,(R Z5460 u120 120),Z930,Z930⟩,⟨(R Z1840 u40 40),Z7139,(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R Z2781 u120 120),(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4732,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R Z5704 u120 120),Z1148,Z1148⟩,⟨Z2179,Z7575,Z2179,Z2179⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z359,Z5083,Z359,Z359⟩,⟨(R u94 Z1346 94),Z6741,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u45 Z2338 45),Z7818,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3467⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5294 u120 120),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1566 29),Z6905,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2557 113),Z3793⟩,⟨⟨Z989,Z5508,Z989,Z989⟩,⟨Z1858,Z7210,Z1858,Z1858⟩,(R u64 Z2845 64),Z4294⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4802,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,Z5737,Z1184,Z1184⟩,⟨Z2225,Z7638,Z2225,Z2225⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u80 Z396 80),(R Z5134 u120 120),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1394,Z6774,Z1394,Z1394⟩,(R u109 (R u103 Z2410 103) 109),Z3540⟩,⟨⟨(R Z748 u16 16),Z5347,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6976,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2615 113),Z3875⟩,⟨⟨Z1005,Z5554,Z1005,Z1005⟩,⟨(R u104 Z1954 104),Z7278,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2978,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4551,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,Z5618,Z1032,Z1032⟩,⟨(R u104 (R u103 Z2065 103) 104),Z7496,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R Z3049 u124 124)⟩,⟨⟨Z247,(R Z4855 u120 120),Z247,Z247⟩,⟨Z1216,Z5805,Z1216,Z1216⟩,⟨(R u60 (R u12 Z2258 12) 60),Z7694,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3357⟩,⟨⟨(R u12 Z513 12),Z5185,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1440,Z6825,Z1440,Z1440⟩,(R u113 Z2507 113),Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5429,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,Z7100,Z1815,Z1815⟩,Z2748,Z4047⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4702,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z5659 u120 120),Z1108,Z1108⟩,⟨Z2162,Z7525,Z2162,Z2162⟩,(R u60 Z3076 60)⟩,⟨⟨Z321,(R Z4900 u120 120),Z321,Z321⟩,⟨(R Z1253 u120 120),Z6187,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u45 Z2304 45),Z7751,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3437⟩,⟨⟨(R u12 Z567 12),Z5252,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z6853,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u49 Z2529 49),Z3715⟩,⟨⟨Z934,Z5474,Z934,Z934⟩,⟨Z1846,Z7154,Z1846,Z1846⟩,(R Z2786 u120 120),Z4194⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4764 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,Z5712,Z1155,Z1155⟩,⟨Z2184,Z7588,Z2184,Z2184⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5097,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u94 Z1350 94),Z6748,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u109 Z2358 109),Z7825,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3493⟩,⟨⟨Z671,Z5302,Z671,Z671⟩,⟨Z1606,Z6925,Z1606,Z1606⟩,(R u49 Z2578 49),Z3818⟩,⟨⟨Z993,Z5519,Z993,Z993⟩,⟨(R u104 Z1862 104),Z7235,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u64 Z2858 64),Z4326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1198 u85 85) u95 95),(R Z5743 u120 120),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨Z2232,Z7645,Z2232,Z2232⟩,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z429,Z5142,Z429,Z429⟩,⟨(R (R Z1408 u89 89) u95 95),Z6797,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u109 Z2420 109),Z3569⟩,⟨⟨(R u80 Z806 80),Z5368,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1725,Z6986,Z1725,Z1725⟩,(R u60 Z2645 60),Z3881⟩,⟨⟨Z1009,Z5575,Z1009,Z1009⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7318,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R Z2994 u124 124),Z4471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4576 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1036,(R Z5634 u120 120),Z1036,Z1036⟩,⟨(R (R u104 Z2082 104) u120 120),Z7503,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z267,Z4863,Z267,Z267⟩,⟨Z1221,Z5816,Z1221,Z1221⟩,⟨Z2269,Z7702,Z2269,Z2269⟩,Z3382⟩,⟨⟨(R u12 Z519 12),Z5192,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6833,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u113 Z2512 113),Z3645⟩,⟨⟨Z894,Z5438,Z894,Z894⟩,⟨Z1822,Z7121,Z1822,Z1822⟩,Z2756,Z4138⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1117 u30 30),(R Z5676 u120 120),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2170,Z7536,Z2170,Z2170⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u103 Z336 103),Z5060,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1321,Z6719,Z1321,Z1321⟩,⟨(R u109 Z2322 109),Z7761,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3455⟩,⟨⟨(R u12 Z574 12),Z5261,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u94 (R u93 Z1536 93) 94),Z6866,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u113 Z2549 113),Z3733⟩,⟨⟨Z960,(R Z5490 u120 120),Z960,Z960⟩,⟨(R u104 Z1850 104),Z7167,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R Z2813 u39 39),Z4230⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1165,Z5718,Z1165,Z1165⟩,⟨Z2197,Z7614,Z2197,Z2197⟩,(R u64 Z3268 64)⟩,⟨⟨(R u80 Z384 80),(R Z5111 u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1368,Z6753,Z1368,Z1368⟩,⟨(R u109 Z2362 109),Z7844,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3500⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5309 u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u94 (R u80 Z1646 80) 94),Z6950,(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,(R u49 Z2591 49),Z3847⟩,⟨⟨Z997,Z5533,Z997,Z997⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7248,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2946,Z4378⟩⟩,⟨⟨⟨Z160,(R Z4822 u120 120),Z160,Z160⟩,⟨Z1203,(R Z5749 u120 120),Z1203,Z1203⟩,⟨Z2237,Z7655,Z2237,Z2237⟩,(R u64 Z3288 64)⟩,⟨⟨Z465,Z5147,Z465,Z465⟩,⟨Z1414,Z6802,Z1414,Z1414⟩,(R u109 Z2424 109),Z3578⟩,⟨⟨(R u80 Z813 80),(R Z5378 u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1749,Z6994,Z1749,Z1749⟩,Z2670,Z3990⟩,⟨⟨Z1020,Z5587,Z1020,Z1020⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7346,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z2999,Z4519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4608 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1040,(R Z5643 u120 120),Z1040,Z1040⟩,⟨(R u109 Z2115 109),Z7509,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨Z295,(R Z4872 u120 120),Z295,Z295⟩,⟨Z1228,(R Z5858 u120 120),Z1228,Z1228⟩,⟨(R Z2290 u76 76),Z7724,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3394⟩,⟨⟨Z555,Z5210,Z555,Z555⟩,⟨(R u29 Z1473 29),Z6841,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2517 113),Z3656⟩,⟨⟨Z907,Z5454,Z907,Z907⟩,⟨Z1832,Z7130,Z1832,Z1832⟩,Z2768,Z4162⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4718 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,(R Z5698 u120 120),Z1133,Z1133⟩,⟨Z2175,Z7559,Z2175,Z2175⟩,(R u94 Z3202 94)⟩,⟨⟨Z347,Z5068,Z347,Z347⟩,⟨(R Z1329 u30 30),Z6731,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u45 Z2333 45),Z7779,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3462⟩,⟨⟨(R u12 Z581 12),(R Z5273 u120 120),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1556 29),Z6878,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2553 113),Z3759⟩,⟨⟨Z984,Z5501,Z984,Z984⟩,⟨Z1854,Z7177,Z1854,Z1854⟩,Z2831,Z4247⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4782,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1172,Z5723,Z1172,Z1172⟩,⟨Z2212,Z7633,Z2212,Z2212⟩,(R u64 Z3272 64)⟩,⟨⟨(R u80 Z390 80),Z5122,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1382,Z6760,Z1382,Z1382⟩,(R u45 Z2386 45),Z3527⟩,⟨⟨Z724,(R Z5323 u120 120),Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6971,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2605 113),Z3860⟩,⟨⟨Z1001,Z5540,Z1001,Z1001⟩,⟨Z1924,Z7259,Z1924,Z1924⟩,(R u60 Z2961 60),(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4834 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1207,Z5781,Z1207,Z1207⟩,⟨Z2242,Z7670,Z2242,Z2242⟩,Z3328⟩,⟨⟨Z478,(R Z5161 u120 120),Z478,Z478⟩,⟨(R u12 Z1421 12),Z6809,(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u104 Z2472 104),Z3594⟩,⟨⟨(R u80 Z823 80),(R Z5404 u120 120),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1761,Z7004,Z1761,Z1761⟩,(R Z2678 u124 124),Z4007⟩,⟨⟨Z1024,Z5598,Z1024,Z1024⟩,⟨(R u103 Z2019 103),Z7363,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3037,Z4534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4540 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1029,Z5606,Z1029,Z1029⟩,⟨(R u104 (R u103 Z2060 103) 104),Z7489,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u1 Z195 1),Z4850,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1213,Z5800,Z1213,Z1213⟩,⟨(R u60 (R u12 Z2252 12) 60),Z7690,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3351⟩,⟨⟨Z510,(R Z5179 u120 120),Z510,Z510⟩,⟨(R u60 (R u12 Z1429 12) 60),Z6815,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R u49 Z2496 49),Z3620⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z5422,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R Z1788 u39 39),Z7029,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2719 113),Z4042⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4695 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1096,Z5652,Z1096,Z1096⟩,⟨Z2156,Z7516,Z2156,Z2156⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z303,(R Z4894 u120 120),Z303,Z303⟩,⟨Z1244,Z5868,Z1244,Z1244⟩,⟨(R u45 Z2297 45),Z7738,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3433⟩,⟨⟨(R Z561 u76 76),Z5240,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u94 (R u93 Z1529 93) 94),Z6850,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,(R u49 Z2524 49),Z3679⟩,⟨⟨Z931,Z5462,Z931,Z931⟩,⟨(R Z1843 u40 40),Z7142,(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R Z2782 u120 120),Z4182⟩⟩,⟨⟨⟨Z87,Z4755,Z87,Z87⟩,⟨Z1149,Z5708,Z1149,Z1149⟩,⟨Z2180,Z7581,Z2180,Z2180⟩,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨Z365,(R Z5084 u120 120),Z365,Z365⟩,⟨Z1347,Z6743,Z1347,Z1347⟩,⟨(R u45 Z2339 45),Z7820,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3488⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5296,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),Z6906,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2558 113),Z3794⟩,⟨⟨Z990,Z5510,Z990,Z990⟩,⟨Z1859,Z7227,Z1859,Z1859⟩,Z2847,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4804,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R Z5739 u120 120),Z1193,Z1193⟩,⟨Z2229,Z7639,Z2229,Z2229⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z5138,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1396,Z6793,Z1396,Z1396⟩,(R u109 Z2411 109),Z3547⟩,⟨⟨(R u80 Z755 80),Z5352,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6977,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2616 113),Z3876⟩,⟨⟨Z1006,(R Z5555 u120 120),Z1006,Z1006⟩,⟨(R u104 Z1961 104),Z7284,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2989,(R Z4454 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4552,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1033,(R Z5621 u120 120),Z1033,Z1033⟩,⟨(R u104 Z2067 104),Z7498,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R Z3050 u124 124)⟩,⟨⟨Z261,Z4857,Z261,Z261⟩,⟨Z1217,(R Z5807 u120 120),Z1217,Z1217⟩,⟨(R u12 Z2260 12),Z7698,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3359⟩,⟨⟨(R u12 Z515 12),Z5186,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1441,Z6826,Z1441,Z1441⟩,(R u113 Z2508 113),Z3641⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5430,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z7107,Z1818,Z1818⟩,Z2749,Z4122⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4703,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,Z5661,Z1111,Z1111⟩,⟨Z2164,Z7532,Z2164,Z2164⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z323 u39 39),Z4903,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),Z6449,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2307 45),Z7752,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3451⟩,⟨⟨(R u12 Z568 12),(R Z5254 u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z6863,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u49 Z2530 49),Z3716⟩,⟨⟨Z941,(R Z5477 u120 120),Z941,Z941⟩,⟨Z1847,Z7155,Z1847,Z1847⟩,Z2787,Z4202⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4766,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1158,(R Z5713 u120 120),Z1158,Z1158⟩,⟨Z2185,Z7590,Z2185,Z2185⟩,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z5098 u120 120),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1353,Z6750,Z1353,Z1353⟩,⟨(R u109 Z2359 109),Z7833,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3495⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5303 u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u64 Z1624 64),Z6946,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u49 Z2579 49),Z3821⟩,⟨⟨Z994,Z5521,Z994,Z994⟩,⟨(R u104 Z1863 104),Z7241,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u113 Z2921 113),Z4350⟩⟩,⟨⟨⟨Z141,Z4815,Z141,Z141⟩,⟨(R Z1199 u95 95),Z5745,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2233,Z7646,Z2233,Z2233⟩,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨(R u65 Z434 65),Z5143,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1409 u89 89) u95 95),Z6799,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R u109 Z2421 109),Z3572⟩,⟨⟨(R u80 Z807 80),(R Z5369 u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1735,Z6987,Z1735,Z1735⟩,(R u60 Z2646 60),Z3889⟩,⟨⟨Z1016,(R Z5577 u120 120),Z1016,Z1016⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7332,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R Z2995 u124 124),Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4582,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1037,Z5636,Z1037,Z1037⟩,⟨Z2083,Z7505,Z2083,Z2083⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z269,(R Z4864 u120 120),Z269,Z269⟩,⟨Z1223,(R Z5848 u120 120),Z1223,Z1223⟩,⟨Z2270,Z7712,Z2270,Z2270⟩,Z3384⟩,⟨⟨(R u12 Z522 12),Z5195,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6834,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u113 Z2513 113),Z3649⟩,⟨⟨Z900,(R Z5439 u120 120),Z900,Z900⟩,⟨Z1826,Z7122,Z1826,Z1826⟩,Z2757,Z4146⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4714 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1119 u30 30),Z5691,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2171,Z7546,Z2171,Z2171⟩,Z3158⟩,⟨⟨(R u103 Z341 103),Z5061,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1322,Z6720,Z1322,Z1322⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7776,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3456⟩,⟨⟨(R u12 Z575 12),Z5263,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u94 Z1552 94),Z6869,(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u113 Z2550 113),Z3738⟩,⟨⟨Z962,Z5492,Z962,Z962⟩,⟨(R u104 Z1851 104),Z7170,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u103 Z2827 103),(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4774,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z5719,Z1167,Z1167⟩,⟨Z2198,Z7618,Z2198,Z2198⟩,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨(R u104 Z386 104),Z5113,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1374,Z6755,Z1374,Z1374⟩,⟨(R u109 Z2365 109),Z7846,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3501⟩,⟨⟨(R u80 Z708 80),Z5312,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1649 80),Z6952,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2602 113),Z3854⟩,⟨⟨Z998,Z5536,Z998,Z998⟩,⟨(R u109 Z1905 109),Z7250,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2950 60),Z4379⟩⟩,⟨⟨⟨Z164,Z4824,Z164,Z164⟩,⟨Z1204,Z5752,Z1204,Z1204⟩,⟨Z2238,Z7667,Z2238,Z2238⟩,Z3319⟩,⟨⟨(R u12 Z471 12),(R Z5153 u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1415,Z6803,Z1415,Z1415⟩,Z2435,Z3589⟩,⟨⟨(R u80 Z817 80),Z5388,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1753,Z6995,Z1753,Z1753⟩,(R (R Z2675 u120 120) u124 124),Z3994⟩,⟨⟨Z1021,Z5593,Z1021,Z1021⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7348,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u60 Z3005 60),Z4526⟩⟩⟩,⟨⟨⟨⟨Z35,Z4615,Z35,Z35⟩,⟨(R u29 Z1044 29),Z5645,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2122 109),Z7510,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3066 60)⟩,⟨⟨Z296,Z4874,Z296,Z296⟩,⟨Z1229,(R Z5859 u120 120),Z1229,Z1229⟩,⟨(R (R Z2291 u76 76) u124 124),Z7725,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3395⟩,⟨⟨Z556,Z5213,Z556,Z556⟩,⟨(R u29 Z1477 29),Z6842,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2518 113),Z3660⟩,⟨⟨Z908,Z5455,Z908,Z908⟩,⟨Z1833,Z7131,Z1833,Z1833⟩,Z2770,Z4170⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4719 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1135 94),Z5700,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2176,Z7567,Z2176,Z2176⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z353,(R Z5069 u120 120),Z353,Z353⟩,⟨(R Z1330 u30 30),Z6734,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2335 45),Z7782,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3463⟩,⟨⟨(R u12 Z585 12),Z5275,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1557 29),Z6894,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2554 113),Z3763⟩,⟨⟨Z985,Z5502,Z985,Z985⟩,⟨(R u104 Z1855 104),Z7181,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u103 Z2833 103),Z4254⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4788,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1173,Z5724,Z1173,Z1173⟩,⟨Z2217,Z7634,Z2217,Z2217⟩,(R u64 Z3273 64)⟩,⟨⟨(R u104 Z392 104),(R Z5123 u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1383,Z6767,Z1383,Z1383⟩,(R u45 Z2395 45),Z3528⟩,⟨⟨(R Z745 u16 16),Z5329,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6972,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2612 113),Z3861⟩,⟨⟨Z1002,Z5541,Z1002,Z1002⟩,⟨Z1943,Z7272,Z1943,Z1943⟩,(R u60 Z2962 60),Z4415⟩⟩,⟨⟨⟨Z190,Z4836,Z190,Z190⟩,⟨Z1208,(R Z5784 u120 120),Z1208,Z1208⟩,⟨(R u60 Z2245 60),Z7674,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3333⟩,⟨⟨(R Z506 u76 76),Z5163,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6811,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,(R u104 (R u80 Z2476 80) 104),Z3595⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R Z5408 u120 120),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1762,Z7016,Z1762,Z1762⟩,(R (R Z2679 u120 120) u124 124),Z4030⟩,⟨⟨Z1025,Z5599,Z1025,Z1025⟩,⟨(R u103 Z2022 103),Z7377,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3038,Z4535⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19435 ok19435)

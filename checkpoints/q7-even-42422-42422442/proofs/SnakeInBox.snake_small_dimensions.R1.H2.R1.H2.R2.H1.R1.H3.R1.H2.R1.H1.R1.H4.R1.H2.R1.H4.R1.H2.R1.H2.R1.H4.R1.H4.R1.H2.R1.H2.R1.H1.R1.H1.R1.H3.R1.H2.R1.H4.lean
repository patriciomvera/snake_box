import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s25071 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 131956428636256) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 7674584206371291693076) (lf 59928551661581) (lf 59928551661581)) (lf 8523735143)) (node (node (lf 1006739467) (lf 1294366) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 138001057775648) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 1153052355081388064) (lf 121510330671253) (lf 121510330671253)) (lf 1135041812513849524)) (node (node (lf 7822122132367603810436) (lf 6715326495137909162008) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 94905178124558540946620442) (lf 1062977065811017832) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 9445777908613570691140) (lf 16980353229) (lf 16980353229)) (lf 141304224686273)) (node (node (lf 846763051944411276) (lf 131951999451166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664571351072) (lf 8707691939896383438856) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 7986864231) (lf 3506479))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 1130531058946473992) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 7674584207470803320854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856946257)) (node (node (lf 95118293049477) (lf 138550143057966) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 1130531060825522212) (lf 134702322458773) (lf 134702322458773)) (node (lf 1745049) (lf 9076734923155465437220) (lf 1745049) (lf 1745049)) (lf 2072827)) (node (node (lf 100615985504407) (lf 9298023787849274884120) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575925) (lf 1130537662861443182) (lf 4362575925) (lf 4362575925)) (node (lf 70925010313297) (lf 9445804931310846591046) (lf 70925010313297) (lf 70925010313297)) (lf 3482023)) (node (node (lf 999903581552459918) (lf 131952938975276) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276696404100) (lf 8707800026287440527368) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 13282160193960349040712) (lf 3350935))) (node (node (node (lf 1006706695) (lf 98966247473176) (lf 1006706695) (lf 1006706695)) (node (lf 16040452267) (lf 1153059502712422412) (lf 16040452267) (lf 16040452267)) (node (lf 7583965257) (lf 1107975676205760544) (lf 7583965257) (lf 7583965257)) (lf 141303419347177)) (node (node (lf 783713206178758790) (lf 112163071557696) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 1130511270958104632) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 9002947947960004640806) (lf 1827037) (lf 1827037)) (lf 2089087)) (node (node (lf 18143619768329) (lf 7084369465202851627036) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980091061) (lf 8559955857719852957704) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 9445840980998586548332) (lf 1925349) (lf 1925349)) (lf 3277079)) (node (node (lf 1315106070263595045) (lf 9371765743541136310324) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 57729259970569) (lf 1107962482066194444) (lf 57729259970569) (lf 57729259970569)) (lf 16040943819) (lf 3408201))) (node (node (node (lf 13355835527) (lf 112160655638556) (lf 13355835527) (lf 13355835527)) (node (lf 1974445) (lf 1130538756333289492) (lf 1974445) (lf 1974445)) (node (lf 1745107) (lf 936857579513495584) (lf 1745107) (lf 1745107)) (lf 16577880243)) (node (node (lf 46731190542357) (lf 138552693194836) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719541) (lf 1130538759554515012) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 9002947957855609290808) (lf 6510321749) (lf 6510321749)) (lf 70927023841377)) (node (node (lf 1269787) (lf 6420241643651337650206) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 1062924286098145288) (lf 12953575599) (lf 12953575599)) (lf 6778560549) (lf 3178789)) (node (node (lf 15503515783) (lf 116561118134336) (lf 15503515783) (lf 15503515783)) (node (lf 13490495625) (lf 7674674275065304383502) (lf 13490495625) (lf 13490495625)) (lf 139104396091565) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 139654083887216) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 8707691946493453205524) (lf 114912724082885) (lf 114912724082885)) (lf 140203907735783)) (node (node (lf 11476787339) (lf 98967589650476) (lf 11476787339) (lf 11476787339)) (node (lf 93089501971846011145191444) (lf 138002668584992) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2023635) (lf 7231871364596804927524) (lf 2023635) (lf 2023635)) (lf 13798732086116386390070)) (node (node (lf 7822230220957885309060) (lf 9371657641756916432920) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548443) (lf 1130538761970434152) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 9445804930211334963268) (lf 8523620447) (lf 8523620447)) (lf 1157564759124213952)) (node (node (lf 8117414155484147122316) (lf 6715398563727063498796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 8560172030501967134728) (lf 46734412161093) (lf 46734412161093)) (lf 6912794663) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 15906218149) (lf 1130537656016338952) (lf 15906218149) (lf 15906218149)) (node (lf 7449747527) (lf 9445480645749396258838) (lf 7449747527) (lf 7449747527)) (lf 62129722695761)) (node (node (lf 774704907278172292) (lf 112162266251316) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002839869819446395028) (lf 1153059504323035172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239497) (lf 7231952430489609371686) (lf 15101239497) (lf 15101239497)) (lf 2072701)) (node (node (lf 12282175639) (lf 131951596797976) (lf 12282175639) (lf 12282175639)) (node (lf 4094074925) (lf 1153059509691744372) (lf 4094074925) (lf 4094074925)) (node (lf 106390194929471084095471648) (lf 9003074071839315427408) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3211529)) (node (node (lf 53328528793629) (lf 100067235512366) (lf 53328528793629) (lf 53328528793629)) (node (lf 13490512007) (lf 9445669789237164769288) (lf 13490512007) (lf 13490512007)) (lf 1621357445551800392) (lf 3506497))) (node (node (node (lf 1543626759) (lf 116558433779736) (lf 1543626759) (lf 1543626759)) (node (lf 16040452239) (lf 1130531059349127182) (lf 16040452239) (lf 16040452239)) (node (lf 62128917192781) (lf 1153012772662198304) (lf 62128917192781) (lf 62128917192781)) (lf 141303419314385)) (node (node (lf 95668115988614) (lf 139650862661696) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076626847213796245654) (lf 1062950677531951160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 9076861025044543668262) (lf 1810587) (lf 1810587)) (lf 115457138711704186097745982)) (node (node (lf 31338296188949) (lf 9371810766343270563868) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564735) (lf 6789077433839769534472) (lf 1564735) (lf 1564735)) (lf 1990891) (lf 3375389)) (node (node (lf 15369412773) (lf 131953475846196) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 9445669791436188024844) (lf 13490512069) (lf 13490512069)) (lf 68726792478765) (lf 3490125))) (node (node (node (lf 1122313) (lf 1277980) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1130511268676403222) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1153030364848504864) (lf 64327135043605) (lf 64327135043605)) (lf 68727329169461)) (node (node (lf 86321931657363) (lf 1966192) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526453) (lf 1062958374113345606) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 7674737355146901635140) (lf 8389369941) (lf 8389369941)) (lf 70927023611969)) (node (node (lf 1302683) (lf 9297942726354516951070) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 8707601867903835865096) (lf 12819292319) (lf 12819292319)) (lf 15638241445) (lf 3309861)) (node (node (lf 1368229) (lf 138551351017536) (lf 1368229) (lf 1368229)) (node (lf 8560226109437932765320) (lf 8781587005880947834894) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104127393965) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3211639) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 1130485978969063432) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 8707800032884510294036) (lf 130305886871693) (lf 130305886871693)) (lf 140203773452463)) (node (node (lf 42333143932939) (lf 131952938975276) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025331) (lf 135247849324571) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023623) (lf 7674728330355460833316) (lf 2023623) (lf 2023623)) (lf 140204310421687)) (node (node (lf 30238650327059) (lf 95667712540696) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 1099008061853302892) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 8781587036667273412678) (lf 8523603999) (lf 8523603999)) (lf 3162371)) (node (node (lf 86441664369572614550798358) (lf 7084369473998944649260) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11953940565910847266820) (lf 9445615746041636225032) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15638257831) (lf 3178809))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1130494775330652172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449665551) (lf 8707745990788493377558) (lf 7449665551) (lf 7449665551)) (lf 132507192107241)) (node (node (lf 918828892453707908) (lf 105565330604086) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772796967) (lf 1130517866820010022) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159531028632) (lf 7674728331454972461094) (lf 123159531028632) (lf 123159531028632)) (lf 141304224719085)) (node (node (lf 100615985488007) (lf 86871887822876) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 8707502788712033533960) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 9445804936808404729936) (lf 15101305041) (lf 15101305041)) (lf 3326217)) (node (node (lf 35736342732825) (lf 116559910174766) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453701) (lf 9003074032256896827400) (lf 44535120453701) (lf 44535120453701)) (lf 16175145189) (lf 3293509))) (node (node (node (lf 4764917767) (lf 139648178307096) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 1130494775867523092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353737) (lf 1107986671322202144) (lf 132506252353737) (lf 132506252353737)) (lf 9445818464107210014928)) (node (node (lf 5570207763) (lf 138551887888456) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 1130538758749208632) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 8560172056890246201400) (lf 1826971) (lf 1826971)) (lf 141304358887615)) (node (node (lf 84122774184073) (lf 9371864809538799108124) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358271) (lf 8707538817509052563464) (lf 8523358271) (lf 8523358271)) (lf 7852597349) (lf 3490077)) (node (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 7674521152677973508110) (lf 128107132035271) (lf 128107132035271)) (lf 68726792233005) (lf 3391829))) (node (node (node (lf 9740205143286557491204) (lf 95668115193886) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 1062934734277804054) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 1107999865461932064) (lf 14295916741) (lf 14295916741)) (lf 139104664576181)) (node (node (lf 86321931657349) (lf 2080894) (lf 86321931657349) (lf 86321931657349)) (node (lf 864792845495992472) (lf 1130538759688732742) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369885) (lf 9445624786226239815748) (lf 8389369885) (lf 8389369885)) (lf 70926084087873)) (node (node (lf 18143888187405) (lf 7084369466302363254814) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325151) (lf 7674593206973476683784) (lf 17114325151) (lf 17114325151)) (lf 16443547845) (lf 3260711)) (node (node (lf 1515685) (lf 9298113888429124780108) (lf 1515685) (lf 1515685)) (node (lf 13758980235) (lf 9076861011850404134926) (lf 13758980235) (lf 13758980235)) (lf 9298240007368015970476) (lf 3178857)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1130504670667014152) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 828744798566613014) (lf 130306155323533) (lf 130306155323533)) (lf 1144046262788374702)) (node (node (lf 9887797121270128132100) (lf 100067235512366) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447573) (lf 140747891277856) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577519767) (lf 8560226089090658467876) (lf 16577519767) (lf 16577519767)) (lf 16577781943)) (node (node (lf 10256632915856673923078) (lf 98966247473176) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 2056371) (lf 1108015258960576620) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 8707908146763358076998) (lf 2089183) (lf 2089183)) (lf 3260675)) (node (node (lf 122606218043535) (lf 109962706092076) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747289221) (lf 8781541966586139164680) (lf 117111747289221) (lf 117111747289221)) (lf 16577781959) (lf 3359035))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 1130517865075179532) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 8707908120375079010326) (lf 5436448841) (lf 5436448841)) (lf 132507192074449)) (node (node (lf 3154370575) (lf 131953610063926) (lf 3154370575) (lf 3154370575)) (node (lf 65424767508503) (lf 1130534359494672422) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 7674737338654227218470) (lf 778323) (lf 778323)) (lf 9445872513900345131196)) (node (node (lf 1253401) (lf 7527055294175667142684) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 6789068426640514777096) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 9076861061328427384936) (lf 942181) (lf 942181)) (lf 3244303)) (node (node (lf 10625612834976808796184) (lf 139649654702126) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 44535120453641) (lf 9445831918823750402056) (lf 44535120453641) (lf 44535120453641)) (lf 7449976939) (lf 3227975))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (node (lf 1581231) (lf 1062934734143586324) (lf 1581231) (lf 1581231)) (node (lf 131956429430988) (lf 1044942872669356064) (lf 131956429430988) (lf 131956429430988)) (lf 16577896691)) (node (node (lf 12013723795) (lf 138552156323916) (lf 12013723795) (lf 12013723795)) (node (lf 11511056563710617616408) (lf 1130531062973005892) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056395) (lf 9445624779629170049080) (lf 2056395) (lf 2056395)) (lf 9445881521099197104318)) (node (node (lf 10268876937) (lf 123155772080156) (lf 10268876937) (lf 10268876937)) (node (lf 4228243487) (lf 882780298318970888) (lf 4228243487) (lf 4228243487)) (lf 7315693637) (lf 3440927)) (node (node (lf 1324114369164140550) (lf 138550679928886) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14027399365) (lf 1152999578522615822) (lf 14027399365) (lf 14027399365)) (lf 139104127639757) (lf 3539291))) (node (node (node (lf 13490004103) (lf 109961766567966) (lf 13490004103) (lf 13490004103)) (node (lf 1089971177462849682) (lf 1130538756467507222) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14832803989) (lf 1153049056546455584) (lf 14832803989) (lf 14832803989)) (lf 139104664330421)) (node (node (lf 117108525670533) (lf 7084252369413516525592) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007677) (lf 1130533262801600592) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 9002947964452679057476) (lf 15101304989) (lf 15101304989)) (lf 141304358904033)) (node (node (lf 85837127663781805736280084) (lf 9298077834343338311710) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 7231952413996934955016) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7449944167) (lf 3391789)) (node (node (lf 1908921) (lf 9298239993616737894484) (lf 1908921) (lf 1908921)) (node (lf 59928820162629) (lf 8707538824106122330132) (lf 59928820162629) (lf 59928820162629)) (lf 8523751535) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 11611234443) (lf 138553498501216) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 7231952420594004721684) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523735087)) (node (node (lf 9597722763) (lf 138549069316126) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 138001863180320) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 1108019656671526944) (lf 134704470204565) (lf 134704470204565)) (lf 1103514964915290292)) (node (node (lf 7822230220957885309074) (lf 7084261376612771282968) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564861) (lf 1130533264412213352) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 9003074065242245660740) (lf 14832738461) (lf 14832738461)) (lf 141304224555201)) (node (node (lf 990878240020267148) (lf 138549069316126) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17248559289) (lf 9445561702846107680776) (lf 17248559289) (lf 17248559289)) (lf 7449927719) (lf 3522863))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 1062934733338279944) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 7305658333195195957270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 70926084202601)) (node (node (lf 112710479093893) (lf 139649654702126) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 1062939682415673380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843401) (lf 9445669804630327558180) (lf 1843401) (lf 1843401)) (lf 2089211)) (node (node (lf 10671562903) (lf 112160387203096) (lf 10671562903) (lf 10671562903)) (node (lf 4362575917) (lf 1130538762373087342) (lf 4362575917) (lf 4362575917)) (node (lf 12987084341976450695248) (lf 9445831952908610863174) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 138550008840236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276964839556) (lf 8781587002582412951560) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1621357445551800420) (lf 3375425))) (node (node (node (lf 1543577607) (lf 100065759117336) (lf 1543577607) (lf 1543577607)) (node (lf 11745419407) (lf 1130494775464869902) (lf 11745419407) (lf 11745419407)) (node (lf 7584096337) (lf 1153011673150554144) (lf 7584096337) (lf 7584096337)) (lf 16175177961)) (node (node (lf 86871016292486) (lf 131954281152576) (lf 86871016292486) (lf 86871016292486)) (node (lf 7010591510958326464662) (lf 1130512370469748792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 9076734924254977064998) (lf 1810643) (lf 1810643)) (lf 70927023792239)) (node (node (lf 31338296188951) (lf 7822284264148849655836) (lf 31338296188951) (lf 31338296188951)) (node (lf 12684992669) (lf 8707529810309797806088) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 9445840985396633059444) (lf 1990885) (lf 1990885)) (lf 3293463)) (node (node (lf 1315106069726666756) (lf 105565196386356) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57729796874249) (lf 1152998479010988044) (lf 57729796874249) (lf 57729796874249)) (lf 16040943787) (lf 3391821))) (node (node (node (lf 11208417415) (lf 116558702215196) (lf 11208417415) (lf 11208417415)) (node (lf 16174817453) (lf 1153059503249293332) (lf 16174817453) (lf 16174817453)) (node (lf 1990867) (lf 1044943972181000224) (lf 1990867) (lf 1990867)) (lf 9224480056519836713138)) (node (node (lf 46732801155093) (lf 139652204838996) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 1153059506470518852) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 9076734934150581715000) (lf 6510321741) (lf 6510321741)) (lf 70927023841345)) (node (node (lf 237595) (lf 94568603549726) (lf 237595) (lf 237595)) (node (lf 12953575583) (lf 1107960283042938888) (lf 12953575583) (lf 12953575583)) (lf 15906709733) (lf 3195173)) (node (node (lf 100617059360903) (lf 9298113881832055013440) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638077641) (lf 9445615749340171108366) (lf 15638077641) (lf 15638077641)) (lf 139104127590605) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3195253) (lf 1204357) (lf 1204357)) (node (lf 1053937981860438154) (lf 139654889193596) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130306155323595) (lf 9002839851673342902292) (lf 130306155323595) (lf 130306155323595)) (lf 132507192058031)) (node (node (lf 13624270987) (lf 100067101294636) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 138004279394336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728663) (lf 7674593222366639472676) (lf 1728663) (lf 1728663)) (lf 1684411689229664310)) (node (node (lf 1237015) (lf 6420241640352802766872) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 1153059508886437992) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 9445831951809099235396) (lf 6510338079) (lf 6510338079)) (lf 9482770506746634698944)) (node (node (lf 1302559) (lf 95669054717996) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 8707745983091911983112) (lf 55531042086981) (lf 55531042086981)) (lf 16040927463) (lf 3473717))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 12684992653) (lf 1130538755527983112) (lf 12684992653) (lf 12684992653)) (node (lf 5436399631) (lf 7674674279463350894614) (lf 5436399631) (lf 5436399631)) (lf 70926084153425)) (node (node (lf 918820095354028164) (lf 116560312827956) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857884217955877012) (lf 1130504672680280102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101239449) (lf 7674674288259443916838) (lf 15101239449) (lf 15101239449)) (lf 70926889558125)) (node (node (lf 100615985488019) (lf 138548666662936) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074909) (lf 1153059509825962102) (lf 4094074909) (lf 4094074909)) (node (lf 12987084341976450596896) (lf 9076861048134287851600) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3227913)) (node (node (lf 35736342749209) (lf 105564793733166) (lf 35736342749209) (lf 35736342749209)) (node (lf 15503777927) (lf 8707908112678497615880) (lf 15503777927) (lf 15503777927)) (lf 1621357445551784008) (lf 3522881))) (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 1062934733740933134) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 936849882931986464) (lf 62128917192777) (lf 62128917192777)) (lf 17248952553)) (node (node (lf 783713206178758790) (lf 112163608428616) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 1130533261190987832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 9445831935316424818726) (lf 1827027) (lf 1827027)) (lf 141304358953199)) (node (node (lf 31337759285257) (lf 7822338307344378200092) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 7231799291609604079624) (lf 4362592311) (lf 4362592311)) (lf 133056612319460) (lf 3391773)) (node (node (lf 99517413499013) (lf 138550545711156) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 8707908114877520871436) (lf 128106595147973) (lf 128106595147973)) (lf 68727060930637) (lf 3359055))) (node (node (node (lf 1188963496369373188) (lf 138548935098396) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3691421747) (lf 1130512368188047382) (lf 3691421747) (lf 3691421747)) (node (lf 12544200348022960848916) (lf 1044949469739221024) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 13724936101522781798452)) (node (node (lf 99516071190675) (lf 138554572243056) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 1130533262130511942) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820701) (lf 8560181070686570725444) (lf 6241820701) (lf 6241820701)) (lf 70926889525345)) (node (node (lf 1269907) (lf 9371729702649489375262) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 9445471630853560107016) (lf 17114325175) (lf 17114325175)) (lf 16443613413) (lf 3326245)) (node (node (lf 1515687) (lf 139650862661696) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 9002947934765865107470) (lf 1663051) (lf 1663051)) (lf 9298240007368016167116) (lf 3260771)))) (node (node (node (node (lf 80273610948740) (lf 3252619) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926403964941) (lf 137997836353544) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301381) (lf 8707908119275567382548) (lf 121510062301381) (lf 121510062301381)) (lf 1144046262788374758)) (node (node (lf 42334217805837) (lf 1409068) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 135250333057056) (lf 99517816152213) (lf 99517816152213)) (node (lf 1630359) (lf 9445615761434799013924) (lf 1630359) (lf 1630359)) (lf 17114783975)) (node (node (lf 84022336846697872777953286) (lf 9297942723055982067736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2056383) (lf 1130537662727225452) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 9002947965552190685254) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 86441664369572614550798350) (lf 100067101294636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11953940565911115702276) (lf 7674737322161552801800) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16577847527) (lf 3211577))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1130504670935449612) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407054918) (lf 7674737329858134196246) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 132507192107217)) (node (node (lf 1171471) (lf 109963377180726) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 1130531060959739942) (lf 34638441930791) (lf 34638441930791)) (node (lf 778333) (lf 8707745999584586399782) (lf 778333) (lf 778333)) (lf 141304224719069)) (node (node (lf 10671546503) (lf 7084324429206577840156) (lf 10671546503) (lf 10671546503)) (node (lf 8389107741) (lf 9445372551661757775880) (lf 8389107741) (lf 8389107741)) (node (lf 17248821457) (lf 9445831958406169002064) (lf 17248821457) (lf 17248821457)) (lf 3195149)) (node (node (lf 53328528777241) (lf 131953073193006) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259987013) (lf 9076861008551869251592) (lf 57729259987013) (lf 57729259987013)) (lf 15638241481) (lf 3342661))) (node (node (node (lf 4765048839) (lf 86871887822876) (lf 4765048839) (lf 4765048839)) (node (lf 1433773) (lf 1130504671472320532) (lf 1433773) (lf 1433773)) (node (lf 1080987069898653896) (lf 1153022668266995744) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1990771)) (node (node (lf 10134659219) (lf 116561923440716) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 1153059505665212472) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 9445615772429915291704) (lf 1728715) (lf 1728715)) (lf 9445881521099734106334)) (node (node (lf 10268893333) (lf 116558702215196) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 9445408580458776805384) (lf 4228309039) (lf 4228309039)) (lf 7047258181) (lf 3522845)) (node (node (lf 1324087980348203014) (lf 112162400469046) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 114912455614601) (lf 828740400520101902) (lf 114912455614601) (lf 114912455614601)) (lf 110016824881924623630630988) (lf 3424597))) (node (node (node (lf 1188989885655097350) (lf 98966650126366) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 16308936883) (lf 1130533258909286422) (lf 16308936883) (lf 16308936883)) (node (lf 14295916693) (lf 1153035862406725664) (lf 14295916693) (lf 14295916693)) (lf 134706483601589)) (node (node (lf 99516339658901) (lf 139654889193596) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 1153059506604736582) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 8560226106682844512324) (lf 15101305045) (lf 15101305045)) (lf 141304359002353)) (node (node (lf 33537050976269) (lf 100066161770526) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 8707610875103090622472) (lf 1581121) (lf 1581121)) (lf 16443547813) (lf 3309863)) (node (node (lf 1351817) (lf 131955086458956) (lf 1351817) (lf 1351817)) (node (lf 128656552321162) (lf 675621310113693716) (lf 128656552321162) (lf 128656552321162)) (lf 9298226494919463764140) (lf 3211625)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 11068316684945203691532) (lf 1130511267736879112) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121509793800333) (lf 1062931982679539734) (lf 121509793800333) (lf 121509793800333)) (lf 1144046262788341934)) (node (node (lf 95118293049483) (lf 105564793733166) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973625493) (lf 140754333728800) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568218308758) (lf 8707800041680603316260) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1144050111280365750)) (node (node (lf 87421443301523) (lf 7379517368183718068248) (lf 87421443301523) (lf 87421443301523)) (node (lf 1400987) (lf 1130538762238869612) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 9445777909713082318918) (lf 1826975) (lf 1826975)) (lf 3293443)) (node (node (lf 855771350710796430) (lf 112161729380396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276964864197) (lf 9002902895471056437256) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15503777959) (lf 3391803))) (node (node (node (lf 13221666949) (lf 86871619387416) (lf 13221666949) (lf 13221666949)) (node (lf 11142112669538808283150) (lf 1130531059214909452) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223437) (lf 9076861016248450646038) (lf 6510223437) (lf 6510223437)) (lf 16175194345)) (node (node (lf 9961448981879698046982) (lf 1490998) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633159703) (lf 1130537658029604902) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 9445624769733565399078) (lf 778315) (lf 778315)) (lf 9445872513900345000124)) (node (node (lf 18143619768341) (lf 95667980976156) (lf 18143619768341) (lf 18143619768341)) (node (lf 16980123837) (lf 7231790284410349322248) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 9445795942803289505896) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 10625756950164884652056) (lf 8855256909476329340980) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 57729259986953) (lf 8707529812508821061644) (lf 57729259986953) (lf 57729259986953)) (lf 16040960235) (lf 3293511))) (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (node (lf 1974447) (lf 1130533258775068692) (lf 1974447) (lf 1974447)) (node (lf 131956429430984) (lf 1062957271447273504) (lf 131956429430984) (lf 131956429430984)) (lf 16443662547)) (node (node (lf 7748434236364146507923) (lf 139651667968076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445291032) (lf 1062957274601717828) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1663131) (lf 8560226100085774745656) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054)) (node (node (lf 12416393365) (lf 131951865233436) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 891787497707929608) (lf 8523341871) (lf 8523341871)) (lf 7315693605) (lf 3473695)) (node (node (lf 10847144912193109417990) (lf 139650191573046) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107132035269) (lf 7674584203072756809742) (lf 128107132035269) (lf 128107132035269)) (lf 139104127639725) (lf 3318163))) (node (node (node (lf 13490004101) (lf 112160789856286) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 1153059503383511062) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 1108015258624950304) (lf 16443416773) (lf 16443416773)) (lf 134705544077493)) (node (node (lf 117110136348821) (lf 8855139800492854706200) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 1130534362313244752) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 9076734940747651481668) (lf 14832804045) (lf 14832804045)) (lf 141304358904001)) (node (node (lf 85837127663781805736280076) (lf 116558836432926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 7305739390291907379208) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7986815079) (lf 3457325)) (node (node (lf 1908873) (lf 9372026969911710318676) (lf 1908873) (lf 1908873)) (node (lf 44535388872717) (lf 828743699054985236) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574767) (lf 3195245))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3408241) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15772000427) (lf 139653010145376) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 7305739396888977145876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203907735787)) (node (node (lf 11476770955) (lf 139648580960286) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 138001997414432) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 1153055653616320544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1135041811574325428)) (node (node (lf 7822230218758660702340) (lf 8855148807692109463576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548467) (lf 1130534363923857512) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 9076861041537218084932) (lf 16980353181) (lf 16980353181)) (lf 1157564759124345056)) (node (node (lf 990895282651873428) (lf 139648580960286) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 7305793433487435923464) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798663) (lf 3277107))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 1130533257969762312) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 7674593214670058078230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856913489)) (node (node (lf 112711552835717) (lf 100067638165556) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 1130537657895387172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843353) (lf 8707908128071660404772) (lf 1843353) (lf 1843353)) (lf 2056435)) (node (node (lf 100615582834823) (lf 116558433779736) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575901) (lf 1153059509289091182) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600452128) (lf 8707908152260916215888) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3547567)) (node (node (lf 18144022470681) (lf 139649520484396) (lf 18144022470681) (lf 18144022470681)) (node (lf 1630279) (lf 9002947931467330224136) (lf 1630279) (lf 1630279)) (lf 13282160193960349040712) (lf 3408193))) (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (node (lf 16040452263) (lf 1130504671069667342) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 882796790993436704) (lf 53331750395977) (lf 53331750395977)) (lf 17248952557)) (node (node (lf 95667109314694) (lf 1572928) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 1130517868027969592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 9445669805729839185958) (lf 1810635) (lf 1810635)) (lf 115457138711704186634747998)) (node (node (lf 31337759301641) (lf 105563585773596) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091053) (lf 675614713043927048) (lf 16980091053) (lf 16980091053)) (lf 1925351) (lf 3326231)) (node (node (lf 1315106070263537668) (lf 109963242962996) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12101532526851584983048) (lf 7674584201973245181964) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 9224444023324234301610) (lf 3440973))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (node (lf 1974465) (lf 1130494776001740822) (lf 1974465) (lf 1974465)) (node (lf 1728659) (lf 1062958370958917664) (lf 1728659) (lf 1728659)) (lf 2007157)) (node (node (lf 46732801187861) (lf 131956428636256) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974297) (lf 1130517868967493702) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389402717) (lf 9445669815625443835960) (lf 8389402717) (lf 8389402717)) (lf 70927023743073)) (node (node (lf 253979) (lf 7527055295275178770462) (lf 253979) (lf 253979)) (node (lf 17114341567) (lf 1152996279987732488) (lf 17114341567) (lf 17114341567)) (lf 16443580645) (lf 3227941)) (node (node (lf 127005875364007) (lf 123158187999296) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399305) (lf 9445624756539425865742) (lf 14027399305) (lf 14027399305)) (lf 139104127590573) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 129752774959212) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9445561709443177447444) (lf 114912724082829) (lf 114912724082829)) (lf 140203907735727)) (node (node (lf 7453250302387237781643) (lf 105564659515436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 129752774836256) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827015) (lf 9445480653445977653284) (lf 1827015) (lf 1827015)) (lf 13798732086116386390070)) (node (node (lf 17044108140563) (lf 7527046284777389129752) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564851) (lf 1071986464089030764) (lf 1564851) (lf 1564851)) (node (lf 1040479) (lf 8560226107782356140102) (lf 1040479) (lf 1040479)) (lf 1157564758318907584)) (node (node (lf 18144022421519) (lf 9371729710346070769708) (lf 18144022421519) (lf 18144022421519)) (node (lf 46734412128261) (lf 8781532959386884407304) (lf 46734412128261) (lf 46734412128261)) (lf 16577798375) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 1153059502443986952) (lf 15906218125) (lf 15906218125)) (node (lf 6376005647) (lf 7305793441184017317910) (lf 6376005647) (lf 6376005647)) (lf 111225898279995991999184976)) (node (node (lf 918828891447050372) (lf 1474612) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 1130511269750145062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295834777) (lf 9002839861568947552294) (lf 14295834777) (lf 14295834777)) (lf 114852675792889672658288700)) (node (node (lf 10671546515) (lf 139648178307096) (lf 10671546515) (lf 10671546515)) (node (lf 8389107765) (lf 8707493781512778776584) (lf 8389107765) (lf 8389107765)) (node (lf 12987084341976316379168) (lf 9445795929609149972560) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3260681)) (node (node (lf 53328528793625) (lf 112161863598126) (lf 53328528793625) (lf 53328528793625)) (node (lf 126457260597382) (lf 9445777875628221857800) (lf 126457260597382) (lf 126457260597382)) (lf 132506789404873) (lf 3547567))) (node (node (node (lf 4764852231) (lf 1245208) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 1130485979774369812) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178579145) (lf 1062950674377408544) (lf 132505178579145) (lf 132505178579145)) (lf 16175145169)) (node (node (lf 1204243) (lf 131954818023496) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1130534360702631992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 7305793459875714990136) (lf 1827019) (lf 1827019)) (lf 141304358953151)) (node (node (lf 31338296188937) (lf 112160655638556) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362592303) (lf 7305586267904576503816) (lf 4362592303) (lf 4362592303)) (lf 1876069) (lf 3440925)) (node (node (lf 125906229502117) (lf 7822284278442500816950) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 9076861010750892507148) (lf 110514274869385) (lf 110514274869385)) (lf 68727060930605) (lf 3457359))) (node (node (node (lf 9740205143286557491204) (lf 139648446742556) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11289920813158069854226) (lf 1130517865746268182) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12544308438262509879316) (lf 1062963868517138464) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 13724904574675183108148)) (node (node (lf 99516339626131) (lf 139654083887216) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 1130534361642156102) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 8707755023276515573828) (lf 8389369933) (lf 8389369933)) (lf 70926889525313)) (node (node (lf 1269899) (lf 6715425577628246376478) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 6789149491433807593480) (lf 12819226783) (lf 12819226783)) (lf 15906676933) (lf 3162407)) (node (node (lf 1368201) (lf 123158724870216) (lf 1368201) (lf 1368201)) (node (lf 630859) (lf 9445669792535699652622) (lf 630859) (lf 630859)) (lf 9298240007368016167084) (lf 3309923)))) (node (node (node (node (lf 1089541) (lf 3277175) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 1130493675550572552) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 9076861015148939018260) (lf 130306155323589) (lf 130306155323589)) (lf 9372026984762366017710)) (node (node (lf 9887652997285959254020) (lf 138550008840236) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702322573461) (lf 135248185573408) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023575) (lf 7674737337554715590692) (lf 2023575) (lf 2023575)) (lf 140204310323383)) (node (node (lf 10256524826167014998022) (lf 6715425574329711493144) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466539) (lf 1108015258624950299) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 9076734941847163109446) (lf 17114603743) (lf 17114603743)) (lf 3195139)) (node (node (lf 86441664369572064459407374) (lf 105564659515436) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840344261) (lf 8560181037701221892104) (lf 125907840344261) (lf 125907840344261)) (lf 16040911047) (lf 3277113))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 882790748511567884) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879407054862) (lf 8707800033984021921814) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16175194349)) (node (node (lf 25840603750411) (lf 112162400469046) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772698647) (lf 1062940781927301158) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 9002893904764476096550) (lf 761931) (lf 761931)) (lf 141304224653533)) (node (node (lf 12282224791) (lf 94568469331996) (lf 12282224791) (lf 12282224791)) (node (lf 12953559221) (lf 5534689829625983565832) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942032) (lf 9445840965605423759440) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244301)) (node (node (lf 53330676293661) (lf 9372026949020989390894) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 9445795890026731372552) (lf 40136939708425) (lf 40136939708425)) (lf 16175145161) (lf 3162439))) (node (node (node (lf 9597689991) (lf 94568469331996) (lf 9597689991) (lf 9597689991)) (node (lf 12953444525) (lf 1130512368053829652) (lf 12953444525) (lf 12953444525)) (node (lf 123159329734856) (lf 891820483057057824) (lf 123159329734856) (lf 123159329734856)) (lf 7986913395)) (node (node (lf 12013707411) (lf 131955086458956) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 1130512371275055172) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 7674737348549831868472) (lf 2056403) (lf 2056403)) (lf 9445881521099734106302)) (node (node (lf 10268893321) (lf 9298113862040845713436) (lf 10268893321) (lf 10268893321)) (node (lf 4228309023) (lf 747672307484590088) (lf 4228309023) (lf 4228309023)) (lf 7047258149) (lf 3359007)) (node (node (lf 1324114369164197927) (lf 116560447045686) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 15638012103) (lf 936826793187606542) (lf 15638012103) (lf 15638012103)) (lf 110016382146554406048989228) (lf 3359067))) (node (node (node (lf 1188989885655097348) (lf 100066161770526) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12282388627) (lf 1130534358420930582) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1062977062656868384) (lf 117112149942421) (lf 117112149942421)) (lf 139104664461525)) (node (node (lf 117108525703317) (lf 5829873772398985314328) (lf 117108525703317) (lf 117108525703317)) (node (lf 499763) (lf 1130531063778312272) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 8707800059272789360708) (lf 15101305037) (lf 15101305037)) (lf 141304359002337)) (node (node (lf 85835946946058649289785356) (lf 105563719991326) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 70922862534689) (lf 9002758780282980319240) (lf 70922862534689) (lf 70922862534689)) (lf 15369543845) (lf 3326247)) (node (node (lf 1908901) (lf 138552156323916) (lf 1908901) (lf 1908901)) (node (lf 1679437) (lf 6789077440436839301140) (lf 1679437) (lf 1679437)) (lf 9298240007367613317292) (lf 3260777)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059428) (lf 1130512367248523272) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886822541) (lf 1107967979624333334) (lf 130305886822541) (lf 130305886822541)) (lf 1974385)) (node (node (lf 112710479093899) (lf 131953073193006) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025301) (lf 1130494776941264932) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843413) (lf 8781587017975575740452) (lf 1843413) (lf 1843413)) (lf 1024123)) (node (node (lf 10268893331) (lf 100065759117336) (lf 10268893331) (lf 10268893331)) (node (lf 2056347) (lf 1153051257381847148) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 9076861042636729712710) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 999886538786652302) (lf 116559775957036) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 954875284611965060) (lf 9445624753240890982408) (lf 954875284611965060) (lf 954875284611965060)) (lf 9076870068535266164902) (lf 3506491))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 1062934733606715404) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583965261) (lf 9445831926520331796502) (lf 7583965261) (lf 7583965261)) (lf 17248952559)) (node (node (lf 96217938911371) (lf 138550679928886) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 1130538757541249062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 8707800042780114944038) (lf 680011) (lf 680011)) (lf 9445872513899808129212)) (node (node (lf 13745439023113) (lf 9371729701549977747484) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 7305577260705321746440) (lf 12685058221) (lf 12685058221)) (node (lf 1594336947366314084) (lf 9076870070726705397868) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3326229)) (node (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 936825693675978764) (lf 57729796874309) (lf 57729796874309)) (lf 15906726091) (lf 3342663))) (node (node (node (lf 10134610055) (lf 105563585773596) (lf 10134610055) (lf 10134610055)) (node (lf 16174817455) (lf 1130534358286712852) (lf 16174817455) (lf 16174817455)) (node (lf 1080987069898653896) (lf 1107993268392067104) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16443662515)) (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331224) (lf 1130533261996294212) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9224371956932425629850) (lf 8707800052675719594040) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2105473)) (node (node (lf 12416393353) (lf 138548935098396) (lf 12416393353) (lf 12416393353)) (node (lf 8523341855) (lf 936823494652723208) (lf 8523341855) (lf 8523341855)) (lf 7852564549) (lf 3490079)) (node (node (lf 12282355879) (lf 109964048269376) (lf 12282355879) (lf 12282355879)) (node (lf 114912455598217) (lf 8707610878401625505806) (lf 114912455598217) (lf 114912455598217)) (lf 139104396091621) (lf 3375457))) (node (node (node (lf 13490135177) (lf 116558836432926) (lf 13490135177) (lf 13490135177)) (node (lf 31339638579237) (lf 137999715434528) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295802005) (lf 1153051255569743904) (lf 14295802005) (lf 14295802005)) (lf 1135041812513980628)) (node (node (lf 117110136283269) (lf 85772107743256) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 1130538760359821392) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 9445669822222513602628) (lf 16980353237) (lf 16980353237)) (lf 141304358772929)) (node (node (lf 103914386137229) (lf 9371900839435329765406) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601568) (lf 7674674271766769500168) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7047274567) (lf 3408175)) (node (node (lf 1044936279761125512) (lf 138552693194836) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 51132727140365) (lf 1062930883167911956) (lf 51132727140365) (lf 51132727140365)) (lf 7584210991) (lf 3244397))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 138554572243056) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 7674674278363839266836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192090799)) (node (node (lf 13624254603) (lf 95669054717996) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 114359611818016) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728711) (lf 1153056753127964704) (lf 1728711) (lf 1728711)) (lf 2023543)) (node (node (lf 7822230220957683957892) (lf 86871619387416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548459) (lf 1130537662458789992) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 9445795923012080205892) (lf 794719) (lf 794719)) (lf 1157564759124345024)) (node (node (lf 990895282651873420) (lf 6641611587432091074604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 7674728314962298044424) (lf 1613893) (lf 1613893)) (lf 7986798631) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 11611185293) (lf 1130534357481406472) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898083468) (lf 9002758787979561713686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 70926084186217)) (node (node (lf 112711552966797) (lf 105565196386356) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 1130538757407031332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1646745) (lf 9076861023945032040484) (lf 1646745) (lf 1646745)) (lf 2056427)) (node (node (lf 10268893319) (lf 123155503644696) (lf 10268893319) (lf 10268893319)) (node (lf 8389140541) (lf 1130538762775740532) (lf 8389140541) (lf 8389140541)) (node (lf 12987084341976450695200) (lf 9445777915210640457808) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178761)) (node (node (lf 35736342749213) (lf 98967723868206) (lf 35736342749213) (lf 35736342749213)) (node (lf 1468229558448218118) (lf 9076734907762302648328) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 1621353597059760200) (lf 3473729))) (node (node (node (lf 4764803079) (lf 112160387203096) (lf 4764803079) (lf 4764803079)) (node (lf 16040583343) (lf 1130517865209397262) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 1107976775717404704) (lf 62127843418185) (lf 62127843418185)) (lf 16175177937)) (node (node (lf 95668115988618) (lf 138551351017536) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653869361651925142) (lf 1130531062167699512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 8707908129171172032550) (lf 2056413) (lf 2056413)) (lf 115457138711704186634616894)) (node (node (lf 18143619751945) (lf 9298023790048298139676) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091037) (lf 6124994647185017716744) (lf 16980091037) (lf 16980091037)) (lf 1990887) (lf 3424537)) (node (node (lf 12148121765) (lf 112162266251316) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614661) (lf 8707800028486463782924) (lf 114912455614661) (lf 114912455614661)) (lf 1941613) (lf 3457357))) (node (node (node (lf 13356032135) (lf 131951865233436) (lf 13356032135) (lf 13356032135)) (node (lf 131954281660588) (lf 1130504671606538262) (lf 131954281660588) (lf 131954281660588)) (node (lf 1744981) (lf 1107994367903711264) (lf 1744981) (lf 1744981)) (lf 68727329415253)) (node (node (lf 83418980840614172431630340) (lf 1835104) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526455) (lf 1130531063107223622) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 9076861034940148318264) (lf 6510321693) (lf 6510321693)) (lf 70927023743041)) (node (node (lf 1286299) (lf 95668115193886) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 7674584199774221926408) (lf 12819292335) (lf 12819292335)) (lf 15638241477) (lf 3260709)) (node (node (lf 1035927981531652230) (lf 131954281152576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638012041) (lf 8707800029585975410702) (lf 15638012041) (lf 15638012041)) (lf 130307497500845) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3162487) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 1130484879457419272) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8707754996888236507156) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485231)) (node (node (lf 1155085) (lf 112161729380396) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 138005084799008) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826967) (lf 7674674287159932289060) (lf 1826967) (lf 1826967)) (lf 17114783987)) (node (node (lf 30238650343447) (lf 7527055291976643887128) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 1130534364192292972) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 8707800060372300988486) (lf 778271) (lf 778271)) (lf 1157563658807279808)) (node (node (lf 86440483642843358226989070) (lf 98967589650476) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 11953940561512800755716) (lf 9002893888271801679880) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15638257863) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 738675560435449868) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747471) (lf 7674728322658879438870) (lf 7449747471) (lf 7449747471)) (lf 13577380161132323242064)) (node (node (lf 918828892453707914) (lf 138550545711156) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1499191) (lf 1130512369261789222) (lf 1499191) (lf 1499191)) (node (lf 15101141145) (lf 9445561719338782097446) (lf 15101141145) (lf 15101141145)) (lf 114852675792889672121417788)) (node (node (lf 12282159251) (lf 7084261378811794538524) (lf 12282159251) (lf 12282159251)) (node (lf 4094009373) (lf 9445363544462503018504) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 9076870055333542608976) (lf 15101321425) (lf 15101321425)) (lf 3293449)) (node (node (lf 53330676293663) (lf 9298077843139431333934) (lf 53330676293663) (lf 53330676293663)) (node (lf 1646665) (lf 8781713103371979554824) (lf 1646665) (lf 1646665)) (lf 15638257865) (lf 3195205))) (node (node (node (lf 2617434119) (lf 138548666662936) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 1130493676355878932) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353741) (lf 1071957873766367264) (lf 132506252353741) (lf 132506252353741)) (lf 17248952529)) (node (node (lf 1543675923) (lf 1638472) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1130537659237564472) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 7674728341350577111096) (lf 2056415) (lf 2056415)) (lf 141304358887647)) (node (node (lf 10330428900450345598996) (lf 9298077833243826683932) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362592287) (lf 7674521149379438624776) (lf 4362592287) (lf 4362592287)) (lf 7315726437) (lf 3473693)) (node (node (lf 1026919682631049348) (lf 105565330604086) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14027399367) (lf 9445795892225754628108) (lf 14027399367) (lf 14027399367)) (lf 62129722466349) (lf 3539279))) (node (node (node (lf 1188989884648439812) (lf 94568603549726) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282405043) (lf 1130531059885998102) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509764628) (lf 1098992666072973344) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 139104664576213)) (node (node (lf 117108525670547) (lf 2064508) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526425) (lf 1130537660177088582) (lf 12953526425) (lf 12953526425)) (node (lf 6241755165) (lf 9002902928456405270596) (lf 6241755165) (lf 6241755165)) (lf 70926889394241)) (node (node (lf 1286173) (lf 98966650126366) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 7305658325498614562824) (lf 17114325167) (lf 17114325167)) (lf 15906676901) (lf 3211559)) (node (node (lf 1908903) (lf 138551887888456) (lf 1908903) (lf 1908903)) (node (lf 15772262603) (lf 8707908115977032499214) (lf 15772262603) (lf 15772262603)) (lf 8855504637150434525356) (lf 3342691)))) (node (node (node (node (lf 872488965) (lf 3342711) (lf 872488965) (lf 872488965)) (node (lf 59927477723173) (lf 1130494775062216712) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724033677) (lf 9445795896623801139220) (lf 114912724033677) (lf 114912724033677)) (lf 1080995317913796782)) (node (node (lf 9887797112474035109892) (lf 139649520484396) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103916265447589) (lf 138005219033120) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577618071) (lf 9445624768634053771300) (lf 16577618071) (lf 16577618071)) (lf 17114783927)) (node (node (lf 10256632912558071889926) (lf 7379508360984463310872) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1466523) (lf 1108015261108060268) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 9445669823322025230406) (lf 15101321375) (lf 15101321375)) (lf 3219847)) (node (node (lf 105014031999119) (lf 9298023798844391161900) (lf 105014031999119) (lf 105014031999119)) (node (lf 112713432342661) (lf 8707754990291166740488) (lf 112713432342661) (lf 112713432342661)) (lf 16040911015) (lf 3309881))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 34637770711055) (lf 1130512367516958732) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 9076734915458884042774) (lf 1712209) (lf 1712209)) (lf 141303419363561)) (node (node (lf 2080497675) (lf 116560447045686) (lf 2080497675) (lf 2080497675)) (node (lf 65424767508519) (lf 1130533259983028262) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007709) (lf 9445615762534310641702) (lf 1007709) (lf 1007709)) (lf 9445872513900345131228)) (node (node (lf 6715326495144419672198) (lf 9297933718055750565916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559213) (lf 666607513789169672) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 8781713156148537688168) (lf 843877) (lf 843877)) (lf 3162383)) (node (node (lf 53330676293657) (lf 138550143057966) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874311) (lf 9445804897225986129928) (lf 57729796874311) (lf 57729796874311)) (lf 1080992019110461640) (lf 3211591))) (node (node (node (lf 10134560903) (lf 95667980976156) (lf 10134560903) (lf 10134560903)) (node (lf 16174669997) (lf 1130531059751780372) (lf 16174669997) (lf 16174669997)) (node (lf 131955422757064) (lf 936856480001851424) (lf 131955422757064) (lf 131955422757064)) (lf 7986896979)) (node (node (lf 14161191059) (lf 1671244) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 1130517868833275972) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 8560181064089500958776) (lf 1728667) (lf 1728667)) (lf 9445881521099733975230)) (node (node (lf 12416393367) (lf 9371900838335818137628) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 828737101985218568) (lf 8523341879) (lf 8523341879)) (lf 7852630117) (lf 3408159)) (node (node (lf 1324114368627269638) (lf 131953610063926) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13490512009) (lf 1107963581577822222) (lf 13490512009) (lf 13490512009)) (lf 139104396091627) (lf 3391835))) (node (node (node (lf 10268778631) (lf 105563719991326) (lf 10268778631) (lf 10268778631)) (node (lf 16308953267) (lf 1130537656955863062) (lf 16308953267) (lf 16308953267)) (node (lf 14832804037) (lf 1108013059601661984) (lf 14832804037) (lf 14832804037)) (lf 139104664461493)) (node (node (lf 99516339626117) (lf 6420169582758764707864) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 1062963871671484496) (lf 499755) (lf 499755)) (node (lf 16980386013) (lf 8781587035567761784900) (lf 16980386013) (lf 16980386013)) (lf 141304359002305)) (node (node (lf 85837127537679366701088780) (lf 112160789856286) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 9445480638052814864392) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1892455) (lf 3375405)) (node (node (lf 1515657) (lf 139651667968076) (lf 1515657) (lf 1515657)) (node (lf 44535388921869) (lf 7674521155976508391444) (lf 44535388921869) (lf 44535388921869)) (lf 1957999) (lf 3309929)))) (node (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 1130517864806744072) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854109071898132676) (lf 1153003976569126934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856946281)) (node (node (lf 112711552835723) (lf 1425454) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996881045) (lf 1130504672546062372) (lf 103915996881045) (lf 103915996881045)) (node (lf 1745097) (lf 9002947946860493013028) (lf 1745097) (lf 1745097)) (lf 1040507)) (node (node (lf 87421443301511) (lf 105563317338136) (lf 87421443301511) (lf 87421443301511)) (node (lf 9224227824150015983770) (lf 1153059509154873452) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 9445795924111591833670) (lf 1843297) (lf 1843297)) (lf 3416479)) (node (node (lf 999903581552459926) (lf 9298113870836938735660) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026932878649892996) (lf 8560226073697495678984) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1908841) (lf 3522875))) (node (node (node (lf 1105927) (lf 95667712540696) (lf 1105927) (lf 1105927)) (node (lf 11745452175) (lf 1130533258238197772) (lf 11745452175) (lf 11745452175)) (node (lf 6510223433) (lf 936838887815544864) (lf 6510223433) (lf 6510223433)) (lf 16175194321)) (node (node (lf 96217938911367) (lf 139650191573046) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669463) (lf 1153059504457252902) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 8781587019075087368230) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9335178535360133824700)) (node (node (lf 31337759301653) (lf 6715425576528734748700) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 7674512142180183867400) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 9076897092324469669996) (lf 1892581) (lf 1892581)) (lf 3162391)) (node (node (lf 1315079681447600132) (lf 9297978767246163886132) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 44535120437257) (lf 1062926485121400844) (lf 44535120437257) (lf 44535120437257)) (lf 15906726059) (lf 3375433))) (node (node (node (lf 11208351879) (lf 109961632350236) (lf 11208351879) (lf 11208351879)) (node (lf 1581229) (lf 1130537656821645332) (lf 1581229) (lf 1581229)) (node (lf 1728595) (lf 1153029265336860704) (lf 1728595) (lf 1728595)) (lf 16577880275)) (node (node (lf 29139004497941) (lf 1736788) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405158271937314840) (lf 1130534361507938372) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810525) (lf 8781587028970692018232) (lf 1810525) (lf 1810525)) (lf 70927023841393)) (node (node (lf 828746454143238280) (lf 139648446742556) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 1044909887320227848) (lf 12953575607) (lf 12953575607)) (lf 7852564517) (lf 3244321)) (node (node (lf 11745419399) (lf 112163071557696) (lf 11745419399) (lf 11745419399)) (node (lf 15638012101) (lf 9002758783581515202574) (lf 15638012101) (lf 15638012101)) (lf 139104396091597) (lf 3408225))) (node (node (node (lf 900803497552822404) (lf 131951999451166) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987412517) (lf 137999849668640) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416725) (lf 1108016358136594464) (lf 16443416725) (lf 16443416725)) (lf 1135041812513980596)) (node (node (lf 6641530511650192507012) (lf 9371648634557661675544) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417835) (lf 1153059507275825232) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 8707908145663846449220) (lf 14832803997) (lf 14832803997)) (lf 141304224686305)) (node (node (lf 121506572181645) (lf 123155906297886) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705568800) (lf 8560117987306438590472) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7047274535) (lf 3457327)) (node (node (lf 3154485291) (lf 139652204838996) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1107966880112705556) (lf 59928820162573) (lf 59928820162573)) (lf 8523735147) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p25071 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163c1ea83ac9d37326474d8c949d2f00ec74b4ea18b12076274fc46708fa0e446484e9b9d363a760f78c8a9d37011c74c8e9100dd3a6600a801d00323004648847d0ace3a5e1ef83a09c43051415a8e2100e53a560a68c3e9d2716241d34e918b123a3e39887a10f7a0e9a746c7bb1cfe075a745c3710a3a067a744c7f70b4d399e73387749d0f0ad414287911cad3a16003857108f60e82741c47d02013a066d387b69cff1f6c3b94e7d8b261b2c71a85490c2939ee116841d0159391e2a785a6891f123c115c48b09b905f6115817d1c8d39e62f685490cf939de14280e69ceb23a42fc88f08ca715ec34582db0ca639ce13d86829b6b019c6da4e71828630fa737c57108f63842736c043022e000c0384e6b828230fa734c2bb1cad399e3d087f90b452f1600d8017178939962c283a69cc7392c02387f71cc301c4165c7db0e5d0b26164830d0595397e0158e369cbb01240c681149cb70adc0ec8e170b511ce640987389cb3075c70f80709caf15fc02781d89cab033c09f82b503b2045c3b88e5390021d02156c06107590aa61568305055139461ed85670b6d1a161a7850b1bf503fe06980fe8d031a142a186808beb004404e8d708be317d42a085f09c9f209c3bdc8090ef539360c180d31ae1392e2be85a69c9315d40e7447588ea1372723c083015139162b8867e83430c2418185170341390e1b382c29ad308f434f8d689c831e843fc4e3f804208640e14e3d81a6041271dc083018938e604180c09c6f020c05648198d461a8438446618cc209e23cfc3010f5a1e7a3c7c8190f1d38d62c986cb0d3538ce1f984dc830f059c0c340ab82da059c055480b903a202a061c083018538c6365870c9c5f021c1f94e2d856e0762715c5970c2d38a61cf800907e5389e02983a69c4b09bc18f4e2382820aec0358e2183b2387e30c87269c3b051c41c46cf8d9e032270dc06f0ec71d8c70cc81d0e51385e30c87f09c2b0f0c1db8a1c9c272b3c1408a5e8fa720643e948058d3a2012708c3e100620e8232fc54b0d4a197c26e4821869a0de238fc8210e3e1f7c2934e0f90361ed2706c05700fd2fd60a38141029a2fd2705c83b034e2112704c58b0b6d196e352865a9c0f154c1de838e8cb7196c26e4e058502155401281c48f230b6c3b6881b0f21380e33c86ba9c03034c0804dff833e0dc41b680c89bfb0fb42718404816314741b886d8815f02bc00480b09adb0da46b64dfb9bde149a6fcc6a30a321a5c36b4df782ca0d5408781909beb05941ac80b90325372e1a68dca8cdf19d4337854a9be70cc42e886ae9be314a46f7c37d1bdb1f843f187a8833f05a40cf46bd8d460d9428a86fd0dae164c19d84f70d7a37ae2dd81089bd3145435186fd1bcf0d9436c4de58a021af2084c6a10d761af432c856b0a95040e081800b0211378e01d839c8e2f001438b87149bc317041f94ddf810e10340564ddd8a521b246edcd570fb91d1e40c87469bb30dbc36d4dd78ace0e6a6eac5550385374e31f80c89ba31a2c29c85a684ef09dc18f4dcf84de0b126e6c03b0209372e193837c8f2736e43c94dc9841a099a6a9c3230dce354a36dc6a30db51e5640087949b8f00f40094dc58c8e11626e1c46109b9370620a8dbf8c8e115a6dec5a71b721fca6ddc575007a0e7a3d8c7db0f6136e640e87629b6f0f443b5c58f07591c7638e876a811b05b40464d6b9b360e423aac08b018503e607c87548e431c843ad47cd9ad61f326dac59b07591d4627c875081f320bc3ee40ef81f203bc00940f589fe03d26d9cda30a5136860b38da09b63166c0f34daf88c2121239ac8130e69367e0b38d9e8f9720bc3e5473b90021cea3fec8130ff936b627b8dab868236a635086bc9b4f20743d74da58e961f7a390c7210f991de641187789b47357c3ef4d9782ce365a6d0c5031b3f0ce40c34d9d8f621f6c3b44d4d8a0635323c4c78910321d326cbc5051b2d1b5635186d49b371ebc40e87f29b3305a40b680c29b2f0d1c0c348038b7617b2317c8030c5d20963c48819104936562c685b69b2714fc34d4d918a8e15243094d8f8a7e15043094d8d8e4620a2416c5930d35200e416882f1005201e39088069b17355c40f4d89859a0c541284d878146061a6a9c69f0bf2354a6c2c6a1068a17a435f4d6f8d3a35ba6c1cd7506f536063d2874b90461d2a3c3c0bf0341072e4118786814b02940e582309aff01941d64d7d8b9a087a6bdc26f1af3080419e831e9aef058c27881789aeb357c3d24d73867e03cc1bf4879817221e26b8c18703060cfc0824d6f89e21ab26b6c1690242067a3f3c5650b6d1eae2b883a08c371d8430cc81b0ed9032630c85450c35031e063800d01911c9639287aa8f071c943c147138e261f9c29e4d699ad21b226b5c809106535a6419877f90121dfa6b3c5cd0c5d35964e882d11389358e06980129ac305a40d048058c5e1abc4028d5f904620826aec7a31ab720bc3aa4d59906a1d763f1875c9aaf20bc4164d558a7a1fc440d87e69aa70d4428686c91aa30df46a7c82d105e1e8a6a6c167014e1d461a181868e471c8c3a843819126024c46b41858886141c29440f582ce03d40c2437f82ce0612179c38105e60dfa6a5c16309ce0c940da81789a930594285834f032114b6221843b13e514ae29684b30a55351e16a834b06fd35162e2831b09b9) (q (ReplayFast.packedGroup 6 0x66e0b4819a8d7f1a8435f4d6f866635ba650c36b1bf102c635180b0992b019c6d84c8f8a023612397c417073d06ee0b88868800706ec64a800300a61cba645c13503ba031a610c11b002506ee24981ba87ab15fc3a181d88377323c1ea81bb00b230840288c8b1929323e1ea81bb00b2000c645c59b07ae0eb20ddc1bb1842322c64782b5009e000c24882c91175327e15a891c993b016c648c59507591fe62be87f897b715b475e476d86ce35ea001c003037707dc1ea40038376323c00183af1d9e0f5464781390eda2f6a001c72f191e06ec64a80031d9d1cbe3978c8a97b739c4610477584f604121f3c7a10ee906ee0dd83e68edb00b470641bb87aa056442640038376000c2be85a70fe2206c3b68c9b17b630820ddc3d5000615342a981ba9803385c2d243e787aa0f9c0ae884c978b02e44834b6781160312329c5091bb90f9e6478c01000632541ea83e7076632447378c9f0ca60554610872f1d0e322a329cc01191e0f540018c95076632447378c9f050a0aa448c43e7800632542be83d50ca630840aa83e71922205e2a987f99c961ed63f8879790361ed41d347459c5a1d0e70b85a68e830024062472f83da0f521f3c3d51cde0f841f346539802323c64a83d50ca607b4645465380060f5464d8e870eea327c3d08e6f0ff232442a98e4a8beb140c2fa43d596ce000c5e283bb192a0f54021849318410f565b38003178a0f0464883bb192a0ebc1ea865308fa00ec1d08571193e12442498ca1184215ec74c86550d16205440087711cae39da329cb6700062f141dd8c9509262d9c60083d500062f141dd8c95075e3084067813d0922328474c81170e8220043b88e571b6a322a1eacb6700062f141e08c91077632541d783d508fa00ec1d0853f193a2d9c0018bc5078232441ea847d075e00ec1d08571193e14fc1dd8c95191e124465082b91d221cba1eacbc516ce000c1dd8c950926323c5b38c01029600645e28003078232441dd8c951842033c2488ca10af60ae41ea81170e8a1d0c3d087db102e1e5c3458655193e15c432947d190461f426e8cd8106ed12061218e3a88eb120423a4bc596ce000c5e28491092632846108e55191e3a646e887a10e621d147354e99857639da735ce6b1cd9395615c81451ba21e8472a4dd18af6374274bc23903ad3a562a885a6993715fc7624bc596ce000c64a857d008e0e9c3dd87b50fb6206c3fb87271c9615442a98c9f192211ec5e28037193539de0f58c8a978b2f140374c9b800615f47258e470a9a3b0c64d4dd18ff2205c6e84e558e621d147364e418e6239042d24c99875e0eb2001cc9903f2000a239c47309b932766bf8c208e5f38c46454063809e3952001c72f1932163c03183af000630fe02d83ac80073a6c6458b67008a1cbc64c8e7700ca308400185671922007464e8ca10b0e388c61f4c9d89221cba001cc8f16ce1cbc73b80651842051474d8c8b056a011464c858f00c60ebc2db863b193a160c0ec876d0ee2206c40087270e82045c001806a9d2301142c38ed09cef1cbc03183af0ed63262718c06707591fee0a582850f211ee640e87fa8f230adc3c88e2c8e5f1ee4397473790361cda3dcc1f919311cbe64c872f03f62d9a397cc9500c632641da8c910e5e1cfe2b3873e8e5f323c600814b192a3a6c6458e31184232646478e9900a601ac029872f0fb61dcc3dc4e319932323c74c80531daa0514651c76d10361c9c035480d9c5a19543ba866d0f4220325edc0530f711ebe37c87998a2a14d239fc47d1d2d1cf6417879906011c563a088010e590f5615c847b07aa327c39e86550f42205c34543d588ce11f423d8c01193e033c73b406399320f5403181f900ca016c0338b67007e322c6478c211c42161c2488ca085bf163c75741bb9d723844648406399320f540fc81fb192a2d9c74e806280db09ec16f4063991e00fc036806319163a6474a8e9080db3a64647803f184206ec0368c8a8377051476b406d991e30840a28e99007e001c007805f17b630fc0c6806d0e521cc43958715103a1e8440987af0f7a1d7c39f8e65086204046508c9d02de06e40dd837306ea147c651863b1c6118c62b185bb0c6217ba39fceb91d3d1c5660080cf00be2f6c01f872710361cfc394881d0e2a045405b80049d3b325401f8e9d00c6322c5b381391d323a4674880709d3b3a7464a4ed98aba11a623483909daf01c470f8ed49d3b308409c8b67191e00fc74c80710e5e1f6c3b98e9d1dab0ad47504ed382b200b403f4ed19c5a195475bc68b1d6e1dd21f3cc01191e327c1548285122d0f5664c83d507ce2d9a767cc01029230fa3dcce2d092a328239cc7390f713b3627f81829d97150430b43e787ce233a764c81b0e7d3b1e29b8ec5856a0762761c41d07453af601b8ebc9d7311f423f8eb919210a6623f8682847f08fc18f428f85320a3c18f4ec1819e045a75fc233018939fe15d8e651d4239fc3dd4ebd883a0e7a20dc41b081e1372757c5671d5d3aee044820a9d73157464f4eb78f42205a3f4c81d0fd214f275ac5fd1411203e40d880e9d671b0c4784eb1808a38b62c38e2c80eb16ec2f7407380e6000403a4eaf879616da756c01d07213aae2dd86169d5318c42c586169d3707bc64c43d599320f5474d4ea78e961d5a752c209063d386670c87ae9d47161c15d81d887ab) (ReplayFast.packedGroup 6 0x34721f7c3ef0b893bde13782c69deb34745f8858f05591e4e3c982da9de701f45d980450e7707bc66440e78e76039a778c58303ad328e0fc8ce71dde34f40f78cc90b0601f45d9804503ea329c0fc8ce71946075c7628233047230ec7788bf0994701f45d9801b19453bc602e8e3a9b9337240df4eef80fa2ecc776c14d18f53bae2c180451dd308e40378ee79c3e075a772c14718f53b8e1e882ac88d311a469f4ee187960e7a76fc07d17663b760a08c7a8b4316841c74edb80aa020c70b4ed7804e0a040e24ec5809e3b12767c02907663b3c0e24ed58ff21fca768c11d01b53b3e6dc87f31c953b1e3fb85aa8e3b1ecc38e81c49d87154c6824e5d9cba31ea75ec4171a553a3674683a68c6f162c31b407d80fa3b0a459c42b1a391d9e68e842b1a5501f60fb8ce700fa22cc60a81fb03e634e4653857f1c0a15546de407d80fa2fc402588b3182a07dc67387671a0a009c0f98ca70ac20a040e287610c3207ec69c8c9b076630ec48dc4931a391d9e3b381f3194d1d9e4598c15075e07dc6738e6f1a7e0a1403e8bf1009600942af81c50ec2186476787671936015c61d48b39166347402d83d71da522ce0ac802d03da33244598ed303ee015c0fd81f319ce0b2461d8d39194e1f8c2aa876f1b72246c1db83b31a56341471f847d1a7e0e741418417038a00845e6491b856a246c0a18c7a91670f94695807d08562fc23fccdb9038901f602a81fb03da07dc69c8cc919ce3b1c3fc8d051da201f41d98d1d1da60f7660a849300c630ea03eced10ff234140f98ca703f634e41ee8bcd004215540fb8ce703da22cc75e807d005a34ac30e8c151c0a1da43d8838f07ea115a768c7f91a0a0ebc03d88b28ff307cc65381fb1a7215540f68cc91da20ebc1e687f89da307dc67381fb1a7201540f68cc90ecf00c4768473b8e761d9a767c1fb1a713b1e2bf8ec383da3322459c1fb1a720f745e681ed199215fc4598d2b1c06369c3f98ec69cd711fc08248b383da07dc0f98ca70aaa3324673805511660f4c3fccd1d00a61fe2459c5550afe01fc4598c151b7a3812459c1511876013c15a8e6a80fb00842aa8cc90afe339c23c8e091a561fcc3f88da71b720e3c1c88e05038607142338c15012609ec0168ec30022041403e815118760b244594ec3805a015470b8d1d07a601fc00980e910bd0f76015808307ba34ac76181ed03ee07cc6648ca70afe3b3c68283bd1cbd3b3e67380551d9e0ebc768c07f027205540ac8e6f187630547438d3e9d9f15542bf8ce700aa16943f987f10fea36e470b87951c0a347460a83cd1c7e01fc69f813902a20a0c16d82b518753b360798e71867e140c1bf43dd810601547668d3d0af200ac1ee807f03da33240fb8ce702aa056461d80631829397e01485550b4a1fcc6d38db9071e070c1fa820d1cbd0f760418055075e0f4c1ee8d1d1a0a39c470b8481199139c62a98e709d9b09240624ec783e6329c2aa85a69d8701543128d3d1d7f092471d4ebd805e00b40158ca7182a2f3470187b30e3a38140fb8ce68eeb00a41c881c508ce1dd275cc3af07920f3c6828d2b0c4a3822213c57f03ad108621084c5084d385e2c480530c323afc0eb41e7849e165c0f344799c2e380a239c47908e5044e067813f02253abe233827b02053a8611285bf01093a7e104854a9b37120c1d14085810a082a2d0cd9b0b41381e1fc8e069d3b13dc35b4e9b8ada17aa74cc74b1a953a460278c9a9cff0dc473cc51d1ac139de2a985a69ce31fc47254e6b8aa60f52701c0231c05398e23e83a09cb7159c1cf4901831a240272cc33906fd395613880da8c6f18dc2db48b3856a22ca2d5c5ab0a6e16a2726c517033938fe24187aa9c4714740d143f187e20232002ce53000936261b38d8887f70fec1c74e179b3638226b5ce090aa6009c6b54e098aa61692701c3fb1c0d37f6331854a9bf3363c7044df38a2e35826c3c4f9030535f602b815500fd02d605a87169ae3139c2934d458086388a417c57f1cb5208e0228e58903b0eec731481b82ce3932342c1af0d0920560b38d708e8b15fc3a24813808a1e42404c6a71a8920061988d7c8ff70adc74847ef808a1fea3f6c04f1d8d1fae0298e7e8fc7014c76a47e18d3a37ca3edc6a11c051af635e8de88fb310ec6fe417982c605e20c7c165031d064e0b281928f5b140c6c3417b82c605ea0bac16302e905de0b18176832b05940ca419182ca06423c3c36d0f0d1b1e34f86c68d8b1a7c36246ad8d3a1ab2357c69d0d5d1b2634f86c88ea71eb43a947c98fc61f823d0c7e30f911cc63d087308e371f6c38d47bb8fb61eea3e3c8090f8d1e1641187848e33208c38c47c390461f0a3cdc82f0f351e36417878c84db200413647d7900220523afc8130ebd1cce40e87328e23206c388453d8fde14f23eac7ed0a791e763f5853c897f1f6425f479b8faa12fa3c2c7d7097d0c063ce83008e331e6c180426d8f0a09b2002c71900091c4638880048e371c6c0024df58d6215ac73c4de782ce3b326f2c0531d4137762ad8e3e9b631a846f24d858a1e37d26bdc6a31bcd1d460b3875081b705ac06d46638d4a198a369c6a30da51b5e35186d68db31a8c36c4d49835e35220c0c1670301060e0b381828313059c0c445c58d4e171235dc6a10d751ae635086b88d6f1a8435b419d82d206720d1c1690345))) (q (ReplayFast.packedGroup 6 0x403582cb0fee246c30e863b1a7215fc1e185a49237397467385a9199201f45d98c1500322fc4020814b00d61c9c30c87291b723c5c69c8f190466074c15a8c3b0856246a78cc26703ea08340e18ca69e2f01f45d98c15003216a46648e5d19ce2fc4020814b00d60b2c3fb857f0786169a72ecc1503f234e42d48cc90afe01f45d9801917e2010472e806f1e2b0b2c3fb85a70aaa07c46534ec38aea3b0a72ec07d1766006402083bb1a3a124c61d80cf027a01ac3938ec91cb93c4e1dc83b51a56341431c8e508eeb15843ba4f118a36358232ec65d04f122ce2db83cb116511a62348ed7194d11a62a685750ae611a46824f0f806e0e72731c3c91cc53c3600c8f0b82962072763c0171d8d3c162ba803d07453c060438de09d8f01bc1658ec69dfb15f41dd801b1c631554714420b8b86082a2d4c5a903de34e22d4c0010b2e2fc403e8bb30b523bf41d783bb1c62347277ec07d176601040f48ca71d73006c0374d3d803a01c22d4c5a903d2329a2d4c0010b2e15540cb8d1d00ce326416587f70b5218742d545a98002091403e8bb30b2e155400d87291b72071413d81eb19ce10c469f8e05182a000414cc6170a92150414c419785961fdc03e8bb30776392a0bec5490a821a0a000c1970b5230ec03e8bb31e0a01f45d98001179a05f478041979a7a05f40cb8d391d72329c2aa8efc9e1308fc76ec017008201ba75cc1971a723ae4682855302fa3b7469e8579047d3ae669e81971a723ae43128d2b1dba0b2c3fb817d0af215d401e83d9074211ec74a8d3e9d733b7416587f702fa34f40cb8d390af238242d28f091a0a15342a88d2b007a34fc214847b1a3a3ae41d04edd8b5230ec03e8bb31dba3c16023891a9dbb05f403e8bb300022f34311c01700dd16a60be807d176600045e6801700863b740be8d3d032e34e42bc82cb0fee188c69586250b51188e16587f71e0a329c784861d0c453c260be8d3d032e34e42bc85a51c1215342a88d051a7e0f64783c47b1d8700f41d0462385961fdc3948da702fa34f40cb8d390af23b0c2998d410c46382446683d91a093b0e0cb8d3908b63c1c1ec8ec29e0f05f403e8bb300022f3400b8f089e0b01f45d9804302fa00045e680171a7a065c69c85790aaa39046958f050b4a18743118d411e0e1ca46d385331e13116422d83f507b20e3c6824f0782fa01f45d98001179a010c00b8edd9dba01c2782c0431e03005c77cc7f71dcb0b2c0374e41802e15e43128e299c8201ba0bec1971a7238a461d8ee5194e15540be4ee580fa2ecc1d781971a720f0c69583bb1a3a0f046828b1b162e36ec744c4090826039a714c1971a7201f45d983bb123505f60008bcd00fa2ecc00b804302fa328e76e806a82fb01f45d981971a720f0468283bb1a3a0f0c69583af00022f3400b8b1b162e1ca43938db90c3207140be8ca301ce10241d6853f0a8a38a2651c41308ee0e6c6f18571182a0a1c69f417d832e34e469e806700c233241118bf081cf123424384dc8003065c69c807d176600041d783c307760f046958d1d1a0a00dc20b8ca31b760e742a68571194e119c23e84931a7e006c60a8c3b050e04f406780cd81ce0712000c1971a72033465385551a7a15e40be8001047f0b2c744417d9df2347403e8bb3008604562498c3a8003000403e806f17650336000807d176603345f8804100de03347808bf0819b05f460a803500023be468e807d1766020c0308013019a030c0c5823f1dca01c43938ec9025a045461d4ee580fa2ecc021812d187508fe03e8ee5176505f677c8d1d1e0a2fc401a80610106004c06a8b1b162e030c062836d02fa08fa782c07d17660104000806f1e0301f45d98041032e34e469e87270c3207a466482238472109a000cef91a3a01f45d9801d1a0a006c6538575194634ac00081971a7234f42178bf101060184062823304461fc430c84271e01088e03e8bb30032305400e8d050036329c77c8d1d0aea328c6958d3d085e2fc404180611b8e035406280c306da065c69c8625002a15e458d8b170b4a154469f848305421a040e7834504460c7a651c3c719453c0e09e80709df334f403e8bb3008e065c69c85791df20e9a780c24319913bfe23e8de29dfb15e42d34ef99df234ac03e8bb3008e1ef4398806f00fa2ecc00d801d194e341477dc57507b2328a77cc4291a793bd60f88eef19cd3ba62b383db1945388601d8e3e994700dc397443185063bea1eec07d176601bc0358145029630ec60a84930e7e34741da8d04832f34f403e8bb31de6328c5e6801703ea07e40f78ca719ce33242c18197075e0f745f8823903ae1dcc165806b0862051468e8c3b0e8301943b543dd80fa2ecc3a08d1d1dc634ac1df8d050e7e0f723a0c3af00fa2ecc00b8ef3076a34142b3873f182a0a040a5806b0e521c9c6dc8619038a075c762855f046630ec69f805d08f61d041d041979a7a07bc66481f919ce01f45d98ca3179a005c7798ef51a561934774819717e106662b0838e832f34f42c1807d176601bc7108727187618640eb82330bfa180c06388ed0332065c36d4ee38b1e3b8a774c583002e3ba277acd3d03de33240fa8ca700fa2ecc6518bcd002e3be477584291de93bee2af81c49df30ebc03e8bb319462f3400b8ef31a7a01bc3948da707f63be468243fb8ac20fea77cc3cb0852) (q (ReplayFast.packedGroup 6 0x79c157824900fa2ecc64580c71ca630ec0c58043028a046210acd3900fa2ecc00d8dd5041e08542aa81c5000201b405985f7162a2c6402282dd1dca1dca16ec57f008a109c0ec826b06a606e216ccebf179906e638c877d047904de16587f71c95044e28a86d681ff018464840d18afe169a036c11300fa2ecc5f8804101a2341400e806f05961fdc07f806d1cee34e2036c1f900d903fe03685a9199215fc0fc8d3880db044c03e8bb317e201040688d05003a01bc39386190e5236e42d48cc9000203fc03682af03b2074c29b857f05b901b60dc82d900da04dc6b0851b026d0f461198dd280db01b40a982d885bb08cc69c863b1e310b66673811300fa2ecc5f8804101a2341400e806f0e4e3b242d48cc918760ad416c8ce70b52332461d82b500fa2ecc0a281b917e231ec0cd89008373339c03e8bb30b5233240dc8c7b029a0b741e88c9f18750f4616e81b917e2000409b836d06e2124c68e842b1ba634aa16ec07d1766044c5f8804101a2341400e806f0e4e18642d48cc900020abc1b3836b03b215fc69c863b019106e6673811300fa2ecc5f8804101a2341400e806f0e4e3b242d48cc9037230ec15a82d998f604e40c681188373054c03640ff99ce044c03e8bb317e201040688d05003a01bc395875f00da0dcc63d814d05b20d7c1b180ff02de06e40c68c3b02a604de03680d3022601f45d98bf100820344682801d00de1c9c70785a9199204dc0328e931a3903fe03e8bb3029a0dcc0898bf100820344682801d00de1cb43ca806d0b52332407f815318760ad416e42d980fa2ecc6738c7b029a0dcc0898bf100820344682801d00de1cac3af82d901fe05bc0dc8259017220fa16cc06d02a631ec67385a919922fc461d82c903360ad40c6887481ff044c03e8bb317e201040688d05003a01bc3948db91b4e01b407f8039194e15841c88eaf038903fe089807d17662fc402080d11a0a0074037872d0f2a1ca46dc8da700da16a466480ff04f60b6461d80d31c021dd42338ca707220a842ae8d3e85b3051415a82d881ff044c03e8bb317e201040688d05003a01bc39386190e52369c03685a91992040c07f846718761fb41c84237925224ac36f892c822701f45d980d11a0a0f0469c83b51a3a124c61d85a919922fc402081130e4e3b2463d8141031a046415a823583f2339a089c0d11a0a01f45d983b51a3a124c61d801d17e2010465140d180da16a4664807d17662fc40208b15163203445e6873f08fa34e40898ca7003605cc03783af07863af46f141738aaa006c2bf80410e521c9c6dc86191baa071421381d904d60ca411a82370e7a1ddc10f411380da00ec23e80d1179a2fc42ba8f051cc6105c3b340d181a234e4036803b022638fc69f85510b5233242bf807d17662fc404080170082000423e83a1073a14fc2a0857507ea329c0b987290ede01bc0eb83c3046634ac31f861682e701f45d980170e6636e404b8431038a05bc673827b02b6040a089c5a9199201f45d980d11a7215fc5f883af1dba1c9c30c804103b20b2c3fb81730226339a0b9c5a9199215fc036803b056a30ec2d380d30a9a15542a88ca71a7e0a8424181cf1e0a353408341138b52332403e8bb317e2034469c857f1e2a3b72068c73f00d902563d1837c80db305403e8bb31cba339c0a585a900322fc4020809501a20f44695806b0e52369c0898d3903fa01b46828e0302e62f32089c07d17660064020814b00d60b2c3fb80990e5236e4000858b03ea329c14081c50a9a15844598d04816b1c9c76486190e520ad406781d3016a044a036c07d1766305400c8e5d19ce2fc4020814b00d61cb43ca87291b72034404a83731c0a01b465343d1982a3c5c068809506e601f45d98e5d19ce052c2d48cc900322fc4020806b0e5a0b2c3ca87f707a2329c0368d0503ea34e42bf83c11ced01b601e806d1c910f463948db900fa2ecc00c8001050238140e28d390ac2162c7288d0482e71ca46dc8da700fa2ecc00c81730a9a15a423483c11a7105ce01a872d0f2a0dcc03e8bb3029601b40e740d184be025660a807d17663974673814b0b52332400c8bf10082246c29b83d11a5601ac3948727059636e430c87f703ae07641198235046e0ac404c8267041a02541ee8ca68133000403e8bb30c3a18ec69c83c30b55025603e8bb3182a006472e8ce717e201040a5806b0e521ccc58a8b19041a089c5e680810132025438b83f707fa05cc068879f085a12fa1e8c91b0a6e305403e8bb31cba339c0a585a9199200645f880411e2e0f4403888230e5208cc3998db904ce08341ee8ca703ea089c69c8bcd0aa60204682809907ea0f646dd43dd850206fa1e8cc151e2e246c03e8bb31cba339c00c8bf11e0e34e41ee87290e4e07d46dc8619194e0f4414082331b913c1e1d7854d0aa615542a88d05194e3c1c69f491b982a01f45d98e5d19ce052c00c8bf1008201ac2d48cc9123634e42bf8c1500fa2ecc72e8ce7029600645f880410e4e0b2c30c87f7193630ec78d881d1a393c6e000859500ca32642d3491b923634ac60a8f1700fa2ecc72e8ce700322fc41ee87290e4e36e430c8f1904660f421eec07d176601041ee43d18b52332403e8bb317e201040eb81d30b120ad468e8c3b07a21d0278bc63f0001246e60a807d17663974673814b0b52332400c8bf10082) (ReplayFast.packedGroup 6 0x15b47a14f4787b210547a2c47b07353bf60238efc9e87105403a4f41808e0e9a79fc2a1020d3ce62b68f389e7b15ec2d34f3b8ada0f6479cc415073d3cde0b5816d002517ce2a285f29e6b187c2d14f338ec601aa036c06d1bb93cc61e78c909e5f010c09e806a9e5b142c76f4ec1808604f47604f2b869e0dea794c881034a21a23edc4fd06821f6a793c09302f53c6621d84e3012605ec1ee8f189e4b1a9c791c5c109b93c8627385a89e3f365c0198d409e3b06d40db8838826704b409980129e370a8472e4f1989c62fc278bc5dd0bae152a78ac6710cee152a789c3690a3604d40cf4f078a8e14fc341412186d204840cd4ef58a36048c0ce4ef38a36048c0cf4eef9b4a14a2776c5711c420e84772c0a303113b7e0c98d0d81f2149a679c85d035221da5cfc36306e21c32319ccf3173e0ed468640758c6601d275fc3bf077a2eb275eccfd17220f0c6804eaf868e1aea749c48909b930ee2828c3a9a8314146a04e73864631ea72ec573039d35b62828d6c9ca3146436b4ca7867e329a3f0c4e30efa1f8271fc6f91ba718346e44d038d2e340a5e6c5cf087a2f326e4c36f0db1367e27c8d729adb03cc6a04d6389ee145437a85349a830d1c1bf4d3f868e365c20c8db0993713dc64d4d3988ca036a695c33505d60e1268ec1ff0b9e024c10f4d0583fe02e411e4bef987206345f74d0382520b1a673c35d0a221b22664c3650dee0e12653c0f30301328e224862e993f02e4216c23d085a10d264dc7031b51326627686ae99170cd41c247998dfa1e623c0c23d0eba1e0263dc1ff043d30ee1a38da8984713b43f04c15868e03d25f8c3ed080d2f3637383510bf2143431747d583c6390a38dc71b0fa92f161a886c68f9b14343e6432d865a19a43564bb38a1e0d743e64b6f838e0a8a58dc5fb0d912c6613782a6962b1334211491b8ada0e82480cd750d5d100e1f684028abb0cb42ae86ac916713e41bf48258b2604223f6cd570d911f362fc86c8832b143c05c8194866f0cdc37b87a19b2e14141168da88f3f071c152479787da10d23c9c5fb0c5d0ace2a182b28f0717846d4477d90521f24291462f8c5e1b223bbca29028229da3b3c72108691d7e28b8d6c8e7735640c947338a1a0fb42a4472d9b52171c20346cf8cb61a0a2dac6030d9116a606f81788abb209414545498d921f3421a44bf81f60dfa23ac7a1106910b63c187ce87bb1f1c3a74391904e1f1c20342b38a9217aa13ec10b0d0e0b1a11ac4f91b3d06e627c8186832f065c0dc805300a22d1a0dcc19716de013c5a64197808601140238c2282332f1441f409988620a0c3c9407d8aca159c681406d8ec601ca000c00100da02640cb80ff1a3a01f42c4873a80fb01f461d8115800201b40cb80ff1a3a02640f781f90232332467387270c321f8a03ec07d07220f74000806d032e03fc68e8115013202cc2fb8b151632017408c87290e4e36e430c81c3038a0ca40f781f91d7e33246738bcd1bca075c13e820f056606e203ec07d182a0e440cb85610abe34147108d3e823310b41ee809903f20464673407d813201f411a44698c2e15042db407d885a0e441ee8001032e045404c807d17660a040a580710e5236e40e2854d0b1618ec2db442d800201b40cb80ff1a3a02642c5807d1e262eca1c8c39101310fde02e8d62832f02641ef819687bb026403e8bb300360e460fa8ca6842b16240eb4197813216d42d983af0002162c036807d1766341400e824903f207d46738ca70ac2185c2a481190e52369c6dc8391086207142338e731a7d046608a807d17663bbc03841159de6026603e8bb30132329c08a804507ed045604c8ca7032e347469c80010b2a01b40308c9900fa2ecc10a8c1500320464393861903e207a46738cc91936045208cc07d02322eca10ac1971a3a00042ca806d00c2326404c8ca700fa2ecc2168bcd002e0854165811980e204641ee42159a7208546828553032e3474000859500da018464c8099194e1fdc2d3857f07ed085603e8bb3032e34742168bcd002e085404c8ca7007234e4000859500da018464c80ff16362c5c1e38d2b00de1c9c16586190fee16ac30e862b1a8209240f881e90c2e1b3c6738cc90b82326c23a8c3b1e0a38042818422885b000403680611d7d0ff606a8278842b065c68e800100da129c07f41979a7201f45d9857d0776065c00a801d0032005c6828c15179a0ff469c807d17660eec3fb82cb042a01ca1fec099194e15d469c8e951a7e0a8411381ce87ef07a466441979a7215f403e8bb3077602646538e8f032d0f760f88ce6842b026477a8ca6832f01f45d98ef500e1026669c806d016600042fb807d17662c5458c801b0132347402383bb032e017c6648299042a01c214cc55500361ca43938db90c3237540e28427065207fc16e421580da017476f8c3a832f01f45d98d39013234741dd857d008e0a645e681971992085416cc7970ec1065e03e8bb3077607ac67381971dda01ca0cbc555032d0a660368ebf00010266036800100c20b64000859500da018464c807d1766006c04c8769059601cc08c8ce703d633240f3c04500dd046603e8bb3028a045204cc00100da092469c859500c232642aa807d1766006c0e2827b042a33240f58ce708620a0469f8c1502321fd414c80010c7e0264695411983d6339c036800100c2)))) (q (q (ReplayFast.packedGroup 6 0x15841d781368183019403d83cf15ed00be032807b15ee032c0558adb00ca01ec57b83e31602154c1d7857d047e0194060802f1446011c00a83af00dd030603d8af700ca03041f18b008183019403d8af7018203361f28a228183019403d8af70182032e1e78ae8818315f40558adb0aa601941d780c11e1215f4525804701562b6c00e8065075e032c393806e8197011c0b486191b32031c02f823303ae2ad2060c0cb147902ae03d8af707b2019204bc4831e7d019603d8af7012e001c0608adb119e0194525806100aa01745748a2314e20eec5808ee90ace1cfc7428a3d0742296458881f5002e119c067813d154602062af8287019901960b98ab5119e030456d8097007e01ec57b808114e2015c0328a2315d20eec5808ee90ace1cfc51e801703ea07e408a408181822b6c04b800700f62bdc04080ab1446006c00b8aa3147a15d439740ab812e02040608adb000e01ec57b80ab147a01dc00f8242810305cc55a80c115b6025c01f807b15ee02ac51e8081151a063418d807714460c5c393811104722c3431f84a508b50c6e03d8af701822b6c0558a3d02ce05a4429817114b2025c0038e82862f030456d8097007e001c0358f2f0272090e7418a5882e7233c04b806700b22ba451183bb03de2c02060c8cf012e001c03d8af70182288c1e083b5003a2c04574858f0486019455a8a7103ea2a8c32681f90fce2b245888145056a02620b6c5871a89030604b805b15d20ecc0fd8b00812f0c240b3831701822c040b98a3d012e2b6c79b88cf0782288c016802f03ee29645518a8d15920a8c0b8828110b1025e0b5816d002605cc51e816d02d6371c5518021006200ec5118a5906360fd46cc8a4b01020104546814702e201ac04b87350e55107e3b18e04863700ec52c831b02e60c240b6816b1b8e08c45518a3d02ce0c5c20f857116220aac14388591112024c454441f82da05ac6e38aa3007629640b98a3d00f62bdc1848167062e3d1458882ab050e2a340b8885883cf15c47a2417381822c0403d8af701562b6c79b802b144605861e088ce815700dc20b80aa818301ec57b8db703f62ba451180c100f62bdc0fd8a231b6e2ba40238169147a07bc55a85891b32292c0b088790e2105860b081fb14450586029816b02da28bc1da8adb0e7e07e46e38567022b2a8c52c8309062e2b24151814b00d61ca43938db90c3210c47168b11162e196423d868281833ba456d80a9876a233a03dc0c114962c74054807b147a00dc08a805b1e6d045603d8a3d015200dc0608a4b03ce2a8c50681611446006c020841f04862ad423c806f1dd605cc5868115160111e623c8ac9015201ec51e8037083e090c55a8a230182292c02081e71546006c1e18737160229c42b38e63028a296405a806a88f3288c26b83c308f1135e054807b147a00dc20f8243156a288c0608a4b0082079c551801b141a0584037817308f307e4580441f81822c74525424382d605b40338012815310dc26484db083e2b6c0608a4b03ce2a8c03d8a3d015202ac106802b14460efc02085610052386c0e140c183ce2a8c03d8a3d086e136c264816d02d202a410684d700c211e40608adb083e08cc1248243005215840558b0d156a00ac2c18a23008a3d2c0e144d782d2135c31dc249018d135e5748429161911e603d8a3d006e05ac0b68061002502a626d8167099205b405780a9006e107a0f3c07b147a00d4065c16702da089c054407b80f6292c0f384d701962ad20f3c1e708f2288c21b84db0992023c21183af077e36ec56d44d783ce135c0fa8b0089af11e45118017008a01bc3938e0f0e52369c0f3807b149605ac0b6857f1c062b6c6e38061074e2ba20f3c4791446005c03d8a0d02c22a8c0f38b010786155426b8ab5008a390414c806e89af01ec52580cb8486032a0f3caa303ce2b6c38b856708f2288c21b84db0992023c21184d1062e135c1d783b90c76375c57488090b1e124423d8dfc8e2f0f7c46741e788f2288c00b83bf07f61ecc0f7873103ce2ad223cc07b1eba292a083c5830c4a01f61de847880f705ac0b6807d144610bc2158b0d15d2165402d83ad00f6004a03ec7171c3e2b2403e801702d6059c31d81e903de3b745518b010e5215546d38db9038a0fec2188e0504f62b6c5888a590076120c0834e1f83d601f258ec42b15d11c5e2178b0c80fb10bc586863b1dba387c03e463b87720f0c1df8ae916022b6c08ac63b05bd01f60408041156a10bc5868ee714e2005c76e87290e4e369c6dc811108562ba408a8e5716021c5c06781f914b22b2403e81f5154501f621b84db0992023c21183fb08622b6c03e803b1dc104561198017086e136c264808f08460abc15a82bb159204540fc8b011c062b6c7b18aa31c6218743158e7d16393d8e1e48dba8e6f0ee439b4ee788561cde2498ae88e233b9c76e41118e6e18640e980bb02221c42718c3c30afe38c27b0c51103253d7e2a785a4819705b40b4805f01953d7602a8d989eb7239c7acc8f10dd223127abc4f106661aba7aacd5d06f53d4e05c88529ea30f0c2aa8e409e9f1dec3d34f4d80ce166c1e483ac9d0705ac0b38e829d53069c4344a358b763aa2517c16b02da28bc6e38a34922f052c14089169e8b0f647a24a35802e007451a4f4b8c36075a517c01b002e28ba78dc0391e353d2604988869e87) (q (ReplayFast.packedGroup 6 0xc9c168832d1aea2082645c2e919153a1e28d8e869f6309ac3c44faf86420a2a7d6c0a303053eae19386ae8cbf166432f4f478eb21e3c13582d31e8d3ea61f28ed29f4f0b4c1454a4b8012004408247199a823c7c0824225863e08946cb46c786ce07741ae851114961b1c162427f86be0b9c1c2421d8ef21c6413f821c85ff0d1417f4e6585ae39942d4478986561e242754fa58022003c0624fa385a60af2752c35d1d49386e1a88e1a9f03116c639455d8cd213a4071855c9b1b13ac6c6832c8f1303943c44f2f849238c2767c36b1e5d36262c7854a98f70da47c04ac998f63b3c564424d83ba3622044c24d011113ae19584eb01ca05e27d0c34b06f53e7e1ab87cc9f3b1d2c0bc4f9b8aca19fa3c4c78905153e6606a831e84170d0410583849f2f3a9c404471786a21f32155c7170555387e3078e1e9f2b0c8c10f4f93800e0402006c00d000e02b27c8c51106ba06427bbc3410cf213f435f4f6186ba3d827a2ce7f049202c2752c37b1aba3d121f8c207013a0fc270dce1b0d911cee673835d0a221cea720c56f0bd904c63538ea4825704c4095801293cb39044f24dc389f6370a502c0070189082e7bb8b0c811302241054a03940a280a412c505187620942dd80b09f1f171c35c4db18a0236c42ec88249db3140c19f8ed8940b281437189e49f1b0c8c1be427d8a220d746ad8d5704f93e2e1518573054d3dee0ff8f7a9f1314042ef86be843707fc10d4f8786ca1bec6954f8587f206627c1c35b0bf608f27c0c51b026a068a7bfc5990d353df634b8ef69ef717f434a4f798e4620d27afc58b1ebd3dde14e8d409b0336041bd4f7588ba31ca7b7c4eb1edd152628685489ee714146cb822d0d7d3dc627583251edf03840bc482590ca20940584f6d86c60e127b5c5970c291b1e343810b0d8d3da6266809b011935de1998d769dcf0d742888ee719cd3d9e1d98b929ecb067c02e8d609ec70cf407b80a103013d7e2c686da9ebb00ac03f4f4b8b1a1a6a149c293063d1e061b787809e8f043c15e4e2389fe388a7a2c5111bed3cfe1a582d506f539067208a029e7b09c406982a29e730c9c3564f2f8d2e1b6a793c819153528063738a009e430bdc1bb4bd588b62f523c0c6110c1e1e0278cc5c7043d3c262ef8db08b6b14342da4eed82ae067a70dce1b106d1b1e3638ee79ab2064213ec6c704fa0642772ca870ed93b8630680b0984336342404b1589822c52102c6a7040a0c7a08fc11f184139e61b880b31cf105ae0b582711af11eb605f87ac9db303dc7724ed7837a0a8a767c77b0e9d3b2e6b080831cc13b2633e82a69d5f03b407b80129d3f36041be4e878266067a741c53f1d95075630c81d49cfb0c5418382a48f5b02f4009466384e6198a3c3c27100251e066bc82730a951a566c283590f011a4634a8690897f140c19f84bf0f5a0dfc3c385f501da004a73dce9f063d39ce0c3837f006638da732cd8105e536ce6d982aa9cc73d546fb4e61833e358472bc05d0189392601b83a28833140c6398419030d390e22c8c72851b0a3418f4e418dda2802718c51d06e21b6a711c0fb0311387e308854a8d231a442a54a8d89fe2a326c1c34b1b05386e392837a9c17183c1f74dfd8e4a0df26e3c77b1ce536ee19f84be9933172c64c4db3862a08c2333c6670fd1182e19f837e8c0f181c305854a816b013c05a479386b61e4a329c69f0ca52bde3728af69b3b15fc7af4d9b865e3c626ccc5611d9d17d600485f4945f15c45174b1b86b62c6a397c5511e79157e2af872e9a070dac6814d4983663c826a2c0191e5d1e861a287a08b530cac2d4479f867a1e7a111c04504450fee01083fa999300dc73d4c9b827e3a1a404c32f15911b1e28886c689030ccc404405f80be12020ccc029033108560298214865b13a41964c018676332225fc4ff097d2ece01d8e6280a301447324b1d86c637ca3d6c1670f591e1e0b48786962f0ce407a41cf8ade073a06ac29501a91ece2b887b296230cec64d4b0d8a0a3aba580c03d1c912bde5d98ddb03092ba61b18ef295b7138c2248528959313bc7934ab589de37447934aa3830e3c7c0564a8d86fe061c04180ee94e320ac3928dca8d8f0d743634a5989d203841998178949707747214a3d86460dda517c39b0a063bb2511c6fb1af528360878d4891f31bc422181b70a5521e62938ddb0d8d219628e83710dad2026278817a85ff17a46d842b18a1e1b5c36983490bee1d9c0c9423b86e2388a117c2ff06960ddc158823a839f00d411781ce8cbb006c2aa881c81ab035432e4427808a109a3bacda71b721dd23d9c03b1b351cde2ca86128e6b14cc3824731834a06b4432472f850e0712395c56d1e8d1c7613d86808e2f07c415347119802075a1eac2b507a9135e2b084d689b7158401484da89af00a426b44db9db20a1c38e41c3805215840e144d7871e36740e14483862e052c730876888f306d40d788f4863706a447c43178ac23b5a121c2431082038442c424381ca038c41c41738ec23b2408b41378aa60e3a08ac3c71e7103361e380cc82231bac6d986ae819b10546dd40cb87061c1a055c6350155030601d8e828157165c1228eaa80f7382c41c40658b26185a017c07b15ee019406680c115d2011c0558adb005e2a8c0148065075e01bc0178aa300ca01ec57b83e31602030457480ab15b6) (ReplayFast.packedGroup 6 0x10c15c814505b634f413d8b01155901460cb87eb06320c4c1618a6104c209940288a6515720ae431e89db157d014653080510af60114758882f0c320f0c1e087f10b461534508827b1026051453a863f14d9284635386a514222c042a5859515bd29860288a7714d6153c5398a61156d29ae2bd85a30fe218645358eb1204e2ae2535ca6b008a1d12535ca650572275a028c57b0c3a29dc5358ab714ca2ae42a790270b4e1fc470780512039409e1dd901d8e6e2aba535c61d14ee15ec0228e2d0c321fc45308a7514e6391c1dd873714d529de35386a114ed29860228e2d0ee60b2c0a28073028a01147168773059634f41d78a110e6e2b7c7618ea908f6297464d8b208e6f1a9c351873694231a1c26784d509351fae0fa81f31442285c508857f14c240747368a270b2a287481787eaa03b39a430c87f1009e15fc0f9882f0b460ebc2a98551143628a480cc47b1d8539b635386a10c3a187c5128a7784523902530ce690c321fc42bf81f30d4e1a94351901b1436154c2d1861d0a9615bc512861f0c26289a0cbc1f506320c4c16181f30d4a1a8c0cb8a611efe28aa530c6a50d4629847bf8abc94c3011453b8599161229e474881450ee60b2c69e8ae100e60ebc761847d08f6298269ec3c11a7929de02286a70d4a406c2a5854d14ee39b424883d514f129de53b8e6d89222c2253bc3c109222b820cbc1f506320c4c16181f3032e406c53b9027202e40647368e8f87760f0456a4e6d83e640bc50e4a778d4a1a8c53b869b145529de7478e6d14ed3a3e35286a30d3629e2736c2b5028a39b43f18e9115cd39b63b887731ca60b2c7364a778d4a1a8c80e419783e6065c0fa857714ee2acc50b8a65155e0eec7478145077601ca53bc1f3032e07d481882b5142229dc5374a4d829611f45264a7794d60eec29f85770d4a1a841d387b70f76369c3fb8e9514ee19f423d846714d2154c75650318aee07d40f981d90ee21dcc72982cb0f7640c45738a6b143a018c0a28a551cda0ebc1e0902d15a940c60f983a7075e40bc1dd8a6f202e018c761847d14ad40be1d781f3144228441d980631436283c816c47d1d853cd62a78f34a0572b8c1da8a2c93b71a8435189cf13b21b8c4ed5029856e0aec5335027942e2abc1da8aaca04b2aac5338ac30fd62b42811c2b514f13d2e35286a31e95408623f867c94c3298464d8b269d5315d45d9497f9d522312493c92712fd407e80f83b7077a2b5280fcae507662b5a80ec69b1579406e35386a50aea152a80cc57d0afe2aba80bcae715b20ed45104ffd86763ff280ad01511d6174446a50158b9e173446c50138aa60ecc725501186720602388c57f0e21194e2fd8652a01f0d3c2858df09ef702e47bd41118662173408847818d461e02806c51706c6067a6f2c33d1af2081430b47ff855e37921c9c3930ffd402e30d87e2a013015403f4e278b12389a803cd4b036a3a7a7e3cfc717891ec6466844511a90e4e3d883929197112c4655005800634cc1418ce49f27003c7c95003866a3f8c1c2417782ee3694292500186761ae2743c3631d0d3ffe0878355052d3ff638186ba9b670cf40e38db29aef35dc75381909ff70c9c2e689011f193fe627388689fef177c37986b69feb0cec3808f0887df17641f74ff381721d9a7f8c6f719412046408868a9ee70d147b94a018dd228022fac1670be93db619c8f6c9c17082470545b586b616d22afc0250abd35261958d488fdb006c001411189ca0442356c5090fda149a138c3310d5903ae07582709fdf15c41d142a788f60a9a7f6c5090a1622127f5cd0d0a513fa62cd854a854314146a082a11fc9392620e8e489f973f2c1ce4fe78a1237c27f2c3410d7d3f1e7e388348fdb1fb43ee4fe3861a0c0c1524fe19bda0bca7efc0d702013f7628286be9fb70d443294e23867e388a398c51f0e613f66757837e82f70c940bd427188ca09c2469c4e309c2234a551c5051b2e020c5514fd78ace0e827eac4e509c2278a7e9c325064624d24a5c4e709c613844a54fcb807a3f2a398c731107606cc42947318e6206a441c4fd1910a06b44284ab5865e2ad2768c3411e2a1afa43cc50910f121ee4378853101221ea138c2711da117ce29f85f292ab06d4498494f89ca139c271894e925f139427384e112a9240e4ef89951012251223cc74b10110c6e23c831b08f2240c0d9892e88f306dc23c431b835a0c6a7e7c56d073539262b68e48926f0c941918327126d343607c8190852f142c6868190851b0a5c1464f1d9e3a21740d988449f9b12540cf4fcb867a00dc01d8db299e733cc0da81af10a53f2627284e313e91e1e3c3831e9f8f1f242944fc59aea0bca7e1c50b069e3f0629480f903253efe7aa81929f7b160c03149f189ca138c27089f09f173e2c0d681b710ed3e2e41d81af10893b7e285834f1dbd3b2615386591f163b22752c323064e2252564c1ab1d49256604985cf1591249e4ac81a5124d3eee27e866f0d75362e6c586ae824b04940f182c89f7314140844f4786aa3d1a7dbc5730cfd120e00e848285cf0b9c174827881b3036418f4825868e2092160c0a101e2060206cc2c101b10afe43283391eda0dc428e819f057e39fc05881670d46036418f825f011128160048a049f6b146436c4dc98a32372206cc0d90cc1048605981209f5b140c0788fac9f67))) (q (q (ReplayFast.packedGroup 6 0x14cc685470b86a20dea344cc211ead19f61e086148cdb06b40d488fa8a8b14fc2a285ee80df01041e1806e8ccf15542d2465f8662173427286ae8047156401146498a2a116a313c4f71ff9187e2178a4881971a84351864f0195018e02287108047008c03146158fe2383c2be8f408c27011c00c814b00e1175632785d48be7007403745d58d421a8c39a45998a661a8435186490e0915de7478a1d0766286a2bac731124d15be70a8a1f07762b9229ecae715b20ec457a449980ce3cc220ec5b90c3e17521e8c655057614f41f381da863b1a9c35185950c7e184a16dc043028a34f2155c01d1c0d072635386a51fd1071e3dc86670ba500f60f481f10079065e35286a31efd01461e08ad6807b014424a803d03ea2acc0cb831306320b141538b08819b35944ee40738d4e1a946c4403d80a207cc01e8073142e033450d4035806a089c71b40cd83e603342498a1c819b404c1d980530afe1ed2039c03d032e03342be80470776205c1dd857d00e6071c2d5407387761fdc1658a83029a01ca066c03d00a203342498ad4838f391c30e8a7715b903360288197019a0f042a981c905961fdc06881c6839301440cb80cd038e011469e814d09262a120e3caaf09322af2066c3c10aa615ec2d387f10c323ac42498aae807b03340e383bb0aea065c02886a50d420724155803d0a722aea01ed01b0b262af42bb8575007a136426386a30aa23a5432a87f310160b6c1d18ec307b22ac42158a430492017471d80c90c6a108a16dc46708fa19b41428a50855715d455c82ab157615442148ab107b23bec7618a3108fa005c7858a508393014424a80cd038e0eec02383a5203615dc2cf81970b3a072416d8b270f6a3a5216dc57505571a94350853883930eec02386a30e8a20bc2a785510c3a29dc0648b1304a62c0478d827b14b6052c40941c7819a15d40f9819700a21a943508a170a72014c80d81f3145215440e38ec308ce11f45078285092a203451541c780a60ebc1ec8745143e28ac2148593144d025e01e8096819b406c2ba81f3032e1a9c26c831d099e0c4c2638319019a285c50e865f0b2a0b145158a27056e39b40f9830b06323aa41e48a0f1d8611ec51482ab050a2c0413089ba819b406c0cb86a1019a07240e38aaf15d601141148a770be6191c20e8ae5146e0f0c76341c78392071c0cb42a7856e22ea0e3c4cf0aea131c35384d9063a197c18583191d520f24761847b05562c041148ab7038e00020e4c0510926153c0cb80cd203615dc0288aaf0392125457841c99cce3ac2066d01b0c3a29dc0668aaf15d601142a7861f15da164c5788745075e3b0c23e847b14aa1fbc57740cda03615d435384d9063a133c263865f0b2a0334591861f0001033680d8595019a2c3c55c854f008a1d141d78ec31d5211ec52e87ef164103361c3861f0c4a033457c83c71d863aa423d81c794b61fbc589419780a2065c2498ac2832f065c0fa8ac6832f065c560901b0aee07cc50c8aab008a01441dd81c703922b142d587f10fee186416581d7085608cc522805d1c76188c51941c987761a9c35081c91b3a2b2c11486471c8107261dd8598838f15dc351861d14ee2b2c30f8629159a2b1472387f10c320f440eb4197955607cc50c8197158616241da81f5158e071c56681c9076a16242cc41c78aa607cc50c83b50b1200740228e290d421a8c30e8a771596189c3148ad3158a14cc38582590191065e35386a5032e2b1c2b48d88832f2aac02881f31432126456885870782065c2ca8acd038e0726704861d0c3e29dc56541c7878200740228ef8832f154c2c381f31432007402286a70d4a1a8c2a5856f0ae607245658acf0cfa19543f987f10fd2369c30c85b91c0e075c5668ac5046618fc30a405183e61a9418986a306320b0c0fa805114322aac563857f054e2b4416d81c71582065c3448f7f1585065e35286a31c12187453b882d032e2b2a344c57f0b3301143da41c783e628640fa8ac705b615fc02286a709b20c7426784c70aea197c56187b52036164c56684cf098e1a9c26c831d0aea197c561803d03e628640fa8ac705b61a943508689159e16640e38fb68d1315fc2a884290b4a2b1430f8f3b15951666580830b0d420c6478d847b1d910b6e1e083bb15822b0c2cc901a854f07cc0288a191556011453381f5158e0c2c18c8e690ee6186416587f105b61a241d783c107762b045618ea916020a9c76146898e5e2b3c78d8a5300323c0a33ec6a50d420f043978fb7159d0b6e0fa8051158e2aac5338e690c321fc42bf81f3143209841148acb05b60eec56187371e6a2b3216dc54f1556299c73486190fe21a1c2bf90250b4a1cdc0cbc61f1599018e200838e80a307d40cb87eb00a22acc53785871d6205143b982cb102609ec03182db1cba1fec58340638072018c52b453988f619f216dc1f5156601141138539147501460cb831906260b0c02882db14ee1a245328ab70572187c4eb468985b629dc2bd87eb008a3ac43b9861905961fc479a8a73028a204c13d86891a7a2b72344ca771602089c51f8539802e01aa16dc57b0fd6187413082db0b56168c1d783c307820eec29c854f019a0adc75887710fae1a24361879515ae193c57147959d862c0413d8813028a2932066cab1155a2abc0668ab685b71fc43fa87f70c321e541658eb114ca) (ReplayFast.packedGroup 6 0x38643114155819605541e281ed007a2a845638ab31c1a00b40188a5715b20c5c3b08619092a2c24716805309262b9a1e2c03d1542032c563830b06260c6453783c504f60a941518e2115b207b42b0802905862acc02781c50ec2186471687e31612065c57343c582aa00f455080cb158e0f141418281160e295c016807f005a003c73543c582aa032c0f68a6f158e0c4c18c82c315660ad448a8143151505560aa80770baa133c189819f078a191431e83ff160a187c57a43ff96062bd401e8aa109b2131c02a826104b638e451d842307fd0f1606580770baa133c189819f119e164456c8a6f15ea00f45508ac70616131c18c81591cde0a8c52b837f160e009414083c515ce00f455081ed1566402c21843c594de01a456383130d421a8c18c83a509220f1458482c70f7e1f0415c8d571abe25b44e089bb137e24fc67386211ead1646537803d15422b1c185831306320e1c20a849102b22c2416382a314ae0ae414088a48af7011475c4223882e38da065c0770196088a29ec23900961c42111c223119d0ffe1ff8219111d088e0fc81eb007a088c5508ab303ee2a2c18e8a210922006c584816d092629ba028c05107860ef450d405180a2287a111c1eb04462ac41e181f7142d088e03b83830af600f426783130d421a8c2bf853d00062bec2aa87070c3a19142d18af90fe61fc46dc86191bba28e40fb856f143e088c022801b084e291c0ec81c50466018471c82af04f63bb4178453d83f214f424881f7063914f61e1853d03ee28aa29ec3bd078614f429c81f7143514e635286a10ae214e229ec0770d460e0c35087070c8a15ec29e81f7145219542bf8a27144a16e46aa8f348af70e0c31e8b568a7b00f42aa85511549105680f853c863b15bc57a8a2107722b9a0aec1c508ce1c7203bc0770cba2c2a03bc07715e6274451683bb007a2aa42aa8e4b0776011c01e8aa900363be203bc6a70d4a271403b8b0b0b1e166a03bc9c500ee233c18e8aff078628b402d803102b90c764e2803d155215542c88a6314f636e43f987650ffa1244595831d164a15ec20b8415148115ee2bd803d1552155435386a10b463cd430e8e9b163d105601e8aa90aaa0fd420a8b1f043210722c8c03d155215544e284d9098e2ecc23e856d1bc62c7c1fa85911482108c10c8ddd0eca1ff420e831d164916464e2847d1bc62ecc29f88cf082e2bfc1e1859094f700f455480250d4a1a840e2855f04f6391459449c5938a233a4e8c1f700ed271657180770cba2c2c1e081f7145919760fc80768b37159c2a54591987e28b203bcad300ee28b46ed85911616166c6b2803d1b162aa22cdcb2b0b222c2c6ed8077145a2b4c01e8aa90cba2bcc2cd803d03f919762aa801b0776197472589d105a63b522cdc9c50b222c2c6ed8077145a2b4c2cd81c91afe15c453d8ae305720f044e849c58b222c2c6ed8ad3007a2aa403b8a2d06160c6459482a5050627144de83bb057207f45798b8514f516466ed85911e962caa2c8cad31832376c03b803d0d4e1a94185831914e60a944e289bd056e0ae455f8a7b0b2235fc2a58af30ace40aa6edcc211bb62bcc2cd8313063212446bf82c69bb730846ed81ef1615376e01e8aa900ee28b45698d8b8cba053454d4d898776233a6b2c19715e535660a2806a98430c4c18c82c5092a0b0a539c03d0d4a0c2c350831914e5306601e8aa90d4a1a8413d82831f362ca2539c56514e63e6a5fdc2b713792e162cd8d7e80ef01dc0fd8b0b03da2afc5c28ad3007a2aa47698a631c0a1d8430c8e9114f635f40188ae30766124c579407783f62c2c0f68abf170a2b4c01e8aa906160c64007800700ee016c02b8af314f60ecc3f18ae30ede3a146dc82a51c0a298c5f8c47d02092e165c28bf103f62c2a5f8cad3007a2aa42aa857f0b4e1fcc3f88db90c3238147488a6314f62f26016805702a201fa5c2c1ed157d2dbe1df88ce96af1a84351870696932d2460c8b57027a2fea5a4cbf5167204ec5a44b2393ee1ba44ef4b2181e62dba58dc34f052d2c3e2da8d591b092bc6190900e8f8b1f4c3e24aef9d321f7a576c32105ae0dea575c6030d592b96193868495bf1454369470b864a1c2a56bc4c7099e14d256ac36b0db1194e3728652959b142458d465386b6194a565cc4718fe08e45eb4ab98dee35ea55bc32f1edd1c7e38f86ae955f0ed468b47938b9e1e4a53bc3b707862e1253ac6e91fb529ce81082a294d7362c6734a61869e3e3252ec2cf1ded11fe23f8d4094b73afc75e45778aee405a4acc32f12b129562e78d9a94a316240298e8c949b0c941be48cb89ce0c9480747b18f6211244654a4987762e1a522c6ef1e71290e6f6837a88f311e43ef4a37887614a21c2c1b3070903e607c8d84870b14946d28d4881f303e429242e185c20e12519cd8507da02e421d8766872310f41f683909463193422d4a1d868a178435c4783868a1e0a508c34d06ed1a560ff80b90d29283e21e8bf093bb116463649db868e0622493c3711de523ee67e8401179120be1938f3e902f09bc170835f0585204e21d87e0901b0d6c35647fb836e37ea3fac63f01611fbe2e88d9a8fd70d946954177836603840bb47e99bb6148a3dcc3631e211ed61b68ef28f2b13041bf47458b063b1239bc50b06aa3faa0aec15d00fd186e30d84308e6b0f047b3472f99f2)) (q (ReplayFast.packedGroup 6 0x16943f987f11b72186476d8c67079a01fc0fb8c511c0a3b14537406381962f040418cc9000218a42aa80b315222a5400d83c31b3a018c3f987f1046636e430c8dd5038a085c10882dd0852319c0308e3a819702cc5488a9514e62d8c02283c31ea2032a539c05507c200c40fb8c511cde35f47698a719906307464d8bfe94df2ffc0a88c1c94db28d463f431d863a1edc7134a69885231c2533c42f17ad29965e083f717fd1036043840d1bc1298e1a38fdc94af0e7c1d084718826102423884dc822f033c15c813f022d1abe19886ed1f8a1aba529c3251bf50f5602783d4883b153c20e4735877a1cd2527c5791e691c5e3728acc860f1bcc183460d86de183232fc1b11ee11046373871683fb10440fe43d387a6327225fc03d15510ca6375865e843b0ca410e4299808a0a6217acecd097d08be17a822e948f3f3c7e54a45867e3f62521c1af1f8529060d78ede947706c47324a398dc629c2146c03d051928b628c8dd904121902515c5190c821b5a514c519144f0cec1b287cf8dee19fc55c4419868e106461d44358de63c2217bc34d096612d421a842d0f9e0bdc6fe4a219486149a2cdc59b0fb9166637a8598943f0dbc18f4a1b9a9a099a50cc2d104d63eba50bc5071be128562848eee94270c9480349db86a21ba47f349d18a2a1b624e2c367059926fe05c85fd087a2fa2317c5f9087a18ba4ddc6ed1ff525b62fe842c83bb0b8c0ee470b834e1c2a49fc5151c7d1f363e682fb0ab9245e135855c922b13945224901864a36047b848e58a023fda364c5090d9122e637a8b0c916b14144ed48a589ca1b841384819877a1682407c14916690bf6413882b0ef61c947ca82fd06f11fe66a788208f9b0cb46ba8aec8f831c346d444cd84d63e8a183c5d70f821b6426084cd1b520c1c2e247c186060c3c6d484c50b891efe34985a28f230b447d84775887a1e5a306c60d0db51d0e21f8443119907760ee8dce8e3f405444788910b96225238ec44310951c463888b4f1856052c5fb47118e222cfc0a28c068e2304fc09e8b7c8d7f10ec45a46a78876239234dcf55032112f620284bd08d50fbe2cd8748841308241f7468b9aba361233fc4150dad188619c84f9037218841bf465d9ac23d9454646418d261a3c2a54621a01a0fdc58e461f864e24041be45ed8dd22bb22b7c6e90add175628a86fd06ca1b5a2d1c5190da5166e6ad8d848b33145427b86d7082a1b622c8cff31b0915be1a888788ac301040a6806a8a7310c432a8761101e1a2a1fbc08300660fda26ccd610606061a26ac0551da5133e27b8517068e0dfc0dc8f1f1be6067c04183f6882b164c6f58da8863300942d28d6b0fe6038c3fc42c586ba1b7c3e642c389c2149a153c50b1a1a149211fc0371c920e8c2b886be83fb16f471741d9877e3e120e4c0431ab1065e2bf80450aaa006c0cb81d9039201c41698ed501a107262aa823e832f15fc2aa874282ab08b471b40cb808a0a642bd40778c5616aa028c0770196055426c88cf054e17541628493058a0c4c18c82c3032e014429c81c915fa0ef457041c98a720724189831905861a848148415077a2b140fe8a6c882b40a429c831306320b0c3508ac114d207f602781430f2224742c8827b09561a020e4cab1077a2ab2028c2c506260c64161819700a22aac55e8ab114ca0f0c15c8a1700b60722028c2c506260c6416181970b3e07f4028805b039240a48118ad0839300f418c830b054a0c4c16188a51da607220fec03d06320c2c15283130586065c20a84cf205222940e4803b08fa04140078ed303f9133e01e831906160a945688a79099e0ad40a18914882b00f420a81fc899f00f45688aa705062c9a20ac03d06320c2c1528159039222b2162c3190ade167c20a8031099e0c4c26a8d7d0586126c35286a30b221a6c29f849d1c210a9e46784d902aa032c03b803d06160c4c18c85d514fe29f4540856115120f0c1de8a13150639bc24882a5054e0b145fd8a968b231a84351870504ca20622bbc4e50a121c7a26cc07709b205522b0ca85076e2a2226ccdb50baa07b42b788ce884700c41ce43ff903e0fee6ab85b4863b034c0a8802d0ee905761688fa082ab05540fd815c854f2a041418a8e82bb0554065815d007a285450c830b063229cc0f782a51452285c61082831e962fec515415d82aa01dc32580cb0d4e1a840f7859916ae3084539825f1e9605741538acf15762c9c58982b7117222f42e6888a854f308453982a7007a0c6418582a507f60c7456843fb803600f418c830b14e60a9418e8aab158a2a040b68a6709262b0c1e2c3b9119d0c7614188ac854f00f454f8a9d054e2a9a039c56700e5011e2188047050f0534799428585aa2b220e4c03d03922a7c5528285149d07267098283050e294a0aec5630c8217b20aac03d019601dc0aa81fd119e28840ae831d03922b641df85d515e907260e48ac714de0514021803d1542006c2b88b071e6610c20aecb85007a2a84510801b158e1a845738047063a0f1409c80710e52369c6dc8431160e0fec56c856102ba3ab21fdc03d0d4a0c2c35083191c4215c4151867e878b0c7451083fb07890c762ea831c87f700f4185831907fe0fec71082a500762fc21fdc03d15422b1c185831905460fea1ffc03d15422b1c1858f3d01a60fee48b8a56878b15dc467431787f6) (ReplayFast.packedGroup 6 0x342012c01918ba003463b8e270f761fdc809400d80d600340fc8c50801b08440f78c47008a006462e801d004a120c5ff80570e521c9c6d38db91c1e070c218820d00c631c40068ee300d900366418565041a006462e819907ea383c30c81ef188e019c03a800100462f040068db700db389c6334067988e31fc5658ef080c7006462e819907ea07bc6238045003a0c5c0ec8bc1000200cc318815518fe3bac5eb405783de311c022801918ba17cc012c1ef188e006462e801d075e0ed41df8c6718e2163c249864d183a1f9c0a282b50132320a00cc02518ee00640354025804a00641f08b62808307fc18040198032010439f8c768083015c0208c4680af00941ec805700c631c403387270c32109c11982cb0fee1ca46dc80570afe00941d7801b1baa199c106861d0c56321c1c1826680cf00941d780670af63102033c1f100af00941d7801918a2065c620806700ae2f041138b011e36320c2a883d5183a0fdc03684171e0a36ec057406d97ae31c421583c918cd019e2bf8025075e006439382cb0c321fdc7488e95183a320c06987b31e36353404b4057808a0ebc31140418082319c012805718fe07a462083d918e23bf431480ab0001015e0208c67004a0f6453440418792009600c803b1c42320c2a880250082015c5b1806d1882006c2188db90fe601fc48d8001149e31fc0a88e4b18ce019c648415187760f0c633849918e101fe23e801880db40b400c405783da010600c8e21190600942a88c4708fa3b0c620805707aa065c60e8b6302a2010202bc01908fa3b0c6208c47004a3884641805716c60eec00d8c670862124c3b08c1d0c323a4202bcc47003211f4012815900823074748876f1b7201b2020c03b01a6015c020801280db00640ac847d1d86310401d891b0002378c6ee8bc100fe105c0df402598a20094031c1f11881009662880250169010601d8de30bea3802012cc5103ee2d8c022857f0082006401d8a93152e11f46f1891b0002009420b840908262f040738ddd05b2319a020c01915262a5c0fb8b6307760f0c6338c7108fa3a246f1402596c601142bf801b00323884641855118e218a4714401980da319c00c8173183a085c0128c51008231dc5ff806319063c3464d80c516c5018e00c806d18ce0094628804118ee2ffc737847b16c63b0c1dd8613083e310200cc06d18ce018c0128c51008231dc5ff83af07c20f645b18c710032052c3098729059636e43fb8e051d2a01dc62084291906321c63f847b0c7a20742a78001045237d20b9c173042f010463b85550aa2310480c8c8282e70094628804118ee2ffc0368c671e1a2d8c0188d7c80db0094628804118ee2ffc1e4806d188207a47618c4708f6320c64d811589263072036c3c9004a31440208c7717fe01b45b180311cde320c6be8c1d193603160f68c4680db018c0128c51008231dc7a68c4700da065a031c02518a2010463b8bff0afa15fc2bc8c67188e31fc0f4849303da09146208c1d16c632547028043027a033c1578172804b010463b80cb016a2ffc0f88c41042e07dc5b1804500c60024003803717820094641855f0ec21da430c82cb03ae3b7411980c517ad00960318037178207c4620821703ee2d8c022862308f6010463b855517fe009439482cb1b721fdc6ea8ddd022a1694106800118e218743158df5190d018e0f88c41008231dc10b81f716c601145488a9500c62f0416e8c830ae211ec1d083c907b2319c638842908560a6431142dd808231dc2aa82dd17fd018e0f88c41008231dc10b855517fe018c64182dd9b7a157a031c04118ee15c423d83a30742105c1e48c7118ce018c2158bd6842f07c4620806d03eb07dc5b1406d875e010463b81d1008a0eec1e18c6718e201b40048007006e3cc45e081150ec218640eb8233018a2b2a08acbff0abe3774641872b000101b65498a97022a0004036820d04322f0420b8f0f1bbe11dc073406d822a00040208c7717fe00940e88a93152e37543b087650c321ff40eb823303ea31fc565841d00da0fd429f839e83eb18fc2ca86170a82123452b41bf80b631c41db8c66819715fc05ac1eb188d02066da8c4680db0f1c1564041808201ae0fd8b6280832ffc036808118e22f5c00c804103f207bc6288c47019601ac05a8c1d092610ac63340819dd207e45e08c51003e07ec5b180cb03ea07bc6208281188e2f5c0208ee9178201ac39487271b7218640df81c51bba083429b800103ae3d0c565406d80da0204108406d80da08460fa8c4080db01b40f78c4680db08446338ee300da31c2108c56715262a5c0368c710c9a3ba41ed8bc1042200046ee87610c320854119845b018a14bc0048a5684230f6c6e0408183f62d8c00d8567000e017460e83df0e7e3a141d08bff1906119c09e80cf010101b60318c7703f62d8c0fc8c5100da0ebc1dc8c6701fe1cfc2498c7f17fe3ef460e406d80c631dc0fd8b6303f23144065801b008a01c439487271b7218642188c8304222ffc71083cb18ce385c10a808300d908460318c7703f231440fd8b630036011406580710e5236e414081c50a6e156c41180010466190c16f8c67085229b2065c14b0e7e2ffa036c23308522f0463f806d146a0002031c0cb178200dc0418cc9000218a40318b6304220ebc0fb8e6f1afa13545388c508423015401b857f0aaa))))) (q (q (q (ReplayFast.packedGroup 6 0xafc7a28089051e0b7a23bc43b0c0629d2235c4430bf229d2215c4430221109e0638bd8883f09bc17186c6883b1c0c105441588f22b6a209c51906060c2436c8f251455101628c846109fa1a8435b8da90cea0c0c1848a2b1e461b62200c36b1ef90fe62b8839a87c313f433786b687b70cec37b86ba87af118c33143d5834e3612084c6a30db2019c181810909ba16f46d443078c0a0c1a1e9c6970c190f062fe83591a090c761b1851b063a1ee21ddc51b0266068a051c347078228bc1dd88b4813b02740518012879b1b2c20a40f581ea0c0c77943cb8b9a1aba1e4c2d102a1021e0438132878f07fc03f43c18076388448d8a6281f7118427f849f0cf23ddc07d8e2317b612121ddce4914c501c6285807087471bcc61d8b0d0bae19bc1cfc6090f7d0e0e28d87b906c6365c6a0831d87ee067a18cc50710250af6232812d01da39520cdc36d0f5a066a117c22f05790c5e27286ef0a4d0c4627e8a268603147405a40ef81de379a17bc33906c6197211fc3470a0a08fc45a803b0f660e8c2b68a6285cb1ba41bd42df86e21474765901085bb3a2c6cb8d4107ee39fa16dc70305fd0b6620287c508d50aae673842f1ec10a667af85b684eb00dc3d5424989f2059c37c8513117230ec2b585d70c822b7c3048f171e2a196c0fe83f3149622d2116c39b1f9e15c435b422986de1662113c1b11201085e27c83430ea20fdc1bf421184de0b9468141f5887a15220f6c51709f214d20f4c3470b3107663928a6083a30c9c79541cf8b963d5a0e1c3351c4906fe50181bf00331bbc00c41bf9406065e4f486e113d505fe1718b1882e71bb46e541558bc21bcc61d4151864e360c79c412b82560b4c16a89c282572464168891e822b145c095819e820f0c8c1bc40d3869a37c2068c3471545032e2e386dd1875031619189da816b0d9419d85010f9d02b61a18186815706b47ff4097809e3a8a040c6030d2901fe1ad8d6880fb0d0434140778d16372a037c5cd00dd01d622185fd01720bdc52140719bee35746a3406f88861394402406d835637da035c1ff1f05019e18884d10db1018e75e8a5b1a4e0f045d44035965e08645da402b89ca1df4196402586de2742011c4e50dde187a00cc6e911e500360068c770032317401183c116c600ac0128c5100460ebc00c8c5d001a31dc1d98c6700ea0f045b1805b1b6a311c7698bff1c0a1d8430c8ec5022900960068c770032317401183c103e9008e00c8c5d001a31dc2a9802516c600740338c7100c6314401187290596369c6dc880b0fee04dc1558e0300ee0fd40008bc1190e08b432285f10d521ac464184311d2a310429d866b04f6073a011c00d00320094011806707d22d8c01a800d003200940338b6300c6314462e8c7705b6307400e8c7100de2f5c038862302962992031c019004a31745b1801d00d63be4006801900c6317473b8c7680cf00945b1806718ce006403f8c5c80cf0f3c01140438f2a067a01ac0430229009600c8c5d001a31dc2a980250002019c638862907f200d440c8029005500d60068c770afe0312012c023004a07cc620803518fe07b4623800d18ee15fc31a801918ba008c0368c8309b62ffc1eb8c6708560c745eb82490c76032428e8dfe80db18d42dd801918ba00a40068c770ad601b43158c870d62200c2f5820d07ea135a036c01918ba003463b85530b4201f41fa8bc1045a17ba01ac01918ba07cc620800d18ee15e401a806718e201f45e08e5f14cd019e1f28022806b003463b80230c4a00961f28c708047020404b8c6700ce006462e802516c600740068c770fe61fdc6d382cb026e0fd40118bc100da31c4703806f00022f5c07f8c7f0af2189400c8c5d001a31dc2a9806b006a055469e8c4100660c645ff4023801a31dc00c8c5d004a2d8c00e87f31b4e04dc1fa80231c0600046df8c70812f006462e802516c601fe0068c770c2a404a033c02516c6003463b801918ba019c04b8c670cfa404a033c07f18e2006462e802516c600740068c770aa61ca439382cb1b4e18643fb81371c06381c06885a70b560fd45e08001188e15e430e844918fe16ec033822d1ed617c46b189ec812f314400c8c5d004a2d8c0068c7705b6045203fc08100db1fdc165800d18ee006462e802516c6007404087f31b4e04dc1fa867d18ce36e403f8bc100463b740008bd70c8e01b42a282ac8103006462e800d18ee154c72585a700ea319a03fc02516c6006462e800d18ee00743f98da7026e0fd422b83f50c8e193c1308001133202bc2e88c3b13dd01d60068c770afe0202036c01918ba083411481c3188101ae02280b480cf003463b8233048a109c6234063801a032c63b4025804a031202bc2751a710096012802b83e63102012c00d18ee00943f98056804b0094633801918ba00a40068c7715262a5c6d38db9026e37541fa820d00c61fc430c806b00da00042f8854500ce31c47018bc1005602b405780871a8205fc073406783a20f4c1568bd70096019a036c06b001a31dc00c8c5d005236e46ea8da7026e173c466406b801a31dc00c8c5d005236e46ea820d1b4e04dc036800100d61744468406d8c3a003463b857f003231742a986350c8e31fc63881070a7a2f0472f8bd680d70fd40068c77003231740008e07080231c45e0864f187602ba031c00d18ee015e00c8c5d0aa6) (q (ReplayFast.packedGroup 6 0x1a9c28c85050d46147c22d80a3014e11943a1811d0686080c26e846304f2089406382050db60c3c04680cd01e108963518201143d081635386a30686059c30b8f0714c62c34368822484070fcc101808b0119029e05385e9084102b630980ad0a16149c19687de81e30d0c009857901e206220a8c8bb118a237c456815111dd078628f80791a9a1ec401c870f093102b643b8631110501e623585190d46059c01c851f00f2118427f84dd040a078412b8d4d1b7602b40638f011d9e04ac1788c4f17a610bc625849f08a9081628f846b00f2059c351851908c213fc26e80391a9a36ec05684591e023b3c09582f111ae17ac62541e188d6197403cc46b00f20554309867d04ae04264628881113e026e05c8a4080f30d2423585190686059c01c851f0cfa353422c84b10c5618a42828d41047e01e41e686970d1e1a4c24481090ada3b44366820514c501e63d085190a0a365c04d8a450752126c231807903c215b42d783aa83c3146436d830f0a0a365c04d8a450752126c2698a630542171433b8ed103c20a4a03cc5051b2e026c52286a51a821a8c0b386d100f23aac6f2829514c501e67af807907d118a628f870f11021b143338ca10c52043c35f462b9a9a146435181670d5e1a2c38785050c55081606a82048cfb0d24745846a8c571a9c232434988d6146401c810b0692055433e8d4d0c563b3c31e8ca08c57184c3158b1b110119f624a867c8693042c23585190d46059c01c86b11a9a234c36285051b2e12542478f010db60d2414b88808d8b234c28f870f1102328414b834f0c551ac6235851f092a219416e870e8d5f1c64387868a8c8b0d0c1bf43b58a163f020accde31e1e0602093ce3101fe08ea08ec127023a1912092c4dd019b350428c8c57094e056c244848702b2312c6308b5d076a033476781251c560b22354c12b05e2312a353c5db02fa298a352cd410d46059c1b78d79052a3dca2e0c5c101160fca345cca10d4a04ae345812a8cbb0d0c28c83710cb904ae09589ce8d1704ac34546a599420bc46294499893231ca345c91d05ae26f233ec8650c7a38c2335c9d905aa24aa333c70f1c8511ae47888c51a9a00e4235865989c6235a235c3510d5a11ac301889f04ae23a2322c5791b2d190e587889e8c6b180c44f46339f3e22c2318c87d10ea0544439462b90ee2304458843b0e6d18a621d88468c4b147c25846238876235a30fc8f10a12149c3f28725118a23bc426882f11750cb66af88ef062b22b419688de859b237c477866911590b1e1d888ce83d708c418a82cd03d60b1a30ac26f0599184e27284e111c118061a885ec83c307840f5854b1fc6118c32c849a852716bc2ce403d807a0a4a2f9c6330e6a292467440a181360282099c2d505ae2702050c0a102650eae1d581e10b39119600884651c650576190815c8af3026c2bc45ef89c627da2f2c2d71441175e28d836d1ac2067c09687ac82a30b44334815080b322040d48868807300e40d4805910d11266253845c80b3016412a8498807300e4440454f835e231202cc0590dba126413187a1098323bc37588e888a7260c375898084e723c437088ee82bf21fc0d6884a81d721c40d6883e80b300e402c805b910206b44264059893235341a180390a3e2c5c2a785d71ae635b407982eb01d6329c26184c10136004c253812702be015402c805b102e126c764830d04e634ac71a826308a6227c44088d7137e23a22ebc89f0932175c19b88f1007222046a685a511ad175e24c8b1711be23bc45685d71a9a14b42f245eb88921a9a2f2c0391102142c01545d784c612621ffc3ff065916961ac80b90919126601c83fd918a0ace0d7888081eb141c21d802a807305a428d8f130b4a0d0c6a680f506da08046b0819f017a126409980a11ec606040568039098e08c418f825705660ff207ac25f01e916f617684c591e61bac47642ed8dc21b9447540f581ea0b4e46281fd836e2132046c09b011a1314056419785a6245a00cc019032d03d649388f10b4a249c779830d01ea3c4c28d82610a3e3d6c38688bb0b7a0bb40fe88ef118a227c46f8fb3115907f60b485051b2e30ec58681fd0bca1b3a2dec8bb0b7a231444f88e9115a1c5c19082d10ff116f61a18b208b7706d446245a58b4a16ae46285a7836a21a22d2cae90b4321a42cac1b3109904160078007020915fe20584588a9317e42a444cf84de07944e2423d86da133a0c7c34d021e08bc0c7875b1ab61a1c3bf87a3047a1b4a2bdc3231bf515e6050801288331c3420c456d8bca176c2a542c186da08041a182c10086066c3d6811f1ed23582021c11b01d2010a2afc3031d950b061a182c08ab7393c40045538df6374a2a8c4e50a52368c611454f81e20284808423d8bee08f2117c34f05aa043c0c7875b0eb2356c3bf878f0f4608ba2a2c4e91f5509de352827686ab0d5408780e11aed14f67878de31b0d14ee2998c5e822b0cfc08a453789e216a2266c10b06a6133226dc6010d8a161421944d78f5a0fc211ecf21047901be198806e89ab0b5473143c78c060f1a08ac4f903720dfc0198369022a020c6f944999a820fdc6cb448d8c0610ec39944858a1e17f405c8d850e421dd2241c509087611ee1f68d850172180c3b344799e8e37da16fc351064635442da428f9cfe14741b886a302d21bec1318a231eda) (ReplayFast.packedGroup 6 0x10cc1d2849b08be1e6c17c868486d70b4c092884d06d2142c27185290fca1c9412b834f15da1f746ad8a0d0322042c01c89930d2e0dac1798a5d131d0da60538977014e0da44b34023869a008a1b4c4e3024a029c169812f069a258c1918a16865b0c1c37985a30f7e1a3c3208f170a8504964d589df05a6029c27185070a521f746ad8d8512e904263798109024905de6c28970819b0d6406640c589c605da053c8c5014e031437789b7018a029c28f81bf118a0d3406286ef0dba029c05889f50bee141c1f68039134607fc73c842c818b03144d680c5014e2314169850713ea139419380d2818b029c46282d300720cb42bc80c509c6141c51b87e50e4a26dc1938551105e26344c4835103c217b41728369026a1a1c52e8986818b242c26989128047174401140a7918a031437480a711e1031605388c5007203144d682d313ee0b7c44740c585a6231405385971372138c06280391315165e01c80a7118a0b4c2bcc4e30a0e11dc51b87e50e4a269412bc34d1f19029e16e88c50a0e095c05386dd0de22194491894d13e61a4c34784e705423c5c2b88385138d029e12b850705ba231416980a68a8715c409240a7935a029c4a6425785a60cb436e8ca110ca02c4349868f025e099c1508f170ae2095a196c4e30a0e0b4c51b87dd0f96150c73f832d016602c42fb80c88ae70c947d045438a363b3c63d85f70a8505de04981768ae30d0433b86b88adb0c8c410454b8fd216d22a1c0b301910cb609782d30c46231436e832d0a0e19646f88323112513fe404888689a7141c2a84499825e099a127c5191d9e1a5c1274489914602e4442446b88c62202232c45d110110be21788a288c702e444f445d9b0a227a170c35f05c1115647886e511d110be6c2888487a722746c2887e879b110c47443ab95ee228a1b1c92d0dca24a2164c9b30c062822064c5070f2d019606480651ca1093e12782c88693146476743438a86364a097c25f0071015e27284e712b900460978056801700440058fa5077500c60188fee867b051459b430f940a0d8c28d8169033e3a1c045848e841b356c3ee8d7080f3139427189ae807300e428f80790dba08347ad8ca10562178450e8155080a199408488c511be22ec434879111590ac646286ef11dd0a8618386410a9618242d142578c7e1aa2118c26b01be3e9a106c07904072314100c6f111d107361f680b9056107060e086f10dde281a0e0c9e70dd627a2078c9eb0dca279a03cc0791189018e0318ba919fa16dc2c78aae819b02e41da40a58586369452c409f8b36061203cc0cd04ae080c066803900f232046e48e7480f300e403c80cd040603c454d8a990eda0a8410885f7013e1e046c8882d001a02943da8fed11e222ec43488811dce0c9415c8e1a814b080c15082ff01e2033401c8a9b15321db403c8ff90c3d027e100833d041a15340e685e7014a08c404f81c08543033412b82a0848f14646e941c198860ebc54d8a9904f6091c122878718920ea46348e270f6e36e40e040a5867a0292150c2a10407033412b82030a3e1c32101c0cd01e2147c12b870f04060d0c03c8039019a095c1874343819a09de7458e7f092a3cba084ca1d060e0e7c78a40cd84c201e47fc8039019a0d0c084812982522192066c51f00723c9c06680791ff203c438785e91eee04243868169124e0d22108c51f0e863e02066c07901e200e428f83ab0942129c066845d0f6209dc386852b18ae08443f2832d0e4a237c52688610712217a1d5c0390526147c01c807901e23c9c7fc870f0e1a14641d584611eee13f424f85db08ba1ec454384dd07e6022c73f8108875701e4078851f00723c9c7fc84590a5a2a1c08483498e1a14643878b9f1cfe3a2c7658e611f4a2814245808b0202137435a86b31b650d0e0648e7519010cb61a5834d11310c3e296886911962202150c0390527147c13cc4590a5a31ca13bc39b0ae2291a101cc8f0cee19c40ad411d8a023b42078c11d093e00e403c88ad10d203c410185071ff200e40c28a3711ae0bfc46f84eb0e9223a46ab82570de6227c2da88f081e321a407888de82b7387c516411d918a047421f88ce823b01e47fc8039023a2bc4456411d910222b401c807910d204740ad84a1007214ac101c7df0e9613ac46f415b8072147c312815b0406116a08ecff90a0e14a43ef87e50e9604743928d4902ba12847898842848714641e9423f89c2254a112c4e509ce251a102c4e709c2250a101c4fd0f061284327815a83d7193c3fa41e18a123f1a093c491024d056e78986a882a3139c271894c8253125474541258de61a2a066c51f019904763a58d5f062a21ac47084eb115d03c66c688ee819b1ec47ba40a789ce0c94069408d8486218c42480df115501e603c84a108d614640468ecf194218f42358079011a0844094836b19421a5c28c8ecf0d460d0c0b380390a3e1c3c28286a7094e1d0c22d80a3014e11940668617040209dc2a5856d14c615cc0f58f01024a15e2066c1290b2e0b240ad837e811b11ac03c8927007202340aa8257110223144778077113d02b66c2889a811b01e40468d6d00f2129c0f0408d88d600e404681550c260542046c079094e11ac03c89270a321a8c1a181670072147c22d80ad0a0a028c35380a711a611940468661044a0422046c167007211ac03c8927015a))) (q (q (ReplayFast.packedGroup 6 0x3140a881e1070604bc4798319112d07861c182ed03c105460058151035a26120a8c00b035a08ec0a8838b8dca26020a8c509001606b411d812f02be0e1443740c58476002c00280c510a20014005823b02a203141b1800503c307843dc4151818a05441c586e50cda24121c5c0c502a20e2c2d288f4871706a448380c58366257c0d981ad12621ee405980c4870b11243c940c5818a0dae372895a865b06cc42b42f990da1b8443542f7836621a217ac05b001508ee132800483c302cc0f0415191fe06a448440c583c2257a040c4491139002e44f800b0dba001406284b509be12cc27184e50a42020436085191af628a417c85f705ee16444bc4081818a138c097899b000a054417b84e3010227da062c8d7000a0cb400585190dba35ec2fb83650dae1a4c3438ca1025e0dac51483110a0a0a9c11d88690a5a024c4ac880911ba212c3a7874d018a03843e387d3097612e420382f508d908ee5148505025e0064283843b06be14943ee87df0f961e343a580c910f62024059883910b62164266823a86d71304449835f11020a3c43487ef11dd0cb619688f086d3356c21742f58b8e0bd21afc50b14650cb619688d6810302044bb432d80161b04002832d06be0e0c139435f89062202196c12f112621a4404874b0fbe142421d852485fb141451442f78a360bda17cc4e709be253c514895085ef0e0c17b89f085eb199480042e58586369455b400b91ae188c00542d38a0e149a005c00b054e134c47742a7825e224a150c8eb18462242148c8f31846225a0e3c46b17b100c643388091121002e21d800b000a00c40e38c3b07060a84148889e8543031c28f84891b8a2fb20e3c031025e002c27180af038e142429487df0e960a4427f88568523138c28482910a51071e0e38bc2853f3d2442b41c790da024c44b4031801600143808031000a1c04005812f09c60e0c0e385090a52227c148c3fb0fb9071e14881c713690a46436889712b223b20e3c93d14aa2632018c4e30a0e14a43ee8d5b1aae0f4c01881c712ce339c4dc41c789c6194c2428984806317f41d5803080cb141c0e340318bf225aa005c43b000a002c0328a290a0a146437b8d7b0a3e04bc05780310c7e31ca032c4e30a0e14a43ee8d5b120e3614488400b909a10ec002851f025e0d940058a290a0a02bc28c86f70dae13246bd85931fe20cec35080310c0a0064330831f1d76125411d40319452132428c86f706ca1b5c6bd859306223fc419d86a100ca116475585c3200234b418f849502fa0a4406a88fb00621c42118c13f15dd02960d980a483c30d6c24641dd86a20b920e8c4e308ed01be375806e838f138c51b40f985ae1f32027c04f01f101263768048819310ec06441278926049a0e1c32b046100f614f803c8383141c215418f86be070a0bbc1b70c0105560e089e4824b0d9c0ee41178aae071a084c32305f903ee1a7869a81f3161c1e840cf8dc215da05bc3471f71029e0b382f480f313842bd4075825e223a038c4e500e100663798307003101c61938a2080330d0400c8f1509861ae42ee8f170c82198a002c00511ad00e637789f4800b10ec002401f85aa15ca00cc3411e2a1aea002c005003e1ba400c89b9000a1b74650801f0032029c169891112ce26b44d4834f09c6043c153401f9356006600280a705a6007c01c801900721bbc49589830dba328428c86ef13b219ac05c818e80731bc437486dd0072261459184e300e900e601c807100f2118427e84050fb602dc18385dd08260a842a38fba816f142c650851913e6275c4e484790d0e073203cc03911a601d628580f880e314644918929060e36140e687570d261a3c320874b1e2e101461d8571124a23f427589188073241c4c0897709c6141c650897305aa149401c897b07461f6c498838512dd00e61a687df0fca1d2c392865f1262055451e8962803f0b4c002801f007227ac2418b228073277c002801f05a6029c48f84e30dba32841ac850b054e149408787dd1ab605da00fc0a712e90016169807100ea0014053801f135a142c01c89b70aa2262a024c5cb1f55007e4b2896b12d214242a8803912c1001603a800509c626b2002c0b7024a0da41a7850b00ea0b4c29487e50e4a2bb44d38075135a001407d82d306d202dc092801f00ea0d3c28585290fba356c0c8810d148601243ef87d10f86078453a85810d3e05941f687850cae01e44d840b780ea244200fc07500e226e2002c075000a139c2718938800b0b4c03a812506d20d3c03889b9000a142c29487dd0fbe1f946ad874b0e4a0644084893a800b0d3c285890f11ee138c0f0852914861f743ef87e51ab61d2c39281911a9605ec38580cf0092045c00f8091000901e627180b70bfe01e420187d90b8e023c53188b50cca03742374109864a352c09f8f2a80eb01c405382d300ea17bc58784e312ed01e61c6838b0e3501c6169812506d2142c1a78071021201e429487dd0fca356c392819102162444506834f15da26dc0e882cf135210044d3410980e23f2403ac12506d202e4521407185f226b417c8369024a0b4c03a86f31942042419685f706d601c44e9436b8d2a243203ac2d3024a0da417c807513e50be61b582d3024a0da428584e30a5221343ee8d5b141a14644d48ecf0d2e17dc1a7850b09c614a43ee8d5b0322042c3e5816507da) (ReplayFast.packedGroup 6 0x647ea83fb86b202e479643e192ea1bbc4c143d7810222021eac34108690f4e58789fa87a33e2c7668cf285cb265c49089e305ca251a1d2c34f1bdd06ce0d98200822f172408b43a386823c221c6c4e515c9020644f808111590dde502900881030e3404041b38de61f6a069c991156e2732040c0d306ee04bc1d1851d06e21a8c0b480811cfe398404580311b8604a437d83d10df6002c0d983a4801721ac42a800b10cd0e9636e83a487a3212c42783ab801620f21d2cff9112621a419785070a4e1f7c3a58f6f11bd0e8e19a838a873f23ac43380a511b90446225811081a7034c462437786ee0e36069838595d223121bbc0d306ee0e14462438b863a00c21c2c031066a21a418ec5031cb20c740c3437780620ddc13983838dba0d04784845486ef23c4301884d06b6139c0d986ac86d714242fd85cf194508061a0820086c706d4182421b8646086a118c4e70d59034e069889e840319e43ed8f890e19034e45683730a3e0d8c1a080d30dba3d6c07882010162209443488d704620c1c30481b511263c547c78d9a81a70d8c09783771ada0dac00c85a71ada3fe47e988e90a0e110c069436b86ee35b42d3836a86ef04bc1b9826703fa00641b5c89305be23c2078c6dd1b623c24078423f89ce08fa1b1c363025e0dcc15883771d9a329c047836a86ef3a941b982b1069a23bc42684e50a0e1fea1b5c8ef11260b9c46b43638b4e23bc1b982b1069a0c9c7fc85071bf501e64d1807913f90cb6377895c860b139c529428b836e2102044c1690d460dc405888651cfe022474541bf8dba3b840df419586b20652144c1ab06ed036e18280da81b32e0462681471811022604480d880cf1324268867f00cd08762ef86f3060e10d41f083030c121b542c686508433144423d420f865e34720bacf6f1ef23e7a06fc34b06460ddc3d2816301be09ac0ba417986821f020adc1790bb2178c0ad86410ce20f5a0bcc5011fca382c08e86770c2228b20bac1cb0e9605e40ba8289051612dc10c820f04390c6e2ec85e30d21087e2f1811c819707fc3c581cb0ef61e9410f80cb0ad909b61368d8480331bcc1cf8018861f023c65341a7834e3e5c1ea42f7963a1a8412e84f7061d0bd627b87030a690b9e2e882e718450bb60ff82a78a220a9a173cdc7104d07d61f685f903e90a9e30180b900fd0a861a0859882bf10f4287815e85270d4474f424987460922147c4ef0b9e024c40483dd141d09de2ea85151bd21a8c0b384f9046a1e642068e92809313b402440398072277a136cd5d06462842125c36b12bd08ee753890284631bcc50e830710ca02c42c98f14819b10ec06641e59a9221a2099c13305e50786136879c83bb197c434418f8876152a09ac7a31f19045e32a8117102104c62fc8ee6824b0d3c26a40c5864a139c285834f0a4e288411882968063235c002c125000a00c406286dd1e8a1152092c005018a04c436e82471eb103164268031000a09dc21d80c5025e138c09288f1036e142429487e50e4a224c19181dd01930b5445d40c5887600c400280c50bae04bc17b8f1f1126032418c88f2819314243f088ee818b031429680c50062079409a838309c6232446185090a521f746ab87cb0c66032463d413583ca031401884e3000a04d427188f10a1214a43ef874b101221a209ac6a1025e224444688970a1214a43ee87df1aae1d2c0f081351f3e222a09ac16918f604d40c7824b102d081e38f89dc83cb031428f87051c85031631180c5006200140f283831189079609781e5040e097446442078a12154412e89e883cb09744ca40c5825e0014271825d0189078642a85a9111104967898030818b27ac50a890280632134062803080df0e2c4c2403180de1b7409780050a3e049428c836f048e372436b860f0c2207840aa80b70061078603786dd000a0494123851f08b214b409782a709820bf40578bbd012621a20bfc9a50dd226520a8c9a50dca2682092c06f1eb204c422a806f818a22040a8800500de14b42718243015622ea037c50b09c614a43ee8d5b1bee1f943928151025e001403788bb0d2e049453088c4824b22341a78aed024a2222037c50b09c614a43ee8d5b1bee146409780050aa601bc15384150aa223bc17e8ff110b501be3ef8d5f00de3fc41504151818a0542064c5f9019105460a8851f02fe1c34149417f84b200120a8c25b000904c612e800480d71a840b3834706ce09bc18f8207026207940f18f151d5e05fa018c06b00622602035c6f1132a29544a240318a161b740788ca1063600c4035874880630c6c01840f18a3e03c450086f1141103ae3798246819302cc064406f8fba01ae6ad8df713ad001600288d6801717f40374005913e0014035800b0b420bf409782f5051e1ee40598f13112607fc07588eb117a0d4c224850707da25b2075c00b000a01ac09785a105fa0bd4147889309820c62062c1ad110102061b28519033e04b43dc81690d460cec37b8c0115721b5c044868f05ce0c7a035c8d700d6228c035823b00160014075883f010204bc284832d113a221c1c186e50fc22282035c23b000a03140a887b901662144097884b0e2e20cc3bf806b107905460a88fd10015057e0ff835907da17f464f4151818a08ec1b18509018a08ec005812f107a0e140af40c5800a031411d81510706078426280050476)) (q (ReplayFast.packedGroup 6 0x357c6b786551abe1a741998f571ade1cf42ab85b903c103ce03a801481a7357453040a581a6250200ac031002a130400a827b000a056c22a409b8d32373a013c53f0a82087a00ac027007a0052013c27b000a009c28f809a804f0054013803d893e0842013c51f002a017c052401587ea003413d8005046600541b780f304223ed428c83af0c760904122860f0dae2f646248a2b009615341ca8c5f1532124424a8c69183e389c2c487b70f7a369c1f38199071e076c6218027056a0a3401e8c0c81e7147c00a827b000a026e12c815b0e1d005602f851f0e1a0fd413d80050962026c00a85030bea291204dc3af0466077c1d48c4914a231a200ac51f002a084463983cf07c60f641f28c6918f2317c5b2857d003a026a078c5cb141d03ae7ce87de819b04fc19e40a584021c2203ac27b04ba001200ac45500290036006805f84f6096400240158e3a01bc2848ff90a4e1f7c3a584431122237455b8866801b2134006851f04f60014018805700be06fc793861d0bae005428d836d033e04bc0b480750e12124c63480a508ce370c27d80fd073236bc62f86650cf619cc3038c81019a142407584e50a4e1f7c6af8d6f04e2245449940eb87ea03ac63e840b085231ca075c5590b720e4c2e940cd9416139406688290f920b4a066cd6f122a2522052c51f037e1c2428d836d033e124c6348f13006212c42268c7311e203344978509085221a435680a506ae22da066c509025e0b941a88429046221a203ac4950c19017e13d80050a360db46b0819f0bae00c41a08f8904f6001433b86710c0e082478a851f01d608042ef83a30c9e125424984b1072e16b4210805f0b39003613d80050a3e00c402b85d7002a0fd41b680750e1e05547a2851b033e147c7e6800d092631a42c2809b18e61d0c24f844300de14241cf409b88b60f8c1ec83af07ca31e462f8b65026e3a047a040758a3609ec002836d0a3e00c40cf81690d420d04078815b0a0205e428f870d091e15fc1e68c7280df110c476405786da0af476c87ad07e20eea01cc33505c1008e13284c0803313844f040058046227c0408075003200e41eb83f5000a3e1c02b8273066a0fd400282eb1f0e06a409780570b4a0d640b2886d112e03cc65381ff011e074202bc1a907ea00146b68868807301bc0d4835902ca0fd400282eb066a04bc04d80cd1ada03cc65385bd011e015c47688eb11221a7c01c40cd8496219c42a836b10d9026e43483f5000a0bac60084c1025e0d640b2833501e6329c047805711d6224434e803983fe00e202bc12f0136015c449409b825e057c44a406f87ea0014175812f013621fc0378c0108a6220c42981cf104e21bc3bd820e80df01bc43f84491fda21bc3c9888481370fd40028ca7011e35b4097809a8033008c03a8151113e0204440801902fe09cc44f84e30102033444040398072308a0e8c8f305221a7401cc3310ba200e20bfc519144617dc1af401991020fd40028d6d0032120c097886d134a20241b4874882a3008c03a889f02fe081c09784c103a20fd40028d6d049605441f78808840f227c0bf818100e907461fa800503271b743f5417f80ea227c040817f025e214c437895910fd05fe03a83f5000a35b409783f50be2147c21d820680eb008c44f83d702fe064c03a88d71f0e06a47668ff505f206a47668f87041901d60d480750dba34ac1b282251d9a092a03ac1a903a209a44a68d6d00e909a676681a9041b04bc43682ed10a907460d482eb1802074403ac8d511b2218403a830f00ad07461758c0103523b34097800a83270f5c011889f03a208340c988d71fea09ca0c9c1930419089646a86e511b5083646b820d070616f2106c519016a13020e8c1d102fe227c1eb80231f0e10020e8c17f07ae227c0e8820d044a12844a54225813e2352110c5cd14d5083601183d702fe227c0e8820d0942101404f88e8841b227c28c80b5025e002c285820d08b907460978ecd1ada17c428f852d040d05fe1eb8023113e0204132817e835b10fc4684193825e146451185f70d2a224a0bfc12f02fe064c0d6884b107a21440ff86e5054d064e0bf81930b7a05fc1c18030832705fc28f80c703a2142c1fd84b509c20f4c2fe84430b2105fe09780310a3e146405a8193035a15d4425883d02fe213a0c9c1930a3e031c0e8c0b9093e1d0c5ea41938062146405a84c103a204bc0188519016a13040c941d189ca0fea0c9c3590a1602e40c98d5b0fba0b0c4fc8f7b133d05fe6d0808f00ad026e441887f10de015e0ff855b065100e640f88270e7a1dec1348ed70441008e02b8499113e008c462809b0dde00e40e8817f065a069c13089a282ff1ba400c895f025e00640d3817e83a300c46b682b08137008c462889f013606bc0c0c4e30199026e02b88d6807300e400c8b2280471264040822500461ba41f080191309008e11280570932227c0408023036a026c498803112ee04bc19f80f30302023c17389628047020444f849900ae089404d812f12ee008c4b1409b9306026c4aa801912ee07444c24225810225d204dcd6d0061015e24c80570dba0e8c158405781020f4444f849907ae089420984151b76015c04d44158c26026a209c0190801101627384e1161e255a200cb0f11e108961eb889f044a2c3c4f5422587ae126444f8019080236ec11283fa8803) (ReplayFast.packedGroup 6 0x9947ac805981d6080c02c80ed06022ba401840598dba03b404280d50f42016206ac08504aa220404286dd01da0bfc06a88d701eb121444f40d581d623a2042c3650dba03b402f833b0d4603d407e80590a0a2c3461d837f1b2e035418f85bf04b2021207ec6dd194103d6440825901e903ce079889e81eb227c07580f391d23dec44940ed898203ae13288c505621b740758ee110ca02c44128593113e21a40da80ed060e09ac16880f30cca19bc3c488de81e70d344728a1d11ae2ad444940eb8dba03ac076cca1117503ae1688881035e1b740978247112609b444f40e98b821372072c1af1f7d036e0d28354818b0d3c14440958a1e164203fc1ab024901e6065824880cf0ce41c5401f8362007a031c3390639017e184806680af04e40064043827200c2015c1ab045d009e28684da8033224c00c84ad0055006646780db00be06a4273850b004e006402b807f0085015e08888e8803301e447780db00be0cbc273802b004e001427e82ef115a006418883db0dee19243a1867500c6000c672828100ad006606d805f03520064474407984ca009a031cb0103e6018a02fc02700562c5c434402b9126237c25388cf0026001402f8881115a142c01588ee80bf009c03c80131a82365c06e808f00be02547fa88d6812b22043a182fd0a16138429187dd1aae23c473a8ce680f3004c0028869065e220445684e101ca015a032c8730352216202bc50b035203ac2934027918a009c03c81af00ae0194190834f035e37ba02bc05701e5009e02b8027133501e6062805781b606bc02b8079069e06bc7c640798f521f24032405f89c611141c4805f0fbe148c25d84b905b1017e3e187d10979015e46b8027918a224c02b809501b6142c02f8027062e14ac21b80e9043a01e2074c4ad0359015e04a80db069e017c02b8005004e03a430988ef137622b446f88e9062a19a440f83c91ab622ec121845c81d30d1c21a88df11d213840c240cb868e10d204ac05f01b60d3c19183a511e20254065852a805710fc015405f918a004c1594057918a21a406d805f09420d3c02b88de81b7004c44040cb9ab6355c15540c58026258a03fc359017210fc1da405781ca284a009c4a10025010e12e889e8017002c49d4013924e237c02b801311e21424270889f031e235a009c0570026010c47780f511ad010e002888911520c6445740138026350478f81530085015e02b8013018a0204478889f07fe23ba02bc01311e2015c06288c51fea0f3428484e10a96227a02bc509018a02046cb808f1a82037444f889300ae180c0ff88bb024201fa062cfad0086046c26b811e80870db40cd819f01d2010c26580da80af07fc19082d1019615b450c87a50cca1de478c8a628027237c1c288690026015c04084eb0e961e94062889e80af21a402b8e7f002603b2079c005131d03b6091805f09d61d2c3d2815d05e60b3c12788ba80af237c1c2805711e20d44284836280bf001445640578f6a004c270886d10ae180c406401390d22ba42dd400581e6017c00980311e3a09ec00280571f15017e02f827b01da096c040405f81e6099c02f80fd06de3bcc44040fd81e6147c38680fd1ada3b342f8852d08b21c7c69640fd802603cc3da8cf281e709ec0768259010103b602f888081a7096444f405f80be153c00940cf86ca300437b82eb04161cc2062c257112502ae12b8f4f0435004e00980a584f6001204ec35703e9026e069819080270034250801280f312b43a14015813a0622009c015001a35b4449807900250066273801880f301e4035895309c20c8c342407980d60cbc273868480d70964462402783b21f9200ccaf711e1005600a8893118a23bc0e0825d11d1005600a8dbb00260d3c285838d00f1005649b8ff90d0a004e440836d1de600360978031109a005400686dd074603cc158400d801a004c1c6800d0026031400a827b000a00640358dbb1ce2009c27089ff07aa27f2013c0c500d60cfc0558a4101660fc4757850b0a4e1f94392834f052e042c013826f0faa0b3c14e8a211f120c8c4d1406b92ba0f544af401980260034079801504f6001400c833f1b7639c403584e1069e27f44ce8f8906460a5414e828513aa0d9c13e813480d703cc13d8005002a003400980191ce20d3c28580ab0a4e15bc52082970fca1a1c059810b0e4a0fc4757811d004f29844c94019818a147c00c823f0366257200cc0c50a16149c3f28725069e3e3449a40138032003400984e5015603cc00a827b000a27ac12188b080330034285801309ca149c3ef8d5f0fba356c055816501e60fd400a861d04f600141ae86ad10f23e447b086870b02042c08680b3003236ec73883f11d5e04744c889cd0662229408b80ce8033357c3a5827b128a01ac4ca401381e6005400989eb07aa27a2009c00d01e6009c6dd80190156004a013c0f3004e139c4a24027801a02ac013406b81fa12041098f56804f0034079801504f600140528167067e36ec738801309c23f544e686a11f12009c035836704de19c414e809b1cf5004e73880ed1db20d7413d8005052e3cb443c810b01661a1c1f88013116204761b381e30c29029636080f30a3e029410088c6814b00341ae850b01e6005413d800505ca08142ef8527052e1ab443c87df021617dc343874b04120294267811c801b003444040fd8b02)))) (q (q (ReplayFast.packedGroup 6 0x36627880d880ab13e46c3837f1eba01540d0410d9ef2197a085ce8b00ba39fa07ec08b08e503ee0a08b4281cb1a8407240f38b063a5a076c531091d03ae3408103011a0b3460540578362015a064c0c911890396351801500a1038e299849115bd034606885f30e6a29da06ecc1b16c204f45fe40d98b960e440e740d58bf226e203bc6ed00ed03462f980d1077e0ec45ca40d197120ee467540cf81721d9c0ca40cb8a2e0bd42518456817f1bf465040b79a7e115a05ac33f0372010473f83f71d15027e2fd8eb481132d24044880f168902260a58bf517e50206310800480eb036403a8b6102922d0a03ac14b029a2ff2038cd450e2a3b02037c0b30a1a0f1a033c1b110d1019646280638356220202fc6f91941016e10b8e8a80b3143c06d4057864a374432f404386de044a020c4f90c1500f625280048063328431e83488047231447886e711d1006647788c50dc623c200ac01500321bb43718a088033279c36f89ea802b281c50586e713d1004e037881e802339340cf83031ce5003627c85171b0e157c1bf400b8dea002a002c00511cd002e6cb8c15161a30ec2b5850502ce14546b18f0702fa1a0c05b865b081a2b7a002c05f000a07f4006800b0b2a0012005c00b1189003643488c500ce001402d800b801a097c00c4005801600340978004801722b4005801509ce003402c85090021002e009800d00b2142402f800b0046139c284800d0a4e1f7c3a58d49123d002e00580588023149c3ef874b1a922132005c00b1ff2004442e402386a20c1200ac00b10d100461a883210021004e006802300250046284800d1bf5002e005804100ae22b2005c041001a018c16b80590a120d4403888ef0082010c018803d0082018c00583510a120dcc032400b8082010c01883471f1211fc020804300620d1c7c48665002a018c040801100160034471850705850046020804300620d1c7c486650026018c19082d70a0600343ef87e503961c941bd807505f631ec7d780bf01ba0042040c2d7001625f47f680e3013d00c6031804100620034284808080df355c20840318082018c01882d7001a0bcc3d487c90016282c2728088806300340058041008601bc03183730061020616b83211c36002c73a407580ae002c0068132807b0d1c23f8f88802b005412d8012802b00f400a406f801601ba01ec00d0016018c1b9851f0e1a00f200ac00d0082142c03182d706423cac3d18d57069e039405980fb02160dcc02b800b0026147c38680151c362f142fb86870272314c12682f0802b002c031800d0082142c16b83211e561ea43e482c313fd0046008801480c7231412c801280bf003403a4013913e018c009805906b6017c040800d0c061b24418874b03c9018e02f80b50026018c02140b5802601641ad805f0102003430186c9106e1c940bb88c480cb237c27080651189004e02c801306b600347fc8aea8027004c02f806795d2019a009c05900be04bc0068013107a0b7c4224089801600340c28a0880cb0c84032405f80be2202032c00d0bc9017e006864300b3002c47840318a3e1062005c05f0062003400286a300ca0dc402c808102d6002c73f87ad1ec616aa032c05f00160ff2018c0590016003405a8089006200641458064806301640408d4d058200c205ac859036a229a044c0590016229c0d7887280cb002c02c89c280bf017c02b80591159017e02c812f01110166032805f00b1019602c806500160b741fe40598082002c02c88c5001a21a47fc8a3a80b301040218065019623a4006804100b20b5c7f088f8814b094c44f409f89c20c8400682c314421f7c17d81cb1f5d0196005804100ca06dc4624065808223bc02c82d70a0e0c5c0068fe080bf002c2d54041825e010202cc00b1189010600680191099002e12c800a8047095400c400b80b2020400586f706ca017c19d86a30046033c0328b0d187635046cb8ea104fe3e62011c09f00b2002c01183370111008e00586f70046147c02c80810082003413c4089801a001400c884080b3002c37b833b04f6022402c809f813e002a02cc00b0dee008c006851f016a016419b80d10a5a116400c80a4816b002c37b8023001a0bfc00c80411a7e031c38e80a582322fb202cc05900161bdc011800d0a3e14b422c80c717da3d4c49d40598016016404fc0430a3202d202cc27b00161bdc19d8059011304bc0444075825e006202cc07502de010402c84e7113e2204006809e80b3008c006889d11aa060443f404180161bdc006851f05fe00642ba8040801723bc052805900460204021812f00c623a40058d490ea6224c4158328814b04bc02c80230272016c042c0f3110101d60d4888080b304bc00680191222016403a800d00320eaa03ac00d0032008c4944059801a00644274041801a0464213402380ea22b401180410df601d415f805b0046010437d8075057e0d9465085190dae1a1c4268507117611e4440404180823fd402180231099010637d8059004621a4770808102c60cac0978ca1109a352439188bb04d6227c477889306a61a74020405984ba1bec00680c700461cc40e34023801a098c00c400d804600341014023804600347ac40238dba091c0528084801b003406a8454801b008c0428059019e064c006405980b21b747a2808081ab01d4042c8ad00b3021402c8454810b) (q (ReplayFast.packedGroup 6 0xd74286806b117600e413286dd0e06235c47488ef0b9618ba035c0051b3e2134041810f00d6235c1f68079113e033c251815a80f3001411a808f04ba0d84474814b00f223ba041c081110101ae035800504ee18d4478406b800a09dc12e8e7480a706ac462404f835a06fa008c4f90a2e0042025cb79199a362466840478a660012022c58b007d010e2c58639007f000c2db40299a1234840548bb6804b2ce460280a91805000e0f78002803b06dc62b401b83322e8a001c01d0ad206bc00d800303f2159c2b185650b6216cc29f802519ba33d46948cbd005210c43b08619007e30fc1568ba117ce3ac4025808b000100fe0d7801b0ac600942b385b303f606fa012c01d003607e40d785690ace15942d885b30086363c74186cb046600fc0128045008d00966678cd503f60092022c1fb008a05fc3b082b70b0e075201fc5b100863a0c1198d8f0d8200743658569035e006c00181f90ace15942d9853f0a9a30fc15683ad0e8205f401f806b009e1dbc3b887731b721f5c16581c500a633846158ce30b0e195415d868c80d732ac6608b71184a330c0a282b90131013e0e981d70b0e338c15a8c36808715a40d7801b000607e42b385650b6614fc2a68043187e0ab43a0817d009e01ac0258be117d21d145e8406b9956330465f8c250922330c2c082b90a71012e0258ba319be3ac42488d2e809f1dbc6dc81c50ee60b2c0298ce11956337c5f08c2b0b7208e4027849119c5014e1418ba517d6158463740438ad206bc0fc85670aca16cc021876f1b7207ec022404383f206bc2b385b303f601ac029804280d7071c5b8405380a62e4c6888eb10b0605fc76284951865014e02987e31c5a05fc24a8b4f015230ba00ec00503de006c0fc81af0b6216cc0a1801c808f071c0fd8b70808b000c0be813b0862010e6678cd5004b02a45be401d8ad2000c2b385650a9a33f46629005005207143b08619003a010c0128e83046608542488d16804b00940588d31018e012c5f6401d8c32159469985631a5a14fc2a68df91a62160c2dc804b0e262fb432a82ad1a6a345c3ff8342803707ec0f785b3146214cc2d8853f03f216cc518845709ea15a42b385630aca050c03582ad0106068c00d8b91173a2e0c5b58b77005210c43b086190fc608540ed8b52803700746698c9319e214ec00d8046803b078400e80a9008a336464b8c69050e10c2035c5b103f216cc51881430ad2159c2b2806b02da068e0ec8bb882db05b40e08cd3192614ec5f1801b0345070600e80a917ca336464b8c69034710c43b1856082db2e445ce8b8316d62ccc5bb8029086207040e8406b8aca16c429f81f90b6628c42b3849d0e820eb40a185631d3a115c2b4806b092212940218df903460b345dc8d0b190a30f46a1801d02d9068e1548e7d1fc6400c7c982511435050e2d888e902861bb436f88c5039e23c20a1c5630aca3a74477406b8b661d040fc8a310ac6159474e85690ace077c035814316ed01ae2d9874103f215a42b2801d00d6332c6578c8d185210c43b181c880d716cc2898565093a1d042b18e9d0b6223a40fc856903c601ac6568c27092212940a28043046d01ae1668fe3034623bc23586ed00d5078e5ef8bdd0d5623ba0a1cb7516da2dcc5a384a50d562d540a1892a83c332ec0548b7683bf3a746548cb3196a322465b86ab050631144e58375200627a20edc2331cad022e3658d8e8107022c041842483b3342c0548d2283a32e0c5db8bb917222dac02580290c35073e2d88de904b23a0a061c0c30eaa10920b7c5870caa05ba0e0c7610c3207020dfc1bf19e9071e65880a9197106660cc8cf6838308541198e82837f343c0548ba0836f2d740548c60836b30d463681411741010e56f80431d0506be2d881af11d106ce5ac83c518a906be2d9815c835b06b416383c5171506b66768b6f172d01e603c8475058901b6287806c835313a41e5415596b205545af41a596de31620cdcc39028231d20ccc0a916de34420cac0a9186504ee09d8d13174a02a467c41939a4a2dbc5d5419182aa05845d0418f976a347c0548d0682fb000c3f68029170d04ee09d8cef078a2e3a09dcb6f02f903ee6c48b5c81bb037407d814702762d4207dc0fb17f105e60bc8b5c831302a45c1418589f20012049c4ef10120f74049418188a200120bfccfb1a2a02a45d3417998d6058462b417782ee05e20becb9b058e2e920bccb5916be04f45ad417782ee31640548c6282ef36240b08c5482df025c15d8eb682d7235c44985d111dd059637a82fe82c7159c31b40938126174420340e99d1602c44328e7f092e03a20afc3af074d057622088ce82b710e44674155877a233a0a8c3b7119d04f61d988ce81e70f0c46740cf8a1e033a06fc1b101bd03c61ef813c80f313b4078400b801601e2025c04b01e5002e6cf800a82971074002413f8542001206fc2d501bd01f66d4807d0d6d04f642684ab1bad04de462813585ae22b206acf070759027e164809f01a904ce22388ce825f13dc00241139876044a092cbef18e9048e28b8004824312bc002411f8946001208ec44f0009046e1b68f108233032442640d187d2034446741178712233a089cdab020503363818d3f05e902265a480890286033204ac3ed0129032e28b816909ee1a848068b1105ee1c0c29a80ed0816032a088c49d0739) (ReplayFast.packedGroup 6 0xc5cb8ba1000e2ed40b18429175d001e00780010006013c0038037009a3f5a003c6dd000e02340008b15018d001e0078001009e000c39f8e5b1bae00dc596800700122d0c5b080ef0375000e000800f00062e5c5d081511755000e00180f3078a3462001cd251b12343a000c00f0002000c054802103b5005e05881431dfe11f420b8409039e00f400b4021807e02c40a1802f0272051c0108eff08fa105c2048017039d00fe6328d8918e900866098d89181d000e001800f008e063c058864d009a23a4022803f03a21efc0c388ef0dbe23c2001c03d00a23ba439f815d008e0004001802118fa305c0b88e1c80431cfc010806101e1008639f80b1008e050c2b3802f023a1024238806b007e151c076807d01ba08da001c5671dd200bc51f8143008e02c439f8bcf177e2eec0a380f1023a11c4035803f0a8e01f401e82368003076c0108bab03f2010c0108bab008e050c3268bb516c22e041ba8baf000601ac00086c31d6a034c4f540438042010c5d5406183f201d2010c00f005e167c0548021023a3bfc06e804d0162050c1ce839b0012150424583f3039d0086007859f015204e40588143144a00bc22b8417081211c426e801701da037200bc03b01ae20547ef400f805e005c0108071008e01845128bb509261244000803d109a037400780e31d662eba007c0b11922003c003804d01ce0404206881480c3124c0b0819b160602c40a1838700f601cc22b803d1076049403080c280e7124400080471a76047431f88d7109a34dc071811702761b0c47140718042005c0c881928043163c010864b007d0086010858f0c9a00fa010c04d028a1d043b58db5002e031c248803d025e061404680011f2600845b78cbd186a304415d807080432d845da801709262d442c78021166203fc24885a3018a00fa010c0b3031a057c4bd811711ad005e088802100e605bc0da80d51b6a331c017803d0926124461c80010576025c3b787711b72394c0a28487009a3b0420d8ec318262f2c6528bb3002e153429f81c5075a09ec08240d581aa06d601081b48223008408881b599fe1d040da41118222001c1d6853f009a0e6a039cb0300e62b720dac03d03ae21320b7c02117162eac06ac5670ed6001c02683a0804306d45c5849300423bfc06e81da804301347618b690aaa124c5a884910002121c0a28a25005e106c5968db500422dcc04b876f1b72071413d816f17623a1406a41b583b2076c079802f092607840ef81b483c33bfc06e41df8162050c2048487039d07660ec81db807a21320ecc49303ad02a60548cff1716362467640a98152058409e8b9683af30c462d8141171507561928e1a83a704cc0468f0e815334640548baa83a314fc2a387bf00fa00520cfc58f007d04ae0958d1b19e205845ce412b833e04f46c48b90810704ac04141cf89ba01461858050833f2eb40548d0081fb057407e80ee80f705a40af819f00c20db45b380e680cb019403d405b91d21bb4477400580b6001204cc099000900460088004839b36b400241c99d3a00120b2c1650009071e16d8004819b033400240f181e20012076c0ed00090446088800480ab015400240cb81960012071c0e3000902fe05f8004822b045400241c183d2001205ac0b5000901060208004801b003400241bf8a7a00120dcc2f5000906de13b8004835f08f400241ad83da00120d3c2290009068e2ea800483431cbc0024199a01a00120c4c6270009061e588800482ff1e64002417d8f5e00120bdc1b9000905b63af800482bf3934002415d9b0e00120adc1a10009052e35e8004828b144c00241438a5e001209dc4ab000904ce279800482071bfc00240d98dea0012067c7030009031e29a8004816314c4002408d89ea0012028c005094a001424e80b100a21a843408103011a0b3452f4051800a128c35086a300a2031400285330626322c07240c584ca0062058c0b104f603140028533097e01441e783e307b22bcc5858d9915c5031635086a30032001405885330626322a058c005093a0014263818706fe00cc2528e3d020a3ea442686a10d020b3405840bd800a014436e8ad6817722cc00240918122235a05cc4a9000902c63bb8a8e815b0b1c5a6405b80b639fa04dcddf091d024609988e8809b1274002400380063652013c02704ca23a2013c8d706661b7c64c8827100e1f1c40f87cb1aae172c27783ed058a10f42fc850d01b2009c2da8775080618b42198091027a013405d873902bd026637a84f70d46145c0b480e8812b0d3c04d409382ba23a2035c08b00060dbc6ca806b0da5022e001829880db0dc409f405f817a03ba015c8d7086e086444f400b801624fc002400b800a12944268099000a022c005806d1b0a017a005c89f000a113c46b80b9011604e4002809304ee026428a86f9086e02540e685f70d0e2b540058119015a00ac45e40ad9ab61e8c19380c481170014045809280bf017c44c4093816217dc00285150df21b64181844f11ae09841328099000a113c37c8437015a031c42b829f110e13bc1f6817b01261d3c45087c709ee1cb2056c23b0159031e43481a7112502c644f8005086e113c04c809511ad0266132897f000a129442681ab000a022e13b88c480972dec5bf813d0095020e66c818919a501e6001863680d7162c2344039800a09dc47880050106))) (q (q (ReplayFast.packedGroup 6 0x19c0ed4003807a2134004800d009a004400180d900da059443282dd11be224c09a8869115a015c06f82fb11761e2418d86650391000e0268003002e237a001c0010012047c006800311e20dcc011803d11d220e42fc850d03aa3c4c08c40178002002408f800d000623c44748869021a1042008c0010022224c6a68009007a23a442688ef10d2013446f8a590e961e9400b4019800223a47ab882b0e4a005e0b980a480230004004805b001a00f4477801b000223a42e6884d06e606a42a28119026a20a408a872303b9003608f8001001222041a7803d109a06ac00880170dba016c17f800d06de070409f8869026a013402b88de802f000404988810a1e00241a7803d109a06ac00888e90032224c7c680950f4e005c4038ca1069203642fb8d6711dd006600080931102143c004803d109a06ac00888e902ca23bc193807700fe227c45d804d007a213435188df194203e40238ee511590046000803d00120dcc4748023109a23c44408e7503561cec6a9800708c5002600488c5017e004478988808023000447488f10bf2006467388330efe00446a688930782034a008c00111d223c42fc801919ce20d43ae818b007a004412c8464803300040c588e911e2006400781c711263dec06940098012231447881a3004e12540cc4027917606dc434814b11de220401e884d0a1e036c00dc04d11bd002600488c500020514474803d004e213444088bb002e3e443ab874b039604c436e800f05fe03340c4889310d219940e18ab7115a006c46f40278002020443480cb11de0ccc45d803d109a003c474804d02ea237a007c001004e23a2004c00111d2003c46280cb0012009e36f88ee801322ec08f87b9033205a4000800906ae02cc04688e9004e0fac24740278002024c2a440258002008a007c019001e00f46a68010803300040a286c111d21b7c01e802311de0334008400f807a003c008cf291099003e4408145001e0334462400f8002224c36088e9009a23bc73a88df06620092006c0010109002602880bc800f094c4494001800e22ec13288c5007a213401e802700120994789803111e20064193804d0002019446f886905262962000c265118a051401e80091e2600040c2817d11e2031c36e884d110206ac02688df09d203e445682e3083e0cfc137889f02f628e40478f390cca1e7c152800d1125002601388ee800f09940a288c5004e23bc193834b007a213415781190002013446f802910d20614063817d023e1b7447880bd032e0a144568881067e0104016801102f603dc2eb889f001e001c068829b008600246a6815f00de224a007c145000206140074029809a237c46281b1044e038432f86dd00321d343a38129002e053a013c145000204bc08180c6804b13a4110401b819e1f6a00bc8bb021e220200ac11f000500360de80aa800705140c2803d005a02040728011000606b401581290066005c0068015125a04ac02285f90051000e04080e5028a0614008803d005a0134023802f0e0e028c0d7800301a201e401a8027109a027c0a0801b004a2e6201acd971e3e06140b38087091d00be0268145007a0dc4045812702163a2c05a80d1005e04b46e64033810203947898139005a05140c281ad005604a40068015006600440954033835a115c0408015027200b40cf80450052027c05381f9010500ae05b81ac804b0b1c5c6400f8c96031a001c003033e003a00ec04911dd005e00088e8801b06140b38017007602ec32281830446056a005c457000304740c0800d00d2011c015864d0c8e0004005812b03ce0072005c00b03d609940068069004a0062015c0b100a2002c0918011892601ea006c00b0056004412d800c802300cc008825b14090046019803d001600ac028812302d2047401a8261002100d60c2805d07ee03f440d4033801600ac0c281230236057c26c800d006601440c281690142026a016c055005a2f24804815e8057060401e864704ca193c01581f703e6096c1bb800b024600f4426818101620674788815b17920c346d482a3009a012a015c64f04ca002c0f58647007a04744268f13004a032400c8b8303e209845b580af006a224a012c00b1e260134058864f04ca191c326803d023a21340c081c9039a044c1168f0705e200946bf80888017096c01e884d0016220413280528017220400588f1023a00aa004c03f006e0e7413a8fd7028a122c00480c1017a106a004c40f03a600fc15482e9092602f40048041091e05a4032403f8242055c09d8153007d012e09b80ea8087108c1fc8fcf0002010c00ec1c90039010e7e784230002040c00ec26102d5002600480428007000c00e400980120f140798c62801f05e400781548087318407d8c6a804b05dc01281470292012a01dc03700760572013c027185e06545a74027804e0f145b78c2c804b0224249802502ee05345a08b3b027a2cf2010c02111e100fe13a82a8800f001c01f8cd501e6335a01fcd89078a336a017c185017a06fc0ae8037081e3cdc1154027815a2d2a010c869004e23ba007c17901e60692004cb5f02a22d6a003cb7d16f605445bf400383660b1c5b78b5a8003000c0078001009e01346eb808d1fae00dc58a80c70002000c007804f009a3f5c01b803b000e00243258092801305745e38c1118da05c40a3803d1071001e0078001009e) (ReplayFast.packedGroup 4 0x22ea006c0bf0009002609980b9001605fa003c005033212540d14005918a006c0008005000e000c46b88e9001a00f4426806304a60042002c0070026076c0028063001200441a281a68027001401e8347109a069c03180118002000c46b88e901ea2202003c145000a1a84097800302d2001c06c80e88013000400188d711d221a41478892800f3c4c003884d06e600540128869000223a432f87490e96355c3d28411001100364788bcd1125001e000800311ae00141b988e9013205b445d88f1004602740598ef4800b076c00088ef11d21bb400188d7009220ac392800500c605cc440889f14c2001a002c01111be0004474800311ae23bc37685cb000a06c43448019070100160028dbb10d10016456800111d2000c46b88ef009220a439186ed0b960b5c009800d11e20014434400d836214da002c82b0e4a00140068e7f0216224c1a68109113e023c02f401380020b5c474800311ae012441587250dda0c9c1a883788023000400188d711d2004432f875310560072008c869002223c4000800311ae23a447780130091004600088e911de1bb400882fb069e220405a88ad026a1572008c0010006235c47483270dda01244158725001a018c1be400d800a02d44498135020d002600f88be8007002400680030022005600080148023)) (q (ReplayFast.packedGroup 1 0x14007800301221b0446b804d0042237c19c803902b2045c34082cd0341001e478800d000600140048007036e052c01e884d11de21a444088df00b2) (ReplayFast.packedGroup 0 0x11f028a000c0028001001606e2000c001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25071 : (runProg 6 (evenMask 217) (s25071,get4 s25071 0) p25071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h60 h72 h80 h84 h88 h103 h107 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s25071 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z7207,Z1943,Z1943⟩,(R u39 Z2804 39)⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,(R Z6308 u80 80),Z1321,Z1321⟩,⟨Z2180,(R Z7485 u80 80),Z2180,Z2180⟩,(R Z2995 u124 124)⟩,⟨⟨Z507,Z4925,Z507,Z507⟩,⟨(R u29 Z1483 29),Z6654,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),Z7758,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3305⟩,⟨⟨(R Z718 u80 80),(R (R Z5307 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1632 u24 24),Z6834,(R Z1632 u24 24),(R Z1632 u24 24)⟩,(R u49 Z2586 49),Z3542⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1120,Z6008,Z1120,Z1120⟩,⟨Z1973,Z7312,Z1973,Z1973⟩,Z2843⟩,⟨⟨Z290,(R (R Z4824 u8 8) u72 72),Z290,Z290⟩,⟨Z1353,Z6380,Z1353,Z1353⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7544,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z544,Z5010,Z544,Z544⟩,⟨(R u29 Z1501 29),Z6692,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2449,Z7793,Z2449,Z2449⟩,Z3335⟩,⟨⟨(R Z774 u80 80),(R (R Z5503 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1762 u97 97),Z6858,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2649 u60 60),Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4738 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1178 88),Z6100,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u39 Z2036 39),(R Z7409 u80 80),(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2877⟩,⟨⟨(R Z347 u72 72),(R (R Z4850 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1402,Z6496,Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z7609,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩,⟨⟨Z570,Z5127,Z570,Z570⟩,⟨(R u93 Z1533 93),Z6758,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z7848,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3427⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5597,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1834,(R Z6944 u80 80),Z1834,Z1834⟩,(R u113 Z2719 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4759 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z6228,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z7453 u80 80),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z472,(R (R Z4887 u8 8) u72 72),Z472,Z472⟩,⟨Z1440,Z6564,Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z7709,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3267⟩,⟨⟨Z618,Z5208,Z618,Z618⟩,⟨(R u93 Z1581 93),(R Z6788 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2532 49),Z3488⟩,⟨⟨(R u84 Z972 84),(R (R Z5735 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u108 Z1859 108),Z7120,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2775,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z7243,Z1951,Z1951⟩,Z2818⟩,⟨⟨(R u65 Z232 65),(R (R Z4800 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1328,(R Z6320 u80 80),Z1328,Z1328⟩,⟨(R u108 (R u107 Z2218 107) 108),Z7491,(R u108 (R u107 Z2218 107) 108),(R u108 (R u107 Z2218 107) 108)⟩,(R Z3021 u60 60)⟩,⟨⟨Z511,Z4936,Z511,Z511⟩,⟨(R u93 Z1487 93),Z6668,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z7765,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3313 u124 124)⟩,⟨⟨Z722,Z5419,Z722,Z722⟩,⟨Z1723,Z6842,Z1723,Z1723⟩,(R u49 Z2591 49),Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1134 88),Z6020,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u39 Z1983 39),Z7331,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2852⟩,⟨⟨(R Z294 u72 72),(R (R Z4829 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1357,Z6400,Z1357,Z1357⟩,⟨(R u108 Z2279 108),Z7578,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3158⟩,⟨⟨(R u107 Z548 107),(R (R Z5051 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1505 29),Z6708,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2459,Z7809,Z2459,Z2459⟩,Z3352⟩,⟨⟨Z781,(R (R Z5529 u60 60) u124 124),Z781,Z781⟩,⟨(R u107 Z1800 107),Z6862,(R u107 Z1800 107),(R u107 Z1800 107)⟩,(R (R Z2653 u20 20) u60 60),Z3618⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4744 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1184 88),Z6148,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2044,(R Z7422 u80 80),Z2044,Z2044⟩,Z2883⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4858 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1410,Z6514,Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z7625,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3235⟩,⟨⟨Z577,Z5147,Z577,Z577⟩,⟨Z1553,Z6768,Z1553,Z1553⟩,(R u113 Z2515 113),Z3451⟩,⟨⟨(R u84 Z924 84),(R (R Z5647 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u108 Z1846 108),Z7015,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2743,Z3677⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),Z141,Z141⟩,⟨Z1254,Z6256,Z1254,Z1254⟩,⟨Z2156,(R Z7460 u80 80),Z2156,Z2156⟩,Z2965⟩,⟨⟨Z486,(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),Z486,Z486⟩,⟨(R u84 Z1450 84),Z6582,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2335 45),Z7733,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3274⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5233,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),Z6801,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2552 113),Z3495⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5750 u60 60) u124 124),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1867,Z7148,Z1867,Z1867⟩,Z2780,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3852,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,Z5968,Z1102,Z1102⟩,⟨Z1960,Z7267,Z1960,Z1960⟩,Z2831⟩,⟨⟨Z256,(R (R Z4809 u8 8) u72 72),Z256,Z256⟩,⟨Z1337,(R Z6341 u80 80),Z1337,Z1337⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7523,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3038⟩,⟨⟨Z524,(R (R Z4976 u60 60) u124 124),Z524,Z524⟩,⟨(R u93 Z1491 93),Z6678,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),Z7772,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3317⟩,⟨⟨Z747,Z5443,Z747,Z747⟩,⟨(R Z1736 u33 33),Z6847,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2605 113),Z3581⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,Z6052,Z1146,Z1146⟩,⟨(R u39 Z1996 39),Z7357,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2867⟩,⟨⟨(R Z299 u72 72),(R (R Z4838 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1362,Z6420,Z1362,Z1362⟩,⟨(R (R u108 Z2294 108) u124 124),Z7589,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3195⟩,⟨⟨Z555,(R (R Z5070 u60 60) u124 124),Z555,Z555⟩,⟨(R u29 Z1509 29),Z6743,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u108 Z2472 108),Z7814,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3359⟩,⟨⟨Z789,(R (R Z5569 u60 60) u124 124),Z789,Z789⟩,⟨Z1819,Z6875,Z1819,Z1819⟩,(R u84 Z2667 84),Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4750 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,Z6184,Z1200,Z1200⟩,⟨Z2073,(R Z7442 u80 80),Z2073,Z2073⟩,Z2887⟩,⟨⟨(R u1 Z415 1),(R (R Z4866 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,Z6528,Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z7691,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3246⟩,⟨⟨Z593,Z5164,Z593,Z593⟩,⟨(R u29 Z1557 29),Z6774,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2524 49),Z3456⟩,⟨⟨Z936,(R (R Z5669 u60 60) u124 124),Z936,Z936⟩,⟨Z1850,Z7060,Z1850,Z1850⟩,Z2754,Z3708⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4770 u8 8) u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1286 93),Z6274,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2164 108),(R Z7466 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z2979⟩,⟨⟨Z496,(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),Z496,Z496⟩,⟨(R Z1462 u124 124),Z6596,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2339 45),Z7740,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3284⟩,⟨⟨Z682,Z5247,Z682,Z682⟩,⟨(R u93 Z1595 93),Z6810,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2556 113),Z3503⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z5800,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u109 Z1906 109),Z7165,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2784,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5988,Z1114,Z1114⟩,⟨Z1966,(R Z7296 u80 80),Z1966,Z1966⟩,(R Z2837 u103 103)⟩,⟨⟨(R Z270 u8 8),(R (R Z4814 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1345,(R Z6346 u80 80),Z1345,Z1345⟩,⟨(R u107 Z2235 107),Z7540,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z537 u43 43),(R (R Z4988 u60 60) u124 124),(R Z537 u43 43),(R Z537 u43 43)⟩,⟨(R u93 Z1495 93),Z6683,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7782,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3323⟩,⟨⟨Z768,(R (R Z5470 u60 60) u124 124),Z768,Z768⟩,⟨Z1756,Z6852,Z1756,Z1756⟩,(R u113 Z2615 113),Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4733 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,Z6072,Z1167,Z1167⟩,⟨(R u39 Z2031 39),Z7383,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2872⟩,⟨⟨(R u39 Z320 39),(R (R Z4845 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1370,Z6436,Z1370,Z1370⟩,⟨(R u45 Z2302 45),Z7597,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3206⟩,⟨⟨Z565,Z5106,Z565,Z565⟩,⟨(R u93 Z1529 93),Z6753,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2492 49),Z7835,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3385⟩,⟨⟨(R Z798 u8 8),(R (R Z5585 u60 60) u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1825,Z6882,Z1825,Z1825⟩,(R u49 Z2682 49),Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4755 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z6214,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7447 u80 80),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z4874 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1434 u20 20),Z6548,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2325 109),Z7704,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3261⟩,⟨⟨(R u108 Z606 108),(R (R Z5184 u60 60) u124 124),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1567 29),(R Z6783 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2528 49),Z3463⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5705 u60 60) u124 124),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u108 Z1855 108),(R Z7081 u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2768,Z3741⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4774 u8 8) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1304 u81 81),Z6288,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u108 Z2175 108),(R Z7478 u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z2991⟩,⟨⟨Z503,Z4910,Z503,Z503⟩,⟨(R u29 Z1472 29),Z6612,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),Z7745,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3298⟩,⟨⟨Z694,Z5283,Z694,Z694⟩,⟨(R Z1628 u24 24),Z6829,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u49 Z2576 49),Z3528⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z5848,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1936,Z7183,Z1936,Z1936⟩,(R u39 Z2795 39),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1076 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,Z7238,Z1945,Z1945⟩,(R u39 Z2807 39)⟩,⟨⟨(R u65 Z221 65),(R (R Z4782 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,(R Z6312 u80 80),Z1322,Z1322⟩,⟨Z2182,(R Z7486 u80 80),Z2182,Z2182⟩,(R Z2996 u124 124)⟩,⟨⟨Z508,Z4926,Z508,Z508⟩,⟨(R u93 Z1484 93),Z6656,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z7760,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3306⟩,⟨⟨(R Z719 u80 80),(R (R Z5310 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u88 Z1650 88),Z6838,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2588 49),Z3543⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,Z6010,Z1127,Z1127⟩,⟨Z1974,Z7323,Z1974,Z1974⟩,Z2845⟩,⟨⟨Z291,(R (R Z4825 u8 8) u72 72),Z291,Z291⟩,⟨Z1354,Z6382,Z1354,Z1354⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7545,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u107 Z545 107),(R (R Z5026 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1502 29),Z6696,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u44 44),Z7795,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3337⟩,⟨⟨Z776,(R (R Z5506 u60 60) u124 124),Z776,Z776⟩,⟨(R Z1763 u97 97),Z6859,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z2650 u20 20) u60 60),Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4739 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1180 88),Z6120,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z2038 39),(R Z7410 u80 80),(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R u88 Z2879 88)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4855 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1407,Z6500,Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z7610,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3216⟩,⟨⟨Z571,Z5141,Z571,Z571⟩,⟨(R u93 Z1534 93),Z6759,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),Z7852,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3428⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5605 u60 60) u124 124),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1837,(R Z6945 u80 80),Z1837,Z1837⟩,(R u113 Z2720 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4761 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1242 88),Z6232,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z7455 u80 80),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,Z2942⟩,⟨⟨Z475,(R (R Z4888 u8 8) u72 72),Z475,Z475⟩,⟨(R u84 Z1441 84),Z6568,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2331 45),Z7710,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3268⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5219 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1582 93),(R Z6791 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2549 113),Z3489⟩,⟨⟨Z979,Z5736,Z979,Z979⟩,⟨(R u108 Z1861 108),Z7136,(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2777,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1091 u81 81),(R (R Z5872 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1953,Z7245,Z1953,Z1953⟩,Z2820⟩,⟨⟨(R u65 Z233 65),(R (R Z4801 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,(R Z6328 u80 80),Z1330,Z1330⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7493,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,(R (R Z3023 u43 43) u60 60)⟩,⟨⟨Z512,Z4952,Z512,Z512⟩,⟨(R u93 Z1488 93),Z6672,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z7767,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3314⟩,⟨⟨Z724,(R (R Z5428 u60 60) u124 124),Z724,Z724⟩,⟨Z1729,Z6843,Z1729,Z1729⟩,(R u113 Z2602 113),Z3568⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1135 88),Z6024,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u39 Z1984 39),Z7345,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2857⟩,⟨⟨(R Z295 u72 72),(R (R Z4831 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1358,Z6408,Z1358,Z1358⟩,⟨(R u108 Z2281 108),Z7580,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3169⟩,⟨⟨Z550,(R (R Z5054 u60 60) u124 124),Z550,Z550⟩,⟨(R u29 Z1506 29),Z6712,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2460 u44 44),Z7810,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3353⟩,⟨⟨Z783,(R (R Z5539 u60 60) u124 124),Z783,Z783⟩,⟨(R u107 Z1811 107),Z6869,(R u107 Z1811 107),(R u107 Z1811 107)⟩,(R (R Z2654 u20 20) u60 60),Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4747 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1186,Z6150,Z1186,Z1186⟩,⟨Z2047,(R Z7436 u80 80),Z2047,Z2047⟩,(R u88 Z2884 88)⟩,⟨⟨(R Z352 u103 103),(R (R Z4859 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1411,Z6516,Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z7631,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3242⟩,⟨⟨Z579,Z5158,Z579,Z579⟩,⟨(R u29 Z1554 29),Z6769,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3452⟩,⟨⟨Z926,(R (R Z5650 u60 60) u124 124),Z926,Z926⟩,⟨Z1847,Z7022,Z1847,Z1847⟩,Z2748,Z3680⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4766 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u29 Z1255 29),Z6260,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2158 u44 44),(R Z7462 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z2968 u60 60)⟩,⟨⟨Z488,(R (R Z4899 u8 8) u72 72),Z488,Z488⟩,⟨Z1451,Z6584,Z1451,Z1451⟩,⟨(R u45 Z2336 45),Z7735,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3278⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5234,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),Z6805,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2553 113),Z3496⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5751 u60 60) u124 124),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1871,Z7149,Z1871,Z1871⟩,Z2781,Z3771⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3854,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1105,(R Z5972 u80 80),Z1105,Z1105⟩,⟨Z1961,Z7278,Z1961,Z1961⟩,(R Z2834 u103 103)⟩,⟨⟨Z267,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),Z267,Z267⟩,⟨Z1341,(R Z6342 u80 80),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7530,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,(R u107 Z3042 107)⟩,⟨⟨Z533,Z4977,Z533,Z533⟩,⟨(R u93 Z1492 93),Z6680,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7773,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3318⟩,⟨⟨Z748,(R (R Z5451 u60 60) u124 124),Z748,Z748⟩,⟨(R Z1737 u33 33),Z6848,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2612 113),Z3582⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z6060,Z1148,Z1148⟩,⟨(R u39 Z1998 39),Z7362,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2869⟩,⟨⟨Z300,(R (R Z4839 u8 8) u72 72),Z300,Z300⟩,⟨Z1365,Z6428,Z1365,Z1365⟩,⟨(R u45 Z2297 45),Z7592,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3196⟩,⟨⟨(R u107 Z556 107),Z5091,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1510 29),Z6747,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u108 Z2478 108),Z7816,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3373⟩,⟨⟨Z790,(R (R Z5581 u60 60) u124 124),Z790,Z790⟩,⟨Z1821,Z6876,Z1821,Z1821⟩,(R u84 Z2670 84),Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4751 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z6192,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R Z2077 u103 103),(R Z7443 u80 80),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2893⟩,⟨⟨(R u65 Z434 65),(R (R Z4869 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,Z6532,Z1416,Z1416⟩,⟨(R u109 Z2322 109),Z7696,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3258⟩,⟨⟨(R u108 Z595 108),(R (R Z5175 u60 60) u124 124),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1564 29),Z6778,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2525 49),Z3458⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5677 u60 60) u124 124),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1851,(R Z7071 u80 80),Z1851,Z1851⟩,Z2755,Z3710⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4771 u8 8) u72 72),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1287 93),Z6276,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2166 108),(R Z7467 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z2982⟩,⟨⟨Z497,(R (R Z4903 u8 8) u72 72),Z497,Z497⟩,⟨(R u29 Z1468 29),Z6600,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),Z7742,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3292⟩,⟨⟨Z688,(R (R Z5255 u60 60) u124 124),Z688,Z688⟩,⟨Z1606,Z6813,Z1606,Z1606⟩,(R u113 Z2557 113),Z3505⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5811 u60 60) u124 124),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7173 u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2785,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1116 u24 24),Z5992,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1968,(R Z7302 u80 80),Z1968,Z1968⟩,(R Z2838 u103 103)⟩,⟨⟨Z281,(R (R Z4815 u8 8) u72 72),Z281,Z281⟩,⟨Z1347,(R Z6348 u80 80),Z1347,Z1347⟩,⟨(R u107 Z2241 107),Z7541,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3047 u124 124)⟩,⟨⟨Z539,Z4992,Z539,Z539⟩,⟨(R u93 Z1496 93),Z6684,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7786,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3325⟩,⟨⟨(R Z771 u80 80),(R (R Z5478 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1759 u97 97),Z6853,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2617 113),Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4734 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1169 u24 24),Z6080,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2032 39),Z7390,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u88 Z2873 88)⟩,⟨⟨(R Z321 u8 8),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1380,Z6440,Z1380,Z1380⟩,⟨(R u45 Z2303 45),Z7604,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3207⟩,⟨⟨Z566,(R (R Z5112 u60 60) u124 124),Z566,Z566⟩,⟨(R u93 Z1530 93),Z6754,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2496 49),Z7836,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3417⟩,⟨⟨(R Z799 u8 8),Z5594,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1828,Z6912,Z1828,Z1828⟩,(R u113 Z2708 113),Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4756 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z6216,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z7448 u80 80),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z455,(R (R Z4875 u8 8) u72 72),Z455,Z455⟩,⟨(R (R Z1437 u20 20) u60 60),Z6550,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2326 109),Z7706,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩,⟨⟨(R u108 Z607 108),(R (R Z5187 u60 60) u124 124),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1568 29),(R Z6784 u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2529 49),Z3464⟩,⟨⟨(R Z962 u17 17),(R (R Z5706 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1856,Z7087,Z1856,Z1856⟩,Z2769,Z3756⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4775 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1307,Z6292,Z1307,Z1307⟩,⟨(R u108 Z2176 108),(R Z7481 u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z2992⟩,⟨⟨Z504,Z4917,Z504,Z504⟩,⟨(R u29 Z1473 29),Z6616,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z7746,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3299⟩,⟨⟨Z695,(R (R Z5295 u60 60) u124 124),Z695,Z695⟩,⟨Z1629,Z6830,Z1629,Z1629⟩,(R u49 Z2577 49),Z3531⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5849,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1937,(R Z7191 u80 80),Z1937,Z1937⟩,Z2796,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3827,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1077 93),(R (R Z5867 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,Z7239,Z1946,Z1946⟩,Z2815⟩,⟨⟨(R u65 Z226 65),(R (R Z4783 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,(R Z6316 u80 80),Z1323,Z1323⟩,⟨Z2187,(R Z7487 u80 80),Z2187,Z2187⟩,(R Z2998 u124 124)⟩,⟨⟨Z509,Z4933,Z509,Z509⟩,⟨(R u93 Z1485 93),Z6660,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z7761,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z720 u80 80),(R (R Z5311 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1655 u80 80),Z6839,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2589 49),Z3559⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,Z6012,Z1131,Z1131⟩,⟨Z1975,Z7324,Z1975,Z1975⟩,Z2846⟩,⟨⟨Z292,(R (R Z4826 u8 8) u72 72),Z292,Z292⟩,⟨Z1355,Z6392,Z1355,Z1355⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7552,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z546,(R (R Z5039 u60 60) u124 124),Z546,Z546⟩,⟨(R u29 Z1503 29),Z6700,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2457 u44 44),Z7803,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3339⟩,⟨⟨Z778,(R (R Z5507 u60 60) u124 124),Z778,Z778⟩,⟨Z1765,Z6860,Z1765,Z1765⟩,(R Z2651 u20 20),Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4740 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1181 88),Z6128,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2041,(R Z7413 u80 80),Z2041,Z2041⟩,(R u88 Z2881 88)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1408,Z6504,Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z7611,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3232⟩,⟨⟨Z573,(R (R Z5145 u60 60) u124 124),Z573,Z573⟩,⟨(R u93 Z1535 93),(R Z6764 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2511 113),Z3430⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5614 u60 60) u124 124),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1842 u44 44),Z6951,(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z2731,Z3674⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4763 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z6244,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z7456 u80 80),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,Z2946⟩,⟨⟨Z478,(R (R Z4894 u8 8) u72 72),Z478,Z478⟩,⟨Z1442,Z6572,Z1442,Z1442⟩,⟨(R u45 Z2332 45),Z7711,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3272⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5226,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1583 93),(R Z6792 u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2550 113),Z3491⟩,⟨⟨Z980,(R (R Z5744 u60 60) u124 124),Z980,Z980⟩,⟨(R u108 Z1862 108),Z7144,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2778,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z5935,Z1095,Z1095⟩,⟨Z1954,Z7247,Z1954,Z1954⟩,Z2822⟩,⟨⟨Z244,(R (R Z4802 u8 8) u72 72),Z244,Z244⟩,⟨Z1335,(R Z6330 u80 80),Z1335,Z1335⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7500,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,(R Z3025 u43 43)⟩,⟨⟨Z513,Z4957,Z513,Z513⟩,⟨(R u93 Z1489 93),Z6674,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7770,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,(R Z3315 u124 124)⟩,⟨⟨Z729,Z5430,Z729,Z729⟩,⟨Z1730,Z6844,Z1730,Z1730⟩,(R u113 Z2603 113),Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1137 88),Z6028,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u39 Z1986 39),Z7353,(R u39 Z1986 39),(R u39 Z1986 39)⟩,Z2861⟩,⟨⟨(R Z296 u72 72),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1359,Z6412,Z1359,Z1359⟩,⟨(R u108 Z2283 108),Z7585,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3181⟩,⟨⟨(R u107 Z551 107),(R (R Z5055 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1507 29),Z6726,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2461 u44 44),Z7811,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3355⟩,⟨⟨Z784,(R (R Z5556 u60 60) u124 124),Z784,Z784⟩,⟨(R (R Z1814 u97 97) u103 103),Z6873,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2660,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,Z6172,Z1190,Z1190⟩,⟨Z2068,(R Z7439 u80 80),Z2068,Z2068⟩,(R u88 Z2885 88)⟩,⟨⟨Z406,(R (R Z4864 u8 8) u72 72),Z406,Z406⟩,⟨Z1412,Z6520,Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z7688,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3244⟩,⟨⟨Z582,(R (R Z5162 u60 60) u124 124),Z582,Z582⟩,⟨(R u29 Z1555 29),Z6770,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2522,Z3454⟩,⟨⟨Z927,Z5656,Z927,Z927⟩,⟨Z1848,Z7029,Z1848,Z1848⟩,Z2749,Z3684⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4767 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1278 u17 17),Z6264,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R Z2159 u44 44),(R Z7463 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z2970 u60 60)⟩,⟨⟨Z491,(R (R Z4900 u8 8) u72 72),Z491,Z491⟩,⟨(R u84 Z1453 84),Z6588,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2337 45),Z7736,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3279⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5235,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),Z6807,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2554 113),Z3498⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5780 u60 60) u124 124),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7151,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2782,Z3773⟩⟩⟩,⟨⟨⟨⟨Z35,Z3855,Z35,Z35⟩,⟨Z1112,Z5976,Z1112,Z1112⟩,⟨Z1962,Z7285,Z1962,Z1962⟩,Z2835⟩,⟨⟨(R Z268 u8 8),(R (R Z4811 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1343,(R Z6343 u80 80),Z1343,Z1343⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7531,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3043⟩,⟨⟨(R Z534 u43 43),Z4979,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u93 Z1493 93),Z6681,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z7774,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3319⟩,⟨⟨Z750,(R (R Z5461 u60 60) u124 124),Z750,Z750⟩,⟨Z1750,Z6850,Z1750,Z1750⟩,(R u113 Z2613 113),Z3585⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,Z6062,Z1160,Z1160⟩,⟨(R u39 Z2001 39),Z7372,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u88 Z2870 88)⟩,⟨⟨Z314,(R (R Z4840 u8 8) u72 72),Z314,Z314⟩,⟨Z1368,Z6430,Z1368,Z1368⟩,⟨(R u45 Z2299 45),Z7594,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3198⟩,⟨⟨(R u107 Z557 107),(R (R Z5099 u60 60) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1527 93),Z6748,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2485 u80 80),Z7817,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3375⟩,⟨⟨Z793,Z5583,Z793,Z793⟩,⟨Z1822,Z6877,Z1822,Z1822⟩,(R u84 Z2673 84),Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4753 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1229 88),Z6200,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7444 u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z440 65),(R (R Z4872 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,Z6536,Z1419,Z1419⟩,⟨(R u109 Z2323 109),Z7697,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3259⟩,⟨⟨(R u108 Z600 108),Z5176,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1565 29),(R Z6780 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2526 49),Z3460⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z5690 u60 60) u124 124),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u108 Z1852 108),(R Z7074 u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2757,Z3733⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4772 u8 8) u72 72),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1292 93),Z6280,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R Z7474 u80 80),Z2171,Z2171⟩,Z2989⟩,⟨⟨Z498,Z4904,Z498,Z498⟩,⟨(R u29 Z1469 29),Z6608,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z7743,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3293⟩,⟨⟨Z692,(R (R Z5265 u60 60) u124 124),Z692,Z692⟩,⟨Z1625,Z6815,Z1625,Z1625⟩,(R u113 Z2558 113),Z3506⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5814 u60 60) u124 124),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1924,Z7177,Z1924,Z1924⟩,Z2786,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1117 u24 24),Z5996,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1969,(R Z7305 u80 80),Z1969,Z1969⟩,Z2840⟩,⟨⟨Z282,(R (R Z4822 u8 8) u72 72),Z282,Z282⟩,⟨Z1349,Z6352,Z1349,Z1349⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7542,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u107 Z542 107),(R (R Z4999 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1498 93),Z6686,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),Z7789,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3328⟩,⟨⟨(R Z772 u80 80),(R (R Z5491 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1760 u97 97),Z6855,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2626,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4736 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1172 u24 24),Z6082,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2033 39),Z7396,(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R u88 Z2875 88)⟩,⟨⟨Z340,(R (R Z4847 u8 8) u72 72),Z340,Z340⟩,⟨Z1383,Z6444,Z1383,Z1383⟩,⟨(R u45 Z2306 45),Z7607,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3208⟩,⟨⟨Z567,Z5114,Z567,Z567⟩,⟨(R u93 Z1531 93),Z6755,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7844,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3420⟩,⟨⟨Z883,(R (R Z5595 u60 60) u124 124),Z883,Z883⟩,⟨Z1830,(R Z6938 u80 80),Z1830,Z1830⟩,(R u113 Z2713 113),Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4757 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1236 88),Z6220,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z2082 u72 72),(R Z7451 u80 80),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u113 Z2928 113)⟩,⟨⟨Z459,(R (R Z4885 u8 8) u72 72),Z459,Z459⟩,⟨(R (R Z1438 u20 20) u60 60),Z6552,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2328 109),Z7707,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3264⟩,⟨⟨(R u108 Z611 108),(R (R Z5190 u60 60) u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1569 29),(R Z6785 u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2530 49),Z3465⟩,⟨⟨(R u84 Z967 84),(R (R Z5714 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1857,Z7102,Z1857,Z1857⟩,Z2771,Z3758⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4777 u8 8) u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1309,(R Z6296 u80 80),Z1309,Z1309⟩,⟨(R u108 Z2177 108),(R Z7482 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z2993 u124 124)⟩,⟨⟨Z505,(R (R Z4918 u60 60) u124 124),Z505,Z505⟩,⟨(R u29 Z1474 29),Z6624,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),Z7747,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3300⟩,⟨⟨Z714,Z5297,Z714,Z714⟩,⟨(R Z1630 u24 24),Z6831,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2578 49),Z3538⟩,⟨⟨(R u84 Z1039 84),(R (R Z5850 u60 60) u124 124),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1939,(R Z7197 u80 80),Z1939,Z1939⟩,(R u39 Z2797 39),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R (R Z5869 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z7240,Z1948,Z1948⟩,Z2817⟩,⟨⟨(R u65 Z227 65),(R (R Z4799 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,(R Z6318 u80 80),Z1327,Z1327⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7488 u80 80),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z2999⟩,⟨⟨Z510,(R (R Z4934 u60 60) u124 124),Z510,Z510⟩,⟨(R u93 Z1486 93),Z6664,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7762,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z721 u80 80),Z5418,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,Z6840,Z1712,Z1712⟩,(R u49 Z2590 49),Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1133 88),Z6016,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1976,Z7329,Z1976,Z1976⟩,Z2851⟩,⟨⟨Z293,(R (R Z4827 u8 8) u72 72),Z293,Z293⟩,⟨Z1356,Z6396,Z1356,Z1356⟩,⟨(R u108 (R u107 Z2277 107) 108),Z7559,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u107 Z547 107),(R (R Z5048 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1504 29),Z6704,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2458 u44 44),Z7807,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3351⟩,⟨⟨Z780,(R (R Z5518 u60 60) u124 124),Z780,Z780⟩,⟨(R (R Z1789 u33 33) u43 43),Z6861,(R (R Z1789 u33 33) u43 43),(R (R Z1789 u33 33) u43 43)⟩,(R (R Z2652 u20 20) u60 60),Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4742 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1183 88),Z6140,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2042,(R Z7421 u80 80),Z2042,Z2042⟩,(R u88 Z2882 88)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4857 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1409,Z6512,Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z7618,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3234⟩,⟨⟨Z576,Z5146,Z576,Z576⟩,⟨(R u93 Z1536 93),Z6766,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2512 113),Z3434⟩,⟨⟨(R u84 Z920 84),(R (R Z5622 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1845,Z7011,Z1845,Z1845⟩,Z2734,Z3675⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4764 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z6252,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2136,(R Z7459 u80 80),Z2136,Z2136⟩,Z2952⟩,⟨⟨Z483,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z483,Z483⟩,⟨(R u84 Z1444 84),Z6580,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2333 45),Z7725,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3273⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5232 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),Z6798,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2551 113),Z3493⟩,⟨⟨(R Z988 u81 81),(R (R Z5747 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u108 Z1864 108),Z7147,(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2779,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,Z5964,Z1101,Z1101⟩,⟨Z1957,Z7260,Z1957,Z1957⟩,Z2828⟩,⟨⟨Z247,(R (R Z4804 u8 8) u72 72),Z247,Z247⟩,⟨Z1336,(R Z6340 u80 80),Z1336,Z1336⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7514,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,(R u107 Z3037 107)⟩,⟨⟨Z518,Z4970,Z518,Z518⟩,⟨(R u93 Z1490 93),Z6676,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7771,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R Z3316 u124 124)⟩,⟨⟨Z745,(R (R Z5440 u60 60) u124 124),Z745,Z745⟩,⟨(R Z1735 u33 33),Z6845,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2604 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z6046,Z1140,Z1140⟩,⟨(R u39 Z1987 39),Z7354,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2864 u24 24)⟩,⟨⟨(R Z297 u72 72),(R (R Z4836 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1360,Z6416,Z1360,Z1360⟩,⟨(R u108 Z2286 108),Z7587,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3182⟩,⟨⟨(R u107 Z554 107),Z5062,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1508 29),Z6730,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2466 108),Z7813,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3357⟩,⟨⟨Z787,Z5557,Z787,Z787⟩,⟨Z1818,Z6874,Z1818,Z1818⟩,(R u84 Z2664 84),Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4749 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,Z6180,Z1193,Z1193⟩,⟨Z2070,(R Z7440 u80 80),Z2070,Z2070⟩,(R u88 Z2886 88)⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z6524,Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z7689,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3245⟩,⟨⟨(R Z588 u44 44),Z5163,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1556 29),Z6771,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2523 49),Z3455⟩,⟨⟨(R Z934 u81 81),(R (R Z5660 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u108 Z1849 108),Z7030,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2750,Z3688⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4769 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1281 93),Z6272,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2162 u44 44),(R Z7465 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2978⟩,⟨⟨Z492,(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),Z492,Z492⟩,⟨(R u84 Z1456 84),Z6592,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2338 45),Z7738,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3280⟩,⟨⟨Z671,(R (R Z5244 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1594 93),Z6809,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2555 113),Z3500⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5786 u60 60) u124 124),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 Z1905 109),Z7158,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2783,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3857,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,Z5980,Z1113,Z1113⟩,⟨Z1963,Z7286,Z1963,Z1963⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z269 u8 8),(R (R Z4812 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1344,(R Z6344 u80 80),Z1344,Z1344⟩,⟨(R u107 Z2231 107),Z7538,(R u107 Z2231 107),(R u107 Z2231 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z536 u43 43),Z4981,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u93 Z1494 93),Z6682,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z7775,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3320⟩,⟨⟨Z767,Z5462,Z767,Z767⟩,⟨Z1751,Z6851,Z1751,Z1751⟩,(R u113 Z2614 113),Z3586⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1165,Z6068,Z1165,Z1165⟩,⟨Z2030,Z7375,Z2030,Z2030⟩,Z2871⟩,⟨⟨(R u39 Z315 39),(R (R Z4842 u8 8) u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1369,Z6432,Z1369,Z1369⟩,⟨(R u45 Z2300 45),Z7596,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3205⟩,⟨⟨Z559,Z5100,Z559,Z559⟩,⟨(R u93 Z1528 93),(R Z6749 u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),Z7833,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3382⟩,⟨⟨Z796,(R (R Z5584 u60 60) u124 124),Z796,Z796⟩,⟨Z1824,Z6880,Z1824,Z1824⟩,(R Z2675 u124 124),Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4754 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1231 88),Z6212,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z7445 u80 80),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u49 Z2907 49)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,Z6540,Z1425,Z1425⟩,⟨(R u109 Z2324 109),Z7699,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3260⟩,⟨⟨(R u108 Z601 108),Z5177,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1566 29),(R Z6782 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2527 49),Z3462⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5702 u60 60) u124 124),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u108 Z1853 108),(R Z7080 u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2762,Z3735⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4773 u8 8) u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1293 93),Z6284,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2173 108),(R Z7477 u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z2990⟩,⟨⟨Z502,Z4907,Z502,Z502⟩,⟨(R u29 Z1470 29),Z6610,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2358 109),Z7744,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3294⟩,⟨⟨Z693,(R (R Z5282 u60 60) u124 124),Z693,Z693⟩,⟨(R Z1627 u24 24),Z6817,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2575,Z3527⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5815 u60 60) u124 124),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1928,Z7180,Z1928,Z1928⟩,Z2787,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),Z6000,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1971,(R Z7306 u80 80),Z1971,Z1971⟩,Z2841⟩,⟨⟨Z283,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z283,Z283⟩,⟨Z1350,Z6360,Z1350,Z1350⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7543,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z543,(R (R Z5009 u60 60) u124 124),Z543,Z543⟩,⟨(R u93 Z1499 93),Z6688,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z7790,Z2435,Z2435⟩,Z3331⟩,⟨⟨(R Z773 u80 80),Z5492,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1761 u97 97),Z6857,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2628,Z3596⟩⟩,⟨⟨⟨Z88,(R (R Z4737 u8 8) u72 72),Z88,Z88⟩,⟨(R u88 Z1177 88),Z6084,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u39 Z2035 39),(R Z7403 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u88 Z2876 88)⟩,⟨⟨Z343,(R (R Z4848 u8 8) u72 72),Z343,Z343⟩,⟨Z1396,Z6448,Z1396,Z1396⟩,⟨(R u45 Z2312 45),Z7608,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3209⟩,⟨⟨Z568,Z5115,Z568,Z568⟩,⟨(R u93 Z1532 93),Z6756,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z7846,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3422⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5596,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1831,(R Z6941 u80 80),Z1831,Z1831⟩,(R u113 Z2714 113),Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4758 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z6224,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2083,(R Z7452 u80 80),Z2083,Z2083⟩,(R u113 Z2933 113)⟩,⟨⟨Z471,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z471,Z471⟩,⟨(R (R Z1439 u20 20) u60 60),Z6556,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2329,Z7708,Z2329,Z2329⟩,Z3266⟩,⟨⟨(R Z612 u80 80),(R (R Z5191 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1580 93),(R Z6787 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2531 49),Z3471⟩,⟨⟨(R u84 Z968 84),(R (R Z5722 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u108 Z1858 108),Z7104,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2774,Z3759⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4780 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1316,(R Z6300 u80 80),Z1316,Z1316⟩,⟨(R u108 Z2178 108),(R Z7484 u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z2994 u124 124)⟩,⟨⟨Z506,Z4920,Z506,Z506⟩,⟨(R u29 Z1477 29),Z6628,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),Z7754,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3304⟩,⟨⟨Z715,(R (R Z5304 u60 60) u124 124),Z715,Z715⟩,⟨(R Z1631 u24 24),Z6833,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u49 Z2579 49),Z3540⟩,⟨⟨(R u29 Z1044 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,(R Z7200 u80 80),Z1940,Z1940⟩,(R u39 Z2801 39),Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25071 ok25071)

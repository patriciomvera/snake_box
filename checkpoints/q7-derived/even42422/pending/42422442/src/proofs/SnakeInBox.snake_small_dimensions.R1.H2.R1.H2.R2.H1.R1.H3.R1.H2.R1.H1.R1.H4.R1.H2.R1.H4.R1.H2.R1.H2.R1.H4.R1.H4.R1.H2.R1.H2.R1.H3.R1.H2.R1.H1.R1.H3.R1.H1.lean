import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s38601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 1130537662861443182) (lf 57349)) (node (lf 11142112669538808283150) (lf 131954482479182) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535523123217) (lf 14362312790) (lf 44535523123217) (lf 44535523123217)) (node (lf 68726792429613) (lf 900825486912454720) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112711552835723) (lf 3228009) (lf 140753326931976) (lf 112711552835723)) (node (lf 35737953558569) (lf 7084324422609508073488) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430150857) (lf 954849990743326750) (lf 14430150857) (lf 14430150857)) (node (lf 1153054011731837136) (lf 1008923972597448790) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1269907) (lf 13087703092) (lf 140753058463766) (lf 1269907)) (node (lf 17114325167) (lf 9150666003643397701648) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 9371864816135868874792) (lf 17114603743) (lf 17114603743)) (node (lf 9372058511608756486326) (lf 138004547862548) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127005875298439) (lf 783720904101576748) (lf 936857579513495608) (lf 127005875298439)) (node (lf 13490512069) (lf 105565196386356) (lf 13490512069) (lf 13490512069)) (node (lf 7449927751) (lf 9371900848231422787630) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 16375832692) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3195205) (lf 114354578161672) (lf 1597579)) (node (lf 12148170899) (lf 1144037463741677664) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298454544) (lf 7379454321087469649950) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1067481769849749676) (lf 1008911877969543232) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43433863553039) (lf 3211639) (lf 17181016076) (lf 43433863553039)) (node (lf 417835) (lf 810727102998806544) (lf 417835) (lf 417835)) (node (lf 2040009) (lf 7084324435803647606824) (lf 2040009) (lf 2040009)) (node (lf 64329148440629) (lf 16844488712) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1843345) (lf 14362632278) (lf 8707755005684329529380) (lf 1843345)) (node (lf 1614019) (lf 117658348077086) (lf 1614019) (lf 1614019)) (node (lf 2105569) (lf 9372062974519473537064) (lf 2105569) (lf 2105569)) (node (lf 141303956283625) (lf 138004547862550) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57728185999369) (lf 918829992434565166) (lf 9002947964452679057476) (lf 57728185999369)) (node (lf 13758980235) (lf 117659958689846) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 8855301945472603127860) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162383) (lf 135250333057080) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3359055) (lf 13959299080) (lf 1105927)) (node (lf 134702859460773) (lf 123154966773776) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839151123) (lf 8855220868584682405918) (lf 5839151123) (lf 5839151123)) (node (lf 132507192058031) (lf 8855446071655795523656) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898509) (lf 3359103) (lf 135249460641806) (lf 44531361898509)) (node (lf 2056347) (lf 7527136352371890192400) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 8264952085320225423400) (lf 1827027) (lf 1827027)) (node (lf 1117027414004367540) (lf 17181925384) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 88255274414891845003001860) (lf 17046683715) (lf 15972810808) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 123156577386536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 9150449846254446313516) (lf 1925283) (lf 1925283)) (node (lf 2089087) (lf 16845684774) (lf 2089087) (lf 2089087))) (node (node (lf 11745468587) (lf 1008913531129298998) (lf 9076870049835984470086) (lf 11745468587)) (node (lf 130306155323589) (lf 112163608428616) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803301) (lf 9150593965840568942644) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 140750642962500) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605864921497911300) (lf 3539291) (lf 1098986069003108360) (lf 79791760605864921497911300)) (node (lf 93696104730989123407855654) (lf 9150296708473952649232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416773) (lf 9371810767442782191646) (lf 16443416773) (lf 16443416773)) (node (lf 1657386792662171728) (lf 1008923970718318670) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 46732801122323) (lf 918841536031588368) (lf 140753863868436) (lf 46732801122323)) (node (lf 4362592287) (lf 918813497142902800) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 864783495753891880) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672215) (lf 140754333827084) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1368103) (lf 1144021518340046878) (lf 134154378182736) (lf 1368103)) (node (lf 1035945575395639430) (lf 11543740460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 819750794927980590) (lf 16443580645) (lf 16443580645)) (node (lf 141304358904033) (lf 458779) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 130303739125925) (lf 1080973869248479267) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 139651667968076) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449976939) (lf 1080963973643878454) (lf 7449976939) (lf 7449976939)) (node (lf 3440941) (lf 1071971070926241872) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 1108019659154571380) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 963886881576763476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750395977) (lf 15033401440) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623227781164) (lf 8265060184905422045248) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 112711552835717) (lf 3244397) (lf 639588116658765836) (lf 112711552835717)) (node (lf 66524816023605) (lf 774698309066784784) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843415) (lf 963857189998084126) (lf 1843415) (lf 1843415)) (node (lf 7986913395) (lf 9150666047623862812768) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960965571011592206) (lf 12886237248) (lf 107763145932836) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 9372062961325334003728) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1144037465621446814) (lf 1080956277062484008) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 66528440295481) (lf 17181925396) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8486322021408760414342) (lf 918828892922937388) (lf 1044949469739221048) (lf 8486322021408760414342)) (node (lf 15638012103) (lf 116560312827956) (lf 15638012103) (lf 15638012103)) (node (lf 6912794663) (lf 9371954891426951331886) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 2097307) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 108856348950536) (lf 1409359877)) (node (lf 16308920467) (lf 86871082516496) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 9150341752166807830558) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929839) (lf 1116998269026631744) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 96216999387271) (lf 3424633) (lf 1153051256375050252) (lf 96216999387271)) (node (lf 1548459) (lf 810727106085814288) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 9371720700947792756776) (lf 761931) (lf 761931)) (node (lf 66528305913909) (lf 1269768) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 303139) (lf 15033720928) (lf 134151559610406) (lf 303139)) (node (lf 1613893) (lf 10604216350) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 7527082324569524437036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058410315284712) (lf 135250333057046) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10920940896786378424328) (lf 878301994975412276) (lf 1153049061109858372) (lf 10920940896786378424328)) (node (lf 59928820162629) (lf 12214829110) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820872) (lf 9150485879449511854132) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522833) (lf 891820488761327684) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 16509747208) (lf 4764803079)) (node (lf 134152566751396) (lf 139647641436176) (lf 134152566751396) (lf 134152566751396)) (node (lf 16309215443) (lf 7084360459103108497438) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374758) (lf 1080976068271784012) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10035389073414974177288) (lf 3473791) (lf 7674737325460087685134) (lf 10035389073414974177288)) (node (lf 4362575917) (lf 9371810759746200797200) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 7084369471799921393704) (lf 1728715) (lf 1728715)) (node (lf 69827109511283) (lf 747682759690207244) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 125905692598437) (lf 878300893987373086) (lf 108864805060676) (lf 125905692598437)) (node (lf 1630279) (lf 139649252048936) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 8265096202707324796972) (lf 1876069) (lf 1876069)) (node (lf 14093884496544365527102) (lf 891803996086911014) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15772016811) (lf 900827140743299136) (lf 1153049061915164752) (lf 15772016811)) (node (lf 130305886822541) (lf 123158724870216) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108474212521) (lf 1116991671956865076) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260709) (lf 1044943975603830854) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006739467) (lf 3440993) (lf 1044943972181000200) (lf 1006739467)) (node (lf 93696104730988573316399126) (lf 7084306408210998558736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426781003799) (lf 9371846796239801221150) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419363565) (lf 1117015860944044110) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182981059645083369476) (lf 1116999919636250640) (lf 458774) (lf 10182981059645083369476)) (node (lf 8523341879) (lf 1008885487811280912) (lf 8523341879) (lf 8523341879)) (node (lf 123160135106764) (lf 7896107275837910876200) (lf 123160135106764) (lf 123160135106764)) (node (lf 140204310421719) (lf 16845488142) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88859811084653856798556166) (lf 900812295390167080) (lf 134155988795496) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 105564793733166) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 9371765740242601426990) (lf 15906676933) (lf 15906676933)) (node (lf 141303956119745) (lf 13154607172) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 130303739076749) (lf 1144024269602144328) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 16107044942) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 9371909859828724056118) (lf 16040943787) (lf 16040943787)) (node (lf 3408175) (lf 1107999867945271376) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 140754334695542) (lf 1335429)) (node (lf 1071961176664260774) (lf 1117010368419266646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418129) (lf 139654083887216) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823949) (lf 1144019866924728384) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891648401546) (lf 3285391) (lf 9395699724) (lf 918828891648401546)) (node (lf 11511308765289750364200) (lf 7527055287578597376016) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101239497) (lf 1008893186271871006) (lf 15101239497) (lf 15101239497)) (node (lf 16577880275) (lf 1144037459111149664) (lf 16577880275) (lf 16577880275))) (node (node (lf 14966579343) (lf 13423370312) (lf 129753378816036) (lf 14966579343)) (node (lf 175926223011896) (lf 95668115193886) (lf 175926223011896) (lf 175926223011896)) (node (lf 193520556818524) (lf 954855488301465640) (lf 193520556818524) (lf 193520556818524)) (node (lf 1693419988264484920) (lf 1269782) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 22542605918217) (lf 1008900885470511148) (lf 140753863868472) (lf 22542605918217)) (node (lf 15638077641) (lf 136351522422836) (lf 15638077641) (lf 15638077641)) (node (lf 15638257831) (lf 1144009971320455214) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 114359611818040) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 1062939679260966920) (lf 4630618117)) (node (lf 31339638464533) (lf 98965710602256) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178546321) (lf 8264916051025648255006) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826438324303) (lf 9150503904843137646664) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 91268994875406) (lf 6420178585566483398790)) (node (lf 1564843) (lf 819734302253563920) (lf 1564843) (lf 1564843)) (node (lf 1007711) (lf 8264925063722461151272) (lf 1007711) (lf 1007711)) (node (lf 112434528969722038816768052) (lf 138001863180296) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1351843) (lf 16107724912) (lf 9002947947960004640806) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 98967321215016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 7084369473998944649260) (lf 1876163) (lf 1876163)) (node (lf 2089211) (lf 1130494776941264932) (lf 2089211) (lf 2089211))) (node (node (lf 127554691580068) (lf 954870335466537012) (lf 9002947965552190685254) (lf 127554691580068)) (node (lf 100344237589254090412032012) (lf 12885540928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487591464) (lf 1116991671688085556) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211543) (lf 1044942876092203076) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 114354578456584) (lf 4765048839)) (node (lf 31339772796967) (lf 6641539514444890226704) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 810734802667208734) (lf 1744981) (lf 1744981)) (node (lf 1144046262788341934) (lf 954875279510765644) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9731956877) (lf 9664225296) (lf 458772) (lf 9731956877)) (node (lf 8389107757) (lf 8265042144118633463824) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 8264961092519480180776) (lf 1663131) (lf 1663131)) (node (lf 69826975260759) (lf 882790748511567884) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99517413499013) (lf 918841536971112478) (lf 17181474884) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 105564659515436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258149) (lf 9371954890327439704108) (lf 7047258149) (lf 7047258149)) (node (lf 140204310388927) (lf 1130531060959739942) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 59926403964965) (lf 1008913531800387648) (lf 1153055658985029712) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 139651399532616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835670185) (lf 8265006136212335362102) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211559) (lf 1130537660177088582) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476787339) (lf 3539297) (lf 1044949469739221000) (lf 11476787339)) (node (lf 1107989974220161190) (lf 8264898028930557345808) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12618104422856248672278) (lf 963857187447881758) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419363537) (lf 136347764326478) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10256632915856606773254) (lf 11275624488) (lf 16509747222) (lf 10256632915856606773254)) (node (lf 12953575607) (lf 1143993478645661712) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 900812292772921384) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323383) (lf 1130534357884059662) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 96218610196615) (lf 954870334661230632) (lf 17181802604) (lf 96218610196615)) (node (lf 57729796874309) (lf 116559910174766) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 8265042160611307880494) (lf 15369543845) (lf 15369543845)) (node (lf 1157564758318907584) (lf 13959913552) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1062944631225090188) (lf 1008918479804039244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 123159530176596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930667) (lf 9371954895824997842998) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375413) (lf 1130534363923857512) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 78069083783176) (lf 1335431)) (node (lf 8781505959233624260750) (lf 1117015860944044067) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 6346436652957855711262) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994218402152652) (lf 8855401031261475225664) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 17043571204107) (lf 3482023) (lf 127552744914956) (lf 17043571204107)) (node (lf 516147) (lf 9371729694952907980816) (lf 516147) (lf 516147)) (node (lf 1745097) (lf 1116979577328959518) (lf 1745097) (lf 1745097)) (node (lf 2007157) (lf 1269883) (lf 2007157) (lf 2007157))) (node (node (lf 1843359) (lf 14227767331) (lf 17181212708) (lf 1843359)) (node (lf 565315) (lf 109961766567966) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 9150593959243499175976) (lf 1843423) (lf 1843423)) (node (lf 16712130805) (lf 108862053597206) (lf 16712130805) (lf 16712130805))) (node (node (lf 57727112241161) (lf 1144008874291871788) (lf 8707755023276515573828) (lf 57727112241161)) (node (lf 5167996939) (lf 109963377180726) (lf 5167996939) (lf 5167996939)) (node (lf 16577781959) (lf 7379562419573154644020) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 138004547862584) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 140748628738056) (lf 11074117765)) (node (lf 93089501971846011145191444) (lf 112159850332176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1080987069898621072) (lf 6715398556030482104350) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 110620845065368920025317422) (lf 1117002666804363336) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 783713206245908614) (lf 3441021) (lf 114358739402766) (lf 783713206245908614)) (node (lf 1466523) (lf 8855256889685120040976) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 7084360464600666636328) (lf 1810643) (lf 1810643)) (node (lf 136905641074869) (lf 138004279394312) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1351717) (lf 1335420) (lf 13288128568) (lf 1351717)) (node (lf 112713432342661) (lf 112161460944936) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 9150404810258172526636) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675347516) (lf 1130533259848810532) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400875) (lf 1144013272338382900) (lf 9076843028238220197958) (lf 1400875)) (node (lf 114912724082885) (lf 131954281152576) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404841) (lf 9150539922645040398388) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359007) (lf 1130534361507938372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 108862792384647) (lf 3359067) (lf 891820483057057800) (lf 108862792384647)) (node (lf 30239992635415) (lf 711647911196475408) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 819742001921966110) (lf 14295916741) (lf 14295916741)) (node (lf 62129856946257) (lf 9150593979034708475980) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114358941237388) (lf 774708755769425936) (lf 936857579513495572) (lf 114358941237388)) (node (lf 105565801316524) (lf 9371846788543219826704) (lf 105565801316524) (lf 105565801316524)) (node (lf 6510321741) (lf 7379562412976084877352) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 1130531059214909452) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8412526040113757855906) (lf 1008895937332641822) (lf 17181491270) (lf 8412526040113757855906)) (node (lf 1035945575462789314) (lf 117659287601196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 8264952088618760306734) (lf 7852564549) (lf 7852564549)) (node (lf 9445881521099197104318) (lf 1107976778201088038) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11068316684945203691532) (lf 918844288233209928) (lf 1153055660864077932) (lf 11068316684945203691532)) (node (lf 44535523106831) (lf 123158993305676) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150634525732254580904) (lf 9150485880549023481910) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424553) (lf 140754334302278) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42334217707533) (lf 3309923) (lf 1099005860212703240) (lf 42334217707533)) (node (lf 1107989974220161190) (lf 9371702673355143708688) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967038151) (lf 86869740732446) (lf 14967038151) (lf 14967038151)) (node (lf 141303419314385) (lf 1008922873085821012) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10256777044239291965446) (lf 11678277678) (lf 1044942872669356054) (lf 10256777044239291965446)) (node (lf 12819292335) (lf 8855401004873196158992) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 8265060171711282511912) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968363702) (lf 16844783636) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127004935774343) (lf 92369916493864) (lf 891820483057057848) (lf 127004935774343)) (node (lf 12101532530700077023300) (lf 136351119769646) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986815079) (lf 1008901980485697582) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 15838961772) (lf 3187075) (lf 3187075))) (node (node (lf 1433647) (lf 116561319460942) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 139652204838996) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930637) (lf 1144014369366966326) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408183) (lf 140754334580840) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 1108016360619688046) (lf 90119)) (node (lf 11142328850567594852390) (lf 136352529055822) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192783) (lf 139652339056726) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792233005) (lf 9371846814931498893376) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743109) (lf 3309929) (lf 140753863868424) (lf 95117487743109)) (node (lf 66524816023607) (lf 7527046280379342618640) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711868629) (lf 9371900839435329765406) (lf 16711868629) (lf 16711868629)) (node (lf 1153054011731804368) (lf 9371954913417183887446) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1269899) (lf 12215148598) (lf 140753863868438) (lf 1269899)) (node (lf 17114325151) (lf 1080943083728535568) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 954855485617061928) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 138004682096660) (lf 2039929) (lf 2039929))) (node (node (lf 6715398561535624495238) (lf 878297596391964716) (lf 1044943972181000248) (lf 6715398561535624495238)) (node (lf 128106595147973) (lf 109963242962996) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 8855446057362144362542) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 16846323828) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 91262015422472) (lf 7158066364012550996100)) (node (lf 16308936883) (lf 1117024657037197347) (lf 16308936883) (lf 16308936883)) (node (lf 101553901350691461164236816) (lf 756691604051656734) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1080994217999302828) (lf 9371954901322555981888) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 43433863667727) (lf 3252619) (lf 936825693676175372) (lf 43433863667727)) (node (lf 94905178124558540946620442) (lf 7822230214356251344912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1117015867253227720) (lf 7379472340983537303592) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 68727597867093) (lf 16844505096) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1843393) (lf 14362001475) (lf 11140530214) (lf 1843393)) (node (lf 1630403) (lf 123155906297886) (lf 1630403) (lf 1630403)) (node (lf 17248821457) (lf 6715398563727063498796) (lf 17248821457) (lf 17248821457)) (node (lf 17249018101) (lf 130852286480406) (lf 17249018101) (lf 17249018101))) (node (node (lf 10920724715757726105608) (lf 107214061289518) (lf 9076734940747651481668) (lf 10920724715757726105608)) (node (lf 1053954476615417994) (lf 123157516910646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66528037642281) (lf 9150449850652492824628) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375377) (lf 138005219033144) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 15570108424) (lf 1006706695)) (node (lf 103366241173668) (lf 131951059927056) (lf 103366241173668) (lf 103366241173668)) (node (lf 14430150867) (lf 9150368773764572102686) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735727) (lf 9371954905720602493000) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44531361898505) (lf 3383707) (lf 17181032462) (lf 44531361898505)) (node (lf 9224227824150015983770) (lf 864770298527350800) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 8855247895680004816936) (lf 1827019) (lf 1827019)) (node (lf 1103514964915290292) (lf 698136016963354636) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88255274414894044026257412) (lf 17047249022) (lf 16375513144) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 131952670539816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 900814491796176940) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902529118) (lf 91269867438118) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11611234443) (lf 1116999922186387510) (lf 1153056757825585222) (lf 11611234443)) (node (lf 114912724033677) (lf 13422411848) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 1008905280899776564) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178789) (lf 140754334285892) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152082650513412) (lf 3318163) (lf 1107993268392067080) (lf 9740205152082650513412)) (node (lf 93696104730989123407855638) (lf 711647914283483152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 900806792127774750) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1657386792662138960) (lf 1080981565829988430) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46732801122309) (lf 107212048023568) (lf 11006148630) (lf 46732801122309)) (node (lf 8523358271) (lf 9371864802941729341456) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 7527172394363048755240) (lf 15101305045) (lf 15101305045)) (node (lf 140204444672183) (lf 738675560569667598) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30239724216359) (lf 774711505823563816) (lf 135253889826896) (lf 30239724216359)) (node (lf 1646665) (lf 139649520484396) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 7896026214343152943150) (lf 15638241477) (lf 15638241477)) (node (lf 141304358904001) (lf 1269816) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 130303739125901) (lf 1080973874818842696) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232104501263) (lf 14227767374) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040960235) (lf 100063880265782) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 1130534362313244752) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 1130538762775740532) (lf 1106053)) (node (lf 96218744414351) (lf 1117009268907638868) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388905489) (lf 139653010145376) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873101) (lf 1008911876090347584) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 774698310208405636) (lf 3162479) (lf 9395404812) (lf 774698310208405636)) (node (lf 66524279119913) (lf 6641611572038928285712) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711868617) (lf 9371909846634584522782) (lf 16711868617) (lf 16711868617)) (node (lf 16577896691) (lf 1080987064193646688) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399830) (lf 12885450816) (lf 108862657576996) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 1143993478646038544) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1116985074618318888) (lf 1843297) (lf 1843297)) (node (lf 66528306077753) (lf 90170355646486) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8486322024707295297670) (lf 918841537910636588) (lf 1098992666072973368) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 117659824472116) (lf 14027399365) (lf 14027399365)) (node (lf 16040927463) (lf 9372026949020989390894) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 2097403) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 114354578178056) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 92368640737296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556881) (lf 756691607138664478) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574799) (lf 1144019866925105216) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 96217938927759) (lf 3449251) (lf 9529622542) (lf 96217938927759)) (node (lf 1548443) (lf 7084369458605781860368) (lf 1548443) (lf 1548443)) (node (lf 1007709) (lf 6641611585233067819048) (lf 1007709) (lf 1007709)) (node (lf 68727329300533) (lf 2056200) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 319523) (lf 15033172035) (lf 135251071254566) (lf 319523)) (node (lf 46734412161093) (lf 139648580960286) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 810742496161595436) (lf 1892581) (lf 1892581)) (node (lf 2056315) (lf 138005219033110) (lf 2056315) (lf 2056315))) (node (node (lf 128104447402149) (lf 864790095440904244) (lf 9003074065242245660740) (lf 128104447402149)) (node (lf 44535388872717) (lf 139650191573046) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820840) (lf 8265060178308352278580) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195157) (lf 1130512371275055172) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 2097160) (lf 4764852231)) (node (lf 1098981675319574692) (lf 6198817656675055681552) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430134419) (lf 810734799580200990) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 1144026463994495052) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1225023080250851340) (lf 3506559) (lf 1153035863346249742) (lf 1225023080250851340)) (node (lf 8389140541) (lf 7527172381168909221904) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 7379517376979811090472) (lf 2056403) (lf 2056403)) (node (lf 69827109511255) (lf 10403020812) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 99517145063557) (lf 878301993499017246) (lf 114362363281476) (lf 99517145063557)) (node (lf 47834058006599) (lf 95669054717996) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 8855446056262632734764) (lf 7315726437) (lf 7315726437)) (node (lf 115457101795695841518534718) (lf 1130512369261789222) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8633859947400709554314) (lf 918841539252813888) (lf 1153051260938453072) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 131954818023496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 1144013269855338548) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 1130531063107223622) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5033287691) (lf 3473761) (lf 1098987168514752520) (lf 5033287691)) (node (lf 135801968418983) (lf 7379454313390888255504) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 918821190637289502) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107217) (lf 1144037459110920270) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47830836371475) (lf 10940039198) (lf 13288128534) (lf 47830836371475)) (node (lf 4228243487) (lf 1080943082922950672) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 8265042157312772997160) (lf 1826911) (lf 1826911)) (node (lf 140204310421687) (lf 1130512367651176462) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88859811120682653817520134) (lf 918826688060915747) (lf 135255500439656) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 109962840309806) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 864786791201767470) (lf 15906676901) (lf 15906676901)) (node (lf 141303419248833) (lf 16845930564) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 130304812884109) (lf 112161125417036) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364581849158054887438) (lf 16643981390) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15772246187) (lf 8855446061760190873654) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 140751448268880) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 9395339272) (lf 1597573)) (node (lf 1071952929991475342) (lf 1144031966183538774) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192777) (lf 16644014200) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 9150539929242110165056) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891447050372) (lf 3375473) (lf 107761535320076) (lf 918828891447050372)) (node (lf 516157) (lf 783705505234534416) (lf 516157) (lf 516157)) (node (lf 16711950549) (lf 9371954882630858309662) (lf 16711950549) (lf 16711950549)) (node (lf 16577880243) (lf 9372063014101892137072) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552459918) (lf 13691805772) (lf 130852890460196) (lf 999903581552459918)) (node (lf 17248559295) (lf 98966650126366) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348688) (lf 9371900844932887904296) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988130267192) (lf 2056214) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 57727112241189) (lf 1008913530458210348) (lf 140753998102584) (lf 57727112241189)) (node (lf 1044949476249747652) (lf 12080611380) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577847527) (lf 7379517383576880857140) (lf 16577847527) (lf 16577847527)) (node (lf 3211529) (lf 138002668585016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 140748494503944) (lf 2483200005)) (node (lf 64325255864357) (lf 100065222246416) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898653896) (lf 774706005648179230) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 69826438291535) (lf 963880277192065096) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 711647915559436422) (lf 3375485) (lf 9529917454) (lf 711647915559436422)) (node (lf 1564827) (lf 7822239221555506102288) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 9150368779262130241576) (lf 680011) (lf 680011)) (node (lf 136905641320629) (lf 138001997414408) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1368227) (lf 16643981347) (lf 1153035864956862502) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 100066832859176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 819749695416352812) (lf 1876131) (lf 1876131)) (node (lf 2056435) (lf 11007123492) (lf 2056435) (lf 2056435))) (node (node (lf 127554691580068) (lf 1080962877555081268) (lf 9076734941847163109446) (lf 127554691580068)) (node (lf 100344827885064449117683724) (lf 116561118134336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205353373736) (lf 98964368638004) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277079) (lf 1130531062973005892) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 127550328602632) (lf 11208351879)) (node (lf 31339772698647) (lf 6715326490739862650896) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 9371756724247253647390) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144045712696983726) (lf 9371900864724097204300) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114908697059469) (lf 13087408144) (lf 2097172) (lf 114908697059469)) (node (lf 12953559221) (lf 8855337954478412857360) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 9150404808059149271080) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975260727) (lf 891797947766325260) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125906229502117) (lf 107212987547678) (lf 114362497499206) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 112161729380396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 9150666019036560490540) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099734106334) (lf 1130533259983028262) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 59926403964941) (lf 1080971125838446656) (lf 1153056758496673872) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 13690847308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063176) (lf 8855301946572114755638) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260711) (lf 1107994370387132486) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13624270987) (lf 3162467) (lf 1098992666072973320) (lf 13624270987)) (node (lf 135252682399922) (lf 8855193839290336739344) (lf 135252682399922) (lf 135252682399922)) (node (lf 12618104422856248573974) (lf 1008893184392675358) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303419347177) (lf 1144050653250650190) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256777031044682629126) (lf 13087604776) (lf 2097174) (lf 10256777031044682629126)) (node (lf 12953575599) (lf 954842294161932304) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 9371846801737359360040) (lf 6510338079) (lf 6510338079)) (node (lf 140204310192311) (lf 137999715434516) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005338443943) (lf 1008913530189774888) (lf 17181818990) (lf 127005338443943)) (node (lf 44535120437257) (lf 117659421818926) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 918829986730311726) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9482770504547611443392) (lf 16846028880) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1062952877763674252) (lf 1080976073842098252) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 131955623329876) (lf 1712209) (lf 1712209)) (node (lf 68726792478765) (lf 9150666024534118629430) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391797) (lf 1130537662458789992) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 936826793187459080) (lf 1597575)) (node (lf 1466419) (lf 1117015863829921888) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487368) (lf 6420223629252828135454) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1080994218402152620) (lf 963875881695756352) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 43431850270727) (lf 3506545) (lf 129751768203276) (lf 43431850270727)) (node (lf 516139) (lf 6715425569931664982032) (lf 516139) (lf 516139)) (node (lf 2040021) (lf 9372062969021915398174) (lf 2040021) (lf 2040021)) (node (lf 66528306159669) (lf 138005084799003) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12953313425) (lf 14228414548) (lf 1044925280483213348) (lf 12953313425)) (node (lf 581699) (lf 112160789856286) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 1008898683830009896) (lf 1843421) (lf 1843421)) (node (lf 141303956300009) (lf 114359611818006) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 31338833158153) (lf 878300895061114926) (lf 9002902928456405270596) (lf 31338833158153)) (node (lf 5302214667) (lf 112162400469046) (lf 5302214667) (lf 5302214667)) (node (lf 16577781927) (lf 864790089736650804) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 130852286480440) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 458760) (lf 13221601413)) (node (lf 93091568025198314593337380) (lf 9664315408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609772716176) (lf 783713201815928862) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203907735787) (lf 109959484915784) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 783713206178758790) (lf 3473789) (lf 127552879132686) (lf 783713206178758790)) (node (lf 2056371) (lf 9150404794865009737744) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 7379508369780556333096) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 138004682096648) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29140078370853) (lf 1015875) (lf 13959299128) (lf 29140078370853)) (node (lf 125908377247941) (lf 11274928168) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 9371765739143089799212) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675216444) (lf 1130537657895387172) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3154485291) (lf 900827140072210486) (lf 1153049061244076102) (lf 3154485291)) (node (lf 114912724082829) (lf 136352327729216) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 954862085371232308) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408159) (lf 1130537660042870852) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926016521) (lf 3391835) (lf 936856480001851400) (lf 40134926016521)) (node (lf 65424633258007) (lf 7822131135164449013776) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416787) (lf 864777995108745246) (lf 16443416787) (lf 16443416787)) (node (lf 62129856913489) (lf 1008918475039309900) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 810737552788455440) (lf 1044943972181000212) (lf 1204243)) (node (lf 1564735) (lf 918813494055895056) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 8265006128515753967656) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 1098963530625744908) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8412490009117514285188) (lf 1008913529518686238) (lf 127557308317776) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 123156845821996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 9150395804158429397038) (lf 7852564517) (lf 7852564517)) (node (lf 9408965512754617893054) (lf 1130538757541249062) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11068532865973856059428) (lf 109964249645128) (lf 1153056760912593012) (lf 11068532865973856059428)) (node (lf 61028331806735) (lf 131955086458956) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579047833768) (lf 900819989354315830) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457321) (lf 1044949473161969744) (lf 3457321) (lf 3457321)))) (node (node (node (lf 81000834017446539126980612) (lf 3342691) (lf 1108013059601661960) (lf 81000834017446539126980612)) (node (lf 35737953558581) (lf 6420241635954756255760) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650887) (lf 1144001175227056158) (lf 16577650887) (lf 16577650887)) (node (lf 9445818464107210014928) (lf 9371954912317672259668) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269787) (lf 13087653934) (lf 1044949469739221014) (lf 1269787)) (node (lf 12819292319) (lf 8855446040869469945872) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 8855355982071061905448) (lf 8523604047) (lf 8523604047)) (node (lf 9372063017957968232630) (lf 107762541953044) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 100617059360903) (lf 107213659013160) (lf 936856480001851448) (lf 100617059360903)) (node (lf 12101424440460528091144) (lf 11677958190) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047274567) (lf 1116988373153202222) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 16846258284) (lf 3195139) (lf 3195139))) (node (node (lf 61026049810471) (lf 117660831105102) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523155985) (lf 123159664394326) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930605) (lf 900825483825446976) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424567) (lf 1130537662727225452) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 1130538762373087342) (lf 155655)) (node (lf 11142328842320922066958) (lf 13087244366) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750412305) (lf 131956428636256) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016382146554406048989228) (lf 918839882334961728) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787525) (lf 3342697) (lf 140753998102536) (lf 112709673787525)) (node (lf 66524279136297) (lf 774698305979777040) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761493) (lf 8265105202209998159902) (lf 1761493) (lf 1761493)) (node (lf 1153054011597586640) (lf 9150666042126304673878) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1302559) (lf 13087719478) (lf 91270471270436) (lf 1302559)) (node (lf 1581121) (lf 9372026932528314974224) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 963862685006020648) (lf 14967038111) (lf 14967038111)) (node (lf 66528440393833) (lf 138005084798996) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8486322024707362447522) (lf 810742501865848876) (lf 1062958370958917688) (lf 8486322024707362447522)) (node (lf 14027399367) (lf 112162266251316) (lf 14027399367) (lf 14027399367)) (node (lf 7986798663) (lf 9150593962542034059310) (lf 7986798663) (lf 7986798663)) (node (lf 3416479) (lf 16510050422) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3260741) (lf 180232) (lf 1089541)) (node (lf 12282388627) (lf 131954482577520) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 8264898036627138740254) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 1080969472007602240) (lf 1957999) (lf 1957999))) (node (node (lf 81604190059559036492267526) (lf 3342711) (lf 8560172032700990390284) (lf 81604190059559036492267526)) (node (lf 1564861) (lf 8855247882485865283600) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 7822194198753371848744) (lf 778333) (lf 778333)) (node (lf 68727597867061) (lf 91269867290632) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15101075601) (lf 14362894422) (lf 114360350015526) (lf 15101075601)) (node (lf 1663171) (lf 131951999451166) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 8264925065921484406828) (lf 843877) (lf 843877)) (node (lf 16712114409) (lf 138004682096662) (lf 16712114409) (lf 16712114409))) (node (node (lf 10920940888539839889416) (lf 1116999921649516590) (lf 1153035866970128452) (lf 10920940888539839889416)) (node (lf 1679437) (lf 131953610063926) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 864790092823658548) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457297) (lf 17181139000) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3457359) (lf 15972810760) (lf 1543577607)) (node (lf 1098981675319574692) (lf 136349106503696) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16309199059) (lf 783713204902936606) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 954875276826361932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361882121) (lf 3408255) (lf 936826793187803150) (lf 44531361882121)) (node (lf 1548349) (lf 7822284257551779889168) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 810740300225347624) (lf 2056415) (lf 2056415)) (node (lf 1117027413064843444) (lf 85221546573836) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 99517413531813) (lf 774708756708950046) (lf 16509747256) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 136350717116456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 8265060173910305767468) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902529086) (lf 137999849816102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15772000427) (lf 1144014371850010678) (lf 9003056057440805912656) (lf 15772000427)) (node (lf 121510062301325) (lf 116561655005256) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388457) (lf 9371954894725486215220) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195173) (lf 936857584546742342) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152083120300038) (lf 3375457) (lf 140750642249736) (lf 9740205152083120300038)) (node (lf 93696104703966975552176150) (lf 9371657637358869921808) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 7896107270340352737310) (lf 1761367) (lf 1761367)) (node (lf 1657386792527921232) (lf 1144031961552699470) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1243022085866012676) (lf 963877532305375248) (lf 11140382742) (lf 1243022085866012676)) (node (lf 4228309039) (lf 954842291477528592) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 900812289685913640) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440055) (lf 747682759824424974) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 30239724199943) (lf 878296496611885096) (lf 17181573200) (lf 30239724199943)) (node (lf 44535120453701) (lf 98967723868206) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 8264961095818015064110) (lf 15638241445) (lf 15638241445)) (node (lf 141304358772929) (lf 1007672) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 103915460010125) (lf 1117002671837872200) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197523471) (lf 14362001486) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 1144014369366589494) (lf 15906726059) (lf 15906726059)) (node (lf 3506477) (lf 1098992668690514000) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 140753864188020) (lf 1138821)) (node (lf 131403384938639) (lf 116561319788628) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 136355548954736) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 1080969471202017344) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918813498284261508) (lf 3211631) (lf 90169349013516) (lf 918813498284261508)) (node (lf 66524816023593) (lf 6715398548333900709904) (lf 66524816023593) (lf 66524816023593)) (node (lf 1761481) (lf 8855446048566051340318) (lf 1761481) (lf 1761481)) (node (lf 16443662547) (lf 1117015861212676192) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960982613777399822) (lf 13087801408) (lf 114360215797796) (lf 10551960982613777399822)) (node (lf 175926223028284) (lf 92369580261406) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 1144006672785195048) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583272) (lf 91269867290646) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1384489) (lf 94568939372588) (lf 140751447654456) (lf 1384489)) (node (lf 128107132035269) (lf 123157382692916) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1116988373421981742) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 138001863180344) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 127550328324104) (lf 4630585349)) (node (lf 1482805) (lf 94567664025616) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 9371702681051725103134) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826572574767) (lf 918844280381472840) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938911371) (lf 3539321) (lf 9529638926) (lf 96217938911371)) (node (lf 2056381) (lf 7379517363785671557136) (lf 2056381) (lf 2056381)) (node (lf 761883) (lf 7379481348182792060968) (lf 761883) (lf 761883)) (node (lf 68727329169461) (lf 10402332680) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 352291) (lf 15033983072) (lf 17181229094) (lf 352291)) (node (lf 97926090784102505085681668) (lf 94569274638376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 8264952087519248678956) (lf 1925349) (lf 1925349)) (node (lf 1024123) (lf 17181925398) (lf 1024123) (lf 1024123))) (node (node (lf 11342758052) (lf 900827139937992756) (lf 1153051260133146692) (lf 11342758052)) (node (lf 59928820162573) (lf 109964048269376) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 1008905279020580916) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277077) (lf 936856485035114564) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3211601) (lf 107756703383560) (lf 2617434119)) (node (lf 134153036538020) (lf 6346391609265000529936) (lf 134153036538020) (lf 134153036538020)) (node (lf 16309182611) (lf 8264952079822667284510) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 8265096220299510841420) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1225023080250851336) (lf 3539327) (lf 1153051256509267982) (lf 1225023080250851336)) (node (lf 4094074925) (lf 900799095546380304) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 7822239234749645635624) (lf 1728667) (lf 1728667)) (node (lf 69827109511223) (lf 16845471756) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125906229469349) (lf 878307491057238046) (lf 127556503011396) (lf 125906229469349)) (node (lf 56630687948871) (lf 98967589650476) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852597349) (lf 9150593961442522431532) (lf 7852597349) (lf 7852597349)) (node (lf 141304358953199) (lf 1130517866820010022) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1417261) (lf 107215269249088) (lf 1153052360450097232) (lf 1417261)) (node (lf 8117504253868195217548) (lf 136352864600136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803241) (lf 7379562420672666271798) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326245) (lf 1130533262130511942) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597722763) (lf 3490145) (lf 1107994367903711240) (lf 9597722763)) (node (lf 135802505322663) (lf 7527028265980833103888) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248672326) (lf 918821193724297246) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303419363561) (lf 1117024657037197390) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47832446984211) (lf 10603749406) (lf 13959299094) (lf 47832446984211)) (node (lf 8523341871) (lf 1116971880478785552) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 8855337967672552390696) (lf 6510338135) (lf 6510338135)) (node (lf 135805995245751) (lf 1130517865209397262) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88859811120685952352403462) (lf 918841537642201128) (lf 17181769832) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 112161863598126) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 8265006131814288850990) (lf 16443547845) (lf 16443547845)) (node (lf 1157564758855909600) (lf 13288824902) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 846771849111306380) (lf 112163272900684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 1015886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 9150593966940080570422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 140754334384208) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 76969572139016) (lf 1138823)) (node (lf 1071961176664260750) (lf 1080987066810892384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750363153) (lf 139654620758136) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057627309) (lf 954868682440998976) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891648401540) (lf 3408241) (lf 108861046964236) (lf 918828891648401540)) (node (lf 499755) (lf 8855220860888101011472) (lf 499755) (lf 499755)) (node (lf 1843413) (lf 9150666011339979096094) (lf 1843413) (lf 1843413)) (node (lf 16309182643) (lf 85221547401228) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302673) (lf 639043) (lf 134151425392676) (lf 1302673)) (node (lf 17248559293) (lf 100066161770526) (lf 17248559293) (lf 17248559293)) (node (lf 193520556818512) (lf 8265105207707556298792) (lf 193520556818512) (lf 193520556818512)) (node (lf 141303956300021) (lf 16844783638) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 31338833174537) (lf 1080971124496269356) (lf 7674737355146901635140) (lf 31338833174537)) (node (lf 1663051) (lf 139650057355316) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 7822239241346715402292) (lf 16040911047) (lf 16040911047)) (node (lf 3227913) (lf 127553751547960) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 11140382728) (lf 4630683653)) (node (lf 64325255864341) (lf 105562780467216) (lf 64325255864341) (lf 64325255864341)) (node (lf 1008921229187940496) (lf 9371720695450234617886) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69826438094895) (lf 1008916274136858696) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 783705509597364358) (lf 3391869) (lf 107761669537806) (lf 783705509597364358)) (node (lf 2056383) (lf 7896026197850478526480) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 9371729708147047514152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134706483601589) (lf 138002668584968) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1400995) (lf 16644333688) (lf 1153049059096592422) (lf 1400995)) (node (lf 117111747322053) (lf 105564391079976) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 8264961094718503436332) (lf 1925351) (lf 1925351)) (node (lf 2056427) (lf 16845668388) (lf 2056427) (lf 2056427))) (node (node (lf 15570641062) (lf 1116999922052169780) (lf 1153035867104346182) (lf 15570641062)) (node (lf 100344827939109294114947084) (lf 117660629778496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803303) (lf 1144013269854961716) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293463) (lf 1130533261996294212) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 129749620293640) (lf 13355835527)) (node (lf 65424767508519) (lf 7084261372214724771856) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 8264961087021922041886) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 8855401037858544992332) (lf 1974385) (lf 1974385))) (node (node (lf 14026940559) (lf 878288798419763216) (lf 891820483057057812) (lf 14026940559)) (node (lf 12953559213) (lf 9150485859658302554128) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 819747499480105000) (lf 1810525) (lf 1810525)) (node (lf 69826975162455) (lf 936833944040112140) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 125906229436549) (lf 954870333990141982) (lf 127556637229126) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 11543363628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 9372026947921477763116) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099734106302) (lf 1071947981182058534) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 33538124849165) (lf 1116998271643877440) (lf 1153055660595642472) (lf 33538124849165)) (node (lf 8707854109071898083468) (lf 116561923440716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063144) (lf 864791192335286326) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309863) (lf 1130538759688732742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7453250302387237781643) (lf 3195235) (lf 1107999865461932040) (lf 7453250302387237781643)) (node (lf 135252212596902) (lf 9150341744470226436112) (lf 135252212596902) (lf 135252212596902)) (node (lf 14430134471) (lf 1080950779504345118) (lf 14430134471) (lf 14430134471)) (node (lf 132507057856721) (lf 8855446078252865290324) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777044239291965458) (lf 11544059948) (lf 17180327958) (lf 10256777044239291965458)) (node (lf 12953575583) (lf 9371900831738748370960) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 7822338313941447966760) (lf 6376054863) (lf 6376054863)) (node (lf 135805189939383) (lf 1269780) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100616656707719) (lf 1080956280485314600) (lf 17181868148) (lf 100616656707719)) (node (lf 57729259970569) (lf 123156980039726) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 8855355985369596788782) (lf 1892455) (lf 1892455)) (node (lf 1157561459784024256) (lf 15570526312) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 8707709974640019669132) (lf 112163273277516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 136353669906516) (lf 44535523156041) (lf 44535523156041)) (node (lf 59930564993069) (lf 9372026953419035902006) (lf 59930564993069) (lf 59930564993069)) (node (lf 3424565) (lf 1108013062084804712) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 107756703088648) (lf 1204363)) (node (lf 3691421747) (lf 1117015865977405536) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 6641584558137745408030) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8855504637150434525356) (lf 8855446067257749012544) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25840603766799) (lf 3178869) (lf 130851279847436) (lf 25840603766799)) (node (lf 516123) (lf 7084360451406527102992) (lf 516123) (lf 516123)) (node (lf 1843401) (lf 1144001175227432990) (lf 1843401) (lf 1843401)) (node (lf 68727329415253) (lf 138005219033115) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15100797073) (lf 14228676692) (lf 8707745998485074772004) (lf 15100797073)) (node (lf 614467) (lf 10603839518) (lf 614467) (lf 614467)) (node (lf 17248821457) (lf 9371954888128416448552) (lf 17248821457) (lf 17248821457)) (node (lf 17249018103) (lf 127553751547926) (lf 17249018103) (lf 17249018103))) (node (node (lf 57728185999397) (lf 900815587817930787) (lf 1153030369411907652) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 12214452278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 7822284277342989189172) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 138004682096696) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13153894408) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 116557896908816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 7822203200455068467230) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 1144024264971239496) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 3506557) (lf 130851414065166) (lf 1187857)) (node (lf 1400987) (lf 819734305340571664) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 7527082322370501181480) (lf 2056413) (lf 2056413)) (node (lf 1117027414004498644) (lf 138005084798984) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88255274414894044227608610) (lf 1597564) (lf 15570108472) (lf 88255274414894044227608610)) (node (lf 117111747289221) (lf 116559507521576) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 7896071249239915102252) (lf 1990891) (lf 1990891)) (node (lf 14020088513050138345532) (lf 140754334023716) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7181033515) (lf 107214598160438) (lf 9003074066341757288518) (lf 7181033515)) (node (lf 130305886871693) (lf 12885917760) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835915945) (lf 9371900851529957670964) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440927) (lf 1107993270875504708) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740061023700435124228) (lf 3440987) (lf 1044942872669356040) (lf 9740061023700435124228)) (node (lf 65424633159703) (lf 8264852992934283558928) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804037) (lf 7896071241543333707806) (lf 14832804037) (lf 14832804037)) (node (lf 62129722695761) (lf 9150666036628746534988) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 878307490117713936) (lf 1098992666072973332) (lf 1543675923)) (node (lf 4362592311) (lf 8855355968876922372112) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 8855301938875533361192) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538359) (lf 1130537656284774412) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8412526037914533249156) (lf 1116999920575774750) (lf 129756331606096) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 131952938975276) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 7084369475098456277038) (lf 6778560549) (lf 6778560549)) (node (lf 141304358969585) (lf 140748629696550) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11068532865973856059404) (lf 954873085252239432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028197556295) (lf 136353133035596) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150666052578913616040) (lf 9371846809433940754486) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309867) (lf 1130531063778312272) (lf 3309867) (lf 3309867)))) (node (node (node (lf 95117487743115) (lf 3178857) (lf 140753058463752) (lf 95117487743115)) (node (lf 31339772813353) (lf 6641602564839673528336) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951430) (lf 8855392005370522796062) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731837160) (lf 8855446079352376918102) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 253979) (lf 12080021539) (lf 1098992666072973334) (lf 253979)) (node (lf 17114325175) (lf 9150593946049359642640) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 9150503887250951602216) (lf 6375989279) (lf 6375989279)) (node (lf 9150697582724241866934) (lf 138001863180308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127005875364007) (lf 1144006675268616232) (lf 1044942872669356088) (lf 127005875364007)) (node (lf 12101532530700077023240) (lf 139649654702126) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047274535) (lf 1144009971320078382) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 15973179502) (lf 3219847) (lf 3219847))) (node (node (lf 61026049810447) (lf 123156241842254) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412361) (lf 131955757547606) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722466349) (lf 8265042170506912530496) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473719) (lf 140754334613612) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286739) (lf 3359035) (lf 140753461534830) (lf 286739)) (node (lf 11142328850567594852366) (lf 139651063988302) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434513) (lf 136354475212896) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824881924623630434348) (lf 7822338327135587500096) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 112711552868493) (lf 3195245) (lf 78074720927756) (lf 112711552868493)) (node (lf 35737953542185) (lf 8855211853688846254096) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711950551) (lf 8855401012569777553438) (lf 16711950551) (lf 16711950551)) (node (lf 1990771) (lf 9372026971011221946454) (lf 1990771) (lf 1990771))) (node (node (lf 10551816850382935736334) (lf 12885426211) (lf 11006312484) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 1116971880747565072) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587295) (lf 1008898681950814248) (lf 17114587295) (lf 17114587295)) (node (lf 66528440393785) (lf 17181138964) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8486285992611741450374) (lf 878300894926897196) (lf 140750776483896) (lf 8486285992611741450374)) (node (lf 128107132035271) (lf 12080234548) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 1008901982364893230) (lf 7986798631) (lf 7986798631)) (node (lf 3449251) (lf 16846340214) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3293509) (lf 107756703105032) (lf 872488965)) (node (lf 16308953267) (lf 1144050657881211000) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 8855193846986918133790) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826572574827) (lf 9372026958916594040896) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 96216999387275) (lf 3375481) (lf 1153035863212032012) (lf 96216999387275)) (node (lf 1548467) (lf 9150395787665754980368) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 8264916056523206393896) (lf 761939) (lf 761939)) (node (lf 66528306044981) (lf 137999849668616) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 123158188507280) (lf 15033172003) (lf 127554489745446) (lf 123158188507280)) (node (lf 1728707) (lf 136350046027806) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 7084360466799689891884) (lf 876645) (lf 876645)) (node (lf 17249018089) (lf 138005084798998) (lf 17249018089) (lf 17249018089))) (node (node (lf 10920940896786378440712) (lf 1144009973803499566) (lf 9076843027138708570180) (lf 10920940896786378440712)) (node (lf 59928551710789) (lf 136351656640566) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500509225) (lf 900818886755680308) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490065) (lf 17181925432) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 16375513096) (lf 2617319431)) (node (lf 134153036538034) (lf 9664692240) (lf 134153036538034) (lf 134153036538034)) (node (lf 14295916691) (lf 9371729702649489375262) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 1008918473160114252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1224988445433233416) (lf 3441023) (lf 7674728318260832927758) (lf 1224988445433233416)) (node (lf 4362575925) (lf 864770301614358544) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 9371756729744811786280) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 738675560435449868) (lf 2023543) (lf 2023543))) (node (node (lf 95119098552453) (lf 878297595452440606) (lf 2097208) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 11275305000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 1008900880974069804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544902398014) (lf 1130511269750145062) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745452171) (lf 1144021519950659638) (lf 9076843033735778336848) (lf 11745452171)) (node (lf 130306155323533) (lf 117661166649416) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899561) (lf 1080962874937835572) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227941) (lf 1130517868967493702) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152083120300036) (lf 3408225) (lf 936857579513495560) (lf 9740205152083120300036)) (node (lf 93696104730989123407757334) (lf 6420223621556246741008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 8855337962174994251806) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107241) (lf 1080987063388209230) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243039678052057092) (lf 1080971122617221136) (lf 891803990382395414) (lf 1243039678052057092)) (node (lf 4228309023) (lf 963849490866487312) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 7822320299542938452008) (lf 14832804045) (lf 14832804045)) (node (lf 136905775308983) (lf 10403037198) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 56628540203047) (lf 819747494782369827) (lf 130857453863016) (lf 56628540203047)) (node (lf 57729259987013) (lf 100067235512366) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 9150404811357684154414) (lf 16443613413) (lf 16443613413)) (node (lf 141303956250817) (lf 2056248) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 130304812884133) (lf 109964250021960) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 15033172046) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 8855401025763917086774) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 1130537660848177232) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 140754334679156) (lf 1204357)) (node (lf 855780147877691534) (lf 1080981571400237142) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395921) (lf 16107143280) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307900154029) (lf 1116998268757852224) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046280383705464964) (lf 3244399) (lf 91268860657676) (lf 7527046280383705464964)) (node (lf 11511056563710617616424) (lf 7379481334988652527632) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2040023) (lf 9150593953745941037086) (lf 2040023) (lf 2040023)) (node (lf 16443662515) (lf 9372063005305799114848) (lf 16443662515) (lf 16443662515))) (node (node (lf 86441664369572064459407374) (lf 13422362691) (lf 127554355527716) (lf 86441664369572064459407374)) (node (lf 175926223028280) (lf 94568603549726) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 8855392010868080934952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583224) (lf 137999849668630) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 31338833174565) (lf 107213927071788) (lf 140753058463800) (lf 31338833174565)) (node (lf 15638012101) (lf 131953475846196) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 9372062977818008420398) (lf 15638257863) (lf 15638257863)) (node (lf 3383707) (lf 138001997414456) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 11006148616) (lf 2483134469)) (node (lf 64324987412517) (lf 95667175669776) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353737) (lf 774706002561171486) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856700463) (lf 8855355999663247949896) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911367) (lf 3187075) (lf 90169483231246) (lf 96217938911367)) (node (lf 1564851) (lf 7527091316375616405520) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 783718699374067752) (lf 778315) (lf 778315)) (node (lf 64328208916533) (lf 16844783624) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 417827) (lf 16107462768) (lf 140748628885542) (lf 417827)) (node (lf 97926681079912863791333380) (lf 95668786282536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 810742499248603180) (lf 1990885) (lf 1990885)) (node (lf 1040507) (lf 747687708499165220) (lf 1040507) (lf 1040507))) (node (node (lf 127554691580068) (lf 107214463942708) (lf 8560226107782356140102) (lf 127554691580068)) (node (lf 59928551661581) (lf 112163071557696) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751456828358694338600) (lf 1080962874132250676) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162391) (lf 1130517868833275972) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 108856349229064) (lf 4764917767)) (node (lf 1499191) (lf 6420178585559972954128) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 9150395795362336374814) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788374702) (lf 8855392030659290234956) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1225023080250834952) (lf 10939924496) (lf 11006148628) (lf 1225023080250834952)) (node (lf 8389107765) (lf 7822320286348798918672) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 7896026211044618059816) (lf 2056395) (lf 2056395)) (node (lf 66528440148023) (lf 85221546852364) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125905424130181) (lf 900827138461597726) (lf 134153572876356) (lf 125905424130181)) (node (lf 47834057990151) (lf 100067101294636) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258181) (lf 1008900882853265452) (lf 7047258181) (lf 7047258181)) (node (lf 141304358887647) (lf 1044926383417786406) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 24741897609229) (lf 954868685058244672) (lf 9076897076931306881104) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 13422788680) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789159081) (lf 864791189248278582) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162407) (lf 1130534361642156102) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624254603) (lf 3514795) (lf 140750776483848) (lf 13624254603)) (node (lf 104465887019174) (lf 756683907470262288) (lf 104465887019174) (lf 104465887019174)) (node (lf 12617996332616565440534) (lf 954849988058923038) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507192074449) (lf 1144046255204073550) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832447049751) (lf 13087522846) (lf 15570108438) (lf 47832447049751)) (node (lf 8523341855) (lf 79173159338000) (lf 8523341855) (lf 8523341855)) (node (lf 6510338127) (lf 9150485872852442087464) (lf 6510338127) (lf 6510338127)) (node (lf 140204310323415) (lf 1130531059349127182) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100617059377319) (lf 107213658636328) (lf 135255768875116) (lf 100617059377319)) (node (lf 57729259986953) (lf 11677581358) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 9150449847353957941294) (lf 16443547813) (lf 16443547813)) (node (lf 1157564758855778496) (lf 16845946950) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1062952877763674276) (lf 954875284275494988) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929432590) (lf 17046683726) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 1008906380411404342) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 1130533264412213352) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 9529573384) (lf 1204359)) (node (lf 1071961176664227982) (lf 1080987068958376032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843385361) (lf 17046683772) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307497500845) (lf 8265105220901695832128) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 3457393) (lf 114358605185036) (lf 1171471)) (node (lf 499739) (lf 783705508321542160) (lf 499739) (lf 499739)) (node (lf 16711852233) (lf 9372026940224896368670) (lf 16711852233) (lf 16711852233)) (node (lf 9224480056519836713138) (lf 16844546070) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1581215) (lf 1597518) (lf 135250937036836) (lf 1581215)) (node (lf 140750441922748) (lf 105563719991326) (lf 140750441922748) (lf 140750441922748)) (node (lf 193520556802128) (lf 8855446054063609479208) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775554793) (lf 138001863180310) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57728185999399) (lf 107213927448620) (lf 8560181070686570725444) (lf 57728185999399)) (node (lf 5302231115) (lf 105565330604086) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 8264961099116549947444) (lf 16040911015) (lf 16040911015)) (node (lf 3260681) (lf 138004279394360) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 891803990382395400) (lf 4630814725)) (node (lf 64324987297813) (lf 109960827043856) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653840) (lf 6641611579735509680158) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 110621361578709332567834670) (lf 1080973869248528456) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 783713206245908618) (lf 3416479) (lf 108861181181966) (lf 783713206245908618)) (node (lf 1466539) (lf 8264961079325340647440) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 6715425583125804515368) (lf 1827037) (lf 1827037)) (node (lf 136905641205941) (lf 127553751547912) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1466531) (lf 16644595832) (lf 13153894456) (lf 1466531)) (node (lf 125907840344261) (lf 109962437656616) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 8855256905078282829868) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347548) (lf 137999715598372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15570641060) (lf 98966986260532) (lf 9003056051943247773766) (lf 15570641060)) (node (lf 100344827939109294114897932) (lf 123158187999296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 8265096207105371308084) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326231) (lf 1071964473856475204) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 17180327944) (lf 13356032135)) (node (lf 65424767508503) (lf 7379409277394614468624) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509879364) (lf 8855256897381701435422) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856946281) (lf 8855446073854818779212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026940557) (lf 756694357259911184) (lf 936856480001851412) (lf 14026940557)) (node (lf 12685058221) (lf 900799098633388048) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 9371765736944066543656) (lf 6510321749) (lf 6510321749)) (node (lf 69826975031351) (lf 1044920335097200652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6641602578041397330052) (lf 963877533244899358) (lf 134153707094086) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 116559775957036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693605) (lf 810743595673223214) (lf 7315693605) (lf 7315693605)) (node (lf 9445881521099733975230) (lf 1130534359494672422) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 59926403915789) (lf 105564056027200) (lf 1153056760107286632) (lf 59926403915789)) (node (lf 61028331806791) (lf 117661435084876) (lf 61028331806791) (lf 61028331806791)) (node (lf 8855486620552901755048) (lf 900819986267308086) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326247) (lf 140750777180230) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1155085) (lf 3228003) (lf 140751447654408) (lf 1155085)) (node (lf 135252682399910) (lf 756683910557270032) (lf 135252682399910) (lf 135252682399910)) (node (lf 16577650899) (lf 1116979577060179998) (lf 16577650899) (lf 16577650899)) (node (lf 141303419347153) (lf 9150593983432754987092) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10256777044238822162438) (lf 13087637548) (lf 936856480001851414) (lf 10256777044238822162438)) (node (lf 17114341567) (lf 8265105194513416765456) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 7896125290236420390952) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 2056212) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 127005875314855) (lf 1080971124227833896) (lf 17181884534) (lf 127005875314855)) (node (lf 57729796874249) (lf 131953073193006) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 9371864819434403758126) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 16846225512) (lf 3162371) (lf 3162371))) (node (node (lf 1062952877763625100) (lf 1144026466477916236) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412365) (lf 14228095060) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930661) (lf 1116992771468492854) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359031) (lf 1130538761970434152) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 108856348934152) (lf 1335435)) (node (lf 12282405043) (lf 1144037461594194016) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298487312) (lf 6715371534432717832222) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1080994218401956012) (lf 9150593972437638709312) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 43432789811215) (lf 3309941) (lf 134149814779916) (lf 43432789811215)) (node (lf 1007679) (lf 7379508356586416799760) (lf 1007679) (lf 1007679)) (node (lf 2040033) (lf 6641602578033813061672) (lf 2040033) (lf 2040033)) (node (lf 68727329415221) (lf 135250333098102) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1581201) (lf 14362001443) (lf 8560181053094384680996) (lf 1581201)) (node (lf 680003) (lf 116558836432926) (lf 680003) (lf 680003)) (node (lf 1843409) (lf 1116985074887098408) (lf 1843409) (lf 1843409)) (node (lf 16712130793) (lf 138004279394326) (lf 16712130793) (lf 16712130793))) (node (node (lf 57727112224777) (lf 900827139535339566) (lf 8560226106682844512324) (lf 57727112224777)) (node (lf 15772262603) (lf 116560447045686) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 8265006135112823734324) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 138005084799032) (lf 3244301) (lf 3244301)))) (node (node (node (lf 107763146522757) (lf 3490125) (lf 13288128520) (lf 107763146522757)) (node (lf 134702322573477) (lf 117657408552976) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 8264925058224903012382) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 8265105225299742343240) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9346855575561) (lf 3539325) (lf 134149948997646) (lf 9346855575561)) (node (lf 2056363) (lf 9371765723749927010320) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 7822230227550390878248) (lf 1810587) (lf 1810587)) (node (lf 1117027414004498612) (lf 138005219033096) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 88255274378863047984037892) (lf 17046986878) (lf 15838576696) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 117659019165736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 8265006130714777223212) (lf 1925315) (lf 1925315)) (node (lf 114852565098911132447113276) (lf 11141341222) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 90068884478223274941366282) (lf 963877534855512118) (lf 1153051260267364422) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 139650862661696) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608430249) (lf 8855446060660679245876) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473695) (lf 1130538759554515012) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205138888510980100) (lf 3473755) (lf 1062957271447273480) (lf 9740205138888510980100)) (node (lf 93694038668630720082395158) (lf 8855148803294062952464) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443482325) (lf 8265006123018195828766) (lf 16443482325) (lf 16443482325)) (node (lf 13577312605488510992464) (lf 1117009263874179150) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 115460667555987) (lf 900827137522073616) (lf 140751447654420) (lf 115460667555987)) (node (lf 4362592303) (lf 9150503874056812068880) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 9150449844055423057960) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672231) (lf 1107970729880502284) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8412526040113556504708) (lf 107212987924510) (lf 130855843250256) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 136350985551916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 7379517380278345973806) (lf 15906709733) (lf 15906709733)) (node (lf 141304358969537) (lf 140754334040102) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 95119232770189) (lf 963880284506996808) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 13691224140) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925227) (lf 1008906378532208694) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 1130533262801600592) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112709673787531) (lf 3211625) (lf 1099008059235991560) (lf 112709673787531)) (node (lf 66524279136309) (lf 6715389541134645952528) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101255893) (lf 9150539910550412492830) (lf 15101255893) (lf 15101255893)) (node (lf 1085498367919587536) (lf 9150593984532266614870) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1302683) (lf 12080930868) (lf 140751447654422) (lf 1302683)) (node (lf 12819226783) (lf 9371954874934276915216) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 918826691282436136) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957162926262) (lf 138004279394324) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127005338427527) (lf 1144021519011135528) (lf 1062957271447273528) (lf 127005338427527)) (node (lf 114912455614661) (lf 100067638165556) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 9150539919346505515054) (lf 7986864231) (lf 7986864231)) (node (lf 3293443) (lf 16846274670) (lf 3293443) (lf 3293443))) (node (node (lf 61026049777679) (lf 123158389325902) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434569) (lf 136353804124246) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792429645) (lf 9150485886046581620800) (lf 68726792429645) (lf 68726792429645)) (node (lf 3522871) (lf 1099009161364930670) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p38601 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c9a1c8910f650d7602a835c849b052c124c24d054e092292ec05724b94d0623d83589a5f0e342b185d29a4f34bc6d282d11a4d34be16582c7059234ba99fc6e325554cf6098803902ad1b1617084f325a51b0604f80a11835188e362852f0d81187e311852d0c3d4cee39684e100f24b2430181dd267322ec3f1c8990fc54cde35286a91c294cd62bd85aea66706ec10353318ae2057a44ac40711294cbe036808aa65b1a2c35f532b85f209ba994c54500454c9e22684d29c8f101c20c84111c8d4816103872f240922164078884827f04a401781d7027d4c963459314a64701b4058532180da023a37fc7310edd1bee37d85370dfd4c7e8ae915f0cae456a98ec2f324dd4c6e05a81c300da07d2406c8cd05462074406531984c64c5e46387fb91561fea98ac5930e9a1be2989c1ef03ee070c046531180da0232987c10301194c362228696a61701b40595161a2c2456a984c1350386008a97bc04925ed4c1e12a816aa60b00642a3435386360d4a981c21f05854c0615582bd03d94bfe09985970a8d4bf69058790a5db0db49764aa3a5fa2aa43518aa2a5fb1a943548af2a5f701843e2c7c511621e4a97cd20b10f94bb697692f500c14bde18d835300c220ae41592f5915e1e42951c01725454bce1bb836b1d654bc60e0820e9e0b3e7c1188f04a4031cb49005161a2c21c148b152ef8a8e1ccc34884d2a5db0c6c09587cf105605ac3678354a5d7162c2ea48b585be0c223c2c8b50f0a219c28852e9917222a638787878f0e22a2973c4db0e6d4b9618c832ea5c722bc41552e1897e13441e652df84aa332a96ec129027d1ce63968738a5b71cb416787388d1b1ccc34652d98632153c1b8832ea5af19340e082c28d1b1a34269480184621544019814085230a443e788af10014b562828112812b141c1818758812302440068094a5a74b0c28852d189ce0cd41e6521d8e62140c3798756853f0a7c149921ca59f03f417580a302194b362e584250d094a6e16f929aa5971cbc3658742a5930b44301873ca58f0b2c26d84ed258b144c961c30d076f21b4437881887670ecc25483b6a58313842fc9200a57f0bdc3ac52bd88e21df692987bc8ef700243be877aa577179c1d152b98e621b6c3ab84c10d2d4ade2898749256b47cc43252b386021d6a958c563067d4abe2b281ab0bad4ab62a8813ea5570bf43aa52a98b2a0e1494452a788f60d7a952c50b024d4a8e00e80b2a543116422e84d2a53f089c161529d89ce0f4294dc2cb06194a6603c8b5ea52f0b248f5475b8e621d6a401c89110054a561908131007a008a3d5c8b10f55227e16981268f031e0444f5293a51a21fa948c571007a0d0a947c863104d4a3645887c48f9b163c94447838f061f3203ac10300e9495603980b28f7349543dc528b86460d6a944c32306b943ae06290eaa50f16741085279817a049a875c045008e012402090ed21d6439493c9277864649da942d2491dcd4a0e11f856f0d1e1b0a940c147004549ce93987b8a4ff189410a527d87d2496e3c487bea40f496c3dc47378e5a1cda3c7c7b90f1e219428a4845a40e211293dc4a90a2549e60228049070a43aa0c5c7310316165c2cd875aa4ef16741ae52758266062a939c8c310c949c629e86bea4df070410a436186460d82936d2570a2549ae191859d06c149a6099859d0315499e16a8316a4cb110c231479f91461e7a420c8c31081498e0749261904a1eb644887ac9113228c444525f8d161af2410c8b1104149762ce818890a7230c42947898f1221123efc8b70fbd496e3c7925990ca144a92bd1ff10cd495646188b290af21bc42b52538f0e2152928cb2b022e2efa927c82710c61f2a926c2d5245d1d563988754a4972084458887ea49303fc08180b2a48f1a94167873aa48b027c44a52438276443a920c5e30c35224e4498660a47f0704108523d8b1a174a91dc1c10c2e05240f745dd8a561be22edc5db0a56177291cc5370a7a192291bc52b0a5a192291ac1ed058604e410d823a9183164c37c48939182230c44948978f12225a919d1f3116509e613c82b7043148c609a8137058548be0e081f2a3d71cbc31591eaa45b0aa4108522b8b46198a914c7890f4a032a913d1ef06111e9e40c80cb0f171e2c3d35225828a0b5c0f6522390261fce45b87f2a4430c9419384d2a43f10fc238521d8bf61cf290dc21f242948661658bcea42f027c27e91fca42b070416b82c2a4271cb414486a506121ce48f7d1ff1025225639682d10bf6198444988950f1e1e1442088b50e7a12948f74d5f85be0b746af52118e9a4512907c21d04c548362b68344a41722bc3e7465180ee032a327c64f0a6a194205cc09f23ed02de05b801501714826408830890e7233440dc3090f1b1e3440d47ef8f1a1fba3bcc77910e614a2902d2050e91481e44c88c8a40b23243f5c8990fd51f9e46187e6a407052c0d952018cc21cf444a91ff916e22d28fbc72f23ed47f607e82e1061a04348fdc81123f3230c3dc51f789fa03f431582ef0e9204348fac8cb0f8321bc3e051f3918623028f8c2a704e147be25483eca3db0b5c0f751eb85c613ec3a491e9861a479e46088c31021479627784f318ed478e201831189de144a187c31105260c3a8f0c0fd09e60b8408551df8c5e198a28bc39f0795145628b84a50a2947762f682bd09a5) (ReplayFast.packedGroup 6 0x9ca9e6c7012797113434980dea79315ec43f887d10424b8c96c83fb06a54d9e1788316883b00c41d5841c909b14444048866883b1074426884b10424b8c9b353c78cb6444a9e2c21f04854f0e2cd8186a78307242a353618af6153c9b053bf8b16157c33385d4a77b0ea496c53bb8ac2163438b85d4a7730bf416153b78b2a0d829cdc68b0e2a4e6a9dac4e507954ece2a6870b0b5d4bb601892eca763156419853af8cda174a9d6c58d0e2e4e429d5cab901de2be2411c4c9079916ce42788228b6316cc29285b0a74729bc1fe8a70a72f1bf437b82fb26df141c089536d874201d213cc2f904f14d9e972852506a54d7e3928462a6b7492c9a55357a696153c01a887f10420cc29aac57b06a54d2e2a785aca67716541af51f1a3e20c5a97cc52122314bb61d592d8a597171c964c71f0e4a1a5c2a352c18b2e061a956c59d06bd491e2c7835ea3bb01449b748c38b0e4bb245bc59326bd22c6023934a915f0dbc9aa48ab832a4db2451c72d258122862be93a28523011c14847b780a21eda44cc2d12675062e099818a90f71cd48ee487986424be23ebc2550fad21de02388a090df0c849ad486d80a24d9a431c31b26ad218609492ac90bf1cb4964429f89b60a7a39fc4f72595041e07e8106821b03f4086432d8e5a1cfa09ec1290279050e0948142828304a40a0431986320cb2199c3190665043e07e810e821703f4085410981fa04220b6c12b02d90d5618d835482d304ac0b447458e5e1d123a5c72f0e951d1e39787468e871cbc3a1485b8e5a491a39dc72d0e750d4618d835086af0c6c1ab473d8e5a1cf23a4c72f0e91207638a93968fff20743ff47a9903a1ea2423c86f10d920fe4378846901f21bc41f479b901e1e6a3eec8630fb91dfe431877e9063218c41847b590c61ed241ec899107920d644c88348fb722643ed47a591321e92419c8ab10651fd645587f48fb322ac3ec4809916e20223bbc8b70eed20ee45b883a9017230c40547f791861fda1cec8a30739213e451884e8f3b22c43ce4009915e0022294c87b0a51216643c8528907321dc29444b590c212d241bc85f0969202e42c84b49013216c25a439d906e0e723eec83907390a8e40582a28eef202415141bf8fba06fa004c77700111dfe3bf8008a75316541ac537d80964df29b9c05126e50d76191835ca66304c4998530d8e664c3209fc557027d4b5607f92d4a5770c9495d52cf89fa4b3a400c19d10014afe39892bea5630c8495852af8b224aba06fc10101bd1a5e3998696839704d40e547538e621d4a3abc7310ead1d663988758830f04cc0c34185826606121d1c3250745057e098815e82bb04c40ae4159826205620adc13102b5060e099818286830c841a0434786420d1a2f6c7350bd90d7e191835e845704dc115444f864e113a0abc13102ad044e07f811286870c841a1433f86420cfa90ec2fd243902563988094a4d3015c934529186424a4297cc3c3068507de15b82b104e105ae2be812b25f205aa0f8c1f1055207da1adc32308ca0d6a9d3c59525114bd62b492f4a4370be490d539b8b264e6a9d2c50325654d260cb934890ab12d442a8470a747065c384806725f34be42d753418b324d02428c8b710a14e860168062a73f0414093433186320cc29cec12b02d54e6e3a686f6a73302fc03053978ace497a42ec02900c5215642a88ab10b90cbe18c854f065d4e5603784d2a727178c3a68648a4d7015c9355347a4964cd29a2c5e30c3122163cd88850b5921d631c8529111a22c443a52b7809a4d1a3ebc195008e161c38387d6914b13c495b40078afe001a450c2350e0e0a42443c8b1110d22462ac84550d610a460ca82550522019a3d0c8af0f41223e451888e900f012406e87b784ba11ac9a293728db3230c40382a2800f178436c88a1114a22c440788750f6e14a400380f68f671ecc4488796a54f163c95353918d161bda9c7c80f0f6d4e362af85e30cce1872074c23508aa03a29bec58107ca0d4a92ec13324b91f5e03386890db24df43eb538b8dce09d21a2c32106894e26296864c8f5f22bc3d752f5864200ec97a40678256019a9c3c5390a76008a9b3c31b04ba4d5c9b9936710614e160248062a6f70c8c2af803b07064bd61e48342a54f158c9bd488b864616341c492a68c6f18dc03192f511151f3e3e788af0f2200029c1c64927031b6c2a3426d84d609b4161537f8cce4dda9bec80f1149209e45888750a51062609981888f031e0441353078b1e0e0c2b185d880cf161c98340658bc61872000c0650002019a9bdc3830ba54de618c802d06614dde2f1864ca6eb07241615373825616240b5537190ce143a9b6c12b04a605ac9b687cea6df0c6c095858902d60d5412784650df94db6457879100c94d26129870b046a0a449a4536b8016006c2b6846106894da6410882ca6cf218c3ea536589860f2a197c02d065d4d8e2a585aea6c316bc1a992e310f94d7e37c86450a8d4d765768b010c562c2293bc05724ed4d6e345856d0a8d4836190920ca6b309749a453578b0a11ac1aa5355a66a01249a9c8830f33018c13bc8630f3109d613a82af04ed4d462b087250bb120060948800a69f1af41118622a69304ac9a4534d8c9a194c3ae8756a69704ac0ca816925fa018a9a4c57d009a05aa1acc32306b14d1e09580dd04a605ac9a2c0f70fa7)) (q (ReplayFast.packedGroup 6 0x8c09982111e7e26040ff894581763b9a1c1c2ab057a07cc2688101097e040c07f8f791d964a5479981d713060f441e98321004604cc29d89451e7e50040c68383027e3db43e1858900a2482c0b481f901762634a94c0a31dcd50060998f3f0a7614cc4b181931eea19bca0049839e66075c080810313060eb41d78f711ed20c8401181330a663cfc1a1838d1d5206c40c88962a52b3b2c7bc84d1020212fc0818131252a008c1e98f69075e244aa93c3691d51549608180ff017649240fc80bd27e5548e97e806093130b8418549838202040c4c4898b00450e0e944838303612606080810313062604011552182e205cc1b0551f82de06d2308c60b0c22151aa47c4db291d54763fd8814aa37071c10a551986420c941e5551789e250c4a8ad2b50a2148160dd80a105da18d4902551382de4cac0da82b70cda0842a18c2e92861544604f84050f1e0432a87c51501961ea63d48870819f016c067550d821a467e939851098c313c42798c60a0e3467c8388369235d01963358064aa170dcc1b8907caa13469483283772351541e0b78212aa0b015423e550382e206b2a80c1750359085e37085030ead084e10b82b10425217e26c926d10bd53fe21f880aa9fb05bc13a4dd98c8653d26d4c6f304e5364e6ec8da90506364a6ecc28904f63762a7dc16f29f307dc10854678512519aa7bc59f0e1953d61808758a9e718d410354cd8d4a0b442fd8739117222ec3fa87e3299953c618494efa3ce1d1aa76d143284e441aa75c7e7040153a62cd8184a9cf136c42d410f89fe0bbc36b810ea9cb014c0c154e38c5a538617784ff0e91537e2d1916ca9bb0b445e754db840e1fbc1f654d989c21cf2406c72f0d9a08744068746821f03bc3a591f5021d49fe04b927ea9af534410354d5a23245c4a69c56b02b153463e087eca99f058c10054cd8276076ca65c2a1047553260b78210a98f1f9c10354c589ae1432a18c4f12861530e30184e106595306270885ea97f1d74a5ec643267d52ee2e681b6876b0e5c1da489385c618ac27d8892a97305ec99554b78dd61bc4a5ac6130c1a151aa3ac4f728e952ce1718746a9630a1c45a547789f651daa57c2cf0d5a1ceaa56c1450442090a03ec08300f952ae0e08301042952a627e82ef28ed529e1438308a94b4b0413a54a3828a090aa50c62d0e9101f603e8022a93f05140d6549d843e091aa4dc4c307a152662b48344a92f489c39d54958d8e09d2a49c17504dd524627f9432a91f0c24a46d1ef0e79522e0b08260a9130b9c27c80ef0d9e043c13194878ff61ef2a42c5970309520e32183010422014c10a50bf816e42faa40d1f30e9151fe112947d888e037aa3dc191224d51e63c688aca8ef18ac3a454758d961d1aa39c4fd0146043aa38c1ed28df15ac0ae546d8b461992a35c145048951a644b8662a62f4c5c13054678d521c3aa32c85b1705518e0b18260a8c30a1489e545f872e0fb2a2ec0530045078e0f182c3045614bca12545b8822228aa2cc8470a19515e30a808703e5224e4498748a8ab496c1f6545385de1d1ca28d1f50219513e2cc8358a89b18d43a44e858d9a1b5c742544ba3fe216aa24c749108a0fb2a23c2b703dd511603b81f0a887137c351873aa88313eca19543fa4661ceaa1ec70f0f0e231aa1dc2f30429116e22d84d288e70d2c239543989f60d2c36b843f08d950de0e88776a86b1b5c3a3543385d250c63668746a85f0584108542d8b2206123f7c7ef1091215e42b88caa8571b1c3a35429901e22f2a13c56f02b1509629e8618a8471b1c13950e782de083a81bc56502b140a63d287bea047439c8148051009e408a814d0e7206e013481450e7808a011c02490e6a83b1584a0e51ab8ac2158c8d547c5a7d61f1400053d180a64f42a10c7cb04ee43ae8758062a83f15f402384bb273a087417287770fd2081aa0ec58b0cda1c842ea541b80aa4e9a9d8c66f0bad20de2468360873711549d8412b9042011c095802d0a9e1dec19892e5073613741f68789106d4b0602992c0a833094c14753f9817a4fe2a0bc8110619503e2b8940ea82b06ac0ae54138d1e08aaa08c03b06814aee2b8803d068d01be03792ba910b15ec1b7802b0aa222129ccc02700864e62875d0eb0001503e01e8344910b2214030540d88f211d4269487986fe21e2a04c54f28114c862ae92e525ba0e940e69320a817009c02e4879807621e2a04c33125ca137421f83b5107a20da9ecc1ab27b14fc62b193f08f2b213c3ca455b8466156aa03c5610e42174aa02c27700b9500e2ae92e4870f163c1c353f58b06009c05f93f48ab7156c0a053ff8b024ffaa00c38d0bad4ffe01380c507ae4bda9fec39f0bd94fee10f8272a7f3147c21c53f78b06011c06193f583fe4fce03092fd02d10e1e1c3835ca7e30e0c1a1482b8b3a061a02fc3531056017a3d7c7af0f854fbe972924b0b594fb63388438a7d700d41188140a7d30134129939ca7cf15bc0ae5293806e0d9c0a0929326694f9610f82f904e54f8e2959288a7c314ac0ad53df85ae48ba9eec56502b54f6e414878302814ebe2c593aea7b316442b293d78312061c0ae921b02b54f562b8815c8ff315c40ad44bb8afa06640b443d58ff2098a1e7c3cf09760f529e9c6150cfd4d1e2a7934725d94f46106859724e94b0610692c0a6b74d6c97653cf85f6) (q (ReplayFast.packedGroup 6 0x49c430d4fa58b024bda7aac02b004e3b1a6b9c2bd0566040c07f80bb250e0d724f5c56913d534be230833e9a5314f4310488580922212654c2ab056603fc06a851f062e049a5eac6690b264e4a4f5c3c100c9268601390ea904b20942cb85931eb12096801859b1ea91e7e02483548c3b3e6c7d093931f49073e0e78fff20124e4c80641cf8ace073c9a29002839f159c345881d200e3d740a0c5e325fd03de7b48f71005f15a40e7400381ee3dd400189f71d51000e07b8f75005e263430e80251d96000c15e82ab0f3e0d8c754837506ee0dbc7b48f711eda00f41e081ed1e660cfc4f581410f9609dc41285350c411e7e07b8f75005e009476580031d5243ac3cf8f62931b153c2a88f69007a3cca400c15103d91e7e13b88830f264a3441080250f3e3da42a7833125da11447b8898d0b5e20043848f84931b15dc2bd8f7d25523db2400d3b31f0220747c4479f807a3ccc4008ef48c3b00bc00185690ad600fa017c101020626840118531020604044d0802306463db401780f71eea000c0ea8f6906ce3aa4024854f1d9600c430e8451066220a43cd89f7020603fc9cc8061131a3b9a30ec02f01ee3dd400181d51ed2040c08089a100463aa41c38ecb0c3a3e043cf89f783423d8a3cfc3231eda0d9c75480311dea1e7c1cd49a181ee3dd40988f3302663cfc0c98945836223c230ecf7503aa3da42a78ecb00620c8c7b686bd0e063d8c75481a1115d0e1e08081030a864ca20eac5690716073e1e08342805f03dc7ba8e991d96000c15e810101f60aac0818f71070e008c09881330a6615040f68f331e7e00bc2a8857d032618744a289a10b5a21fc43e8883251a482c13b92dd028207540e789eb29320e047548f6d27fe4e64a0f49eb88c23bd411b8f8093430ddc75449458006040c0808387004614cc2a082ab057a04c40f686550c3518767b88ecb09a212fc7b483cd06e24d6c32a861c870f3dc407b8f751d96134425f832106463da41e6837107560e4c4ec40f789a2040425f810301ee0e1c0118321128a3dc41e68ecb06423da41d58912928b040c08080f7070e008c1c180030cea0c8c7b683211ed214fc2af82bd05560acc15c83910f661c7c7c28f630c3607b495795271e7e09c412a89ba870f000c2af82bd055604c42a081ed070e19d430d438785560af409881ed0a8204cc07b80030abe3b2c26884c7056612fc7b883871ed20f341d5861d0ce6199c7be82110eb226844fb863513d50e1e0988f3305560ae41c78ef5068a11847c0824b046e23fa1c1c10102064e1a07bcea901ee06341c38f690022004c7658003057a0acc4a28f7125c203141d5837307060e247b68049083a162c2c88bd51efa3cfc1088ee707ae07fc6b9441d8abe0ae4266841d1efa178c96493be883b0f5c20e865510f617521c1cea9070e3da400180f7128a3dc41b98ecb07560314970818d0abe2b2c06c838317ab0af4159810301fe162c2c88211017525160c6855f0cea0e442eb888b9ec616440ca8f3e8f3f20a43cd90ea81ef0e1c7b48ecb057a0acc07b858b0b22163c7be8f3f04223db47548051020603fc1b493f512891a1e1b1838907223db49ff8f7081ef0e1c7b480030abe3b2c07b86670bc61a1c1c88f7125c200fc1d5861d028e2ce207bcef5070e3da401280030abe3b2c7be879f1d5221ec3d98f71018a0dcc9ff8f6d0712176407b81ab1e7d1ece2af86750f5b0e442e9479f807e0e1e001855f007a3ccc754813f071e0e1c072887b0ba51a1e00880130abe0ae426683ad8cce178c2e992cb0bad03de023924711163c442328f8501ba54b412e87b301ed0e1e77a8ea90b22163c2c68f3f1a523db21c1c5d701cb19cc7c44003870603947b4803d1e663aa4001813f83363d8a001c2ab057a07cc1c18f791d9603947b4803d1e66075c7548025027e1f1c3e5879f04ee0e1c7ba86871ee20eb4062837700f6000c03046879eea3ccc09f87cb04ee3aa41c58687104a3db41b787ac904b0d7441246879eea3ccc09f928d10fe1f0c90581d70aae3aa426382b30aea1a1c1b78f6d255216742cc8f7d1e7e06c47c2875b0cae011c9ce8ca90d9a16aa343cf330f5a3aa21c3c03d1e663de4765813f0f9609dc77a8ea9004a00440098bd5070e1a1c7b685910b1a3cfc694cf85100e3c425eac38f1d963de479981d71dea0aac15e81f309a212fc15c83d11ee24ac41d684611f02092c11b8d288d0f158c7998f79027e1f2c13b87c30aae04a41c38f6d0d0e19bc697887b8e4e3e22343c31b1ef2134426384bf099a21ec7be85470bc216043434387870e20967888ee7017e54b23d6d421027d03967658f7907060aac15e81f309a212fc1948555075e0f4ca9981d71e663bd47548329004a12fc26680e50f5a4b94414879b104a05642b78f8108c611545ea48259d5200940c690ea8f5b0d8c1ba83692a5e3dd2072cea905560ae40a580e506ea0da47ba8f6d0b1e54c412340e5845a3bd401292e5104a1eb407280dd1e2154ce25f84d106520f4c7658f79075e0aac15e81f316a554c61b19350aa5f1f347b6552d808a0172a95c5610e4a174aa02d4050f9550061b1837728363f22343c6870ef14a560598214931b02f4059498389e654324c0c47b04e50e0e94a838305560af40f984d102020acc25f810301fe3de47658f7d1e66260c0eb83d30642) (ReplayFast.packedGroup 6 0x13d418d83f31ef2178c312805f01f6218c233812909764dcc0fc80ed2a6a3a7c09581d51f7904a63128f79104a3d649c98f5c81d73f2476b8f4f1e3a009c2c4886d00c23fd43c895332a6901ee0048f790bc6000c000805313ee017c075812900f63f247a78f1d10da54d47fa407b93ee000407580e700be1f3c02f89f70002002407581291ef2178c00180532a6a01ec7a48f1926b23f4a03dc0030002014c02080e700be01ec01381cf80c21e449718f1110c63e12094c00300a601040fc81cf1f923d2409484ba839f000c02080e7039e3b5c7a780270b124fca0e7c0030082073c094c0e70f9d03ae9f48fdb06de3f12004cf790bc6000c000805313ee010400580e70cd619a407581291fae00240fc8fb100be000c02089f70002014c32a8fd707be3b5c764807b0af612ec345920b1db621f42a685ac87bf000c00080530082039c02f802700c21e449058f75039f12ec79f41298006000402989f70032006c02f8f790a8e15a42b5839325fa06c459b40eb9ef219ac32a805f0b2603ac7e48ed31e923c647e28fd3004e0ddca91935881d7017c7bc807b004e03ac75b8f4f1e3a21b47fa40eb86de01843c8827725c6220c2d880eb1e1a3c6c4618f2881d715d44318f5911563e8203dced71d8a3b2476f836f10d900267bc86690006000402989f70082039c7eb8009004e3b5c7628ec906de15ec02cc8ab1d9d00260738003008227dc00080531ef219a47eb800b00123adc7a78f1d0b1222ac7ca40098a6e3de433486550bc6000c02080e700be131c159836f0af6018413b88830ca616b43ab854d0d164032000c9f71eda00244fb80030082002c073805f1eea0dbc2bd80590002009c03092f70f261e4413b88210f3a4b8c4418ee700063de42b5800b01ce01a41ec83e501d63c6c79185e30b2e19ac326817102b6073403d83a50c3103ae020801910c603ac0948161104a15ec02f8f791f5a3f847f485e310de3f949d98f9082530584412800b1ef207547db8fbd0cd64e4c7e040eb82c220942bd8f790036017c2a7934b25ca0cc432a83a508a203ac412805f1ef24ecc0e740eb8caa1872000c57b06de3de407d8e951d8600043c9879110424b8c1a9835507be0f8c1ec8ed503aa400ca048ed08003000476740a5804e3b2a02cc059000501962a792e4801327dc00182bd05664bf47b6806503f2083c0bd81711eea0c6c07380030082017c7aa80610f221e84971857b06aa04a47718ec71e1601a405280eb01de259c004412981ce000c020805f00c21e44971857b06aa0c6c3d0879302523b9c7658f1100d21dec07580a480cb000c03281b102f2039c02f8f5513ee4bf47ba857b25ee27ac02f8f790bc6193432a866b110a49c48864fb186de3ade75b836d1fb501967aa89f701ce017c03289ea9d6f0dbc1b481d51f6127ae97e8f6d1dce3dd47be857707ca4bda032c9f71d6e3d5498080030082039c02f8f790bc619ac4f592fd1eea3da4030854f0f262084972864d074a14ac0324f898de611f275bc0e700be03fc06c8a6f2592292a4fbc9f70006015c75b82b300aa0af4107800b00be3de475692ed1f123cfa976c37f005d3e267be8f550006010407381690faa09dc03085839eea0dd47b441698b0605a47a1c1ff1dcd3ade159800300aa0af402b820f0082017c7bc89f71d5a04fc7be8f691e7e3b9c7ba8ecb06ea4fd209fc37f027d3ab62f185950cd619324fbc2b30006015415e8057041e006402f8f791e7e3b9c7ba8ecb1e223dc42be802706ee4fdc9cc8f7d0f261e4413b85e30b2a2084905888325da4d647b48f8510de3e042a685ad0caa192c3a68f888fa349b439e413f87824a4202fcf7900be039675489f71ee9017e0c6855f027e04c47528003003603942c6805f0bc6199c9c193be80bf3df40c6813f1d4a3aa400187d100ae3db40728ead00a63b9c1f2805e9d5b16342af836311171c7c2ec405f8b02063409f8ea51d523b2c01380030082039c02f40e59d52222c07247d19e7e06547b140e5827e0634752800300164f742af801b0fa203942ea47d18262157c15c84cd0e4a1a5c2a3860d09421f42752c0392a7504fe754813f1e6522467a18eb71d4a065c75647818f0222427a1d53d1f2a06647a1553d834206547a75009a0123f6aa9dc56b03d2056aa9cc3c7261d40268048fc8aa6f0404081853f0a82008aa9ac5930c9954ce0fc920b02d134be2b68d2eaa630af41558103011a024401c81eeaa5f0da41a95529817a4bdaa93c101020604cc02b8022a5f7157401b92fb25b900060d08000a933126495d5421893a12241ac541f89fe0432a00c0bd016d4fa61b694008b6716cc972539d8b320d7a9c3c54b033216b205dc05301754d6e7b883d71ed94ca621880b6a5fb3dd41b78f6c9057015c41552e181fe049a965d2cf241347e490452c9aa52299a875c305024d0eb62af801900360ae4266858b075932a606a80b68fa3157c2eb47ab8b124ada073c0031d96039c77380bf1d51039e02a80531d523db479f8f11018a3dc487580c51ee21624013851f19523bd47b180dd032a4fa43db92b70fa23e1423287ab0e3a128c22880e6a1d71624013836307223dd47b181a127d24bf48754fa986d60dc47d452878dce09ca938c3d91dc540261b28fb09a5f0e2c69750078abe175c29a8618a007009c0168ed09fff)))) (q (q (ReplayFast.packedGroup 6 0x3dc024805f020616049ad93ff25ee0d4c76580bd018620b497a808b1dce20849468f6903d24c847994009804e00247654059805e3dc47bc812b01d63db407b800100be0e3c7b4802d00b216340e7838280b305a4000838f1ed200b40178f79025603ac7b680f700be0af415980ff01f601640948ee700a63cfc2c481d51efa08449ad9529016d075600c801b1ef2157c02f85e30cce151c34586190c363e041d281cd03d2156479992e5249e4b72094c02d005e3dc47bc812b01d63db407b80490002157c02f80c307b2018497b87930a4a160441092e51efa0e942f186670c31016600080fb0e3e05a41c78f69005a00bc7b88f79025603ac7b680f70092017c15e81010566040c1c39537025201843c8920b25c6477479f813300460164773937d07b23df44b783510cce193423290e70df90166095805f01d63de47b680f7005e04a40ea8f7d0b0201620eac10301fe083406880b0825304a47b840fb80020e3c7b4802d005e3dc47bc812b01d63db407b805f1f0a16140e781d51efa4d6c07d92f683ab017c0758f6d1ef204ac07b802f1ee200041c78f69005a073c0ea8f850b0a05a42f18667071a4bdc1ec864d041a3b9a1c6c0ff017a030c773820d264507560ea8f84839f3e140e780c31dce014c0eacf3f10da3c420e7c049039d05a6000838f1ed200b40178f711ef204ac0758f6d01ee01242af805f09a20af415584bf0006039c76583cd00360064030868707561e4c3c88f7d1042482c2f1858b271a4b942a3841d03da15640d58f811ec63cfc34580671f0900be00083911ef20004095802f1ed200b433a80eb1eda03dc024805f057a0acc07f8169074a0f1c00180e700c21e4c3c8882125c60eb4a018f7d1e664df49578ee7042232a20b4cf79000219d428f8432805f0e3401740f786c60da41b680f681d707541b180eb00aa0c8c09595271e7e011c000805f1ef20eb47be81690faa09dc1e480e728163b2a1e4c3630646549c081937b1ed20dcc7b88675078e401c04981e90359075607580551dce0acc191812b2a4e0af41078f3f008e00042c7805f1ef20f2476593f503a90f2607582b3064604aca9382bd00aa083c79f80470002163c7bc805f0012018c3c8920b02d207569bf8f7c81d70c8c09595271e7e011c000805f1ef204040818003004654dc004937b02623da4799855d03aa018c3c98821251a500c96e83a501d507562af83731ee219d41e38618825700047bc800b000600ec7b4812b06d20dcc7b68f710b1e21ec3d9412b8016000c77a80391e6600ec7b4802500be3d8c02080451e21010602087990f9503b6068930a814b0f5c7d2407b8c32022430d40418aba4faa000cf79000201041b192f50b0501060208f74808704c401c8022808300047bc810301da010c0208025005a00ac01480a51df6024c03d81e92219010600080ed008601047bc8f691ee201ee2b488788083010c000805f1ef2040c03d800b00823dc41e39539012602f40e681e9025501ee03d804301da075402f8f79057a0acc79f8f71008e15f47569525041d075603d804301da0c8c000805f057a0acc1088f3f1ee23df402381d5007206c41c28d731e8632b20eacf79078e017c08081032a72008c04980bd02620734095d2fb1e6501ee076800100ae010c03d92a91ee101ee02b83232a4e00e415e82b300f608540db882a80f701ec7b840438002010c005803b025200e402f8f331ed2263477a87c51ec504a607f80bd01864c2c77340fb817a030c9424043825603b4191800100be3de4a9381d501f6010c09483df00c104a608081030082011c01181311e5d010e000812b03aa03ec07683232a4e017c09c81b107c6018402183c881f73de408180bd011603ec927812887930f2403043e39ef20f7e3c9882102510f2608081030082011c0118ee501a2235a0eac0ed0646549c095800100be040c049930f039a02f40ea88610f9609dc03080470086034477241d59ef2040c04981e91e6504ae00080091ef103b6000805f1ef2040c7b680490af603b400480610f2609dc410928d110603ec0948093131a16b432a861e82530e941e383c91ee24b647b440fb80be3de40e681e910c23cca004c103001103b60248f79020602f40768025005a02341e48f6881db02f402f8f79020603b4046953901160e941e48f71039a07a47b492d91e6620a43c1886081db02f42bd8e9900ee017c07d803b007226347b48f3301da02440e688610f861f2c971928f06a60d54972839709ea0feca0440ed80763da44c6857b00be3de41d283c725ca3dc440f93c925c64d2c203835281d7073404940a5878e0f247d64009804a002202ccf6d0266014c02c92f726b601ee069924880b304040818025005a008c1908f68801300b40158f691e660f240f480928003000c00080531e7e00244fb92fd1eea02942be80030082002c073805f1ef201843c882772416220c25d80591eda4bdc9ad862f03aa4d2c7b44059800601042be80e71e4622ac7cd400993ee4bf400080091ef2178c001805313ee0104073805f01d601647698f491e32009c0308791241612ec9ac81f92a6a3f4a02cc05f01ce000c02089f70002014c7bc85e3001201ec075800b0af603b476280591d9103b62bd809700be03fc013806125ee1e4c3c8920b25c603b478684bb03f232a2076c57b06aa) (q (ReplayFast.packedGroup 6 0x35224c9c3630c3e49042a4856b066e264a9c1c21f25c20b5c7e4cfc9058527f69708d8305be4a6c40887e713fa4e0c6a549fd85ae0b0c0e289fd02a6090a9ccc18b00a6099a9c9c6e30dbe06148a8538da7a2044a9c1c1bb040e0284733515197462dd48a88b40a60b058c891515182c60a0489148a39cf6228c9824f95a42e2f9a73ac2b705520af49494a17880e03324f8c0ad0045264615b82a9048d228e73d8b8d13e20d8c45183a509421dd472689910a920cdc50b89ff1cea3e548664a17866e15241d28363142d26463ba86450c8e18944f8861b13221bac3458e75219b45c48a385fb1a6a0a0c6a64e759d1237ac141919109321a8c73a4e4d8eea39327cac56b1327157c4c94ec984461a5a726c61d024d285e2b785611325264630d89908f031e041cd4a1585ba0c324ffc7cf024d264e88c914722a245b47648037033a4f6a4c8c2cb0e62264407f850713fa24a42a3899313fe48842fd840709aa48024feca15142e151a4c8c02f1f2a151c00f8959142a26444fe80b3013e17ec86648a38c4a27c4165861f271a1dd49c18e47114635142fd920109be125c726538d886e0b2c9c18e471146472c9c3c5fb1a894e0e72b88991a954ae611186b325714c16982935aa7030f4c1c583d0a6ff1a6435c873b09be2fc27cac95b1f2a13f44ff537d880e51b29bdc73d26c33df445f49f193e24d6c9b08774a6df13845ec5361a6b64cc4093535b812a049a9a3c6b704914d0637093a4a6631c747e24f95859627fc7ca895aa64708840115321a8d2205a4f8c9f103820b5c990861702a607ba990c6450c8e0c0439892e1125a4bea982c4a10ee94c062b08248a5fb1adc39452fb85ae485491882230a8d27c632286470c4a0c0439889f10c32159c0a9824893e3070416b82cb27be07bca98813102a64854111854713fe285c4f884071145096696782eb29ad041e1008259020d4bde50d8a1d0c214bb624c922c9f6f1bc47db52c98f16206295fc211240a085295ec39f0742072a956c3010e621bc43759292a45b48b46035293a4624f04161528f9bbe027c62a528585c20b7462a5271a2be4114062909ca45b0f245f8521f80724cba909c0b71fc2430a8d5c2df235548160298188a3bb47fca608b5aa3570b746b250e7805e151c01080b4a053088c1615009813a0432803c0ef020d400e6c2809d191d3fd6297852b0df93fa679f824a8f8f22243e34fe5858648c40e285469fc33f846bc809f187d3f8604e80a118e51b063608d068d231a442a342038542080a7edc07103953f4e04f84fd02193f262c981c50c993f1628383030eb53ef632385469f6f1bac2a34fb18c4a198a0eec60303b93eb60e293fc9f530b749134fa58c86173c33f4fa189f204327cdc2e102193e5604f91fc9f2319149fe4f818c8619f273dce7b1b89226616594c1113222fc14d8f7d8f1a0c327bac2fb05853dc625d82429ed307142f64e7b9d22388c2508e8f1cf6204c7b44f6d8b9e3c7273dce23059647fca2184991cf53da6165830f25360c3414682831b120b8468e8df102de324c10f85249ebb03bc27c810a9eb3087c4614f558bf253627a7c14d036d3d26788867c8ae70cdc2b94f438a8e1b940be82709e7f0adc0fa46e58dba1b942a341dd80f20772797c2071e531f9c4084f23843e4f3a78ec145036d3c6e16b81531e3307040f74f118c7a19042a348a58e5e22923ccc2f30f313c3639181288afb15f49c34f0b8596523a77dc4ef2a213bd60ca94189dcb15749494ee386d64d1a76fc36726c13b6e17694a09daf13b490f40eb81d6402276ac0492a5d36a617e8da89da713ec9024ed1805254b2767c28b29993b2e27f9452837f04b40df439d863a0e723eec31d0fb9259e27f896691570ba44554ec9806e500a763c55f23553b1626f94ae873700d41cd4ec385a2530a75bc56528293ab6191934090c7013c4314ea98596484a132c56b04c91fe601e87f89d3f015c9564e99807a4cc274ad4a9256a478a6b9c3010c8e05cc91f4ca989b2103428949f7a99607624f5d29125ea07b24c6c8bf0f1a4a6a4b3c2ef0e8d230e0b7932a915713dca1a488b85920c1a442c4ff23f247cc08582570e8d21ee278851090f321bc2a3873304464852437c1730c8248fa430c4f301de11c48f084a7233d20963b192be8f9f0bec10f852504ce09cc10686e30eea02523e5c6430f8b1d7404a47c3a57a042a3d9c281061d1e8628383030eb65294133479d821a40a40664799a45a0c5a3c1c4f30e5e144c45288650c4a47e498e809702191dee2888687a56a1d1a335c2f921cd187628383030ead160e1db85128a4b0bec13744bb856e0a9c0a281ee883b084410a806d28b90f8e16b944704890f7e16b8145288e51aa1e4c2cb28850f1e15882a5075b18540f9438da7fa0e0a1c3c3010c861d521c1c6df27010ace1818507012a1d5c31f938084cf0c0c9b7425185ba06ec18382a304a20802132c03903d2057a0eac5670281073e133829904c905ae2cd818882d3163444540438202040c021412b88f61bea094c51d0ed903ee129816a81ef0f0430c400180023aa2075cfa91f8a0d9c7d6405f8c2a023202cc053016100be00d9304801305c410740019ef200042af80091efa162c02c86670ba6178c26382b30c921c7c393875680133de40048059005e3dc409580eb1eda) (ReplayFast.packedGroup 6 0x24a449682e305960c3440991ff102247cc0e08ba31a9222aca298bfb138222141408b2316820bfc1ef922511464b524e0cf67024e0bfca3489f125a9069e60581a7017a1d144e089ff05ba2e8a4e0c2cb061a205c44b881323fe069c05e822d0ea21d146028bc91eaa105c5ec8127125a3014180873105ae03fc90a92310446517431286470c8a198c2a385a524762d024b9c4b72935069e05e822d0ea2069c60548a38c2a4c420d3c7450c860c0491f813302c21cc4a3481c1295602f445182d7034e0b8416e897318aa270407f8fc513e248542cd8151044652d40f749738e624b8490d41a785960c3440988171792301c8ff87db13fa2d0402d828d0b4e069a3a2c9730e8a4e36165934d980a4c168f58be69a931a649bf873b180e1294a198ba292e725cc605474596ea35244b98744a5a31cd40e282c29ae30b5c0a986b704891d1616f82cb061a20448fc91f318161d147f08d708e8b087c17d82730d8e1d148d5c63517cd041e07e91f90fce041c36c4d499a922dd2642c8ab190945466a694911861402627f90089a9335244b98c0b16b6439e7698be69c874b240664e3f916622fc40dc885103535c6a0f8b229a932dd494d88170fb6204c8ff881123e625cc1658d7113fa35249bf82490272390c2478ba3115634540b18e3f1a2a0a048734e439be2390c68e828102c6439e02d81a29a9325cc6a449fd85ae05144fe4d7192e63db42508d498ede4d324b9cd492a5a49e4283830321ce25cc05e822d0e821d446b88b74871b0e347e24d7197462f2405e843917ce100489d8c050c5e43b41298e7a9a9335c405e8d49043e36a4a974d83a9962dd26b8d2790a0e0c0c87383030a0e02f44b992d1271a18948d5822d0e821d4416591511b0635c420b830d102e1e9444b80cd0cc6016c2cf941919614b4618185071f8a02549cc87750e36506404a92d11f89454605e822d0e821d444b9930527264a6c1818507271a204c8ff82cb26fe09240a29150a7270c0c283938d0eea1874a9a85930a5a174ca0c8775269b4e948a353058606141c4b98fc5012a4e643ba871b28323f1404a897325a34e4c3ba4f298c5e2f9a4b9d5230c4a25cc93c821f0a4a0584133809716ea39ee16f82091e524a6a4b9d4a916ea548c4b9862523564a6c40887e7040e06ec5ad4973817a0b5c4b9821f1cf525ce93c9523017a08b43a08751280625cc5ba50e7812e044a4b9c3030e6203fc8d5863f0c761894165897325aa0c3416b9231017a204440b87e70f4a081c0dc82c30446439c968807701962f242008be692e746ac165941706060b5c39880ff2462141c9c691ab0c7e18ec31287e7040e06e41618223260a4d34a6686c712e64d1c2a3497393824ffc4b9534782a64d1a982c2230606141c9c6863f0dfa187433484bb2609548ea9195292a5b087c6d4952d2a5f264c165830d16ea20448fc94caaa5b087c292816104ce025c5ba91dd16b554a6a9180bd1a9249e2a93c75d267d352616b821f1a9148a691487beaa4b032c3c587e4aa4702f411687410ea2049ca548ba316ea3f148d582cb061a204436393ff012a1d7418185072732301c1418b4117922f9c2009511a27619e40da54eb880253661a583e893fb090c12484bb0d3227f2a6bc30723f6042a9ffc7f70fce058c14093fea99b1734a0c54cb96464bb45fd41a980b6169c0d454c3894a043459154af837207baa54cbe701422dd2a52c21b0db1528615081fb04c1523e175810ca8d747fc39e54698202088490a545d81fe0c0c39892150442141c04a8fc50eea1c54a29811313e302bc4f8545382a20922a1ad13321fe094c8c65419828a06caa0ad0b329ca448aa05c16104dd502609c8242a5db02741758fa09cf7049c6a4c2fd0e6203fc29282c304ce070c50dc05301691d465c68e7b0ea2286c6a492eca807025c13352ed894246ac16592eca74b500c9d28d18a8070a341408deca7ff518c1508200a7ef0a3460353059682301c5d18b75051a4c129fac42527a54fce0a89310a7d71d7404a863b125a24a415953e9a2823d8489181fb0db14b4616b861302a607d26a4cd49024d477616f929b037653ac4084d49843e149417e82730de2099c02981870b9e3c743758133094202d4010807100e601b49f58c071a9222645ec84250c220f3c9fe93e89a93349494d881323fe47741e48d451a92109496853eb8b9e18ec7a792fea7d30cdc7db53db8d7a091a9e0c0a11e5d286e50d84a127814f3e59193c99fa62f9a9e0c2cb17460b74976c30d102647fc97653a5850633429adc2b70421286e25087511cf6286c5c652f78b9e547a50dca1b024d3f268fc94169437087c7e48a1b25da22fc3c6830f051a14940b78b40a19b0cd41e74a1b9132190c7e286eb0de2087c50d8a1d1cb24bdc212852504ce082c33f8f910b863eda7e4cb5b043e190c180873103824854a559483249139368fd810c93fb17bc39c48a38eba0e1c36f8643267e1f2c18081c129564afca41930b24491d465c68e7b114612843ba875126b5264e16f82e1187d1d463ba82cb1c9a27f48d5830d102647fc6028f550ea2264c86647518e621d4497082d71f92164c111848d0df94e0e2f181ee93fb39342c987510c4a1dd4398821f0dd627f49c193a5117e1e3494d8d25113217ec4c99170a74b0b2c7aa899322e217ec6a683c90932))) (q (ReplayFast.packedGroup 6 0x323c2d194609443016408b82d7062e2d044ad8891026607043a0876d1442006c02982150cda0394ab14a21831219042cd931d012e31cc177941f0f82232c5104c73984a315464782850d9a4512510cc0729222e8a4adc059112204cc4ad817b14421cd429f8ee69443087c139892d2add256e02c82d7062e1d7c3b381170382256c10a8625091e28846498df11cd63a0c04f80ef215928865108c551bd6377c94791f694430ba451088cb0f824f3a510d4e11909256e44882d7062e1d7c3b3811700a64b0460580bd2616025c05e84a1091e10e44ad8a210c5649c24adcddf18e6256c7304a21991a39f476586d71bd5256e36b8eca80f714d429582d700f525661b390669123527c16b8059062e045c0e0820f247e02f4510895912b6006c00c90bb0ec619b4ab188911a3942ee05e8059247e0704107895912b61db439886450c8e070400d923f017a2d0450f92eb11224bea50fc00b002a0b5c0a981ef03da185c046495b92b6492450f495b83820b5c39880b324924c2c01081ed02a654ea4acd23f0e8242e43b6895912b6309433688912ac542e6177956694430b5c18b95690ebe302c5d18b2305ce559a50fc76d1442287cab146078c0e412a02fc05f03d932c610f81870b3609ca02cd56d05ae32c402c8145278a05140db859124ea051416b80bd0486002c00a82b7044612ec912855f011a183c01740599962045c02c46c1a02e421c06290b880b30b5c18b80bd0d82087c1398b410b36061c029801b0266566c85d95850baa19e4aca8fe100b2405c85990b90586066c06290af03be421aac2c2d72b0942ee7f09017217642caacdc21f05ae55bc38d92d101ca2d02accceab1ece06847bb46c182c20614a7494e50b22566466886c1215a505412b90c0ab333f84ac95597a02e404c06090409dcb067477255959d563ba40618f72ab27405ca0a90bb834242ea658d49f196156462dc8546996355a4658558f9ece3d040ca8eaa996332c45ba54019fc250048595577a5d61754abac58d0eb532c66588ba2a0071d9c3af95749963045c16b8317017a32c48018b4102c602dc8584cb18ece1d7c6589577206a448c0d08727224d563612e90e8ab171b3476550038d8202748018c552b13058c1429122ab0f045c05b558582a61584122556f843e55baac1cfa71ff2068476055818b36014c0c3557fa582099aabec5d525d616343aa557b8b42198aabcc44f09a555de0b19574a84713e417788ab01de508aabacdeb18aa37c468bc2eb2aad32c66588d1719a2309468e82e52aad55ce1769474834b167c0d2557180ea130c089556f9ae21b92ab6c1a7176d55ae13886c70e953b9e05e921b28d2040c00080e7004617bc044953080b3040c02c8ee6aad3087c137407b82a207bc03d81ecaacf0704107923f012e1894aaa941eaacb164410855639e3618f432095631e21556e0a2955aaac71ccc97d5561a90e09a2aafc1ef05861ccca5a555d9e36183443c555b836e1c8412455598e66151a0d3c305034d555e31690092aab47d4a705553a5a2151c372817704e154ee180953aaaa31b8c30e554f89ee3b6a78dc6131e35553617f8643289a4afaaa2c63501420822150c21f1ae2486c399954484bf0804150825ea733141c1819398aa970b2c39d55498de61d6a692cc3120123492aa3c58b036d182631694852281181e85080bf2185149e30485270c0d551610f921b05f21cd47a155438c164ff2aa0c7f9049154fe35c82489e7f0b5c79f8242aa7b05140f8553b8c8e191497d553985fa54de3718272aa671adc0a68248aa5f164c9c4552d8c2a07c2159c0950c760acaa91c4072a4554a61fd8e66aa473f4c04f9228aa23102c06754cd816e42caa65c5a10e2512c604e90c2820f47e404e810709620432a54c2f901fe1494161820b04cd526e27c91fca8bb052c121544d8602191c108942b8b363f12314c1bd0c52081a9c6c16f0a494d364458b5a914718540f741a7834e30223e7c6250d8e3f123a2c4fb2899069e3a282cb034e087c3e782e3114549fe1708fd28f9f069c9c687451f2a2c8c3e78c0a9f2b0b2c7ca5151a3f24f220d3d38d05964d349c691510e8a0b2c0d38ba305ba0c34408881323f247fc6058c0517ce17ec7e9892d12521cf439c8b2309be1a645f893a5049a27c413341a7834e2d6a8a8c0bd045a1d4405e938d179210e45d18c05082e49fc5a04d35a2a234d21d9c40b06560eca9c9c69904914e363a282cb271a0b8c9c9821f1147228c1865423a3ea042aa0bd42312cd228e40891f311454e4e9c9938ca807503c25c84c907a54e4e9c984fb17cd4e4e17182cb061a20448f98ba311562feca19848f180d4e363a280bd271a4e4c10f816f0a4a049a9c9d39318154fde2e6867ca74b0884a3e53938e8a4e3405e822d0ea2049c3e58c07110a2f245d1828317ce100481d913b2a2219e493b913d06de44e29c6c0bd045a1d443a2938d1816190ca9393a517922d045918be7013e4e4a9d2c267012e2d045e4939380b62f9c20080cd0f4a205c9fb830ea71b302c05e81270f964e945a08bc900b640ea93fc05b0502414271fc137264527fe0e083010c860e1c95f859b247d22163218094834f069c442938c93fb0b8c71f49c1a9c249fca0f48858e8a069c05e82e305960c3440891f3110a087c451c2f917ce09cc27d942a910b) (q (ReplayFast.packedGroup 6 0x42a911c307244608eaae9c059171907560ea9122ab8f0164ae355d18ac21afaae7c1fd228d573613d914683fb07f46cb82871ba107f613e82811b3d069e0b1827d043a42cc7b09123034e07f436c55cb85e60c5a361c49b0d85572602c8dc51a2e36faae3c27d171957160f981ef00724f9aae1c01f00220232ae0c039048539fe36686d71cfd42ee85d8810a147428c82880bf218956fe10785e302e619226f5d0911bd642ca7dec6451f7956f62cb8648ab774c2c02a8392aa53391ca948e56ab730084009808aab6f13fc177810aab6b287c10855b3822e56c6acd8b22a83f0bbca0f4e4189ce0f4c26484629c6b390473384171c6939062038e40ab5f0b444089049176d569617394f50a06569281cc197207156b63018e56ab570b7418341d183a21ce2ad4d57d2603159498055a780b612845e455a5aace3d74730559dab3a2c8aad1c2e309f60c2c8f39432ab43189404b8212ab3f14f429a86fcab271dc48a34e4188023902ab6c34b22a5558e2b3861a8fff1ffc456547b82aa0922a28c59b0df9182e33e86830c1610d2a04c8730e914dfe09a813304211ee63dc9566a6fb140c3ad5375a9c20bbc27f9450a67308541088053261549c60cf903aa48b090ca30815a80b30164ab6474b8dae1d2a02cc11700b1199639a937480b33024169924500b234d499c862518162c8c5f382ef29c247d47e940598cca087c02c82f305a60c5c3b6873124e21a641235271a4e20b44332821f00b20bcc1698c050bf6000439c82c3117606e43f1940903b54ce69228665043e49c402c82f305a634d412382d1043e016434c8c071252302c4968b232ad2505c0be88b32982510c39c8bd917e217bc35d86b50a8e07249fe52458cca087c938805905e60b4c18b875f1646091c168821f26fe22cca0b8c0a8ccb045c3328c08942f027c20392292acd1996ac98b2324e219943128c0517ce101c922466580b20bcc16983172b262c8c5d182e7142e301c93882d10eda1cc460285fb0002567cab180970cca06e415b947b26724df2332c00105ce01641618211043605845f384072ace1eec3df87bd23fe225c3fd87390cca1c2c3828260ab3f49c460285fb05a21a64acac739116647e4ab38be6942f564cacf8b2284b747cc50b872f05ce03f48fc91f3283e096c04b95950db1567e02c82f305a60c5c3af959d9816566e602959781722f9aacac1b90429564e169805905e60c5c3b38d352abb55745919585813e2f9aabac21f271955be0b79568aacf0b9c7e9425b85d213fc4b3825b0215558e16982f3042a0adc123555daa86556e6058ecb164540a63999028aaaf00e41245543980e2e8c3668c0aa9e70854107859703111b06acb86c1017e030c84b45dd8d16177435e54d1a3ce528e164830ca927091ca30868d8d1a1af2a3dc0fd05a21cb439e8739094a1a6408687bb0fbe1ddc10d937ca50f0bec9435417a3e6505aa30c2430ade091a9e7c2fb29253dd610f8f74a6fb091416181390372076a95dc7c1054535e695e82c2987f30fc05c8d78a17747cc4b3405980b255b2692c16104e101661698c090e5a01645ad82d116ea06ec692811717ce2c8c96780fd05d61eec3bb821b048d360e80487bf0fd6360c5f3504985c60c32692cd252ad9360e17680a129e5352627383ca84b330145f3862f04b1349608b8d2524e22c8c5ba8a211a9230226a8c21f1b51352634c8d49043e36a46a84d498d323522510ca21164535461688c051b0617ec3dd91ff0e7135260dd82eb17460b440838c05116617ec39c4d2585a62dd469a8fe11a4a0bc493881bb22ce302c59195692012058485d4d3585ee1d8c18b4d2596ea0b4c02c916717463f8495d83170ece349469a8b2305a206ec083904911661f0460588cb1a9134d67488c912b163a32692cd511a4a47d469a52bb817a02dc7f0831321854a3e2e68684a4e301645ad516ba02e42cc0cd90aea2cf0bac1768c929fb73f6c16150bba9a20802833c63b2a8541268048c0aa033031480c50458a0e48827b8c58b2ae93b9e1fd8e838142032a73ec43f0f8713e43e14c85990a443ca3d9042990b32140cc819f2209222627d9448910322244404deb817e40ea6efc14505ae3dc2646d04b225a064488c4c85a05e064c81a4347868e4aec01d81ec98e714e429f86489443302c17595571809287e2c885d4834f0614a428591208a45040d0916680b3069c02c82f305fe49e250bc62529c1256e3669192912341240d0916a834f069c5db8059055e0b5ca51805905e222440b0818529ca164417882f51fc2564c5a04891a93e01641788ba316820164189912d03ab058c5ba405980b255b203dc09f142d01664488059017a045c03d81c105ae05140f785ef000205c418b9225026624b4aad895b0eda1cc4985921524de088c0ea824892b7070416b814503de17bc000955c80f70164448813300f605ec0be895b1e3624b450f495b80b2224403d817b12b60b5c18b81330eda1cc44968ee6943f3b9c39987350a8d01ee16b8317144201ec3b18c0a80f7016416b83171682256c44881c1017a1db4398807b03124afc00d8a1f2a764bac072407b80b20b5c18b876d0e6251a408b88910266070429c86470b36164403d931d083a4acc04b922f09d617bc6398c85021a0b9c5d14c858f7e225c6028c0726fa2f9a639cc8d18aa) (ReplayFast.packedGroup 6 0x2e8aad2c27b1bdd46ae25084348fc7302c08b8b750fc646aaacac147036d46ae8d58c0900b22e345db929b1022204c8f991ff0e923b1427b959491032204302559d826204cc0d7559597f612145f8555d872e0fec1f65549828e02240f855138ece0c5aa7cc22504e5530e171948b85120c2a353c6cd0d4d521e13d82831b8150de1448deca8171d34a7e53c985f2544a3d3c7a7061d4d6e2e681b4a3e3189410c480d9b3e571c6df46a785d209fc10e80fd09fe259c765880d118e025c0dc87fb2916083a34dc2fd2a9114a634d86a70a51439e2c785469b07002c05a48cd85f64b523f1c2df05da388a13cc16f04f109a660488cd16821f8c1348d829f2b530c42d4d83976e3e54591426980b22e341678b2301fa2d6c3968d8305e647c43218763104a1d5487385030d8e2e8c5fd82e7043a569407787bb0f7a1ddc3fd8268a3e32d6c6c182f300b22e341678b23181650bc5d1942304b62fec4598ec517e2120caae4d8380b22e341678b2301fa1cb45ba8fe103760bac6c182f717ce4b3c3dd87bf0eee1fac10d821d0402502c5d14d8396462dd417581bb1b06302a3f1c8cd164647c45a088cd26b6567402c8b8d16461f8c5d18b5b180a17ec16793c9180e1a94aca53c986022e8c591875f042e2fec07790f28fc72d6c3f191f19f2a2eda3f1cc05285e302c0b785fb00b22e3416791f1180e1a9439c88b3117647e43f193c90536076c09c81aca85f0be40b7942f0f82232c4b394e10d8e1894a7c542fa83e025c8eed1dd0cd54d6e5ad8b2316ea3f840dd825884d306e4a178268a45b53f4461874d26b547c6178875f0dc647c28eec2b71185439e1788317054e230a466cc09022e2d0402c872d23ba2e345ad8bb7059e233460382890d4a0c3c408881323e61fcc8ff922d10b64b6c25690e71816521c5d1821d05ba50dc11d5487976e01645c68c0705120c3c40887e71026099c04b95a716ea05bca7e94872285569e0dd82df04021ddc0b0821b0a49439e5db82e328ea12145fd48cd976e2d6c02c8b8d119a09ec5d190e727831d74aa848cd96b62edc46687cb0eba2dd404a81bb05be2f9c31293c1111523365db8059171a302c18782e3119a204c8ff8ec517e2569c5d188ab09062feaad3cb5b21cf302c2e690e72a3e2dd2acdc22513e1561611288c2aad70b7c44551dd822e574c5ad8bb7180a17ec8ee8c0705121a9418791ef25b547765a0811723ba574c7aecbb7174609ec7ae51dd976e30145ad95d3059e55ac3b886e304ce53f413a809716ea05848ee556b976e5544aadd3051815521e34586bf0b8a15bc0d74fffa2863ffc89f531985d21b5c98c88aa9fff159c7ff47a18dc61e820d2c1170349484e0bd820e834b06946044d59838248bc0f78a21807215940ae41fd81120204a3f8022834b35640d2805903fa2c8cae9959b18161d7c603828b0d4a450ca1391070276352c2d1934d227907f66ac8315034a28840d382f100b2070490987310ebe30145c681fd180e3d8c2d186a5058644f48a182272ba1484e0d2959c9ab330240d281a705e20c5c16a8059171a30145ad813b0bf653520d2cc091442069c1788059034a2e348a383150ec61d9c60386a51ab22d6c6fec13b29d9356602c8b8d180e1a9460582cf164624b449481c12b0a3564aad87bb0f821b1c8ff88cb0e761ce4a70936f0bde1894139922f044a022420e41a580b20694321952703f906961788059171a2c8c0fe8c0b0ece13fc177831705aa2d6c09d8d590f7e1f043d287db11965614ad382f1062e0a9c06683f3202e0694312820d2ad506963cc868302c206926acc2ef279108268fc91f3282e0adc4e0420584120a6c1024a21822e35640d38dfd18122dd451094870ebe301c90995d2a90f2dd451082f1062e0a9cae99537290e565e6038ecf1809521e6a6828b228d37f60d382f105aa0c5c6ac805916ea30145918d1718161d7c6fe534d8ac2175429b86bea4270a2ca0050cd8aca07c2801c425219937f60fe94009ab3045ca008dfd0ece35626fec0bd2425356602c81fd971a0a2c60341a7968230245d18d5900b2400c0fe80bd024e069c15482c52ba64d346fe8bb6a69b0164ae790039ab20c54a434d59968230246ac8ba29ebb0b3cad5881323fe3b140ea4d5980b235640fe80bd024e069caeb8f5d171a2edc5ad82cf2b5604ec44c8813220e2f648ff933d1d32509ca698ec51c822fc2466c8cd23e61e34ad7934d1a7d3d7602c81fd03822e345db82cf1bfb56ac40991ff1d8a2fc46fe954d09361dd26fec49b0edd35666048d591745270617789c09ab3575c0d395d3022e09f41798d5916463014acb8c0b0ebe301c3528ecf0b46450c5ad913d038250742b095b49bd70b9c7ae4d5984fa087416782f30ec61d9c6058b23180e0ba407e84ff04b61a9440687f111661ce411d81b90bde04e409d81ef16b5069e6048d59017a069c09341d589362fc20d3cba300b207f40d39593273207520d3d5d3059e01640fe872d017a2dd41728163282a448c04b8185030652140d3903b1bd6164400a800b1022016c045808d25364fd46fe4d59822e575ca008059022e35646cb8d6520060a2c6f64d5980b209f41428d59189a37043af87672b91575ea438b40abab3a247348e1f23d63a3aae3d1eb1b594f5601e93d4a90f2e8cae3914684c703bc27c8263290e))))) (q (q (q (ReplayFast.packedGroup 6 0x7b2460c2f7101b1d7c18b40098012302a34ac695089608aa004c0091681201e36690ba80134c5c00492788f6f1edc6cf94871b2d1ede3db9487286d1ede70f827f1ba11b0e11382708c7b05bc17c90b8889b087411d41eb82de0be491f41e385c6502207cc44d0d2d002607c82690382078c00482a705fe4c5c02c81eb0262079c0a481470c7a1dbc3db892d0d8619ac4038ba28f6f48fc0d5867c8c7b09a400481eb03ca051c09880f903820a9c17f863d041e05c449695710226008c26080de8c7b078c2e6863d0369099638e82648c7b03e41348009054e078c0f58131028e17340f2814903ce02f4106867f125a27c406f947d094212e42648435068a0f4a0f5c0f904d2078c00493170f6e1dbc0f581f1036e19d41e2d04b214203148b241eb80b20a9c461876f05fe21bc15681eb174618f440383c503591b0e3618f10900f1dbc17f92d50df639fc8c99487176d0f1609980ff017a08340db81110d02173c2e284352a2602241e283bb264e27c23dbd4bb03c51b0e4f8844d01bd0996391869683c703e498b8009054e078c4618ba3058a0164132463d8a86274450e86f9290e256a132d593101a09fcaea41e381f209a498b8009054e0bfc0e081e30292230c31e926f041e05cc0d5923904c918f607c8269262e002415381e311862e8c31e8ba30ee202f40da85d1087238d4a1a463d83ce0b1402c820d03561dc4ac9880d22e245b48b9827b0cae38720f1d3170ee2078a132c77100b21b0a0f1c0bd036e174421c8e3522c9002607c82ff01fe4c5c13481c10012078c91781ed026205240a3826510de1dbc3db892d296a5564a09869313e2570a132c26901f207040f1922f05fe201c13480f9262e00243b981c103c607b40a3813104ca24b40a482ff01fe27c4a09863d247e22dcadf463d829204c405e95132a51078e00480f905fe4c5c13481c1017a1dbc0f1886f2a421edc49688c124de083c31e954302924bfc7969558aa870bfc3db892d10de03fc0e08f192abe52d4796cba30d264b5479648c1817a548449682ff01fe07044608149028e56c4ada89f0918302f4a9087b7125a070417f886f01fe3c64aaf94b50c2a1a5434993111746554c0db85cf24ee044423e8f2c8f6f070417f886f0cd624b43db8149028e566caac47b785fe21bc07f81c11e32557c11394b483c74c5c004876f01f20bfc07f82690382550c3db88c11e32201c78c8059125a03fc17f876f2a8607040f1923b0112183c4f894132a26151c91f858b035d230613480f9262e00243b780ff05fe550c3db892d029223049379239116e570e08985051e5a2e8aaacc2ff01fe1994aac82c2918309a40a380f9262e002405e876f01fe0bfcaa187b7125a0704ad889f1247e504c46095bf81f20bfc134923f02924c5c3b78ba3036a162c2e9848d1e5b39fc8bb47b785fe05bc91f923704ca051c04493451e31099617f816f247e31cc0e0866b015e02b4132802301b61eda132c2ff038205bc3358225247e31cc4f8400984d203e498b82ff01fe07044968009245e07b4098814704ca21bc2e694b50e66504c16189f10d261a3c93786690e51099613480f9038248bc17f8265100f56fc93742658ee209a407c81c103da48bc02c80bd2a52070407f82ff0262051c4f894130ee20524a89860f247e3cb42a3400984d203e498b8009125a02f440382652a4304c4ae186151e3109960e0800905fe03fc02c82652b8e49bc10786690ce205c478c8149028e3c44a09802301024b542509521171a2edc5f38bd917462fec5e483fb04f60d2c8c055c785fe03fc0e080bd015a02bca5d8149028e56c401195b5a47e504c78855b1815e02b417f80ff038205240a3808d0046504ca8942658b9a0bfc43780ff038202f4132480781f20bfc07f87712a8624b440355439f1648c2403c771017a201ca94c4372a5245920f1c2ff01fe02f498884372a52003c0a38fed03c63c62403c77101f20bfc13481c100b248ec403926f041e48e40a081731e3206ac361c1130a0a1c04361480781f209a40e0808924760bfc07f89f12826544c07c82ff04d248fc057877100b23cb43b8848f017a0d8438086c30ba210e471a907721be44cc8e991b5100e43fa796c5bd0b261b0e36187288f6f0bfc07f8665058619247af85930b2a40447ec87b71e59544e0e08173041a151c30793fca8271ccc11482c280130bfc0e0816f247e24b4004922f03da178c09881492a2500260e0866b05fe05bc91f80bd2aa6002498887712476173431e959d2a2500260e0866b015e02b417f816f247e03fc05e9553262248eca0985cd2b3a24b4004541398e648e4aa19412aaa7051c0d655438a761504324541380460894aa94f49803a003c04642659e9252d4132955f0d261a3c3944f498b9a002417f80ff03823c6433e8149028e3c440468733003a0b0ca0986930e51002617f80ff038248ec30a922f1e9202240408733058608a44f880090045544e37294fca62f03e4134805905e6045ca898b8d1646301ca1782ef21722e8caa18161043a09fc98b8966ab5f47e48f989c0aa270b5417995132b6151262f781391e31459e27b84fb1cc11f8e16394c28e9713dc3a540f98fc6302c5ba9167164640243e088cb2b5d03d625484a52891001607c800501e956be3a28be6a447087413d9222a60b0b1c98255a7ab9a) (ReplayFast.packedGroup 6 0x29b27f4c2d700763fa2a97c5770b590f8e0a9856107c5449ea979123224e068481a552faa5e410c0cb903aaa5f06640ca913caa53088406f552180a655a2a8ec4db09b231b2991d23126460b0aa89c5370a561af29b0c2cb26c2552aa86c3c90596489aa7ac4f305c2535628994afa4e60432a43c4f310bd4826904810ca8c70bac4c14c3385be4a6ca518c32a8b7103c671544985ca518a728c4db09b2135c728543789e60b84a865435848e1a2c9edd46127b5502e4238514914f229c429846ca8130b241658a889c87390c187540189da11b29f5c5430a721bf24e0d1f323f2070417c89c0a7d30b8c4399474a79f0b8c1708c92a70f1fe4a69933d079d4c9e0bd8274a6330a348a34e8b850e3a2a91ac20d04e922a618788a910293cb616591fc987f15bc35f49d1987e27446e14c3f8d4a30fa020c369005a0102017cf2d005e151a3e9c16f03ee19aa0d3ce9902be15ac1e541a5ab4a370a004c0bd034a049c004818d0fa6025418181a72afe44b48a3818d031e065c88c923522d934968918d25220d069e3e99551034d360e0068d82834f00240c681a6834b069415187d2a60b003400580b2a5df057400b852f045548d62b2957c8d23488434884d281630a1c1458e1e805f00bc01080b0a2c708ac1614e8b8276441a692c19120751fc628194f4834b02f40d281270fe2016400491631d16353c6928dc2a2c72d6c3f881a700121f4caa895972ba540260a581ac9ecb1a4c1154f5d843a098e1738262834b00240c681a484d313ec05082689cb704ec66d420382c60a1410194629c6b03f459148b5a3de22d26dfc6b9048d36de07793188fa71f4c6054d978bde35623e9c0591b2e2e320b6c7d302d9365e60295b3260a2eda3a5c2e90e95352e176900884130be41044d25827653542fd8c08987f1a8c6db41ff83fe44b23f8c18d00111f1e2fd8ea88f7f0b1c18647b785961cf239cc59925dd155e17382ef1be10cb60dd82cd0eed09a631a955c845f0b3c196420182ee06d20edcc3f1b1106f68ff87390fbe1ddc11781da820f1eec3df87770fd6086c6928200806700cc72d8d4f0bfa3a2a019c0330bf24e1a019d5ad1a9500265a08107017a049c6048009037a00cc1348301020e2edc2ab87750c863f140f5923f0d8e058402c87b7171a0b2c5d18751843a0b74ad5951d04c1155e0048107006606f4998874d0f962edc3a08059017a53f42ab8dad1b7e1d446cb8407087244ec8b1825721d9155e998874d29fa3d721c6c14712b506f608380bd037a049a11ec27b241107f68fd95aa837b3024004861d012a1894019888501fe09a4083874103fa0b2c11e892d12523014a2d8bd9037a0a9c9c695a6847b016405e8dad1b7e1d4420390c083fb041c5db41bd8602070439882c324761a4c7de40339682041c05e812704d23d94604872d020e2edc5ba82df00b22e34494892d058a0a941538009039a1fc494d881110261fcc8ff8ec517e20e3432a875d180e0a2475486a510b617bc25684e126de00cc0fe8ba280670b7c10e92230db208f42ab81bd006618143e392dc83fb4f3c0fe90bf1c690e361348009020e0e347b24f9580e622e21c6c2c516ea30245db87f12536204c8ff8c051eaa2f643ba8059171a24a4496923527322e8c13d838d1f2938d671a8272871b0aa43a6871b036e05240f3838ca46b0a941539536a18310e48b250bf829207c245cc4e707a622e41e84f65820e02f40939235001209a40838bb716ea01645c682c705be0c3440991ff18123d945ec936f1eaa216c602875d180d3d9602c8b8d176e2dd416382df061a204c8ff8c091d8a2fc43968811125224b47b28775180e1854352885b095a42fc8608ba2a17f185485f8e35262f05242e281b69ecb0b1c5ba82df061a204c8ff8ec517e22044496931727322e8c10e827b1eca1b1c7ca53178dc642fa91ac107001209a405e81270fe301645c68bb70fe248d46038289228d48d6aa893eb0b9a4e64908c149035d1fc602c8b8d176e1fc4ad351518b8a5642860c21d24461b6409c94ae9ecb3d9490893e8a17f03fc398830324623f1413a827302ea0adc11381fd03e6185c0a050bb83da178c7f0c56b0c313e56891958d22893cb600f801901613ca6367870e9cff01cc1d147af8f5e03ca73dc6c70e1d39e600e8017016938d63a68fad1f6d3876371875a943b058473d47f198122edc02c8b8d012a1874aa886eb180e1a9414487f1232122e619a84388fe354bc35f42a385ee499a083c269020e002408b8b4105aa016446082a3171a301c6048ba316461a9410e827f05ce454416787f1116608eca2492da85470bdc9338259a81607aa083c00905ee09a416a873100b2230412c8b8d16ea301c6048ba30d4a1cb416782e5043a09fc08b8b231fc203f469a8c05143a01dc07388b90372041c15188b30f823e5250ece1d164522e6167923503e61fd42f788b925b527463548e788d1f1a3c35f425984d2002416a805926ce1d8c5c68b7518123014167825917b23ca4a2d42599c6a27445ba811716463f8416a80591182301c9b38763125224b450e81b904b138d65ba811716460bac16a93670ec6301403b8e1daa462f9a50ec0e705aa230417b8731058607cc11386170c1e1afc05e8fb7016e287438390c09ba3052430b81f0943b02f47f090be93a3045ca00495b8112)) (q (ReplayFast.packedGroup 6 0x3c0c78b4f5b8e661cc47ad4f178a9a15ec99a934b27661c0c32a8f169eb7166c37b4f5386ce0e6a7a6c59908f61bda6ffc54f06ea4de26e6c54b0a9a3fec7f3813f1fa1366639a82bf056a1cc42ca941b041e194a6c9cd931b9a366413f8dfe9e971cd4399832321cd3cae2b8873308c21af439190109e2f3e3c7d34f0f8e621c0c0944f03910609dc6b14ea3abf2503a1adc00b1dfe0d6c95b4de988c21af26b3cf4d1e8e3d2c09f8f52808f011c45047d78b321f5a6b1c375274120c602383230e6a1ccc39881312c82151c2a4856f1062358c3eb8f2b20161c2c07d4d638e661cc46b148318e661cc44188d638fae3fda418c7330e620dd47df87d788f61c023eac36f06ea3eaa1abc54b0cae16aa033c2bb056a09bc0c684c5099606d4b2487d70aea16f42dc858b0b1e11f40338f8f2021019e81182b5057609bc7b38f6f057e0ad4108873100ce3c3c7ab825708d6358c6f4862d1bcd019e03387d510620d5c7894d639ace358c3658d6886af0954398846b06ae37a46f392b70c563c0a4dfcfd910db3f0c1b48ec08faf04c415d82b504de06d42b296490e6a1ccc26284cb2c82151c191847d10da1c9439385d11eb63d7c7ea8fd9137e0da478b8f8d1f7611ac3eb49bf9d5e3a8c12a846b137d21b60da84c509960c8c23e82bb056a09bc4368f5b1ebe592c7eacebf1faa0da47df564b8e62271c12a825d1e293d7e7538f4b06d23d1a436c32305760ad4137818d06c6173c4368f8f1ebe1314265832308fa1cc48088255138f271c4df86cb13853e3e39885210ed921b67a28f151f1e21b47d14f5b898a132c191847d05760ad413787311376277c4f486d71f463d6c1298f2aac931ccc398858d0e3e1be2b23cfa70e12404239bc5ef0e6d59162ca8f7eac871c747fc56418e6a1ccc09883210ae2151ab1fcfcb1f660da475c45b38a9e15347dd4423875215542d98422ac7b1d9cae5563b881a17e4b054b03ac762c0c3018adcac7717f42fd8ae0ac73153c1b3933486af013c2358356ac6f1c5c9964781846a1e02411c4e71046118ab1ac87b076e56aa428c2e309b62142b19c4d710f558c631688a4ac5f10b430a8680ac5b0b8427992c4ac570b442fd960aaa771cc4a9d562989e6136ca6a5627813e1014a7a5625850656aa9a9c02d034215ec9a9934a828700dc0a154ef85c613dca779048a98b139c1e952e989e25164a594e2f9c5e2b4c2048adc9c5f10542078e2e8d0f13c43434acb88261064565524f806e156c927833290a30b2c43d877b10ce21c48ff878d2a961c1c1854457a5d2552a1d3c6a309c21cb421f84ed298a2194433885123fe115c39d8737052e0e9c405548d859617eca4694a2ac47198444b886aa8ef0b1ca61487385c621cca3b5621a946587ea058818ac3b585439f561b86021d52b0cc2892bc1585e2c78358a98714541db94c2ac2b4ad428a54f185c653c2b09c40314754fa6163828927d158461779474a9170b1ca45560f814651529b7c2ed0ef545368a6837506de4522786c6771e19401e1739006a2cf13c48b353258e2a4c927c8c1c91f211d1626d936e84530bb43a240f9845203e2155c2bd000217bc15581f2ac1b00ac88642518fda09423c1c2ef0f0510769bf841c93ef0b344fb48618d9e2182b05c4db0fa1504e0809412931b2634a60548189e25204288560985c60b7c16e8d688d1b13a434656079752545c60b560585a21ceab01c4db1279580627884f3185957fe10f82472bfb0a941395125a082064489255d58ac65752645c4f109e613b464555fba29641041b49152abf3118412355f7813a518aafac4f109e62992a47c09d291d57ce00a800b011557c62ce8546a09f41341b3904ea29b45341b49154abdf45f41b4918284cb088c132403d807a0d02af6d043207a0d9c81f55a5ab4a118aaf5c52b06bd5166a2c88ca8d0f1a1c28955e989e221ec1719481a9022192af3c4f12965579615782a50489578e27882e32589578628a95df876e0c3aae9c1312ba54fce16b81ef27e607caaeec2e3114932c60298cb0abb750c45d455d989b6291aaebc4db179d573615b821f257d570e207841517814c36111930c95b32b6456f95c32b992b6656a8ad92a2e2ab27bac0ff1ee93b7eacc8edeabab00ec1a255d3826a07ba703c4d909ae381a76fcf6f1d563ddc76f8f6a941b136c26b8a0ca0930b2c82455cfa81e0f3aae6cae308122b6276fc0491dbd54a62f78000a69f15b49a754e5889654a2658ccb129c9516e177898294db29b4a2d8a6aab934a4419f856d0491571e82081952249570e2049517155d56fe2dc9274ab6b15842b2824495bf2b7c56a55b38ac60d1270ac4db09ae3852ad8c2c916bd56b617193609fd3495c39d403d807a3fa2ad3c6cd174127be26c84d713dd55e626c95168ef713c43bd5493a926088611095789a5314bc69455798576088cabc557d826255f2ad2d29104912b7e2048adeab37052c01f4085810a008aacbc21f05fa09ba8cfc5330a821882084c4f3233e0422ac9c2e10619564635d8244ab1b136c26c8bdea61b1ad4986445f89b61364570445b88be116a7f2c2d71fc955fe26d84d717ed55f609981acaae315a419f555f85fa1bac361555d89e649b2aacc2c905962d82aa8c0ef2a8713cc8cf810a9c9b0b8472653b98e62087c9dc553789da1442536c4150812) (q (ReplayFast.packedGroup 6 0xeb407b80670e5614742d487030e3a3a747df83551d7e58e443f887d1106208497182770f3d16a62a6857b0e621db432a95990b5a220c13b85a90e163e343eb8eae8b5315ec2d6888304ee21f4971887f10421cac3988d191a42347c26d877b053a3dac3cf8eaa86ab3e8c0d08ebe86a301441d68ff72c8601441d68ff71f661ccc15a8731057616a429586f70df2119478f826f1d72013c07b802d2b32018c3c892e306aa0d442c08eef1fe116a602883ad1fee0cbc7cb8fb30d32019c39a8733055a12f415d84cb0262091c2318eff02ba08d422a8013197e151c75c859b032a3d42197c6b10e620cbc2a7854b199d0cbe02880f70e560cbc43f887d1106208497182770b663e7c74d8fbb0b523af43cfc57b005a4de4781879f1daa4b9421f84f5072e137442a45b380a203dc2d988811dfa3ac442ec04910b922062b780f70e66220435e8451066237fc01a8ea091031c8c38c9010865f15ec07b8733065e15bc2d985ad0b5e195438181290d7a11447e18f09006a0cc4414879b1d821f5e0248d628b6715bc2bd805101ee1ccc2d98fa31f1a3be438c80350d7a1144198881f25c61f5c7ad8f1508ca013c1aa47d79e8a066475745b38342065c753856f0e663afc38c86bd090a3d6a197c0f71f3e0cbc2d4c1a11d790cbe2d685af0caa1c0c094900e80a31ac47b58051075a566432a858501ee4d2c43e92e310c63c5407b8eab0caa01249a9405181ee1cd439885a91f161f5c1978fb9113a16ccade8050865f1f5c4508f8b0b520eb41f980f700ce220428e87312b3233b4b1c8cf319e233ac43f84db09e2208445282932c760cba3ebc8a10b520eb407b80671fe23e5c36382b505763ae43eb8f5104e2065496f48a19f16128409440519e8e01447c647d78e6a1cc4ade405180a222822d4cf8b0d620eb42d4852b0252227438185b30fae25dc07b80672b32128467649778cae3dea3ebc3ad01ee1cd430c83a52b324cd443f8821065f3aac1978f6a8d630eb47bb45a9875a1cd439981310b52151c3eb86b11ff2227639181288d631ac4440c6c710db3c3cb2346b180ce0eb41a486b08faf019c09887330e6a151c009815d055a1e0615d82468d631cc4acc897712fe18ac76f45a9875a15ac2d48f7b0cae3dda2d4c3ad0ade1e042b585490b0a03dc3588fef1f6a3fec2d4887f10423d4c78046b1875a15bc35887818e0604a47fc8705201d04a639881288d6315bc2a486c7075a03dc35887811f2d1ac62f08585063616a443e92e310c61ac43bc86891e4d1ac651184a113c10eb61c883ac8ae3283c509862b13f50eb62b880670aca1ac407b82bf056a1cc41d692af0422563c6798ced0c5a32b22b8c0670aca1ac47bf43ad8cf23e2a07bc3630ae20eb494880f70fae16ac43647d78fae0db41b48fae8faf3ad41b28eb081ef0d8c1d6929101ee15c47598fab06e63f1c3eacfd90b5714742d546b18b164ec21d6c57101ee0d8c1d6940f0c0a147c4df85ab8e6216aa302c067099e12f41e68ea5079516ae39386790ed90eb62b8836300ce0ab415d85ab0bb60eb451095f90ae2019c1b185ab0bb60eb475280f7099e12f41e58679137d0eb603384cf097a0eb43fc83cd0cea0f4a2d5c57100ce12f426585ab27aa4d7a2d5c2ad057636fa1d6c2bf055a0eb22b8c57101ee0d8c03382ad057658fc75193d48ae303dc1b1806706b64f54a0785ab06b71f5475983671d610d5e9798eb506de3f1a07bceab06b61f5c1b1837713020d5c07b81a1033215c493b8f468ae304c42b88f5f1e890d5e1ab940f00ce4f542d5c2ad057657e21abc7030e661cc41ab8f4d1f7d0d5e3848f8c827f366402b92a881ef0c8c1a480670e6a133c16084c5097a04c47b587f90ae24f54b209291281e07347af8739045a15d42ca83a508a2220407b900508c2400434486b1113a482c9ac8f2481ef59042ba8571027e16ac1ab865501ed04fe94883a500ce1fe40e6887f10fa221c905813f0bc2195c302413f9ee613141918131097a1cd426782c10ae21ce409f916f26b23c82440cd671eae178432b888106ad26063eb834906c61cc42a589811f5e333e2d98fb51e1a3f0a4c0d40f08c237323ebc35b06ea3aaa1adc58706b63ae22c3c1310aca3d2a1adc36305233e5c0338733056a1cc415d8f1f0b623d44137819504a6335c3eb8ff70b0e0d6c14887030e0e1b2c7f98ccf0ade121435e4291832a019c66a8cd30522126c1168ccd27ce1ab47f947d78e661cc43eb45b1a4ba260474f406780ce16c41b19277204516c678b8f6f1fa23aac03381ab031a04c42ce8f5f0ad615bc7bb90e70b613c0e0228d628b633d9c7c18f130e16011478185b0a1cf3dec39a87310caa195c3248f7e9fa33dac78b806702623f423c0cff31f663fdc77f86890f01408e78b8f6ea01700b49de4fd18ae23f427eac56b1ef53f467b78f5f8e6a1ccc19195f09e5719243388ec09e2f3aac03381ab1e2e3dda777c7350e62165c3298649041a3bbc1ec8fdd0ce23fe278bc067031a1cd4399857b06de3c5c19085712c824bfc2cd8f671ebe4ecc7e887091e56402a7e8d3630b6219547e880f78e6a3dec07b8f729fa3196c7bf4f5f80ce3c5cb20859b06de21f49718f8710c63c4a78bcf171ed63e0c2a7802d00920634399856f1ac622bc3c9870310421af42288dfe9e2f3dac0c6836f0092) (ReplayFast.packedGroup 6 0x278c29f8531064a0c9c4f386190bf23de47fe84d28f3f101c1fc88e08f03035c00147798ef227cc30189948ef317e42fd898a8e730bcc978472ba81622f237cc50309a51b4e06a82128d930b4c69a46b188aa08dc4d8465d865e23da32dc403122d18164f489db129e0f641eb93748be31394a8c45e589ca023228cc5e506460c9419385a90a42146428d83651fae3f6426945e58642148428c851b1f863f0491045bb86ea25622d9c12d025e1dda2d8c2d32c7916a628f85210a32146c7f58fed2441167604f941e8b0f10144f6457d87f628022bac57513da1034500457587ee100c4f9456f91aa10144a943ad8e621404910433388aa0cca1a8d10d2c1a156a1a4c5e30bca085219ac455073608d49314331a29a57b2197c2d10bf6136c39e4291a522021c3fc40f7a2b6067489d406780b229c2032c3d907ae3bc2028ce331c7a375ca118c62808f3dfc1eb8f6e80630144250803100a2011c03393d5099e0b0415684c5097a019419a949280cb00c4a4c8051855a00c4a07846100ce1e049ea404780621234242940e8063011c01880570b3a20dc93b40319ed600c402880f71d56011c2c38f770cba402c410887f065d01467bd80510062019c75285751ed501467b580470b0e3ddc755802d008e00c41f9860501ee153c96c882910421e6c43f829100ca15bc02886552a5d019614880651d550a4602385871d5604c47bb8f7b033215ac7af8f40827f0f6c775405186461cd439981310ad659142a3403180a200c409f8eb90b0e3aca09fc0311ee6014409f8fcb00a21f5209fc0311ee6161c1c2829080630cc47b9803100a23acc39a87311d76165479540318062011e0288f6e80630cc47b980310a960e1409f83850b3e03dc03382b505763e740d080470b6209bc7928f571996095c41840478b3a16647ab804720090cc67b980310a96167c07b86570aee3dac75595990b5a220c13b8f031e250cbe2be8f40806301447b785871eee0c8c39a87330e6204c401885950a8e19242b586711ff900c6098803106aa3f547af403180623daa032cf031e4100c6018854f064603dc39a84cf0582131425e81311efe3dec2bb856b0b5e4d2c39c865510d900c607b806710fe20847bd8ea51d9a00c403283a50ade19dc7c540518b521cd4398832f00a2162c324866d1f1501461978f6b06920ea41d5805100ce0cc475286691dc10cc67b5834907523dea028c0510c0a15bc7f783310e6a0afc15a87310c92193c2cb820e86933ddc1978f6b01ee0cc47748351105a208403280351ded0cc603392c11e820d2419843559e820d260cc8eaa865f3dfc02886051ed60d2419783d7075a03dc1aa856f1fde196c1c98e368adf1cd47f043ad80a218147b5832f0ade3dac0338ea5075a15d61d58ecc875b0f5c0288605069203dc1d6456f80a218147b5832f0cfd11fe17684db0ef50eb61c98e2c865f15941eb8735065e18647bd835587521964724432f8aca03dc39a8733026219541aa83a907563dec0338ea5065d0d567248e2d13da16dc2a3435180960f649aa43319ed60144302831b01ee019c39a87330e6204c477b803506a2155423f856506620ea46718cff12da25ac68092e50a8e207c2ba85bb0b1616342db8cfd19f619642f890050d921de2198c47f0aca0d442aa8ef7006a014430280f700ce04c41aa83ad08a20cc4414879b270a3ad21d6c7330e4a1af21aac7350e6612f426584631fce0d5422a83ad1a2225c42fc85470b6e343a23fc3511dee00d4028860501ee019c25e84cb08fe15bc23186b10af616cc7f384551a2233d42fc93568b674ef492585b28d633f747f983a908aa33d223fc3510aaa3bdc01a80510c0a0c6c07b80670e6a1ccc398813108fe1ac47ee83a919fe25b44b58d0125ca33ec2f88547103e19642ba920b1fe21de497f85931ea23fdc36993728d6311fc1a880510c0a019c2d483a90cba33ea2d4c0511ee511fe1a885550bde3bdc01a805101ee1ccc32a847f0af616b49ab887f08a211544108685277a3f9c39186bc88ff0d440288605069203dc0338fdd07520e4c67143519dee014430280f70e6a1ccc23f8fdf0ad6186432a83511fba15ec9ab845108aa3f9c35e87231fd911fe77b80510c0a03dc033847f0d621be439585a908aa339c4b88f7b00ce1cd439981311d4a15ac76c85470b6e1862395c06707562ce237cc0510c0a11fc3588ef700ce1be41d58cf508aa3e0a37ccef700a211fc358859f069203dc03385a908aa0e4c67346b18e6615bc35e87030e461c947fc8ee31ffa019c7528ee088ff3bdc028860501ee019c25e84cb08c615bc358847f0df21cac671849719f91cae03380f708fe1be43cf83f70e551e7e3cf8cef092633aa3cfc49709223462395cd0b092e339223fc48108fe338c67583f719c91be607b80670e621be4395879f19d2124468a83f71a091e7e39886cb19e6124468e83f71a191cae68086cb19ed1be67c38731275a3dda358c4510e6a15ec9ab86550c323dea2d9c57b0cba4d2a2d4c0671ff63a9476e43ad99fe25b467a85470d4616ec67e435599ce33c43518cef0e4e3fb21a8c6731fd90cbe3398ee080a30d44197805101ee0d541d68ec11f4e15342bd93b310fe21f4441882125c616a21d6c355075a560a1eec3dd101516a67e182770e563c0c74b879e86ab0cbc1a8854d00a2)))) (q (q (ReplayFast.packedGroup 6 0x412228dc3ab0c2a17bc0208943127a23dc271c4f109b60b44215c7850e790eae215892d0cb60eaa215c3ab07e631cc21584e50be254a41d6442b8756048421589f30afa239a215c79f13da104447143ab8a361cdc6398013064a0c8401083ab09c6022c049842b27690eae2f283ab0e6e24b428a88710f1a219c8ff85fd121a23bc4cb874f85c2528a32ec65d0e9e475c383918e8e9f1c1438591928cbb46448ed870923a9179639b85e5125a145443391ff127a17f632e89308bcb31cc4b787370026008408e85e509c5143e28787748a371cdc29f85310c350d9e1b3907c8757047c6398737075656e4271892d0a1e283448e8515126e219c8ff893d0d46581447b44e38e62140428d853f0a62186c192832124420f4c2488f78875731cc39b87310a7e14c400d832506421d3c1d587650c36138c08d85fd24423de42488781079517f649684e711ee23bc48994871279138e39b853f0a62186c49686252b7234142488cf7126112463bc8a25132e17f44fa43ab8e9e1cdc639853f0a7214c419183210c363404adc8d05075624b4271849309221f541d685d30a3e03aa682c32506425312680c7370a7e14c430d8d0109c6139c1d5892c9a033404092892c9a031cdc3a78c730e62488400d832506421e046a483aa8e9f1cdc639853f0a6212dc3a78501125a186c08f8325064256e41e983aa99ff065495b4cfd88aa437a479c5ef245d1cde48b853f0a72193467d893d038231cc49886250a1e136c27789370a1a219c43591ff112e216c48082d7245623cc0a281ef0e6e31cc28789371262189434c8cf7245617bc1ef88f299f716a44964cf7ac46145267ac9c70d9a1b3c5094ccf806207ba65fd1a5236a0d9c8e44acbaa165422538c35b2c7d258627884f312c1283e01882bf055a07ba500d229021927e629f8531064256e430d83ce93c7288445282ef11dd274e1658f5493930b2c96941fd84f60b1c0fe8dea8baf23dcb15893c8adf136c538450f8ade0454250850f0bae100c20989da8baf01044f183fd1401143e24789250936283459c850f10ca47e447785d7122e4b3c47d45d78936283459c850f10ca47e44778deb0942010429c85310646004c48286e31262245c488834b13162404a7e85d711e605742d290db230608c488f49bda66202524a6ce2f081a2b2a2b7c4a10082142c21c856f0fae196c4888323064233dc838836711bb0dbc82d47d78e4e1c7c30e456f894201042858439091e0c8c00d8321004202cc2b78a0f13f623944ab89df0806027c86490c706d2406a2b7c7d70042006c05984a10082142c21c856f122e128419189bd0806274c3af89c9129a23724e9c323219646d404f834b11bd26f602089d311ce1d7c04f84052195253604f834b219115be3eb84a10082142c21c8323129a15bc4a9894f0ebe33d23ebc4a10082142c21c849b091e0c8c3eb89bd0ade254c65f894e937b1284020850b0872126c1708ccf13f2135caa186c501de0b1c4de898b135d333e2508323199e239c46f8403197f0d2c8da872719ed1f5e4fd88e512ae282404f84d7286d0106020832b8fae0cac3e58cbe80830cac28590eb008133de1918321232a16ec8d7432b8fae126c3eb848f09421d74195842d0646245c488892507fa33d61a591b486571f5c24784a10eba0c8c19089171222249448e891306960cac8ce4ce386960f9a667c2e11df5276618089d894e30b2cb164a23876e0c2a4f0c2df06191f5e49b8041144624944f0886710e247fc3c69603127a0b2c1e4885b2a96589448e89010d322414a4e8a7105ae1f5c4894a23926e01046678905127a0b2cb12881323fe288a667c50306460c9c7c44a238792121448e49e1ac0654da4d1c3f70a2525be07f89e0904b0c0c10b404194460102027d44b10cd01064698825199e338c4778021003602cc67a8041134625bc04e804f1a69010600d80210166027c0204cf585ee27641548d34809f14e400d81870a62004c16a815b215e42cc0c790b0808314c40098d3505aa056c1918321216a42dc85790b3215642b480b916b009e0102671d2a5199f045c4864cbf8036008405a8266904b234c4868d3505a614c4285801305aa057c65f88250042006c66780b52b7206dc33786c0904b1d8c90e82f70a620c8419388250eaa4cfc25b932d036e173c23184a2999f1d8c321816f0f3132fe69a82d3002614c416a815f297634d416a82d3002614c40af8539003632fc3219275035932fe3b182f7104a1d5428193ea967313bc279895294e30c8419384e708c5288e08f890c9397234c2028916903f207c4e54a2189b2244a4f3c03127ad2786398904493032604af79052876b0fe41da49d98c8608524e6d1ef131126fe0ad8248932b0b4ca4e498b843e54e24c0d04f06de0dd48bc497f8d4625c24bbc21d04fe098e367826292e30b2ca4b496b859e489c76243ab922624f429f853100260c8401080930c4223dca608603117a46b48548847075614524acc3f710bd23562e5868491430bb4a4046b18a321244488424b849648841908fc1064e3c1c23184551239092e15d82ad0062092c0188f3d06423f0c1938f0908c61ac2440c2e30ef521f61928327201a403c269465b8cb624c2436c905128622ac492485590ce47fc7624837850e0c3a418c40f0a25207e1fb89cc8faf530447b47d593b2) (q (ReplayFast.packedGroup 6 0x3bec47445718ae20c9c496849914191ac6193892d093227ba302c037128604944ae86cd129516a601b8943024a16a22b8c48d0ae116a64ae86cb12ad15c64a18013064e24b443d886523e600dc1719481024a258435885708a73135c2884037824a23bc4a18327125a14e443291f30936123c01b82090921150e1938a0d125914e624d8327125a04944b08a0d0a21146616394a689630b8ca51432789620c9c28c44b1893e14842584519893a14644f44327893e14e42a184890dee0c9c24e8125023a0c8c28c85a9129e277c3658ecb13b618141ed91c0864f127c24e851913c904960928327092a24b2195c2e325a50c9e285832b0026250c193893710a224f2193c49b024b004c08c8737024a250c171892d141a21ec3bd886510e21b1c8f9878d10da0bec9fd87bf1201049639b8119125a28340098323064e141423e86c7024a21948f995e712851cde08c832a8d63195c49b4037806e2834288886523e621b232bc6cb296512c6244811d0961180e06a94aa8a03087cacb81ab04890f7627b872f087e135c286886523e6214c3a3874308da0a741ee44b18a0212c2009c013121917c640889888baf1064af04125824a14422c3c2e309e2143e26d89c8865724b4009811d0656143c04a457d8e4e1dba2bac635290114fe37394fc8a630b2c36244e38a021d4a258c7590ea60bf49f541ff85fa1d62009c11f0026234a017c2f127f5006e2788eda8027006c08e853f0a7214c42a18117002600bc47d88ef1262027485e862f122d011e86181ff22e50086179923e8037006c08f8123125a010408b88ef11a6250c47d8d4b0f82232c11489168037047c009c013023a006c010804726390f3647780a3122d0eb616a95ca864b5164a18411b89b65812047d10f2086066c89e4013824624b4b01811f11a615f408d8123125a004c39b89308027023c1f98123125a13cc289886523f2004c6a588fb05e647e4a0f8097023a14e400d95af04260adca0b81888237045c32a8123125a023c1f9811a839706840ce9032823723bc49884f30bad00de27884ed1425004e009811f006e14e429f85430a620bd401788ef11a60c4c08d415fa4da216a01bc01b023e56e400180130a7e14e42988543022e00bc01b88ef11a6046e25888fa806f008429f81cb011e0fcc01b8123125a0c54161821b11de03f427988fb11ee24f40dd82d109b60bac396877726e1004e009808f023619e429c85310e4e1eb208dc01b023e0bcc08e80210235004e179811f023a006c01080130237572c15481172529004e009893d024624b426d808f07e624c447b832f117a211c08d850c802714c4009832502be06da192c767024624b402082f3023e023c16981172b7223bc4a1942f125a01044a188ef05de19dc08e801b004202cc10a82b7064a1094510848d075a1dea192c543086a34149ed411b824624b408b8b38811f047c04789f9024624b40208321011e56e409283cf0bde0c941e684d50235124648b8943045223ea08dc51110ce24f48ff811a827f0bbc77d412989b6516a092c4f10f3d046e39e82d111ed024e0eb915c811f047c0098021011e234c04988f7212e01e44894093824624b4049858711c6103c4f64093824624b42ba80411442024c04b811b11ce516c4a140938026008404980d880cb0bb431a80a11111011e08b80b2806f131425e8539008e00dc1c885ab025254ac092403780ca011c29f853106460c8401b861b084a29c4488403780ca0c8c1908f7b14e20e941908f6b06463ddc7b78555006204742bd8f351efe00dc32b93ef033e3aaa032c04700ca14fc29886211ef604a40189599036e1e02094c2ad056a19e418b40658a7e14c4310803106460c842488fcd1e723ed47fe85ab113a04a47f78f991ff61c0c1198ee4808f12f43988123125a047419183250642011c1e585ef00ca3f8c7e3813f1dda0f945038a05131e13c426d82d10fa104fe023813f064212f419295b90799019625e8321064a011c1e684e300ca56e409fc321064a12f406883cc80cb0474032813e89c712f41908325008e0f2c2f78731024624b45038a0509c6263a2c3c3f7080a2382023c53f0a62188408e83231ef6161c0238f728b0f28144f68603131d146e15f8cce89cb0dac1bb9058827f04741918fcf027e3f1a1d6ccf5138e289c36b8a1087574494886424ba4665302092c24b10f9047609283ab0b0e146c49684290be21854190832509ca0f34adc85ef00020eb408e8625121a24f44a188ef2ab20b8c27f8749118a47fc39e84df0d622472092c51b125a161c27283ab085217c430a8321064a0f3409295b8823b146c08e892c8b0f161c28d812112591e064b6897b0c0625922c3c51b125a161c3c08519093a237a3c0c91307f6245a2c3ccfb0a37189428d87d50b0e2884aee890d0b0e1f5428d86250f01161e28d858712a21f54312811b103e2884af449518faa146c31288e705de2884a4048e792a60fdc4a845878a36161c47083f711c5161e28d840f0b0d1f5639b83aa8f3f13bc5034781822e278a3bcc4f10e851cde02089428bfb0ba445245e58a1610d228dc3ab0082250c28d8625127a136c45282e305de24342bec11711dd0d9e832836720dd146e192832107e6146c1e589cb09aa0eac020894309e224f4312857d121a5204177811b11dd15f6171874923ce) (ReplayFast.packedGroup 6 0x4bea2b8c013252515460098e748567004c15942a180260a822a3c0131f6d150e00994b68a3b004c956441d80261072262c01310f10e0e00983828087004c021414180260502229c01329690d6e0098f4286af004c788435580261b9215ac0130c2101f6009807c853f004c45b427180264c22095c01325fd04a600985468047004c01140d385761cc415a812904e23e2c38e812b01a6114c1aa859f006206bc1ab92f3053e0d6a095c26f025509c60948f411f1604a422982bb056a09c47c38f670062167c0d783550e12095466987230e6912f626d84f10ef614441498fe88857136ca8b40d38252114c2cf80310366114c09483551f1610ac398845302520d546798cf11f1600c415682b50576136c278851110ca219c8f991ff01a61b1c1388ccb2a2e22ac6778ce90e46120c122879e81a71cc4229812906aa33cc2788cf109b6144443291f301a60afc15a936f0e8647c4656442b8a4233aa1a8c4db09e210aa069c4530b3e04a401881b3012e0d547c582bf0e660ab415d8243197608dc39186bf0ace07bc65185a900ee0d441f9851d01a633aca878a6a86a3114c2cf8129006206cc1aa82bb055a090c65d82371f161c8c39986bf0ace0afc0f78ca30b5215d426784bd07963dcc29080d114da33aa094c4530b3e00c40db959906a204a426282b50e620aec0c180530226150a1a8c1291f16114c93b859f00620ab439882bb2b3206dc1ab92f314e2147414f8723048a0d4411b8cc5198e32e42c38cc086a300c415d82ad0e4609143b382370e6232ac6618cc5198e330417684db2c610a7e2b88f8b0a3a00c4156873105763e3c2ba8677048a08dc6628cc7193e33042d484f10786217c65e41299f16114c93b859f00620afc15682b5057604a47c79599036e0a7c1ab8a710ce219dc2ba8571042a091406a8237193e16a41e18090853f3e2c22981290b3e00c40db9599057e0ad43988cf119e6148437f8ceb09b613c428888652b5e045c61041298fa249dc09486251f16148401882bb055a1c8c12284530b3e1cc4acc8351197633146638cc106ae4bcc53884f109b614443388571114a219c6618c9f23fe0a7a1a8c723046d04a67c585210fa200c415d82ad0e460914229859f057e0ad43988215012e56641a880ab046e04a21a8c4530b3e3e2c93b871d0e461484acc87ad0fa21c0c2a88350825333146638c1d025233022a8d5990a4200c415d82ad0e46091415f8439086a19dc0f7855114e20f0c2d48237193d154601882bb055a16aa1a8c55100620d5c67285af19d629ac43f8405251a3e4c75a83511fcd1f46229859f006206da3d6c5790aee40120c1d3c304e6060a3cfccbb1d8a339a3c0c5fb1ef5064e3c081931e6d1e06018819d032e3cc239bc78d04f656aa39ac03105760ab41228237196d16ae12282371975064e0ce81931e89114e7bb8f8b0e6a1ccc229865b0b561c9c7c7875900623d9c79a82371d563dcc0cd87368eb3004cabe91508e6f32ec1b9836d1ed64c1c7b7445380620ab415d82450e42114a32dc7212ba108de01882371e6e3cec11a8ef2846f3c1411982371df116a60188f351d9a075c7bd45758e6615b46f44551806215442a68f3a8ae300c415f82ad03da4bd428d4543984233cc656860519c9124604f8d6088a700c439982ad0576090cae84311880a0c421f2d29b23f6352a1e6c41925890c9e00981f303de01b4940432380260be40e0821f243651a408182ab2b82008ca90921286430bdc9be4125856e0aa41214085802601fc042411d802615ac0a040418026010c001403784ea1d3438e8772802704944778041064e24b4009874f11ee00dcb019436806f00dc092811d012e52ac1e688fa80830c9c496803700822064423865b0a2900de01b893707ca1b1c4a183210d9a0c8c9f2890486470c9c4968323141a04944b0851110ca47cc2484323890a0c8a1f2c3230026250c1718327125a1dec242854286430c8c24283e5064200dc4a18327125a004c4e18a0b136a135c163827b2c690c861f2832112861b344dd845313510f961f283230642250c24285710aea16a430289db08a626ba302c22923ea4b3a2d4c5750642267c229899a8aeb00dc009894305c60c9c4968a0b1406269426b85748ae30c8c24283e5064200dc0098327125a15c44f28a0b140626d426b83fd058e58b22b8c323090a0f94190801312860b8c193892d0ae227744ed89ad09ae0b1ca40943707b6530a2b8c323090a0f94009894305c60c9c4968453136258cc432887113821e34a51898688a70c9c496801312860b1ca6183fd122d0f961918321006e004c4a182e3064e24b4092895d129e12144aa84d72c661dec43286c70c0a47cc4a983fd0452251c9f2947712910c8e01b8943064e24b4092801306462574428895e8647004c4a182e3064e24b40928961064652cc76588c71196494c42389250ef61454253940107b2245a191c925006e250c36589368643004c4a182e3064e24b4397812512c20c8c1908571091a1264506877b0a2252042d4886501fa550ca1b873707c20f6c1f2880b232a4364234845314111cde01b894314061b2c4fd46b1851a0c3a2b8c571064e24b4092896107e610c421286b10a2621948f9848d00260c9c49689432bce16a439b88e52c4e27ea39bc013064e24b44a1803705c604944b086571406))) (q (ReplayFast.packedGroup 6 0x31481d902f031e40d23b5c31522e1000e0088019003e022c0014769826a04dc16a95d32a520b0a02fc2d5002204d4098801f00be574a3b2c133026234922bac27b061d148e291857521b20dcc86a457586d20db486b4523a03e40741b2902089ff04cc0988c851289131e29d81330a8a04dc137827505fa1bda25dc9b70bf626ca215c4f309fe13f473543479c9a0c3a148c27b1eb906762a392aa82831bbc469411d87f2517a084c6430eb5019e02b8ad308062b3202bc41508260ff4575405196062a0c54385f91511010e08f8051055624c4179946903820b4c15c95c1083a0c5c1238243028a5074021819d02620c8c9928f8501ca03fc07680570eca1d7c0338b3f16661b3c53a8c291a160b9c77d4057a64a131c26680ff00ad03b626384cd08f9015e5a48b0d1666508c23e8b3e80a324c4179946903820b4c91890292436014403b805701da47b40a98039083a18942d483570212021c08e8117028230445248b2b1756285c5f7414182820a4426d95d917da02e459442918bfa1e0c58a41418282098e26d8c0e8283304445282e91749047608e8be9080a290a08ec4192c25042608f81c11262486c02882f3242a03b425d91ed00720422076c2f305a60c5c02881e904920704814856700ae142c03d811d1286045c076411d83d209242b386690b521c8c3b6407b842a0504107405780f60bcc498921505a6070418b811d23da12ec0a98057127a1da408f826280af070408e91ed02a6014449882f328d200e420e85a905a648c403d831700ae0a443b68263010e035c03e819d0726125c1a3429185e60b4c290831682134c4400a94f280af070408e91ed00a224c417992150976015c148810884c701645204057838204748f6805112620bcca348039083a485425d807b0246015c068941b04c5015e17981c11262486c90a811d0976048c10794f300ae0cc45e4426380b22bec0338949129610e42d29070823b014417981c105a640a44989469062e07a41248567023a021c044860f083a15d40a0858b2a8e32142908066823b01440f482490ace01ec179861906920344084c10902460162084c123148101ee02882f303820b4c814893124620c5c3b58f1b06ae016498e80d114810146498921b05e648540e082d3246251a418b93df244a07b42f78151023a1b94a798097014e16ac29080510ece34d430a867700f6016452e8aff156e562c57e407b80f613ccac689830a220a4c17782e710ce51ac6fc407b80f6042464c8c9d18da55e462c410989b62c545939517185a31ec1428405227501ee5308a6514a610ac53140519262486c0e0922505e60474a7987d527be0b4c0f6856b2052050418b92310a4248540a886e512ba51a42d580a7012e17bc10d80510ebe0c843ad84eb00f604245148b25083214544358897164e51b458641098bde0424131851510ca21ac8fc8897021a0b9c5d287ad19aa51b46fb4109abb2255c4a9810909ab03bc519407b80b2255452e405185a607040f6815105e624c490a811d0dca489490d94f3014e0c5c918902927be15ac4af852128d216ac3ea8141012e01cc291805122be251c03d805914ba2bec57f91f715d101ee28a886523f2135403d896109e6243408682e71bc9258652c8c6312c2308a03dc4ef0c5601ec6348a65185a258602d85a5208501ee43587a510ca47e408682e71bba2afc66b805b00f5135628a886509aa1db4429848f093655fc4b2896118ce321c62b8c97287231f24b0d1f9121a559c6fa44d598ea243473740518a421db4247849b0942142411084d5129225844b28415080a01424b2ca5f275604224b0c413080601424a4c05915f6252c1ff8ae88fab0bcc16981c1244a07b408e8931243648c481493df0ad61f544af8317004219a42d4894892bf05442b582f327b200842f1858b0ae91f563ea925d004125761798bd50042166cae6495580ce2bf455b895515ed255e55c8a7316022be44aac2852911254e2798ae7156a478c17394ae8f5303343d4851284c710642028e6d1a12398c6f0828504c52546202894f881e2f4a4a5c05915a1148e33b8522823b0b4c0e081ed05e624c49ef856b20520c5c0ce89430bc619a408e85a90aea162c4a4c2f305a60c5c9ef81c103da05442b59225224e14843b6849b09420d141988b368a47148c21c894789421db24a1d31d00a6008249eca1f25d600820cec05500ae083a047c08f127a0674938493da05e24de0d0910692630b4c15dc2bb0062090a496c21526fe16aa0d7c1af190a258a28dc031057e146c0f686690839005600a800b01192496077827f0d9e0b9c907491d8e5a137c404491785c23f24a47491389ea1004488c34b07dd243615782b72b5d241636f86472c3524068fd92ce91f7158492f48f78b3a23be939831091d31ea406648e789da14e2472c6ef0dd204a2471c4f3291d2386165937a8f0b13c426b87851d89237e0e0820f245e04740f648d38a061d4a45bd1f9259d115eb0792ce83cf1a94144845683c307840f382c2913b1634349812890fb095c129912a90f343c412a90e490db14d410f85370a560d6a40fc05525151f562f1859502511f461e78e9922191eb6b1482932c151e7e34587150df91cd637e93b90ded004e0098fe48dcb004c71f461180264c8a2d7c0131f7916ae00989f08b53004ca9d45758026) (q (ReplayFast.packedGroup 6 0x531c4324985a4f60fb24bec8cd272d24fe35a810e92130d5c08948f995c20fdc57748f1a31e41f40ca913491cb0704153822503de48bc01c802290db21b48d48369237521b61ba836f23391eb639e84e109be394a2d5c93f162501962d584a900c91d9617294ce8e4327446e08e770d5a3a32348c20d00da286a1e0c3c12ae116be17c94fa8b570bb420286351149151e30a924c8a8b0b7c96241dd80f206eca9281dc8a870b24af1453ba0960654896401f9032211c40891f305c613c426d801f0cb50406201856e8007000c0804533800623e20cec0030339131600188e488a7000c436432380060c8a193c003064d021600180848707000c348435b800616ba1abc0030b550ace00182b28543000c15043558006151a17ac0030a850ad600184c4853f000c1c142458006114a0c8c00306b504d600183568267000c1aa413180060ad203ec00300f904a6001829e821f000c09440238006008a02fc1e102b5000e122805f023e000c09988f10262321408789ab05ea1c84478813302621d943d682330269000e0c8813311e204c4642818d0a7614cc2a282a5055a000c48485d909321af44be87ac921304cc4788131190a1c9c08742f591e22754145876480bf043c17a813311e204c4642818d0a7614cc484805f0e4e17524bec9d513ae1a8c4e7497b827627da087c10f11e125e61fe956c92eb0b1caf148f1aafa23c24b7c4db09de0ff40af496d8dc23f124b4c3fd25892406480929a92c717ec4b14965880618bc051884929e9258e20184db24012586a848acb23920dd483b495f876e0c4248bc4f3122d257616f89578d4a4d824aac4db0621254e20c962a9297136c9368ec4929350fcb084947a3e652544b3494582923c624a1c1510dc921761b4885c86ff0dfc1ae46dd8dba089c13944b589c20e5c25a486386860d141df83b908b2134a0f2c1e503be09b21cdc86326d20e6a49fcb291d8a2c7a080c10100fa0aaa49ed3d5079d24e607b910c926b0a2446b40938126425a3a8c2c70ea1065e163819681f7013407d493185ca4ffa0f0c03103c1195e2788656866700d4199489d83423c0a2ddc3710b75157601893d8826f04dc44e4109860204220a1c55d028524be2b09636857f0ac415f49298c1e3eb2490c0311e69131678d84c484a32064128420385ca080a1adc2f906b51d4613d8750832f0b7491140fb832e03ea15cc731295100f6ab8803c84430ae4110491b855e5732486c4f529d5077616881dc920701e4a8848ff85da55122a8c2e529410f8e2af83e2857f0afc2a842b38eba0aca47cc50311ca1d5a47ac289068d23ae28a92b52c21236e1048810842f0bdc3af821691b3136c5a3484985be129425483ed29b6212414a8f7c91af288c28848d3916e2192467c0872a5922fe18082c28ed308746db40038ed2000a43ec0ef1cf908f6170823d1bd521e627792c48fab0b1c1e646bf880a3a0a0c7c5a1031d196e26d88e089ff0a0418543e58e320922122c24507ca1c7c27f424587ca126c12244c7911a18e216dc2cb1f521cea122c939048a24fc1f2849f0b0e24a2122c9391236137c1f282db12060b7409b8131098e1a6435688ff048a579416b88f50cb61d74a46892e8cb7187410b88eb093e2484aa88928898f24e448d84df05b6240c49c82cb0e7622fc3c68a1487cb0b6c4818935050624e416e83e52a1a246a1f2c48505b6240c49a82830a76151437e89210d9e451216dc9390cb624d435f88eb098e24843ea88ff0f0224a409981371b524cac49f88f907ca0b6a3eac133026e04c4ab482a504851e0626d876b85960a244e6885a8d7f04cc09b85248ceb495ca9b44c788ca131c32dc93902664e2c4908133026e09bc13a82fd0d8e53bc49f465989b6552a2a0c4f30a7112eea0f95a129c10bd6001890885b70484467425da3fe539a11bc4db0a2106be170962083272044a51418f861651e438840198032063c43c90e8831f097443e91228033451443e90f08007006400182a50321043e09981311919031616885fb0826582a00cc00305ea23ac00182f305e20bdc00c89b9133227144d380c52afa25f2062c1330262058c09d91048033031400182f111fe240c08f872f01fa000c16d821d021e1eec6a5801911b1043e00182db065a23d2062c00305e623e2045c6350146043a023c625008d006610e80fd0e5e0cb43dd8d4b023e233a001c0030326006429985450d7e23fc0c78f828033064c00182ad0a8214cc18b87670c3606bc045959d003203144bc41af8a8214cc30d85450cb606bc11b84bb1ef506be11b89848327000c1568191826e04c412140c58f0225d2045c1330262064c7bb401f8e9219642894019826604c40d7401183ae4462001c019000655f40998131002232344b14011aafa004400f88f10322031408f808a832304cc09881d70ed504d633a902e818b04cc098908f202606448464003826a04dc18a82c3023e000a00cc0012462006406247ada22a44a40c89046831f24e43528934818b0b4c062818f026204cc08f88d902761dae81791070ceb0654882418f823e236a062c133026206b408f88d68033000491885410a7614cc00c876b0c36467c0628675078210949448133026206c4642833112d10316008801f017a022c09981312afa0314846908f2122063c47840c5aafa04cc09888f10756) (ReplayFast.packedGroup 6 0x29ac46c863507fa577253bca7914d2161c53b4a17942e23c2611d3db286a112423e48e991d2145260ec419080a103c7244bd58e46091a59fcd6f2862357246ed0710b7623748ca4b39882a101471e4b039b1e36041e48d90921310142078e4a90db0bfc484436790da0d9a05fd077219602fc8534b0184e24db257fd277283648fa57ecafd08f91a5e224869695fb1b1c4404afb8a2a0a34aef4af99c1e50c46e74af7828a540a574c87518dd24d6163893495cf38a472895171ba92b8616595e295a310142078e049597363443a8e709573356c43a8db0956f35fc43a8e5e956b5214a74832095131ab43518c4e809b070428183010c86042437486ef00992a1e321934095071aa4a1886cd04fe50f253ac27f1cf529ce1aa83868d8705bc36147138d521c4a2aec55d042529c6202851494cb0a7cb0d4a5f8592485a52ec0772a1d1cde43882c70e6d1d566b98643060217343ae8f810eaa1b6c1224a27a47208aa508ce871d0a379a4f9c17126b52746277894a91df09b43499450800b0014600483191c647e443284f309b220c2002c005024623ba48fc015261523be0028a3f02322ed41658be5242e2c82002c005060a23ba002cbfb000a049a026c245267248ba002cbb5147e001416584db18062f9420295e2800b2ed44e88a3f000a247c16e804c93bb211c188416d8b8a547a026c7cb13e62e845ff830f009a0a34aba8b3e809b2e2c1448bfe800b27440828bb503f2277416e8a110eea187404a836104ce0834896915921e601342c4816d000928465d089e98f421b8ca7e49dd947e277416584db258a13bc5f249d197f623bc51f891f05be2dca48fc2cb13e60c32477c8ef176a2fec5138a3f14be299451f89d10caa07e408b8a5d13d20b4c69a8b2116b2247c2ce8c0293a31d9c08b8a5d09b628fc8b2851310ca47e425089d11642300c1778a1093a31d9c4e8843494bf289c51f8a5f14cb10145f24a5f85aa58f4021811713d129762758c8b14a71d8c6ec4a2797f6289c51f811714422972513ca27147e045c02189dd13d3136c590955d13d1289e5fd8a3f144e294a42cc7dd10b11dfe3bf885894bb2ff44a98b5894a72f942778bfd13622d62513c4db075a045c3af8bfd16421e0c601404f809e0c42512c31124e6559a477cbb5022e2fec51f8b7309b62f944778b2094472ffcad38c02944313cc5904a1b8b460a2c38948ef91de238a50bc1a120712856279920711c5223e31c888f1071284e399929e94232c847e98be4941b054c0874529980608a45f24297852e14a2003c297000d20e614b883890b30a5c42c4827852e209a3bfc2970efd282e2d08710921f0b54487422f89be1ab41174a0985fe03fc30a82d703823c6c9ef9029141e022409a94691259281e914941e940b18548014a0383820bfc07f87310a0e1f2c0848643289a0b0c91f869304da1bf24fdc62f130d27e616f81bb1e5e222a4fac3551f8927ce26d8819108e0c445f249f1843a5122422c269108a08a24b1c2d112c51cd6814873493df1f9c10249dd880a27724f4c9e917fd27b6167963a90eb1014032459d852e0b4417784db0a262294432886723f247cc8ff859d12ce581439e86890afe154c2f98874922f0b2c48b478388321e0a4f4c85b1715279627e8e6093c705bc91649df8c2a4b324eec4191cc5276e34c954a93af0bfc36e817d04e6239612288e4823b13f431780a3259e496c08e49d589e20fdc1cb92cf014618d4a2a49d185ee190c1c3933f062e1b7c36d82a902624fdc95f49cf882655ea4e6c2e323d23b6a4e5c3b70fc5271e17182c923d208a24e2d44324ae14e24e1c135042926de1fb86352bb926ce201862b2bb9172e2e592469363100cb15499785d6100c0519628932b136c362494190ca08da49dd257134524ae165943323ce5892491c1c105f2486c85c9029141e05f4122401f803e412248ac5b1024d243e3b3936684bf1fdc3f382dd02c6097a1b0c59906c1006612793990031242e0a294ba86c30d84476c05504cd1d6e17e86eb0eb523463798108916b1dd400444438d32265218fc50308860c0c7e2811308fa1204a0d431d86061bcc9fd431b82121dd214ec8b529810a5e487892b13660a5c18d890a852f243c495829d09e21cbc18f831d05c6213414b92d286370c6c07e89b68637243c495829d09e2265a14ec90f1256250414e88ed127613cc4d8429d922a0a74487892b080a234214ec29d1246243c495851510ca210418d89b893770b2cb1249b986064b5218dc097122a0c6c18e89b589de0fa214ec29d121626d44dbc11711d926d607e89b5121e24ac276831f063a2134396893a91a30454468429d936a243c495829d127526d6487892b1367136c49d429d89da1cb418f831d0596213414e92d2936303f418e831f0e5a136c4048867046d19d626d867510b526be32181ea933f1dc400449978e5e0c7c18e884c921f243c4cb499b873e043a487c49d121e04644768915133e266a3bec77d08dd26b601d920c933f10044cf49ab8e0a11b24d3c76106b2513c4d3499f85c2267a4d4c341067e002c9f1499f813e267a4d3c63f09c526961a0833f001657aa4cfc31b063a13f493e810c933704844684989859626224ccc5f911c11f0e36782e701de1f0a4cbc1231215263e1699302930f028416f840509de21249628311052a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57644db8a3a913b00dc28594e5024e26e47e28d83262218fc44e4013a5c2049c16b89b906061ba43778d8327e64c4c15b8153002529d65568409155d253e57183f715e1250e4408a48913b2a6c181850505ae3f1431d8ab2807b0cfc2b6803c80bb142c21b848f0a16049c082831d006e1194246894d2b921dd483b918d21be43fc8d28045005a037407993430f2e227402e91c9031a176a3e7c74d14e90c76242831c8a8331bc63c83c918ed122e3e78204863b142c0938b03091600dc282831d141215044a1957f06222194433887123e647fc3c68b3e928755fc188886710e247fc3c68c5916f6261c18786250d36314a2a0ca09104a55fc4a7431d9606122c01b831d091e1504abf831110ce47fc4a18cb9182e26cc6074cb990a20f245fc4943981a26cc60a454185fe070407f82d70e6226e445f9469015e02b41ab894312b50c7624584ef006e123c65c8cbb0a72219443891f30f1a0c3c18e854099772fcc4fd8b70863b0a0c18e8b6713f62e9265ccc0d13f62de2581c50b024e123c2458e510622219c8ff886523e600dc16b80ff160632e40e082ff1e3640a409a8211042a4fcc2f78a9b048a1edc60b8c1302fa576a65cc48b1ca20c442478b0310e21e3443391ff10ca47cc01b8c59167e26e454d8d83262254f460986b1168d316694d954b16f21a8c5b84c5398260a0c5d44b038a16101421b8af98eea45924a7c31110e21e344a7887515f1122e247848b10ce47fc5f18beb07922fb22a0c5411605310e58a88e316cd30de5bc88e3164d2cfe4a795e70d8e2cfc5bc8b7107922dea59fd29b1826545c7918ba88a83253c00f85409607303c94d8b7695fb2cac4718b7c95f3253c8248b7a929f2df494d8c168a83305c00d8b7a8917122c26b8be28917122c5f185411639122e4a7848b006e145420c8be317d62fa45048b6f17da0b7c54fc6a326c1253e4a785148917122c54f4aa5a3ce4a6a54fcd490a2929d649484c4936f28bc4db8a388463100c5524037891a08c451a8231006e274651b83fd1475234654f83fd154100de285939f0462123caec850b146228a45228a3b058e0a2428284ef11ae51dc16e82df149228cc51789b90d3648743218036910f140c46840659896314c0328c368f6331dc64d806518851eae58f8b29163a2744589469189b62ef2118c50b0462049a293d30b0a4702245804231890a352c118444b95f2019459f4231891e332c32a8105039a1194285957f0c461454433886923fe1e1c1188ab1175a112c3b791d1220610d41d2861521c2420c8ec80dd008a03cc3d888870a4e1cec1678b808897141423289b918da1a44291939903820424aa69317098a419c21a833f0895148e29191750cf219c464381b51f8a337c65c8a751991148e87e907321ba46c48c5913100b61eaa225d07323620da48d042318a2a21c43c6886723fe123cabf8ccb0a0a142c11884350c2a148c58182ff25aa2bfc2258afd182a305caa583c90d4a33da225c5050896347a581c50b091e332cabf851510ce47fc438878d046210d4291876f0c2a33cc17d88cd1b062c0caee88810c4a1b1c33e827304ea3adc153805326352c0e3118b03253632ec8699175046a372a291c6150a0a26e43488cd3038204247c8954d262e1312118c51510e21e3443391ff091e188cabf8ccb0a1608c43b78ceb23a108c62828a9b13720c0c63686911ab6334c0e086432a9a513491f867f1a0a4ac40d58cfb0a4644341188b932a9631645c84cd399a633a45c982c7182658945d44d5ba432364cad58b988d232a6c28286f30d3636a413a82a70d21352e2028d49882a2f0a692c5871725347e68f808910d9347ea0181f0904b1d744124ccb890a142c21c8057091e332c3ba862315624742665c48f1995342e2b285d299f74604828836f06d24624958917a806f1a6c106803698db11ec6364ccb80ae142c21c87750c4647446658ceba31a437c11a8cfa999710e43ba90ff08ca26e490e809519964f448da91330b12463486f907719d6364a02bc40500ae106471b4d09a2ca430c061904a9a0b24a40848301098a4afc2e293d29a031e1460a4cfb972a2e4c4288b9099ef36f46dd88511b7133d601c931099e758246698ce91726522c6094ceb80b64ada674c2cb2536510c7628d5a99a72fdcaa5929b18b235fa667c1630ea1332e04a941b1371331e16f948a998728c43548a44997746441878ab090ef47448c6913323a6437c43b907696032c04040802295bb32ec20183f715b932ee575840d15b532de27984ef14b132ae122810f02a63cfa45fc731038222fa651c2e12915321e33c912698ff14ac297852d04564b5a639c4f329a931b67e2941b04cd179e2f38e7e95132a2463f4c6b91c635acab38d5c98d305148f64c678a2a1444188840f09e631aa348c2b70d2207ca62cc85b05961a8cb128d94956707cc0f8815302a2043c13892d508925412558cab11b4638a43568e1295634cdc6d286a31b392a6e181860d0c26131429986691f89206e1718865103621c249dcaaf15662a6c558893b1d892c2e52d8ec514a12bd62778af095932b245858b0907922bd2555d5171556214455e45ed8bda043a627c3f729e9295652d8a5514c20f245314a77991a29da307c6170c1e043a580cb0100452bce26d84d715e529be0e081ec94cf29e45338a6914de) (ReplayFast.packedGroup 6 0x1c443b693170c2a0d1423c86ed0dea043c0e289290a2e07bc53684bf03c911e613a847904e51c46281869b1b5229b423cc22502ea2c0209ec013091e123408b813d0ec655fc1478415080a2ce46eb95171c710a3e28a886523f230dc55c8afc827b11d4009848d022e015c28a88690f0e21948fc848f002611e4189818d060a0734285876d2afe140c079859f1ee229dc2e992af0a9214b41f1910d0c9a0c843638c370e1a1c44119813d0f92200c14787ab142a559c6ab40f38a060c4c16a81b7036a3c740a4818b0f9e05e407680f288f349a4546447580260c4c24782d50a16045c2468e510d822a6c557876308ea11e42cf86731bbe319c432886923f247cc3c38afd1556289c363936f12ce1c3461e86a31889289e13a82730356511a23cc0130d8250447288117091e3c74ae18c6711ba2adc4334475891a034c23c847508f6289c1399595028e0adc33981ee955f004c3608a9b1ca21234189848f0a16253428a8867155e2b3c3b685030d363dc49c493ae959f1b04a088f1d1597237455bcbcf14cf47fc5334aaf891a123c5574a9b891a034c0098e51022e123c2858a9b0ec62adc3398ddf18ce21948fc8afd15562ae6a8b8c42956f00540da801d0a6e49d254dc01501a62a6c29b801d0b1a162c190876c803b0c4c16a9595036e3c74987808d03be00748b14aafa4ee2a32555cc15156e2ae46808aca953749d453b4a8d94ee163c0da4a77836a342c0d64a6d836a06b42b293ae94cf51945e64a2789d202349879394942f493467a81ee81e703cc23e4183942e02740c14a1798f602846234a0d8a5a05724dbd5c72275256e202841917d11cce399860f141d23c64788a1720ae06648974943a81e2372402c05303691f3646e8b368f5f070416a947124990cde19b83928d2f045c009415382a6310234ac4f109e62caa30cc4b709860f4a2f1c2f303820b54926847706921862265c1f103da183c15b8696808f0bb402388a482570bcc16a931d0e72132c91c92370cca04aa265c2f3038253cc98e8017144d11de0f9856b03d9112e509860e81670704059930b001a07b40f9946f0ad618642f194fa8797132c34a82c28307027c6be415398ea21d464b40f388921a54968810e80bb10642078d74807b0b3c5de40378b9a4842009c48500ba28d4285812701e655fc01e8615091e017401b8a090026054c0c184051c1e3844a8b8dce830755fc5df84f128b2112a0a9c2d7043e0bec46695692a42060c0a2931a802700dc079803d14121854009805d05ae2acc4dc83030a66054c98d805506062acc2998a09243a4e6424681530c2a377c1248c8d260233642b6836681e7142c093805d15a2394401e848f002600dc16b80ff01e6070478d84b905fe40a409a83cb247e17bc1228bbf02fa13c45d9851310ce47fc57392e702871a8c5dd40f380ba2b44728848f006e03cc28a886523e62da45df936f08961b1c79140f38a0a03fc009850b0e62025430e8477137100f602e8a350a16049c01e80f3006e070416b94e50c2e05444ad403d80ba1f340798013006e08b40e684650a1610dc093810529ca185c0a890ff221a437c06e848d007a41dc8d280450f5e050a23bc5e709d211dc26940f380ba28d402e87cd091e004c28a886523e6142c0938505020a00dc16b822d08ca123421c90ff20ee463486f804501ba03cc3da88051dea44cc93b8c23043e112c9cc8bbe913b028c63940138026142c247876e8c2f1414436404da8a621b2009c013038200dc16b85030c2e3c6c084804d13b21f3c54d93f28ca3142c3ba4013890a142c247876f00ba28d42468013006e354430b848f00ba227428a886510d647e43d28c6b162e2acc30a850305ae26e404b8c6d18460adc1118a0d0dde1944655489d880a10546fd40138a16049c30b850b091e1bfc01b8a9b00262272469c8d323c51f3620284191c19185e285855d891e1dd225cc5031bb10f2e0e082d727be07bc9f9867d002a05442ae431d947628bc9678a28855f0b7416f8a8c83eb1ad4122405d806e0b5c285812725c21414a72805d090a0abc0e082ff10da40a40a8808903ea185c2478a6c855f0c74aec89b7128600dc555850b00ba18546ef848d091e26dc24281270a0a0c7416b8acf14ce1f3423e8c230972132415792d5196229dca0783cb07e6145443391ff148e32e452247cd9e465824246848f2bb249dc3e686992a264d444788aaf26c2169c58347cd848e0abc96a80550f9a19745224acf8a16123c4db876e955726dc18e95d91556250e36389429557142c01b81272bb2123c24687731e46193c0338439239a43fc8c691d326ba095c5558abe936f142c01b805d090a049c282831d05ae35449cc89b7104a2a6c559848d18da377c61182b7044628342628153260232145154a0d85ae3f1431f8a0d03dd2ace0e29066936f142c09380371aa24e6418e8465091e1234636806708721dd487f913321be41dc8c691b50b1233fa02ec4850a16049c01b94e50a0a4b8416b848f00ba26dc0e08f1b05fe21b48148a6d8d7a514a4dbc50b091a10d418e95d9136e1b1c4408a49136e11ec285848d006e572402e848f024e0c74aec89b91536354437486ef1b064c446ef8cab0a5a05a455788dd15be29b453a88f907fa102414682dd2a1a3912557cd5f159e2b5454f8ad6936f017418e889d1492)) (q (ReplayFast.packedGroup 6 0x11e0238510830f14ec8a3406580ca005caec8013022e0c745248a2901e7181451d4065802603cc00b821700ca28ac24685db224d06160cf911880cb0b542818ab50d361bcc2cb818700ca1934017800b1419060e31688a081e7123407980170a16019c86040f38026561c24680f282f3130c9c040f3830a004c285818301e60b54178817702f2062c373876c831711e40448147036e501c265417985e21792079c50b01e605e4393876c82f303cc0c1850b036e1db4009831324d2142c21c801700ce4b541d68483128503ce0098313030649a40c28017042e140c9cc818b01e605e42e983e3090a28a451b84f31486104c0f2ca31148e252c51e418380260c4c0f280170026045cafa806703050eb65698a8f159a295c4cb8ad683cb140c0da821703c90196032864c86431bcc13a431d952a293c147ca931d2a2a620c2c01715ba1a5c65b8183abb2144c023c86523f20c7200bc013002e0eb434b80b7030611d430a8697051e005c247801305aa4d9c0c28485218634241f9957f1a6a011c19087b0830b0614a4285910cf911d634b80b7002e142c684848d08710a3e246801305aa005c0c1848f022e0c5c15882f708ea18546348d4b090a0a3a23ac0b70a1610e4684433986720e4a0c1c017091a11d2023c18309e2011c289886523e650c4248892888eb142cae1843522c90e36277945e8643285428b4065838a4e0a00ec2f11425005e009806503820bcc08b801d0642151c99c801d00260194190854705aa070430a81ef0ec6142c24780170086045c10686710cda4c2c02a81b527aa56ec89388d92c02289c28988dd10ce299c678422b83824c5411581e9099a0b0a190c50b0026123c032801d002e045c0e082d5071a0084029930b249a11dc41587cf06410e36285848f0eda01942858013091e007400b820d00860bcc0e082d50a061d340f484cd04ea0f2a0f4c47d091a2bfa00bc04305e6070416a931d0e72165c399819b0a8e1854044808103de02cc0ae852f002e03b60bd87c900820b0a00bd4f324ba005c115931501da0b0a059c1c1247605c4059813483371db439c931d05e60b540cd817b1b52089c112852311bd066e16a82f3263a1ce40cd859703d2183c224925d0a35066e0e0838d033507a698e87390b2e1ccc02182f303820b5492681ef0112066ca79925d02ba005c28d84cd18fd066e0e0923b02e20d6c059d4131601007600980650086045c17981c1091e0b5428580e7003a284c23a819b0cca09143b686f3264e02ca0cdc065003a004c23a81c105aa010c247931d0e7219ac0bd81e90ce219b433481ef27aa1234ae1928903361f320f4cc1d0a1610dc0328013263a0b5407381c105e6007450988df0c4a19ac021848f090a394428a886710d6225c32485ef03d24efc49c8b451686197c24685a1156d19262478c1d003a12140098e510a2a219c03282d500860704335850b086e1ce40bd8475091a07040f793d51ab24a24565451b8a061d3423e401d80260b5403280e70086070417983cb022e123c00e8665151a19a433986770042014c48f93052546495428d87af10de1234ac685ef0382142cae189eb2512237447284d309d6144c43391ff179e4b9c5e686a5170500764c7801300ca039c021811705e6070424782d50a164c7439c8597151a19c433686690c92493450781ef002a00e4a799317003a1a3c3498a17091a570a50bd58d2276456c50b91e50a26219c246928906862b2a546c98f14db123c285876c942f1c2438591ce931f004c03280e70086045c0e082d50ec622fc4c78665123e4a8c23b94250455263e009806501ce0b543b1804303820bcc1e5850b263a178c03786f911cb1214274447582fa11d2332c1c105aa285a324c6490c821db2324c2f303820b5433282c30c9219a4507482b8c2a1db2073c00101ce200e2f795308f93089c0be88e48df31cc437c47119a26545c66646198abe43320efc4b726c904f6281869a80cb1234069813d091e004c16a850b06261c441f98435087218543b18679022e1f24643808f01ca20ac30c80770786077c24285152afe2194433886b23f247cc8ff87a500ca263c40189290a2e29b447b95671ad129b66be95171ac1145e6bd88f70a2d24a661d87b1187251046234803942a0cc435f8c628c3320ac0f982b7090a503c147861918450a3e28a886723fe21948fc8065aafe019414747c991b2200c3e44711802604f424787110ec6045c4948d4b0337066c89d492991b21f244948a27880a1054672492991b2200e50a8b0c8f9332bc65a88f71835066e4db87ab22b616442ec8565221a066c820471180ae004c89d813d091e176c8ad87ab022e1c445a147ab83424102388c8d90e2216846568ce51842265c67847119966285461446f589b62dea28bcc9b142a363a09ec0132b0e04f223ac6f504e90a3e28b8b7880cb238c3d8806529ce31e443a8c9c827b121409e41e59ee229da09ec28f03ca04f40098313091e142c23a84250eda1796281869b0de611e40a395492a8e4dda23ac28f03ca04f400983130a1610e430a86790ce24c5caa481b5125211e40bb8474851f123409e83f30026123c2f28763022e55fc14745e5827a142c21c451796f6216c5b244bf856e071413984758dda043a0f2c48d0bca04f60098313091e0b542858475091a1b040698089027a) (q (ReplayFast.packedGroup 6 0x1d24af385e10afe1a2431c84a1111a26744134a919556132c55c8a911552132c16f82cb09b62ada548c4ed05be2a442878dc695232a443e2862509da0b7c4c3850f1b652a4627682df0a1e2a4255ccab91556291caec82df15870b2c55b84ca95732aac26584ed05be2ae4560850f181d2b069a382b2957313b416f850f182e2ad643a8bec95572aac55a8a42956f13b49694ab585be2ad416f9409061a292440891f3045228ea555caab171e2adc3e28625130e2e1a55bcb93172a01bc20a84a117052aae5558ab72ab2278440c8847181e25545f44ab785be2ad6412849b000a13b4557d5592afe4b4a555caab2ab2278440c8847093655fc1888bee95572aac002887509e255644f0881123e622acaf386c71e462abc26d8ba8955f0b7c962841515352aae242955909e20b7cabf92c5082a21d454dc4a117852a662018af09527478c5774a919b9621d46d94a8f885a1854947493d885a021c30a893d119d2a3630f91108f331d8c321879887ab0874172832d07a929b6a52941694cf1bc43758131097d1136175947283a30874166881303a21fcc2264a638eba190c3414a57924a1ffc7944085a8fe02120e8c72d1022204c36c91ff03a1294e2169386941b24bc99685670cf9266ea6990370cf906f6167872d03791d661438b40897f0f3c94e833b13350e6e6188a0d189909c68a1913721d2434489c839b228909be15882b704dd060615894e52ad212fc0c082708403043c3ac820087eb2f645f383f51791293e04283d0949703bcab08dea942f40dc8834a0d82763092488c3ff1221279619e886287a30f3c1e8833d0742008a058c305016104be27c89e4816302c40978dc080f70adc111807a91b7236c18545178a2e27fa27fd4e513fd097e12f84fe8fa705bcac28a0d23b9146e17e8e1c829f1b8c99387d302de56140d6851b0b5e029c0a78022816302c41448d18941b02a40539553004527fe0e08af7033527ae1638289241104be1468cc0825b04b409786d892931a94167894887e3119c1f8415182a2008a125c24b28e923fe27a94fe8fdf09a43f788fe8dbf190c1c386df257d26c627a839707ea338a3a5c74b1bd5248e16b8922926324c427fc81109fd268e2e086130d0913fe16f84fe903f207c1ac498f851a54324b1c0a329b10a4636b82908f5f4c7499c93050f5d094696780a30f820942403c8070fc5207e40f859524ee084a4a7c6a50516450a4a1c5a31f6124ee3c68988925b1704087405d80ba2a42494c4db0f6d0676295863f03391d2e3e088cb0e95242627783b701d11d563ae86430eaa549c4ff48fb85ee278cae5414f829e0d6a347c3f70d1d2396398830128d2070416b89d92906029c001807d1002184214ec3f70539237e0e387388267087c17d80ff05ae4b4409948d582de4d6a450c8ef042104ce6b8813327f522761fb80ec90df0fdc5b7482baae62da2294d5730a51200e27684ef1cc90a8615082c185820c8a3e7d21d110e1dd23e6c40317a51f2612e88668f63103c42f473985f24c0a399c0a70152008a059c03101651cae3a78b4c8e2f12d458e46f985922c3a361c50314a51a6e31789628d2f13c4a2c87428d2710342078a948d1f10345f4465f88120fdc2078acc8c9b10241fb8e3a8c931064395832e8c5b13bc2f2c2d11389178e27784f118f5165e27780e90c5e219442080668b07327ca608cc48a8f1aeca3d453b97de4b3c59544b589de03a2032cad100c9097e140825e871b1cb425a405f8ad6017a074c4d9134500d601a80e880cf0fdc1c6405780ae019a291cc1d15b9146e17c86c28a2f0b5ca5644cd89de26c201ec2c70079132e009800489231c5c47d445385f2114a199c5590665039e05e80e684a30b24128447985c2535a23ac2ff12590c8e16b8322814b0db40524335806a0cd21f1c4db0596235a1e5c2cb17bd0c96484894e863b2ee42018bb0862f13bc2798c5a853b0bac44e422b8b060c2a0f4c2df2945079621888d483bf0b2c14e419b80fa4892076d459045103ae278832480df136c570406595820fdc5614047a06e00fa00bd559007a349a009c01305aa011c17983170026011c17981c1002e0b540328763022e066c2a386150102283c0f793390cda01bc0598739261620148938a792172292a059c1c101d901be08b854703820bcc99c866d0ce2022416a861503de283c021876700de4a8c10681b502ba4f5429781df045501be33686710a8e022416a81c10c2a07bc507804305e61ce405993d500de4974161839301d628da0cdc017002601940238763022e010c17981c1090a117cafa8a49063a1442037d2ef29e5019600980470a160194037848f03361db40cfc5030d361bcc91a406f802e004c0238043022e121465b8add03c901965368013042e011c08b82f30382142c032819b00de133415592492672015428d406f8026045c9518503008e010c17981c105aa0f2c45f8f6503d1019600980470086005c08b8cb7042e2b74aec851310ce47fc0328485002e2b74aec8013008e0bcc0e082d50a1613a40cf82e718e6025c98e85e300de0f8c401800087c70f2c37c431f8de60c7a1d6c00110060aaa18ec86510ce56bc8ff831c81e703cc517406594c22944a738a62808f004c00b8065022e57d4aec8046863b2c2c531419f95e624ec55e4065802601940c5c2d51a69) (ReplayFast.packedGroup 6 0x1a3c5ed4ae78ade2fb2571cb0f065e2ca2570c4db09ae3202560c41914292a5e04381f091a301c4600487f8d2621fc468898509e6303c4a091f9259e2fa24c2c96500e22fb2468cbb911371a4c5de8997176121fe00c8693162e2c9458e8b2909de100c26d885985961512287cb1d165213bc287482588062c723d8c019162d1a4e39a8b6480bb1a4c02e460189362dc22f9c4db11ee13cc3d882ef01fa1cb421f83510ef6260c42686010be61b4436a809910b11fb617092c28e6b1fb408f801916f61fb4588882505a6132c26d953710ca47e46f5886723fe28bc5b3949d0d321cec1498734904b00645bd87ed16962c4427984db145e144416984db10ca219c8fc91ff2c0a1a64a4e8b672ace2dba3f6c01916222da40388b7a8e6b3bec5b7469d89ae2dc2328c3b70e9d1706a2c96108a630b2c4e2447f8592135c362407189b614c200cc0710032045c5b4407180e200641eec11717010e9e5c98b4d12a62e3a14ac419152d081e4688415080a369a101d0f322b211ac8bb4071822a01c20fac249007e11849a741dd86c24edc7e24071822e077400c83dd00e2209428581f50e060b5c3ba873483eb07d424d8bba83eb20940fa870305ae1cd4381865083eb2eec4128005131628d470a84ed1772241c5d98bb112b62e5c5de80a10c5e0b94286847f10ca22f43f6889b1082081431482070cc2198c1f7891302c6059c14a854b266a1cec43f869d104d01c600c83dd104a00140ee82d7158201c49cc83a70606141c0fa8bbb09da28d45d88b97177a2cd420280a10d9e136c101925883eb0514a0c8ddf04923dc40fa43a785ae01c45608825000a2eec70a84ed146a2ecc5d88b97177a101405086cf074e14345d788650c2a080c6ef8b3483bb045c0ee452596aa58ac5f641dd80320774570407181fe087c79193b90a4a099c0389581016b05d405a432995c62ee20eec01903ba0f72100c33b10c5077641285c10c5a00142768a3516a22eec5d8840501422ef428a81dd09b60b44a87886510ce21ac03b884110a647fc41a96050e7a1a642f784991c822eb419482008b83262c159875d2732170497e84a106c21adca9982490ff22612412c825022e004c242862c83bb28d45de8b5103ba2eba412c013022e20945704ae3977a2d445d98bb5065e495c473462d8c5a2ef2570cae1177918b65d88b51177618b45d94ae197722ec434d8b5095bb0534ac84ad785a21924a218bf2957f2d3c3248ba494d3291c5168a3b0d36290a110c4e904412616893833119b11cd618180ff012a1874a9a8593038a1cd241fca69194233744a98ce087bb04541ee47f7a7a219fa3b2cbb107fa2eb22a8c6cf157d080e3fb87e7050a080c2a8876487bb006408b83dc88ff211c41f898487bb0f7456b801317762efc5da86cb08fe2ef256bcbbf15aa28d21eecbbf146a2b540098bb502662e5c45588c90f121b5c5d88635080a02841ee8913176612645d64ad596a23b4c5d84ad38d962e9a568c6cb0dae2aea567cbeb28662e72566ca43148e0cbc5164acb89de0ff428644cf899e35e200cc11500312b0e04386152b9e233a3e6c68f0f992ae65f9840317c52aaeac6955905be2f7c5f6887987ee21e24d5c145119d26765f689c716c1194e34281c50b16194a44cc28116910de60e1936c8033267400c8b6484030d2c4868379096626aa00cc019133a28ba00cc99d00322de410084cb09da0b5c5bd82cb046e219c43891ff0f1a1964b128699293a2d9a100caab2ab22dec26d8b4b16de226420284ef12aa13345b692c510ce21c45bb82dd23fe1e345b386590d62087c7918699165e091c12486eb05520534833820095572dec4288b7c952f10146d7499d933a28c44ce8305152e132c69389e11032211c5558ab789b62e4a555c311170d2a5e27682df0a1e2e4a549c4f115e92a46365877a951713645ee4a8589e213bc5f74a7b89ae2fd24cec019133a291c16595d905be0c3440c8847148a2a7ca9b8005090a28f24cec2df003229ec26584ed0a1e304c5f68405130e02844fd88752bc21894a878c0f182e0a341418fc500ee2d1c4ce8ba894f70b7c00c9559061a20644238a7b09b625545f58a9f17c60b7caac830d1032211c53d84db2a6e29f6242800494f729c45f6499d85ea54f242bcc1712aa2fba31cc6d71156215c76b42af96c622ac5a740198c72006415784cb14622d9420c82df0dc34b1c5c942af8c7200641578a7d15522a2c19791ef03d10abe31c801916ca0b7c4fd8b9309b652346954019803204cc15786e1145e0b2c26584ed09b62236b0985448dc30b2c26d84cb09da10641e6854511190abe1578a468cb7100c57742af933a2dea00cc65b150a2dec26d898b003229ec157948c8033196c4c58a8516f6106400c800509da4b1c4a982dd1a4500666a886e100322d9a542c65b2ab20b7c1868819108e2a4426d948d23c62a4c00284ed079a2a12549cd510dc200646994a9185be55641868819108e2674aec8a92933b27ec5f6465b8cb62dec00f8b7c8cb7556416f830d102247cc00d8c1709b652345b1463995222d9432d81330c722a5caec82af158518e632d81330c722b045bb4639ac122dec31c8b7c8cb72ddc517865b104a126c9e0800509da2abc446c2dd16cd196e5bd8b7d05c618e627884db26c2196c824806f0aa6204420a840523e6)))) (q (q (ReplayFast.packedGroup 6 0x1bec2858499087230ca0bcc1170a161dbc2ee8179096e00142858c33084a128a619c07b23a6497449f44b7aa26045c285876f05fe4b541ced205091a20e41a4d35111e105e608b850b0ede0e7441c951309460bfc0c38189240a57cc1a48113096e05e21cec1170a161dbc285839c986313b4728851310ca47cc5cf88ab17f11eae3d5913a985f13b4728851310ca21c48f9878d173e22ac68987b3177d309e192806509da2544aec9515184d094600284ed1ca21444614840f04a130ae438878d10ca47cc7288c2b11562e5c35885431a7130ae60a86b1177d30a643291f3146a2924613c8ab0cae2aea611cc23182a1ac45cb82851e51308e4558b970cae2e9a610c4ed08a614e459e4a398cbe570c51c4ad99a962b623d5c7ab22b526de2ec8591136d306e51388398a2a114e438878d16662cd45968b4905d2528a12ac6fb0a16148c21b91d300f649ac49f407b8df6474c899918d04aa01ea1cec48d21810ce61f9833900ad01ee5698baa80eb1cc4180946905ae021c03a82ab117d01d616b81c1010e01d43a981f308ee01ec0114191826a087c229819102620afc9fe406b81fa144443291f910ce0bbca40877b283e56dc2d985e10afe1b442348839109a0f84035839c898b190c273850325661ba437781311f22131435d833b24c92af695c85b494ff29fc47b8d328cb71a8c5d3413f9bf22af409f8de280ff106432d4075838e029c1d0807f00e901ee054807a983330046f58ba89573135c55c4bd79aaa34dca8b8d529123325c62b9517192917f659284cd163909c61b18bd704e217f4235889097af44e481f81a122a917f687690e9204a0e440d090ee8957309c2558c18877b56bc2fe8c1e87770eec1de867a96cb17e41da444789ce111caa08462888b139c19e8b3908c6111409848938806224a401c4f110052cfe9d2835696730cf4aab8e408e2b1adc38a835b012916f60b985bd03692c1e3598241160d2a7e8eb91bb08d644020c2d16d030a412a107c213041e162c15f497392e6340a38ac6b70d661c5454f4b0b81f2043a55fcabf17512c1e941857096072abc4334b01948e10145f64add856e2b7415f4aff85a619b4a1d8213056e07242c895b5021d2bf666c8cf119de0f246734ae391e24f746464acfa3a624fe87f846b2369151e1238547127d2b1655c851484470adc111835b04212b06398876c94d72d1c5a18b3b099a2cb2513c50b144e29aa557d1ff155e58145a78b5f2a2e2d8a557d60718252aae893808f24ba1fe41c94a6ba74629aa54fc35b1f892a6e106942b24092a665a38b4515ae2cb24b9cd111a1e1334652420b815e02b417f80ff036e082c0da461182e6480a105c20b02961842400c2d32b950d261a495628ea7070416b88008e03304420c8a988c7f13b420c94592a9d1326297852b0e010a7e94e839f099225cc35c829f0ea63b2431f84be950317440db496592ca2fb2502c087140906060178181023e0012510d51715791a6e8ff8acc805f060408f802e84a32f845ee9517173500be510869304a206043648a81093613cc34d948f23f21f0443288cb10ae08a44b38acf0d8e00ba540d57f15021a6c50a8415080a2a6a540c0132afe13ccafb8a61948e298451e4a218302047c5104a69982e2d8c0628bd094430944510869294c328b42f28a4494b7291c5608c0e9443004c242957f14d2256c50a4879969e2e940628b988d3703cc524425183021a4c00c8251023e1a6a3d8c131079d1a6e10b869b1451094608f82510d922ca400985e310f21ec416889c5090a296a128c251144129365928649145128860098057131b145443391ff0d072b8c592425180261204594825118ea29643248c2e84a3094458740ed89e20ff407645b58d021a0c2da813090ff271458f487994c2326c43a8c768f632934617887518691a6e58e8875165512ae1978c2a84a30b44277869b192a271463e418183021a4c00c825109562c82329c653180112ae26c829d17c909460c0825117ad0606247818083372f4c3028be0830312ac3d8869304a221fc43c898d0996136414e8a811442087c16b94e5028a4c5ca2e95010302066a540c4d9137713cc28888710f1a2fac5ce89bb17d9263626c829d16aa26345554a2189e61444438878d16761ac45f5487989561a4c128887891a347e49678bd290f3121472882eb1306028c5e947b1890a094434984ab1c0e28822a0ca810bca2b12255c0190d2609443d88b292a3a12ac16582df10f22c72255c25100322c6a128c2510a822344255465397fe214460144ab84a22ed2158c4151429094624782b10a8221fc349850b04a21dbc2558485155d12ae16b84cb085a1854a2b86532c5d0946349887f0a820ac46a88251099610b42468485153d094657e80fd0956136c5f68ba904a22d8257ed5590d892abe17584f3155d2bde16486c4856321fc24282b095d31a44510c2eb1306028c5d842b18c5a132c216848d153d0a9615882a528ae132a2a0c87f0d2600642a08ae918ba322416f84db059631c451092c507fa12846324ae990fe0064349848f0a812a7e56184ca8a832c84242854094ab136c5944541962e15042168ae905be2abc57082df09de31bc63c8a9f23c915060098c33102620648ff884714aa29c42a04ae9891a2b0a37cc6f925a5296e52d8ae919052bd626d8c0095e7) (q (ReplayFast.packedGroup 6 0x3e6283831b0c3901ee10f82b880a32d14387803596660a0c59a400d806a087c9c6800d093655fc995928724d6200c17f86dd1e461b1c08b84a10e320f9438f871d0a2252743fc886510ce0b141b391f323fe03e4028856b040619f2028d57f0a16064409a8435175a19ec44085ef0f5a305a006c1170a161dbc01a821f265605f479186c7271a01eca4e8249058a1fe40a688030dee14bc0ad9557001a17540b48499072255fc288886510ce47cc8ff80510a161dbc34083c50c4a1de456440518bde1cf41e28c172bce2b1a006c035022e142c3b7807b043e4e34124932b02fa3c8c3fc814d0dee14bc0ad9557001a14f49358803293a0ab40288171088a126421a8d290d0905c6935850b0dee14f429788030d8e03fcabf84a30a220e4c43383f3084a47fc27483a31a520e0c088850b0ede19f430386250d2e2b22028c0352aae045c285876f043e3c8c363938d00a2186c19c8b390a2a219443391f323fe05c48a38179182a579c5dd4179851a18b20b8d57f12e620fc4408d210792305a0a6c249043e4cac0be938d1e460bfc28592d5091a11f4376847b041a05542ec810f06ce182c07cc50b00ae10e48c691a521fe437c8e880dd066901ee10f932b02fa4e34791850b0d164e444be848d08fa121423d820d26a2497c2b3856d02aa19f41b3818500ae10e498f8cec806b05c403d80f9049a11f44018005006a563428584a10936144421a95c92a66264443291f3039605348e891a521be1154618414d9006144443391ff0942034c08b850b0ee215f49ad881f04ca2374106820b0cfe0b142f7873d030d01ee08b80f9049a11f4002803505fe142c3b786fb00f60954124930d167e26440a689c282e300d408b8171091e001440186b90d32563428584a10e461c9428884352b922194433896123e6072c0d54171822e142c3b780f9006a56340488171000a1bec40182550a2221948f981790b72173c21a835903962b3a0bcc1170a161dbc07c8035012206dc01882410416181c6144171890a123423e95c92b3503e60b8803501f2123c4018117000a126cac6850b0942144421a95c913222194438845323e61e340e58c2f041e05e439391d119fa4692107c2ff251649741ac8595015e08620e5c3252b8622ac53a417991ba072a0b8c03501f2123c401811709361adc34c958d0a16128439187250a2210d419f896110ce21c422991ff0f1a2eb432c87b31bb505ae4a88a6081f303e408b850b0ede00d4ac6824902f210d40b8816b02aa11f20bcd58d091a1264002880304a214446158c3482e3142c21a8c1b15b2463483b89b703424722028c61f00a103e608b850b0ede00d417f80f902d64b54242951306920e720b5c0050df6309c61940f98a160fcc21a85151072123424c8c2b000901462858523086e472c1e28050806b05e40b5824d02e2123c40183a5022e142c250849b2afe54cc288834501f2083c02b843923a2463486f90ff234a037419992610069083e43291f305fe27cc2e6928b0b7a0d9c39486c7279a0d5c011951b040718943bc8bd081f354cc38e87710b7a080c107826506ae4cbc07c87b084cb0bfc08989c309820992107c6770ce211d49fe8b0a84070adc1548bd482d705c40bc848f094205ac124815b0a560d6426493dd25fa1fe4401849b2afe1444438878d10ca47cc08b8005041e114a0b5c171093605e42478117001609243fc8155000a200cabf851108a621c43c6886523e61284945820f02d605a4101416b8e5205ac478420f8a1615f419881cb973222ac3d98e02835747fc0c386591759061e60b8d430a8638020bcc17102f2128406981870d721adc17f80ff0b7a2c1a0c3c725036d05e608b81710d7255fc2478005100605e435b815b0e461c9438c851108a62b8c92e8a9f0396464c87a846b230d05e60b8800b091e001425087230e3230ea0b8c179022e142c3b782ff030e093423e80050df6200c03d93a509324c341248b3f029a06ac32e846302e2071c22489c300ae144a0b8c02302e206d20d5c1ab041d01ee37d850b0ede0014abf88030a2221948f98c210cba092425185cf072206ac03d870112b6288432b854088fb539430b446389b6304a224c86523e630820c3c44902f2061c08b80050d3230dc28a8b0310ca47cc26d8691182e195c609444982f2061c40186992afe2c0c288418785fe141496a94e5090a185c2ee9513029612341ae847d08921af498081b682f32a4c0c383f302f2045c12487f9187a4e94273882308c6555c260886c987b200c37d80050a161dbcabf84a30a2221948f98c210cba0e241014a93830e12142468d4b152629820c3c179022e142c3b78187090a001424286fb0932139c9d2954108c61304436800b1875061e0bc81170a161dbcabf8187000a200c289886523e6308437d850b094630cc1c8865c984330544558ba6830f05e408b82ff25aa02bc285876f091a145412487f908a6061c92e81890b22166c32e8367179905e60bc8c21186f1264611cd4b13a130860bc8699022e142c3b7957f2a2630dc00288030a223084432886910e247cc3c3878d184530de17f92d5069348142468349144d05e60bc86b50d76045c9d28485186e04d424c8c3d0016056c0928474987b1bec002850b0ede30ee94582029873575c5814c37800a142c3b784b6986b23642298512896f) (ReplayFast.packedGroup 6 0x40c60a8c131eb20b4412d8ba68207003c072817f030a04fc279957f0a2221948f9886705e655bcb038aaf02061a8ca488bf8827f13ccabf851110ce47fc40082d30ec623ec09f8170830b55fc0bf84f30a22219c8ff8b6116ae2d7ca2182931df62d520bfc0e5001a2c3c5948b1f164e293416889c50d92178a072d57f02fe13cc288886710e247fc3c681850e9e03945de418589e62d44aac8b6116ae27145af417f801a05e458f8b27165214c458b417989de2c7201ac035051a0a145cb417197da28945d4416b94aa2ca4b0288bd13ba2c720b4c4db16c1056e04782e7173d05562798a60829b3bec5f64143964e293458a95171a6a2caa09fc64915ae3032081c65b173d03965a8960502862eca06fc4ed1bd603bc3de847924a62184ad840db85ce03bc3e184a72a85023e202809f18e501ee077847880af1d8cae5400f80f6003c285808f0eda036c24280050932121402b84b681b7142c006800f011e1db406d80df091a176c21c8057239241dc0d0918c81bf0034007807b011e036cabf850b0eda1bec2518c8b0a22219c06f93010baa0e441c78a1f0a6a544c5718c8d0c3621dc01c83cf183a1a6a06fc6fb000a036c285876d11e2497454f957f1916144443391ff10ca47cc8fc86fb000a142c3b68c210cba168c34c8bd7112258146f5813e81b755fcb00851110ce47fc54c8a2a811f142c006807b001e023c2428499000a176c06d843900ae1eaa06dc4ed11b21444432886723f247fc06d408f801a049428582f3113e003c06f808f091a10e402b87ab14d5037e98085d5143e14dc11193da811f0034007807b000a55fc276851110ca47e443391ff01b6142c2518731113e023c0728aab224e1fe41f9838501be0adc11f88ef04e1037e9228179048d036e2558deb166501ee006850b043e52e417c889f01b64f92028c10311bd003e028800d0a16227c06f81252b960534242849900f6322c00286fb103e4c3400782b71322491434c930515fe0554611851482ab0cc461c400f8a16003444f95cb05e6055400793010cda55942ec400f81a6142c006889f2b960bcc047912701ca0b0c11f800f0c8219c410681892be61b0441195d902d221948fc91f3039628a446e8deb1559003e95f800f0429055646c851110ca47e48f9815b115656bc60f414d8a16003444f81252b960bcc06f8051029a12340b593010cda17640aa9513132105ae285800d113e0bccae5816b224e05c415b8991248a05e6a89800b031105c600681550c8219c410681892be61b04afa8a6082d755fc0069601144e1444432886723f2056c0b589910d322aba0b5c00d02aa18941de415b985a335c53c95671a19055695f82150a56544c98289be829b0494285800d113e572cabf80df00a2322c00284a30a121444432886723e605340aa866d0b6e246c922800b260a06241094155913e572c1798aab224e566407284250ce2055415b81c703922644a3083a30d19055616192bf042a08840bf9254829b3084abf8b470e221a8c55741258a16003409340df85f2087c9f294b901b74cac0be949d278a51843458031008215c203dc4612a810146006850b0d92049a007d30527c1003608a800d001e099a01fc6b30e29003e006800f0f961f5c4de820d224e06d453540258b4e1c32007c00d04ce025c2838731022e03fc28580f900a21bcc10f938d265601ec10682c5012a003c12480250d76118422d8b3f06aa0e7c048803e804b1a642858775000a13b4abf84a3103a1244288867f10ce21ac1f9842523fe1e940a6873b168d003e08b850b001a099c028821f0a0e4cac10680950eea195407c86f3000a13b49c686f1012e03fc0fc802527ba4c0433983550bb23e441b184992b1a144443587a5001e05ac0a6400f8de60014276958d0a2221945308951001d0096006805100f6090410f938d0ff2045c28582672656083404a8775058a02bc07c86f303ba1bc40128499167e1114ac6843502d219fc43385ef23fe1cf406d8bcf11ba056cae18ade81b7289c46e8cf0804b014410f938d0ff20034133921f022e142c283932b041a02543ba865501f21bcc00284ed015e077412786f10d8e025c08280ff03f255fc251851106c60e4c432886b07e6109442987a5029a298459d87a9001e0d5c4f380db01be152421e940108e20d3c1a680f10f6a4d0c44187970b5a018c4d0802d2149003e28584e90de6001437587310e82003c0128155089e0d5426985df072a04920a6c4ed029a2f7453092990195053657d862c824b2104abf84ed14c22cec3d483ed136a0d3c2c0863680a3142c08b800d01f2141c17f8051024a0534126868b0dfa3dc4308414d81f2099c05780ad06ae1b9459f93cb286a1bf4154944c824b121423e824d24be12447a740518a16045c00680f900a20924092868b029a513437e414d84ce2a6c28580f9091a1214377847b26a2497c642856d029a553421c40518a16045c00680f90a0e0bfc0b88ff500a255dc7b888850f3e0612028c171000a13b40bc800d04ce2a6c285811701f21b1caa691271322236434c851110d21e1c0284185932255320bcc50b022e00341338a9b0eea23c45354171801a099c54d850b022e03e417f847d0dd21bbc0aa835b057e08420b4c5110a2a13bcae1865f15b5056e4c088dd051a01920a6ca270a2a237443391ff15f9))) (q (ReplayFast.packedGroup 6 0x42e02b822d001a00645938103045a003400c805714aa060439a953710e21e340f48b17045a00340c087350032015c52a953710ca47ccab9886723fe2cac3648682820708b402b800d00322c3a02bc10309b6015c116800d0e6a1a440b481e9102247e49678bec820708b4006818109da1444438878d0e6a0bac4c180a300ae2d540f48ae880af08b4006873500ae047c26d82eb029a576202bc11f045a00340c084ed0a22219c8ff873505d6260c05195f705a6015ca4e8699145a581457740e9963e2c9c58785e51651039639a851101bf21c43c681e9162d0216aa180ef174e2a445d5405785d6550cafb84d4801f1344267400d81ca126c00780e5001a015c0428b0f164e0b2452a8b2910a22cac0d58b1d09de256458d84e7098a10b4590953710ce21c48ff878d0e761cf4b1286990bde2c5410f94b9014e042a042c057060a049202bc00f001a015c08f8b1680af003c0068223161e00142768085162e003c00682d300ae29545948b2716561b2c0a1844309790216587807196522c944a98a28801f039424d80e5001e040c06f80e900e2029c10f94b9017a13cc6098b47051a061caf083472b1a0fcc04b808501b103a611180db00e2040a06dcc131752036c60040df82060b8400780df01ca13cc5af8b61128221448fc8b63021a0c0432180970426085415b82a9039203a45a780a702fa151c92240e981ca037c0818b5f16c221445b18b552ab213cc4a091f923c25894077881916b2211c26280e88207037c072800f023e040c09f821f297212143488b51177a2ed4168953710ce47fca60873b0e7a2ebc34c85ef09ce10b4085c447149d040e072800f023e029c242810a81bf0394081817305c2037caac93e509321b1c10584db08c62364aeb8c0f051a063a105c1730206088c57b816916be2d6459686b1076e54da06fc17305c2088c072849901be528c408881910a6211c28a81c7174a2ff44308c0c838f104c2018bc281bf2d7c5a78b590506037a0b9c223001e047c34881732a6e2ed20b9c00f023e040c09f821f05f22d44285877510ca219ca0b91ff041e56a40b9832f177105ce28587751c523894a6f8ce0827f088c007811f02172eec5cb80db1769040e007811f09e6088c05381030216194411b82e1294604fc408410b84162d7a053c21f02de5614a5c90090046029c0e3866a82071a44279810b0a222194433810323f247fc0b9832f1ba637ac70c41739c3603bc6ea410b9a8234c406d8d3c820713cc43291f923c2042c1738b96801f039424d800d0a1643ac006850b024e088c0028103001e015c0b984db182e3d64a118ba882e7088c00295370432003c432886723f247fc11180051bd63d645cb800f0206039402b8173047e003c08180e505a6015c0b98c172c0a1a64a4e8baa847f136c60b4223890a03920b9c2f305a647cc8fc95af097605cc111421982d213cc28881690206003c7ac821900ae2d4210cc21916be21948f9943116c5040e11f800f01ca142c1208ac10eea0b4c242800504a24f14028821f2b0a52e40814251aa6e136c23180db17510906006850b048108fe006850b21d6003c7ac823e841f142c3b68801041d08fe11f886523f2219c072824d1bd629f2126d1ff17520cbc5d242419002049a11fc00f0a162d441698801047e23ec3b6423f90ca47e40728485000a37ac5a7422395ba1ad44c842218eba376210cca7f1a75083e713832f1c55082e5ac80db169d06261778a90830b062459541719d2a2ec2072c00d02e22c3c0b880e52afe06145168b63023e2d44aac820b10f503a60748b528417219440d8209169d06160c284f302e2082c02b8b5716a20b84aac89c516be1d7454394bf070e2d645a786c710f9082e0c2817101ca28b45ae811f16a204045aa418596c205c6072800d030a2ca458f8a29023e2c5c0b88587165505c659482d1060206ac3218b1d09de25644e28b1b02e22c9a0d5c5fd165105c62168170831313c417186f8830b0394abf84f30a22219c8ff8185030e1cb416896050e7a53042a98189023e06ac36285ef09e62ebc21681cb177e01ac101c48f1769072e321875d0d0106ae16884f303562eec4e28bb283570b443624189aafe13cc0728185030e0b4453085b10d8a28d20c3ca47023e2bdc5de4185aafe13cc28888710f1a219c8ff80e5030a2b3408f874f17790616abf84f30a22219c8ff80e505a20cbc566811f0d8a2ee20b8c75d1579052e60b8e9517d904fe8fc8c188207052c011405785a6015a072c00d0a1602f40728915027e040cabf80bd01ca0614279851110ca47e405e800d030e00146f5898b157d04fe08184f32afe1444438878d017a03943a78189027e16c40b88bb0827f062408184f32afe1444438878d0e9e21948fc80bd027e00141948deb05e62afc10f9417182e1924608413f820602f4072813f09e655fc288886523f22afcab3819192b614945f44189820613ccabf851110e21e343a7886523f202f407281890b622a1ca5f8b971bd600120c4c301020613ccabf851110e21e343a780bd01ca00340c3832905a620320c3c50b042e049a0c2cb6311ee2d520bfcbf312a62fda0b8d62711ee2efa081c0bd020504fe37393e4820703940068b29161e29342d88b170b0e2caca5f8b1505ba143a072d57f001e0394179817f09e614444328185027e) (q (ReplayFast.packedGroup 6 0x126424d8507015e221428580f9090a001427684350e6203fc286886723fe011c74c845d08b2134c1d1959f0bd64f2413683ab168e2d1433a85831979011e01a958d022a00940a18485000a13b4286886723fe0244133850b093603e41b08499015e22143218435001a03c433f80f728fe4f24023835681ef5634276850d10e21e342858435001a57ec5c18bad0aea2e62078d58d001a005c2f786730e7a23745e740af8a16148c0574035822e050c2428115000a050c00680f1006a105420284990936081c049ce3b0cea38e201ac0350032003416c8115004a0c0c2838731028603fc28582670932126c28a8e791b064cbc05780930432083c37886eb0262080400682d909ce39041e9892f187e4af40db826d224e0abc59a409389ce18747e286710cd219b41e887d1100a024c07b8b2c815f10e457c4035801a0b640788115004a050c27385070e6203fc28582670932126c05780f903ba08c428a88710f1a041474c833d06761164431932f06ae134c533947d073e0adc47781370366321459a8b45006a0c3a082c025001a050c08a850b093603e413380af01e2126418181dd0462190c04b82d90e6203fc082819f001a3fd49968a5d10450416012800d02860454285849b01f2099c05780f10932141c18181dd0462221432182d90e6203fc082819f833e0ae2082c097001a3fd49968a5d020908c607c81f908721dd404a918d236a41dc86f8593041a00a41e28a7722664cbc2ed858911620cf465f421986061cc407f8267093639e46c1820f265e299a078c143022a03c424c89d081e304540788004841f567c7b28fda833f0adc45041058cee279472040f1801a04540a1849b055900960a18115004a29f204dd58d09da2f7c0af8bdc804b00941328b63013610145aa409b850a01bc5b04025822e09940068025080a2e1c04d840517624fa41078bea813709941188025841e050c1288265001a0b4c10c84ed020a09541278311120e2eec3658515093221944348bad23e6210442987870e7e067c3128bb1069611cc318863308da12cc220890d012e026ca8380f1166a4e3c14b802486230b8cb10425584aa585411f4255a7d2082c5d34219977e09542768c1709b64b1c28982dd043221c45d588d50f1a20dc5a442d3972a2e0417186e084cb045c08a8143001a126c13242adabb213b45188a4502be291a132ca49146228d49f48a4484a3045c08a8105001a09444ad820f04ca0ab45c78c0d27d22ee2156c00d05a60ab45a693e916bd0b4e5d88bbb0c565872156d297170e0a569f48bea84cb49445ca8255ac323052128ca49148628b451d9297146905ce14a8172848309fc3678a0a841f126c0a1419f90562eea0a1c14304ca067c0a1811516ae28f45b88be303d22064423957f0621067e0a18265022a083c0a18241001a26e42478b89033e0954187424182860454006800509da09045c48bf50cea2fda120c143041e045451e87cb02fe2d5a0a1c117001a050c5c08115146a135c1284143822a090410789b9012e050c00c82ad091e135c157831116de2fac4ae8bec855f0b1c438878d061e27841448b78855b00640068a2d145e0b7c0f488110fce4ccc312896d1f8a04f46618a450d8e06ac4544143822a083c26b824113720ab40a1848f033e0c3c409881923fe211c762831117d9067e0cf81aa828700345a68b8702860b2427792c505ba067c5bf42ad945a28ec2778a4714c213345438a42850b045c5a8425b90aa2d82120c25b022a045c00683dd000a0904473427185ba0f3212dc115000a239c438878d10ce47fc12d80191d8a0b1c4f08b7a84b7045400288e710e21e3443391ff04b63b142ba820f061e0a2460989e91751096e08a800511ce21c43c684ed041e00345a682c929460b745bf89e9172227145c942559032211c12a8a3c841f083c12d8265822e2eca12dc20f17f2045451e8b5705c6528c40c884704ab29c45f1420f84aa083c08a825b022e2efc56a8b6884b7045c51a4255841e086400c82c709ae2a14969421985be0b8c5be420f89ae04540068117041e086451a825197620c44120c86723fe088e7628bbc8433003408a84d7022e0864002820f058e088c542832b14922fbc18888710f1a20dc1878b49051214fc60a4223801a135c08b820f020a088c5cb9251146a2ec417484050d0e1b342478bba8447135c0068223145a2d3c5aa895f0ae9088e54284d7044620644238538846310145f74219822e135c08a800d11ce219c8ff820f1d8a2ef4006811509ae045c10782c709da0cac006811509ae045c473886523e621c43c68219041e20dc429843f17de2d24a7e830f0d8e0a24a008c15069612845e8420f841e2e0210cc2af0462086411f420f841e2d3211fcbbf11562e5a118cb9511562dfa111c20f043315d42588baa841f2e540a18542841722ac8f38574835709ec1448ba6831f2ed45b98c0316b2271c5f2418790de2db20b9c231154105a603f8c0e828728c42028b868237303c5bd863f148d042e44c8baa82071f3457940e58dae2b4a02bc0ef0c7100360728057045a003400c8a5481cb08b4085810300ae00340c084ed00320392085c10b02360b4c460411b845a00340c084ed0a22219c8ff886523e6040c02b80190e6a2cac9b788ab0d8e2ca408d8b150d3257fa09fc49b2afd04967278edb1ca5) (ReplayFast.packedGroup 6 0x2fcc02b8bfc863703142fd835117a10c5e6008ba9182e015c5fb43118d8e53da169c6a904fe295a15cc4f312a628542ce418f89e2063a14ec55d24390a5609d81a9851606a213ccdb11d8a397a10cc85511cd063e17188d681d30ff44a54017802e00949524017804a03a458b84f316a2005c5d78bbd12b22ec200bc0e9001a063c10c8bbf177a1a440128b1709e62e045d88017175a1d940d9851316d2219c06f91ff10b62eea00bc0e9002e063c10c8bbf0d22009458b809704f2518c5b4427981be12643164219804a03a458b8017012e0bbc10c87650d2231ca10cd41f23f2219427984990a722eca0c7c0e916a2009458b8219177103a60c780e9004a2c74277827883d3101496340e9804a4a940c780e8839725045c941c797523b145cf419f975623545a4418f89e6005c04b82e1021a47e4408800d0f7e1caa074c025039605e4012800d16262c3c0cf80e9162207a440991ff031e2c9ca738b28831f2c3c58881e9102647fc164800d14aa16ac24b81c681d3009400680df035e03a206fc75d085a190c1c386db0b69005e012850b002e049a049c21d257637aa00bc0df002e024c0068b8109e61a445de84990eca126c28987c91775061ea188b9681bf009458b801781be005c0c7829509b213cc0068187053a04145c34187830e2d2c42f8b7a852b2d4c5b681e911a2204206fc017031e00945878b1b1622037c38b426589b20a7425a89cb16f109060cd8b6c826f1a4c3028b86815f136414e4017831e02bc049800d026e005c4ec849b056e5634012800d035e13cc1208264826f04dc24c8092850b2f7c5f0885117b909e65878b1b163a2564594423796262c6c5958b1d164e24243f141378126063c09b849b046d09960068b4d170a2e1c4ac8b92846f08dc13c84d915162f045e9826517c109e6082823785c213cc0068b4d170a2e545c18b910592136444094810462235c14686c70c4a09e45984137804a547409b418f8126003400b818f093208dc279800d050a126c12882af09b6118c5bd829517d90abe17084f30a22235c432828923f22fac9678b7884a31a4c5c3825117250a165b58bc312022f3a11bc025001a126c0d741c796222c7458c82df09de25a20c7c00d015e024c216818f002e00940e3849913b207240af82b70c86084c0069277046e0a1412082ad890a2bd2142c485171508de11b824109b6118c5f682892bae0d2c1fe918084830b8427988d703560a2414388c3168908de279800d169a2e4c3288236838f10b44ec81c902be06be5898b29164e19d40e3418f848206bc04984f3001a0a1424d82ad055e1a4c5bc93e90902063a157c00d09e60ab43028beb170e4fa4242818e855b2df45ca8bef182a0a5605188f4850b09b40068017050a26544ce42858b0e2dea136cb7d17de2f4460b825189b606ca120c1af004a2c3c5888b2b138e2c720d7c0930932024c057819f085a090412881af090a2f1a0d7c19f035e12146018be517fe09961fe9476835f00345a68b8707fa06ba128c00d08ca207c1288bd117064fa45e64251801a09444bc8255852a2fba128cb95170e2e441fe88ea8483126c049423189e62e545c38b7f07fa088e40d8512833f009452a8136815f02bc5dc8b51033e0866279831d2c562ef2107c30113c5081e49287ff0481067e057819e840312d45f441c7890a2c82057c093039602bc5ae86510a2a071c24c8bca838f0ff45f440af815e071c100851508062d52100c2c70fd9071e32885150932071a057c00d0e56206442380af0a29072e01281cb104a2c920e5c025131906ce17580a307fa31ca0cfc025162d057e3218a630eba072c2af8a6480f709ec03d41438d8e05843a840af88062e1a049c025001a024c70a83170a22219c8ff8b8104462eca049c093015e03dc0a182e1036621944338871033e47e48ff878d16ae2d54967857529163b140af41b389e655fc288419f90ce21c48ff878d0aea522c0f4815f1d8a2fd45cf8185a97e2dc20afcc130eba2deca5e8ba882870b8408284d716ae528c40c8847158903de0128ae1001a2c74277851110ce47fc2d540f1804a00345894093804a024c0788e1518c2144443291f923e62efc58b94e1283e0f6c5d840f1812603c405780f705c2041426b8bf916ae050c4088575291620dc0f48b9f14f6236446a869c828747e48f9941f29c20f6c5f14137804a0612078c09301e20c7407b8ab9020b0b1c36240f7804a2b840c240f1801a024c0578da10806366a057c025001a2e245a6847f1625024e01280af012631845d9894b1779024e28a88710f1a0b1cac9851510e21e342ba802501262c3c58a81e923ba2c42057c00d17021454438878d004a00343958b12812720dc5864067a64e0be4023d4f90045009608b8024806b19d4522402581fe050c01287310a0e00d41338499022a011c6c180931472019a049c45d08b20d0c269852d1cfd019e08a80350286126424d80250a1610d40238019090a001413380af00ce1b1c04983612bf5024eac68bad179e079c5e64067ab1a13b428688651082142c21a80970a0e1cc407f861d1f8a1894336941b0bce019c95088dc80cf56342768bcf0126057c0338e30808f142c0128143093603e43638499006a0454006958d008e570c032820715be079c47c4047806a563400682d9004a099c0568143022a))))) (q (q (q (ReplayFast.packedGroup 6 0x1462081cb7b13da2db2080c11514a900c6012811514aa04541168b29163a478c43391ff10b616ac24d8b26804b0094080803117b6040c080803117b6009460784db171e13cc00b811d181a21446088731060251a434789ff0a262d0c438828d1275047600b810100622f6c0128c0f09b62e3c27982a1174a0474398830128d21a3c4ff8513168621c4140893a823b040400b8b8f05422e940188bdb004a303c1658c1110360802018c101004a303c26d8b8f002e00c4349890117d100c604382cb05ae070403a922f055607b460885ef00621edc39c89fd1749040e34980af17d1040601284f302021034654886723fe274c5c981030d260474573410389e632a443391ff13a621c43c684d9081a005c0a58731060251a44ff8b470d62304c247813e820300940818b9302022e1a081c02502062614349413f89e615bc289886523f2262c60c4103802e04fc0ad807517be040c2b7415b802e0b5c1428087245e17bc0ad84db17da224c60b416b90362e6a09fc2e109e6005c09f80752b1a0f2c08192c4827f005c16b813f02b713cc0ad8bed003e2fba0adc4031366305c5f082cb2c16021c4794025822a2c94589815b018a009427682df14aa2724594415b802e2ca4165815b163605e4b1d415b80ea007c595415990ce21c48ff878d0aea071a074c4ef01d1055e2738a4e82ab13d4488412f89fa115a08dc42d158503de49e8a528107020c3a9402f88ca00ba078c4f3025d033e29a819c8023073400840c5845a0602027c08106f100961168734802f004400b800d169a2d8407b8b5f29ce22f4423811f145a25545aa4011809e1264194800d02aa004451b8b8301ee2f34a7388bd108e25545e1401182aa136c062832901e213cc00b8025001a03dc008815710ca219c8fc91ff02b2105450a80cf10b624cc5bc82b9182a2fac3cc956702de2e9a067c11b0d261e645c3816f2ace2dfa008c0f702aa136c19480f109e600340ab886710d647fc3d28159082a004442d8b4500b6033404f8bea8023055426d80f1001a005c19480f709e60314012815710ce47fc0ac8415142a0b4439e886b0f4a046c59886930ec6190c067899b00210566518885b1489055e289841513a105565e780c5065203c400b80f702aa291c60984150a2a21948fc91f311c62dec0ab8c170d861e640b780da82af50c4a178ba882ab03dc00683291726291c6098b47082a145409d886b0fb606a2062c32901e213cc0aa816b02aa136c19480f109e6013c00680c502b20caa0aacbcf002e055419480f1009e03dc6098c0f148e05a428a886510d647e444b88e3139e2dec31282f302ae05fc0ad88fa82ff121406d4157802e0bcc279850b0eda29a4ae582a92b5d055619480f109e6055c0aa816b9796254c51b4159948610542898867093609746064157979e055619480f109e6013c006816b01ee176c0ab8155063604ec2d3828b2235055660681551689055e2858e9929a6055c99e8159284e002c2958e41090a0d7c4a6843b11b905ae19480f1001a2e3c5188b310826016c474809f170d05562d2924281e3013c24c8329004a05540788b1916521a944b7816b14b1056e15494c882ab009459380f78936013e07b804f16ad03de02780f702aa13cc26b825b0a2105560068b4c80e313cc2e0404f82b601c400681552afe2fd45c48bf7009e2f8a0adc0710652009451e8b1f02fe55fc5fb819117f22f8c202815b142a06120c8c919057210542508bc482ff13cc0bf415580e20ca451e407180e212341948005001a05541268071002e00941588191043213b41984191800a188c26b8b9316520b4c60988e72bee1aa44328b7b25ee06445a3876305164642158c4ed001a0c7410c8a46849b0ca412684f302aa0cbc18b82cd00e2135c1998169181e296c609851316f61aa4434878714362d1c158848d01b50cce4a989c518190cbe0aa824d09e60ca4530431d955217945534317801a0caa126c329004a0932188c4a1164d0ac6a8f831129f90556250807180e200940aa8bcd29ba2c6427989c5179d05560aa807109ae005c2858415062e0cbc27982b10a1a2194198894b16f6064436184a28323064418e4331801a2e4c2f28b90865f00940068b29164e2c4c4b78b1c862f135c20a8329004a003412684f305620e9c4a5850d18262dec607886b10d21aa42d088970f0e198c38687130c4a1b1c145827f168e16bc5d4424d949a2ca20aac071065200940aa8a2880e30ca4038848f0009085e92887851651046e5c98a31170623f45898b95082a0ae2038c07111ce219c8ff886523f2135c1948025001a16ac6f5811b0432071c52395f716f652fc0c8c209182d046e473886523f237ac26b8b93146223f45bf82d12bee17cc34994bf172901c600b84d706520094197811b042e1a54288807110ce47fc7628acd182e23dc0c8411b865e0ca400b8025000a046c3af82191652239c432886723f221048ff8deb049a2b345e7933f0c4a2fb404f891282370ca400284ed09ae009410c8b2911ce0c5c432886710d647e48ff8835182e0bbc08d877b2b6e2b345e78c0f02d211ac198942f06350cc602d85a506f90cbe194848f001a0014276832b874e28c2194c11f002d0c7660b8bf717522a0c609431b96862d1c0628b3685a730045fb8c1305a62ea218bc2cd062e13cc43c831b1822) (ReplayFast.packedGroup 6 0x21948f989c1047e080a018c017004a00c401e806fab1a2814abf403d806200bc01e84a1182900f601280310862005c01e806f0176021c038811c817700c4250801700de00f41718031005e2fac5ee83f7096a1a1c43289c101ca1234511407181b20f1c2e792f721724f449e9406f807a00c4017806f0d2618142508bea80df00f401280310862005c116806f0482233c04380f701b2173c04b93d3283e1894aaa406f807a00c401784a104ca2faa01ec031005e04541884031805e00c4080803d0062040426d84d9004a005c037958d0236042c0ad406f85c600c408084db150a005c012822d058e01bcac688cf010e10b407b80d90fa62ea404b827b241101be163822d05c600c408084d9150a04540128017048218544678087085a046c94e80f701b20e8404b80bb24123b2c9ad86c704ea06aa018c02f00de00c401ecc15020a09b2018c06f004a005c0c280710062070401e811d28ae185463487d3058a08c45c1403d830a01c40188a85005e047c08a8025002e00f40978bdc807b0614038803100de2a140178187059600f42478c00807b00c40178115002e2f3401e8bff09fe2e42018c0c5006101c60c2806f150a005c01280f5023601c40adc02f0d26126c3028bea81eb06140378a85002e01c41208115004a005c0bf80f50062242c0ad418785c2005c44095430a22235c12b886513822e9c2478ba0830b0b1c362806e82e3025ca1b4071a8461cbc17080fd1102260caa18511290211a4432884d13820f845ce406f822a2c6458e8b2b07fa01bc594402f823e045400b8025150a00bc5d88bbf162e18145b4807110ca021629c84b517662ebc5028bad0d222b2a038d1f31382061a017c115004a005c0388085030a136426d8171005e042e0e0810a82e305c4a8e4185810a00940388115002e066c01781c1030a2fbc5ca82d71eda515c5a48be1051a12d4438878d1312305a0c2c11500e2066c170870315221234329402f85c2021408a8191030a00bc018419b96560b8c548848d16410216012807108622a143818115002e08b41638289010a13640cd82e12412025c06c808717c209049f481a8833708dc0b8ca0515c1021614482c7150a045404282e111ad02160c78b2a80e3045400b802502e206740e0819b00e2136426d810a80e3005c012811502e206740cd81c10e0601c4085828510a21854043811d2a7a2e52038c017004a04540b8819d03361c0c1d28071010a2f445ca84ff007902164288017022a05c40ce887b10ca2704b034071874a005c012811502e20b840ce819b010a1c0c5e38be518060ff4038803c810b034c3818017010a2a441918b9483370b843c0948b1032211c0cf819b09b2305c0d4c2e1291620440e088072b5e27041528b9a83370b8414482c70335067e38182550a2a4fa41fe8bd0833b005c012811502e20b84542819123f206140868465012e03140188289033a13641208087085a03620cec2c705c2066e54288d683230b84012801710222194a4580310d260314358953709b223644d5819a830b1c0c8fc91f3030a14a429d417181a6005c58c8b1d16560ff428a947710ca47cc1149431033a2c42075c4d9002e2c74565886723fe03ac589814516524e4caa54137963a2c4c075c96f165101c600b87d301d62c540388ba128ee13fc5bf40f581ea05c40cf40f588121364542819103522fac58e8071018a51dc018403d81ea2a1401e8c1516922cac14682e107c6305a01ec40909b22a1400b803d17d62c74075850d173a2704432403d8812136454280170a1a219401e8b27182604dc4e08ba6807b13642048a850a1a219418280d3002e03ac01e819d13822144b03419d962a0c8c589403d89b225bc01e40f582fe06745b68be117a62c6c17683fd01da18d405180f4833b05fc0ce819f02e2047c5df417189b2047c0b841a989b222720cfc11f16d106760bf840909b206440ce8bef03662caa0cec17f0812064426c815b01da2c720c8c69316f251dc5be418596f22df4a3a8b7283030b1ca58417f96d62f0c58c80af178104fe5b784ef027d05e65b68bd303662c6a09fc69316f62c445978287027d05c60768bb082b709b4120815b02d72f0c2048ae682b7275425a869316f62cbc43882871275052eac68bbd17be2ca46278bec807b00f45de8b470c9a0b8c143822a827f144c1db8988826f0b2c111412f8382042c26d8b85175e0f2c5e98bc116360a841fe816b0a25047630a88cf01ee021c9ef410b97262f7c16b9456820b005c08a8a85004a047c5df8c1717a22fbc59584db07fa144c433887123fe1e34aa587b713121a642f78105031a0f7c0cf827b172904165a4810b050e0a845ca4031822a2c4c09b8b94804b047c0128bb900621a445de8bb123c6219c8ff885b1d8a2eec074c49b176501ee31784a9025d00c60128115162e13cc5dc801717020b5c018807b175e13642068ca910ca219c8fc883b23fe2ef4b1d85f905264b9c6398699012e03a40628deb293a2e5a074c2d7038252ac0008bb10b520ed403b847680f72e0400b8075113500c60128bbf022a2c5c5dc869102e100960128031022a2c946078781181a01ec24d8bf280f72fa410c80e917fa12345e54031804a00c408284db00f625945bd407b804a00c4082957f055a136c00b8bed08060b8427982c700f62ea43e988d92c3e)) (q (ReplayFast.packedGroup 6 0x225c4328841258e0c3c16e80fb13d22dfa07dc04f02e601ec2858775012a1894331870b1b62099c04b820d21e6055407d912c81d3013c5c940c595523bec6d940b5809e01ec5c0409b804a013c00c812e8113238c20c878e809f04dc0448017004a013c3ae87c505664f043e5861d0c4a4e6401b809b016a005c26582190d8e031424d8be3130e2dc2062ca2f1466333c51540b58d8e2ea45a38ccf16f5026e04482b3002e1f2c9e09399006e1d7430e86c700f61f143128025146a2da45cb80c51669013e09b809b004a02240a5804f13d202d45218be9174a1cdc4aa40b58112013c4f48025002e132c0a584db09da02d420c85130936056205aca3b14661cdc8f1404f804a005c265814b09b60b1c276804f14862ddc4ad8544809f009400b84cb0296086426d8089058e13b428580e902d610641e6960b0a8a0b742f7810316ce013c3d086e304ce02d413a416b911a28ba0a5c089004a2fb46078a4713f62dec4f48ba904f6175a074ca3d02962dc204dc07b004a005c265809b043203a4044404f809e01b47ca414b85be0f3209bc025025f01ec95240db8026005a044c13701b6009400b8013000a19d427684db025e02240b58bdd081e27b42898c0d10e21e342ba8ba7135e20dc5a24089825e04dc06d807b004a005c0098005043219d416784db0a16052c5fa8beb12aa589c4338871164e47fc3c6850701f21cf439d85750bde1a645d38f9128fe0d54436833b011239020a5c0db004a052a0b5c0db0297005c0098035000904de09780db004a005c00980050cea2de4098c4ed059e136c16f92d2825f036c03d8025002e004c002810b8cea2eea06dcc13004a026c580961881372ef403dc025022e005c03d8043002e0b54460807b0136005c0858173002600142768ab70a26219443591f9112e0b5417b8b8f16262e446f58b7f11f604fc4a18b308137045c097958d045a01ec085801705aa004c26584ed118254dc43588970262052c20c809b13da2ca460980db26ce083c5a385a328da0a2c6cb913c825f005c16a84cb118204bc5938675165104be085807b002e0b544608137025e132c0a584190a2a219443591f9112e37ac0b5820f174e005c265851510ca47e46f58675175105ae03d8017025e0b5446084cb045a0bdc09f86250c8e1d340af8ba7083219d49158cd482bf4c9ca7c852702b7070416a924d0556112a0a5c01705aa230452284cb0cea291a09fc1c10f5d04de00b81318996303c33a8c0c825f0bdc933801682372f6c5218b7710622c9203fc4cb002d01ee08b801700f601fc34980250026001433a82190c022de203fc07b09b6009400b8013000a13b4085850b00fe256c2898a1510ca219c4358b25163a1f9c42091ff0f4a225c050862f0b2e1afc3d4866107da198c1028b1b00ee17bc1ca859f033222e45868f1d0b5501fe012810b145228ec4cb8a4280f72dec012810b023601fc5948bed00f6296a08dcc0f0217062c00b41058b2209d2038c071144503ae0fd80ea8203154458440f5886e10e43078572812703f404940eb843a0b9c52540e58b86109419b40af86020e1c321890527ee1b6c09891ab015d031606281630ffa1fac10280a11761031613e89f081770a9cafe408582620212057d4bf14c6057c0e485cd0dbd021634086850c7624b2038c0e5182a1b3c5d5406fa3fe24a201ec42d0c2a4a3c49e40318a0e025428d8774805f1854043842d023a1f4c9ad85cd0fee0362012c017004a045408f802f00622c5c5d8803d17761d743aa8b690d2202bc0d98baf13be2eb201ec4f3010a219443391f923fe4b3c5b488e51702539c5de4031805e047c08a8017004a00c4218806f007a070447287550c86276404b807109e60b8408687bb23fe02ec2e78fa527ea17bc3db814a81770b84279810d23f204744a0814a80e32c7459481af164e13bc165887e807b00c4250803d002e0094018806f023e045403880bb1eda03145f58c13172202bc9678bdd0f7628148ff8ec517e9031627980c50f02250445b8b86818b0b842798bed1726028c4f540bb80e202ec5f58901182502ee17080eb127a02ec3c08b85015e2e1a05dcbed0146052a038cb790d261e045bd403d804a00c408a84a1002e2c9c58e8b1109de0b7c59482cb138a2c7c0d78f6d161a0a341f14031805e045400b802500620704472875513b2025c01e84f305c204348fc881100e2136c231948b172501c608a802f004a005c01888e50eaa07044ec8171007b2c9c09b8b188063045401884db14aa575c5f68b7b259e0ff43c74031805e0454012801700621d7401e807126b61734a5d8a8f24ee4a441b3817e80e31d7405d89a300e21854043811b053e24f2038c07102fe05e40d9816a817701c41f994f501462b9a038cb6f16d60ff409f403d822a2c6458e8b1116520ff42778858806300c401e807117d606cc5e64071806200f4170802f002e01c405d80f505ae031478e95371306219c05191ff17da26ec4ed850081eb2e1c0d98b82817700f417080bb01d70314a9b898310e2028c3c686b1167502ee1288b8280e30b842798934807b1a4c16382ae806304540128017164e2c6458e8b1115960b7c438878d29161ac45898b0d028a03ac4678b1a805f00bc08f80311776128408f8031005e2eec3488bbf022a2c5c5d8860516d22a1400b87650a26) (q (ReplayFast.packedGroup 6 0x336a031c8110a31017600681a480b33da4087405795123262027c00d1169013616e803f859e0c244b884ad03a100d63ae80ae804b190c180816f0b5e557c10886f102da0afa00cc00d00b1005e1b18062802703f4167872d043a4aec803401195a20402006c03f009e005c01a8011001a013450481c1004a0bfc07f82d720523c6c09a821527e656342f7801300ae0064276805d12a24ba428986d710ce01bc5d4405d809e00fc171803501fe004417f8017001a01340e08a09004a0b5c8148f1b026a08549f9860d056a17bc0098057148e28ac51982811e1500fe00b8035002200340268a090382009417f958d0026015c00c84ed008600fc032851310ca47cc11f404f802e00d4008800d009a28240e0802505fe03fc16b90291e3604d410a93f32b1a17bc00c84ed007e0c94289886723fe013c494805c809b019c026858700ce006403588ab1196211c28a802502d101ae00b800d002207040128013006a0bfc02b8ba8809b01ac26d8067002e003400881c1004a004c01a82ff00ae00640218b971772013451a406b802e003400880431779019e02e804f0596136c00b800d002207040128013006a0bfc02b801909da00fc5248bab04e23042027c017001a0044021804e80af0b5c0998f751e463d6cab44035802e0094006801100864a9200fc2c11245005e012801f0022005c00c8035007e2e5402b82d5022e2adcb1e8b1303122e4202bc035007e2e546928b80803f00d400f80170022015c08b806709b628c45c787831625007e02b8067006a2e3c00f8b8080cf00d45c94057806a00fc5ca405182f601aa026c2e90dae10643434035804a00d4026801909da004400b81c100a2019c179805709b6144443291f32b5e22ac08b8b1480af045c02b406780a20064276806709b619d4288886523e622ac24d8ba680cf2ef41058ba880a30064276803f1756305c26d851110ca21c48fc878d1bd615d4928404d80a200d40088017022e006427682d5038251fc17c804d00ae136c16783510cea14442f78865249a07bc8f9820900722c9c20e890f0c4a2c943a1963b0d8e2c6c040806680af291c59482ef0299014602880350936015a035c0ad13ad015e00c805727d2161c609405782162ef2028c035009b00fc60b80190cea126c60a4035aafe0134278851110ce47fc43291f3006a071c4558018806b0134abf8011002e006402882c705c6063ca4082870c4a07ac01a4051aafe13c42888865002201445d98209022e2c7a028c011007e1e145de8209022e085a026c03f17f2305c10c8018806b2cf410c8b468037070417c8a13026a070417c8a13247e05f4059824503dd006600b8025099500460088117009a009401a80510036004400c8b6f16f6101426d897480a3006c517404d803601ea01acb690037006c01a804d017a004400c8017099601440988ab50099014643a8bb0806b004400c804d002e00942658051043200d451e95d9147603b424b8a3680a30094523404d8022045c01280170996004400c805d0262013a00dc1170023009400d80111621006e008801b009a21d458e404d802228a200dc051002313cc0088655002e132c026801b0d2601ec1778b7b09b623dc02b85108037013400b84cb0036238c3e088cb00d61814b08807f09b657da03fc49b1ce101ae47191f910ca00fc42b405d807e305a026c0f30099015e167872f09e603f4432886723e604b48ff87490e8e0d4439d86d50da21784355888e809f00fc5df401b8036022403f401b803655fcafb401b945e01343028ae5009a004400b957f0996006c473805710e21e34523929b1466243c51a401b85d62a445224011807e0044027815300ba013c0088b110832585400d405d807e00445954051807e2caa027ca29002301745bb807f00a201ac02e804f074a1bd40088419284602e4177872f0d2613cc07e85130d0e31cc3ea88a510ca026431391f92b6e11a440587dd037e2dec5b38b69059e0bc453640898d262dec10c8b7080d701ec02ec05100ba345c13195f700a1017601f8c11011201460288a952bb200fc147405180a2181457595d90305014601f8b052bb200fc4698af0809f13cc07e80db009e0144349805d16f61cb426d82cf000a144c43391ff0e761cf4355869f011e0bbc47b8687114a16cc2bf85e100d6209c4f684c6811f1a4c01f8d7713da362a03dc03f16f9014606d88e30f82232c8fc8865013a20c4279803f00a2345c7658e550d96239c72e849b02490146418803f17c1013e517845f009a060c08d404d949200fe01f804f009a003416b8025002604dc5018018809b02d401f804f009a006428386430442005c012801314062adc1628b91002e132ca9b88710f1a58945bf8017099654dc438878d003207ac3588b30809b009401f804f002e132c02686432956025c05a8b1309da3e6c8fc81ca809b005c265804f0d26013403d804f05be014203dc04f0d262aa45288901154101460288c5103d2312a028c2df122e0312026c04f00f62a743488c4905d6023c6cd403f80f61cc4285809b060203a4006946905ae0704012801300a204dc07f85072052025401f804c812b1dd407c80951fea04a2028c2d700a2087c9e294b902a103a60278b8f004a005c07480b5009e2adc26584ed013605cc289886723fe1964165960b0bee04bc438878d10d6) (ReplayFast.packedGroup 6 0x51e32781468443088446e85bb09c9088e23d83812739088646e822106e60d948344221a0ba0db48cb41939d5a4ea4271406980d21dfa0b8c0eb0c5604a20a3c77122e504be0a38b0f023204ba0a3c193145a05c40a34193824204ba0a3c14716a22d5404f8f2d16c105c627e8b54828f048c097410d821602bc767808e81db069413e81708137026c42280c4816b391c07683fb0169007e16a88a2801b042c10c8289051a003409880a702d500361468219022a0be40068887004a003c0a78147043e239427c814b032647e4086809713b24fec15482bd28c21472006c28d022a0be400680a7043e04040a39417003e064c0a5400d822a003411282210fa605bc4a38193044508960c58289030d088e0a8828902f50866096820304310886036828902d1086604782890215085e3b7867c82db0be40b7938d04de089ca64816d0269081e2b185690d09080e00c810283f707ec0d742018c0a03aa0fdc745015e266408d41ef81a207ae48080ea83b747ac09440b186e6076a006c00d016107a600683f483cb00344cf41df801a1c820edc00d08450026006800883ab00349e741d1801a38d20e5c00d0aad00ce0068032838f00346c341bf801a28620d9c00d1d1906be0068c088357003472c41a9801a10820d3c00d1ac906960068dec833f00346f7419d801a37c20cdc00d17f506660068e1683230034591418f801a31520c5c00d189906260068c5e830f00346474185801a38820c1c00d1c1105fe0068e1e82f700346964179801a36aa0b9c00d1b3d05c60068dc082d700346e14169801a37120acc00d1a9d055e0068d4682ab00346a24153801a34fa0a8c00d1a99053e0068d14829b0034660414b801a329a0a3c00d184904de0068cd08267003466d4131801a346a097c00d16b504b60068bb6825300346054125801a249a08dc00d17b1043e0068bf0821700346034103801a2902080c00d1a3903fe0068cf881f7003468c40f7801a107a079c00d083503b60068e6681d700345f340e9801a382a06fc00d1a0d03460068b74819f00346b640c5801a361205ac00d1cad02be0068c04815b003474440a9801a36b204dc00d1cd102560068c90811b0034711407d801a324a036c00d1d1d00e60068d88800705bc00181eb0072024c153932a8073000c0f5801b026a089c461401b8c2642fa001c003054e477400d938d123d006e06891dc8007477403681eb03820be4001801b03de251401c8135011a504c399401b8bde184c000801a800707ac8ee816f03820be404a80a9000601f411288bf058648dc9a28a0e812b00547a49311064e051c9a2855f0361024e0e090bb245d02260068ba2810b00340ed405d801a2d0201fc00d00262eda01ec6d705d6024c075874a802700340908c09001f00340908b8d001e048408a800d05962fec591823d1745003e0068121171a0034009800f022a048401e814f16462d04170828712d6075201ec00d022a04845918be712022dd2009c00d0026048401e8dc31d023a4416382e309ee045464889cd00ba361c46d8209050e204468d94a30fa6353a01ec12100260034165955a802700340908c09001a0484602800d02422e34006800f007e048408a8e3517f62c8c0ea800d087e1ab426f84f90eba1cb45f3801317b20e5c47f891d1166210c1178ec30bde2d6c0f2875507ea2f244b18b7480270034170875d01be10b401e8b7516b6028c0dd801317460bf406786dd010900fe0068121181204540068121180a00340908c0b001a04849e7803f0112003c047800d22ce2fec5ec8be716462fc41488ec5174622cc8f98749296608a431286c716ea16bc0178094813300345e4409581ee00345a08e8b16b5022624d800e80bb00346e1805d0ed237ba01fc00d0242003c5c68bfb1812302c602811504162c8c5d1808916ea00fc5f34089801a0b8c16388d50eb2236a01fc4e10e5a13e407e83970452231446488cb10121e243e08088801f0034057800d013602540908099022a023c007800d250a0a246048ba30d4a00fa007c08f001e003414481cd18122c8c35282e10f8e30140128dfd1681003e14480ad001e003471a8c0916462e8c5ba872d0d9e03bc1ea40ad801a264c0068289181225ac5f8400f801a0bf44c98e35039a0b64006947f05120b240e68c0916ea1cb435287c703be06ecab58c0517b23aa44088813085a139c2f786d90fbe1fcc0ab821b0016003c0d3929d2a0201dc4bd8b408133048404a8115001a02649f48c0a813300349e78dc529a251d204ac00d015e003404d800d018a025404c8121022a00345ad8b23016a003435280ad17920b8421380db8e8a255a056c00d05c20a2410394cb174622b43c68cc70a322dd43e98b40812b02b40068095018b04846044095813202540068121180a2d6c6058115001a2c8c05a800d164613e471a872d07e610b42188be70e8a2f645e4839710b60d2c45981e723f22104405846913620fa42268625012e52ac5ba40b589f2328c3b588110e8a47e40438f9b012e0362057c121180d02b6006809b82422fea04cc00d02422e3204ac00d0242023c603800d27d22fea047c00d1719022627b844d0c6a028c1f8407f85c21f1a03dc2e1061a204440991f923fe49fc13c8e7080df0f0ca08406b801a34fc72d8d9e80cf00341cd4065801a02c470f8d9f0516)))) (q (q (ReplayFast.packedGroup 6 0xd2c01f40b381ee1e547684011802228fa04dc0c30182405204cc12d03c604a204ac20706890236047812d02524fa4085408187260202042c313062a0b0a040c221007f2f3c01f8bad0246026203ed40f048500fe01f8489013101ae5528228807f2f1c04c807d007e01aa03ec121013101ae08c8b18807f13e41658a3723fa027c5e1403d8cfe02ba010c11f007e0be4035803d004205bc0be821f01aa19c42188215055207249228547094501ae03e8041022a035410f82f9042a0aa40e4946114e601aa03ec643022a01ae08f812d03aa00348a34041823e00fa01ec431023e034c08a842d0646004c0bf8185031206640b98745129202343218602804310c408f80d305f2008491f87d3064619c4337801311e204ca010c03d00fa008201ec11f014e00fa010c115023e0be42168021042219bc32188f1026604c40a580fb01fe053c08081d504950086216811f03ee1b1c0108065007a004c893806b142d008615b94b903920aa417c824728c20104a1a86b5026a008203ec6710da500f6099813101f603fc0a684e103cd00862cd858d247e188433e401f8dfe3e9a00ec1cd0bf63ffa000c01d025200f4000801d003e045c08f822b05e602a40c8809b031a02240e28655011e42e413e8f6302564f4409f401f823e000400e80a9022e026c1158103007a007c3b380af0042063c0ce8d17034d008604d811f020600f4115811700020074054801f0ece02bc042809b023e040c01e822b022e000400e80a9003e1d9c057818d02c600840c5807d039609f4304402182c6063404e8d17282a09f40b4401f831a03b40c381a5018a02740b19414803b000404d822b007a1d7c3b1808f003a0344085801f015e06342d1913d285a4d34ac4894f033d00763af808f003e1d8c057818d0042007489e401f851603b2000c117013608ac08f803d003e1d7c3b18001015e020404a808f0216168c145913c812b06349a6808f129e042a040c103012a05ac0e381b3013a0a2ca66401d8b46042a000c09b023e040c01e801f0ec602bc3af82f1022e063411582d50382008404086470e9a00040af95c5086e02d48b0915d036617e40d540018c8e070416a85ef000200741ad860f0ad6159c07a80b512710206178813e80430b546ac93bf0abe008200fc12903e6070408b811f05e2040c16a8191217205f405c801f01ce00741228665263a18949ba809f01d5007e0be81c105e20b5400f815b010202ca05cc117023e040c0c880b9015d026e04d805d01be07ce0688129022e08040c840df822e037c0dcc129285e064206fc03d023e045c06f81b9038b02bc3b3810a8373045c08f81910206052609480b9817203aa04dc1af0136045c02e803d04b21d7c115811f020606440a4810f09be023c085808901d61ee442d4149807a096408f875f0456121411c409b835e071404d811703a200f43b180af05ee1d7c08f810305aa0644085805d01a21a940a4809d291e4bb4252800510b60c8409e88b302c218944f74149813a0bac167872d0f7647fc96d85ef029201dca9180ea829307c40f9814903710716115808e837306e40e28355020d026e08b803d0ebe08ac08f809a84730014118c089011e06444bb810a81370224047810b04fe040c0c8809b01a108ae08f8202807b054401e80088397062c13e9122807b054401e82a3025100f63a082d526ce06bc3968117017a006406f81910112023c08582cf2c7a034401e8157891e066a0a8c11f020502a60448703020600640a88219034606bc0ab86a502d205ccad180a882af1c0c0a881af043204a4096892b094a0b6a0a8c11701bf1c0c081801903220224094808f02a2072c403821d04fe259c765812d118e02743fd80d104c20bcc3538161059a42e409740938c4a287203dc067013e037c054813b02ad015602a93b680af015c5fa86ad1825015e02b812303bd015e0ef807b0232015a03dcdc915620b2c0ef812100f62a9a03ac4e116ca50a44e940438242239405780830e620c04a34873300ea0b5c937809300ee03ac08d81af09c217e41da883d1176274c021812c844b49fc07541d98112058c06841a3811e0b1c09641798fde02320aac179009605ea0a8c08902161b340944143817a054207cc303038203e4321814282130c0408486430382050e0a1821081370274a664053a93e3c7402995be80db06ac04d806c82a308941158154806700cc54640ab822e04b44f480f902a206bc00c808f0d8e02ac10c810b0d4a22a20a8c0ab0205008650f802081c73a4c7428df2819303240bd40ad82a217ec05640e18e3619b43b640c982d617ec5c74041843e0be415d93c5048e5184a1a80410d6a15c203cd1f90be1012e047825103b208c4096805d02760b343f087e50fbe09043ec87f51066203c3c58813021e012c126823880971a8435784dd00ba04ec092807901c6038422a823d0132016c20583b306f6068c1d880c90bea162402583990efd0946118812d00ba04ec16681d90fc21f7c3fa88130476093614c888a84831f843ec82410936042a120c05d052a126404c41d9846204b402e813b059a01e40ec829b0a32204c40b87f30f4a27dc4818099047a08fe24c810e847b1aa411bc4a1021508c60968231050e0172118c019011d08ae0818079023500e601c80cf05da023201cc2e305be00e2112c079025d) (q (ReplayFast.packedGroup 6 0x1ec0339087140e4ca409487630c8628341c34007885e04b42178425023610bc21881030046017410181a3011e0a1c003819100f205fa003c42f084a10c408180230066080c0478007035e02243a282dd12ae08da003c05d011e0a1c0a18077000e00e417a913f03e20ebc9ea9136800f093c047828701d60e5c0d183f302520b8c27d83071022205c3c691f310821e9413480d1007a3d8487481af11120fa4066874511c2255c2ff95ad071a52cc024869f08ce001a019c42f0862080c0118103084a00cc023804501fe012c0a5404782a6012c0c14045885e10c410184250046040c019815501220a1c8484033885e10c410180230206109402e8033025a03ac08d808f01a23b9c9648180806710c4217802300ba080c08183f3008a032c3d187a523f2205c096808f02fe146401982e302510116218842f004601741018103007b070404b89d9034604b4075808f0252027c14384fb032202c431280988047008c2e7818d086210bc08184250caa02440a19099007a19c433b909d213615dc2a5817d11060e2c1c282772026424c84a885d211500f60118431084a0244217810302864282011c42f000210c42178203004500e630e86711f89008e011842f0862040c04285cf036a128401e80452731008e01c842f0862021421283ad0b9e4bdc17d8e791b064c5c40281b5036e008c0bb811100e6030c02382270dba1d6c0f08216808f091402c4039885e10c408181a3010a173c21280b325ee0bec4668267000a4c5c0da9595022600e40b0817702ea130c27580a5061a20448f981290e921d1ca3a86250d8e01b402386dd038609142f640c38ce2451c2508218816710bc218808504ce128401e40b185fe49ba052c18301d205e40674085886210bc093406f840608c4085819b0d8602a2034c1b900b90196835812b20e50186071818f0d9637d2022c11702da04b405e8203011e02f408b803d01f2022201ec0a9021500ce0e089d901565532016c08f04160222014c061221e00a401e8385071640bc88591090af601242a7802d008a12742508d630f2609dc410888302d605f41d28655033a0004019403da5f200f2022d02f00c224dc887403d8052018424684a1093240bc886910f220e06dc0d080fb0e121c2c88c9117222a4e6c40e93c7007900a6030910f00524434080902e8053147c030910f0052442c09f902e80533ccc022910900520ee41df8921281a3a7c03081b1190a441488790cf21c6441c9a48253222a04dc9b5822304e90116030910f007e40ba014d02f21c60184887813f007e0404022910b2212443469790cf222a00a406e854d00ca269403783c106820cfc244848f08f64234888800b0a56445c9d3837f0af21c143449113215e06fc2f0806880cb018488784950936121474f8c85036203ec38281a880c340bc03280b3221601848868391026244248679107014a02c488a8249010902c61c8872508c202c41019513085a54aa058c7250c450296059910b00c244341c881312212433c8838065256234bc22e84592b4a4454042c235011d019606c8061a2321484059910b026a01942e885bf01620e3c884802d009202bc03080c30822101c00c90af010a05a4416882102d605bc2ac84510c464452042d11912423ccc2c285810b12445c88991050e9a08349e887730c9609ac2f4808480c302c488c80af0166442c09a80650ba217240c6838f221200b40248061014a1e4c3c89113033a208497180e1222e16140b483f902d6155488880012481019697c80b10166442c09a91190e4e02cc885848d0932438c88380f300ca047c002846b222e4eec0ef911481e7080c08f8774816302cc8858135071e442432a85cf016242bc0b9819522260f5c76a882f109e03cc1d491110ce644620cac0b3221604d42e7838f221202c4857802d00924b043339105222215541d4816b10521e6c00b8195220d05ce2c0858922264b0488240b18caa04d402480c307b202c40b991111096199c97191130b0205a2059c389016640bc0cf81a7221a053c0d291090ac64c1c24384930b9606ae005834483533ab488b419f871206940cf85da834b0e240d240d98a3e4432059c1ab215e069c886819f21c60e2481780d9029e030c1d29109254e4c1c86786550352063405983db222506ae2c7838906b9036604b910d205e053c061910902064fc401d80d8835319b488c41a7833e069c33c9118834f0e242ed81a5a4ee06b20cfc727223106763ba9118833341e48e28135236d063e36780e2810713f421f80ef016a1df4803405f843e0b5c15581c101064f7c17c805f03d9062e0948ed301d50626a278274830f0b4409741858936043a031c19102fe0b848fc806282ff08940c8406186c601820bec3630b5905ce1b181a882df0d8c18c416b86c64b920b4c36306a503ce1b180f2807f0dd401f405b80b600fa0b1c401007d057e1ff803e82b7105c01f414f86e600fa0a6c371007d04fe1b7803e826b0db401f413386d600fa098c369007d04ae1b2803e82030ddc01f404785f6011a007c305001d03de24787ce81830e3c06040e18e9a0382058c02d0161004e182801281eb0bbc46d40ed87de12bc1f540e7902647fc7628483021d037e26f810e81ab06bc069c0d103d60642062d3212535030624a92b08173244c01f409ba146026c80c9088816b) (ReplayFast.packedGroup 6 0x23c00e812f000e0644031863d00b9001e0038003025206bc000812d020603ac03580d105f2007409781e509f600640d1808f11aa017414394f101321b1c312923f00a249ba003c003025200040d7812d05c6040c00c810b04320234a8680410335000e01a801b0012001c00b808902060064047801d025e000409681af00061d1406882df03f6255c9e0810a8037000400b808904ce025c283812d043227a4371851b04ea034404981ae8013000400b808904ce025c0818019011e04b40d780ab01a20b7c4b5810f063e008472187a700ee006c0578009009e00c43128055018a125c09f93ed2301006e00b8089000204b408182df000e099c04b8019011e007409793c11566006c08589f512ae03ac31288488043040c075849902c5001e08180070012000400b80890f421dd2003c001025a040c00c808f00ba005c0448267003a04bc02593c101a2042c16f8021035e036c559800713ea19b49608d8302ba3212003c0170112040c00c808f000204b402580d105be017414381af12d6043c18f819b2782042c75485ef01b60c3c40b87a504ce025c297852b01d600e400384bf00ee031c072805a8043005c04493c10216000409681030032023c02e8287061e20543c388111082099c04b850705fa48740ff87570336189436380eb0172519c11f4017800204b40818019011e00840cd81fd0322005c068801d025e008c3aa80f88047000409681030032023c13d82dd004606bc4b581848047040c000804e8043005c068801d025e000409681030032023c247802101f2013a010c001025a040c00c808f0aea20448fc817e802f03ac000812d02060064047857510221f9c8fc80a102fe008400b805c80430004096810303f2093c00c81a312620764245401783f2093c0818001025a00640478575102247e40bf93990142205c3d2827b05ba00740978125031a005c05781af12d6043c010810b006e0aca010c01d025e000409682dd020600640478ea90d4a17bc24c819702c604e4a2280ca802f02842ba8817112e1e9440888410fce0b74314862f080e08148ef80cd01961984076816502ce152c013813f002e22bc3c9879b251a0a5c96e8196803b008c0478203003a022408a81910002008409481af025a4124408820903dd008600e80890046023c101803d01a2029c02e802113160112010c001025a008c047801d0112080c01e80d1022a064417080f703360b2432194bf001a0084a4d914122760f6c0754045800204b40858775263100f608a8191000204b40f581ae804700f401180af003a0224000812d008a0344443804b032200940268102809702ac1334045800204b416f80450206012c0c8804d94be03aa025c01d011200f4000812d05be011401180af05924f04133810b0432025c18589f9102a18943c38fc50d8e06bc352870e808b08b4000812d002606bc24784850216037c4ab403d807a08b4000812d00260114023c289091e042a022c001025a08b401e8013035e04a417182c90616204c8ff8ec500831214087403d807a04a40d78001025a412440991ff1d8a061201ec001025a040c09482e3004602bc00e80890592042c10c93e90612066c40987f3006a0bec075818b09f60344a78816d0d8e0174242813b021e1aa411d821b04e5008e01e8023021600040968115035e01fc0c8403d8046040c0008655009d00d60008126804700d40118102806b123c012c22d0081008e000812d0592008c07581db0caa007404480010062099c0d78625012e2252011c00124f100760d78001025a008c085801d03220b24b12881123f237ac0cd8001025a008c085828305ba121408780df12fd008e247801d0322066c07784f90936043c6f587bd24a6128421f846f016a03aa00ec01d022a040a00ec019011e0004096827b05ba25ac087849b000204b408586a5009900060a88001022e009400c808f017a008c0448035021601bc13f80af035e1a9400e4035806a045c0c880af00121d7c0a440358ece128401a805d00b6412a01ac0bd025e009400c84a1022e008c0d7872d011e0b34044819105ce074410e803501d610ac04f8fd302c61eec50091ff0eee074c1178184803b195400e812e804b009408b8190804b008c04480d105ca0064047821d01fa06bc3968001025e0cb43dd956701d5008e08f8023031a045c0d780250206002401e80d1041e01a201ec1170406023c0818025015e000409785fb03220744175809d037606f446287bb0fd2538c9998fa10252189409e819a804706bc08b8025000204bc02e811f0406023c086813b00461ab40c24025823e0004101808f007a042c02281290ec6011c1c38643141a00944a7805c808f040c0c88045025203ac04f8763016e430a022c12f02061d04022818b01a1011601e810b0406023c3528191285e04bc101808f00ba04ec011403d81d6047c08181af0e5a243c0c3812f05e2045c24784a103a206440cd80f102c602d404f803d01a202dc0dd82eb25da42dca278106807b064408f8103297e04a403482ef00b61e7201cc8ed03b900ce83b81312369001e35284f50072001c36380b503ce1c3c25388a6804700a481b942729da411c0d09168800f1284003842f000210c408184250406045c0a180910046427c24c81de8047109421784310206050c0488203000e008c1f994270052))) (q (ReplayFast.packedGroup 6 0x622005c0212c2d001e010803d0052006400a95f30c2a001c02c804b2752585c1dd4007807a006400a95f30c2a002c0208001005200c4012800700ae008c124402580624dac31195130102377c9a84007800e56cc01540198042010400080290062006401292f5281e26b433d82492676015c015c199005604fc0999072805741ac08091b0804b00c40408e9f06be166402480368033008402080292baa00aa000c021008200e4013802900320004012944f008a00ea012c02501010006000805a807700e402a80211d3e1c0c01bc275006701c40174025a562014a00cc025005200f401c802100660064b0b944f0cb900660148027003200e48ac91d1026a420a00cc03500720104013802900a60034ad993050076503c1248021003200143818aa31562026c3839159016a00dc02640618072008402c9617289e00ba01bd4ef17d900ce01280330e0600840209513272200e41ac862300520034a0789ad241a07d403e80bb006e017e8e191d3026a421201bc70300e100960198039004200dc012404f829e053483e402d805a471c83d8135237100fe0148052801f013c007803f020243da02dd6170019014e02f805300b604d483e405fa39246d409f907680bb2a7c016893f00b704cc029401b8036016c095814f207d016e81e81352291016601080410087010c945852b0355015602089a8805b00b483681012365014e8dd810120dd01462c58008809f40ac813814d205901367398e11051236d2000c0c10001012e9da80008093064c000404789c60002022c9a70001010ea10800080831254000403d8242000201cc49d000100de3b08000806b0464000403388520002018c49f000100be017803120ea053483d4031807e053c8e3402fa34e418c08091a2805b04cc09f90748057491c00640298a420002013c51f000100262ed80090ba500968b2904b020204d48b6961722b1007e2ed8009003d008ea07800c80431224000401f803a04142e9401d8bb6002491e400d801a007200cc1230001002600c85630b92002400f92770037006c8a5401d80664692004c01d0aca158c2af85c50b92171c2a4818d003e49dc28f8433074a00940048023004e11440109055230a04c48bf40218052493c0104029a24240c4098911c804f03cc0ef4021a332417c0248020804b007428f81030abe15942e485c508662a5c2b18561004a453c2b28563004e056401481d701ae424a013c5c70b8a009c05785650ac217ec352824902f5009e05681b2804b007428f81030abe15942e485c508662a5c00f92770ac2009412480c8804b00a40128233207604c489c4025a2ae04c482340238abe15848de8ec7026241fa010c02b280a156a00fc5c50a56171c2e48a76803b17142e493f88037410409891528033171400c852b003a158c2e28019015e172400d401da84202ba00dc5210019006600081210b92056c0af8a3a802f469483b803f2391004e00b8013029e05348294017a2f6414401f918880274134080917c801f43ec0a790f8801b0034095813520c90036837814f2339001e00391b120e604c48d04009a10246fc09891ac800f001c8cd813520c1001e0a780648007018450840018026001c001801d025e0024021800101aa04b2004c01300120004096800703220b84075801d025e04a400b800f05420c8c006801e802f0004001801d025e004c16b8009000e06bc09680af002e05c400c814514de034a00cc05f028d004e000812d0006023c0128047002602bc00080030012023c012829d025203ac09681af059621ca009c08f000600040968013008e0004096800300260064068800703220b8407581af05964b2a00cc009000e0644000812d035e0b2c44380f502510026000812d0006007409780890012006c3b787750032023c00980210a060424068401980120004001801b0eea04b404480eb000e064400c810b050600740978517028a3db402980d1119e07a40db80a30cf2431200dc01b01a200860758001025a06bc1658089000e064400482e102160a0c965401b800204b400181af000e06440048019021600740978517011e004c00d830109721fc40578645002e14cc6e887450ed5006e000812d035e02240758007032213f4004801b02150066000812d035e02240758007032213f4004810b0032006e49581288033006402e800902160004096800703220b8400181af003a04bc00d80d1023a010c06d808e80370004096800703220b840d782cb001202240858283061220448fc898f021e03ac0519007090a066a00cc05d01120004096800902160a0c003819101d606bc165801d025e02bc3ba801710e6168c09490f322da03bc30c92eb033605042ea401781d6000c0d7801d025e00040968077010e01d408d4009811200240ab400f8c0a0342004c017025200040968003035e0b2c0758007032213f400e812f08ca22ac36b80ef0116003c46388c9119603443fd87890f82145c803805d012e0a0443981cf015e0584109802f094218940044017800204b400181af059603ac0038191003a04bc247819b001e03bc02180d10146097c02e81452a7e2a04041810e801303ac08d8397016a07a41f34007822a000e0008003020606bc0948019011e04b40038089005a02a42ba819b01ce042a003c003025206bc000812d020603ac03580d10032) (q (ReplayFast.packedGroup 3 0xfa001c027005200e40008031008200840018005000e017a002c027005e010c0164003804200e40208005008600040108041007200a401e80270006001400b8e9f04ea00c4021800f0026002c0048709009e46a2005c2570086004a004cabb02b637ca002c003004200f40028027005200e402e4003804e00f401480350072000401880410042007c00380090022000c0ad800d2b66575498280be801300740288046800f163c00440018072009c01e8007000200c40148021147e002c57680b522b1001e0058041000e02f401a80290d82006c9828094801700c401080590052002c00a80490df600ca00ac0211d3e) (ReplayFast.packedGroup 0 0x2700061b1c0308039004e00040188003003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38601 : (runProg 6 (evenMask 217) (s38601,get4 s38601 0) p38601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h64 h76 h78 h80 h88 h103 h108 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,Z6692,(R u1 Z3 1)⟩,⟨(R Z1169 u24 24),(R Z4636 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2037,(R (R (R Z5181 u14 14) u78 78) u126 126),Z2037,Z2037⟩,⟨Z2752,(R Z5715 u126 126),Z2752,Z2752⟩⟩,⟨⟨Z283,Z3795,(R (R Z6877 u64 64) u68 68),Z283⟩,⟨Z1418,Z4802,Z1418,Z1418⟩,⟨(R u108 Z2270 108),(R Z5296 u126 126),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z2890 u88 88),(R Z5855 u126 126),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4140 u14 14) u78 78),(R (R Z7387 u64 64) u75 75),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z4898,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z5389,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3051,(R Z6216 u74 74),Z3051,Z3051⟩⟩,⟨⟨Z982,Z4314,(R Z7697 u92 92),Z982⟩,⟨(R u108 Z1846 108),(R (R Z5116 u14 14) u78 78),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2587 49),Z5571,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3326,(R (R Z6482 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R (R Z6756 u68 68) u74 74),(R u65 Z30 65)⟩,⟨(R u93 Z1286 93),Z4708,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2055,Z5198,Z2055,Z2055⟩,⟨(R Z2785 u126 126),(R Z5745 u126 126),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z310,Z3852,(R (R (R Z6981 u24 24) u64 64) u88 88),Z310⟩,⟨(R u29 Z1477 29),(R Z4830 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5316,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2956,(R (R Z5964 u68 68) u74 74),Z2956,Z2956⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4166 u14 14) u78 78),Z7534,(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5067 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5416,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3089,(R Z6276 u75 75),Z3089,Z3089⟩⟩,⟨⟨Z1009,Z4386,Z7745,Z1009⟩,⟨(R u109 Z1906 109),(R (R Z5132 u14 14) u78 78),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2645,Z5604,Z2645,Z2645⟩,⟨Z3382,(R Z6526 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R (R (R Z6821 u24 24) u68 68) u88 88),Z88⟩,⟨Z1351,(R (R Z4763 u14 14) u78 78),Z1351,Z1351⟩,⟨(R u45 Z2096 45),Z5231,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2820,Z5779,Z2820,Z2820⟩⟩,⟨⟨Z357,Z3880,(R (R Z7116 u24 24) u88 88),Z357⟩,⟨(R u93 Z1498 93),Z4850,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z5347,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2995 u126 126),(R (R Z6028 u64 64) u68 68),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z907,(R (R Z4187 u14 14) u78 78),(R (R (R Z7639 u24 24) u88 88) u92 92),Z907⟩,⟨Z1760,(R (R Z5083 u14 14) u78 78),Z1760,Z1760⟩,⟨(R u113 Z2517 113),Z5461,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3211,(R (R Z6404 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u93 Z1070 93),Z4496,Z7792,(R u93 Z1070 93)⟩,⟨Z1962,(R (R Z5148 u14 14) u78 78),Z1962,Z1962⟩,⟨Z2665,Z5644,Z2665,Z2665⟩,⟨Z3465,(R Z6566 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z164,Z3741,(R Z6845 u68 68),Z164⟩,⟨Z1382,Z4781,Z1382,Z1382⟩,⟨(R u108 Z2176 108),Z5267,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z5823 u103 103),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z469,Z4016,(R (R Z7291 u64 64) u74 74),Z469⟩,⟨(R u29 Z1556 29),(R Z4874 u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),(R Z5371 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3031,(R Z6100 u64 64),Z3031,Z3031⟩⟩,⟨⟨Z936,Z4252,(R (R Z7664 u24 24) u88 88),Z936⟩,⟨(R Z1817 u103 103),(R (R (R Z5100 u14 14) u78 78) u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),(R Z5524 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3298,(R (R (R Z6449 u24 24) u88 88) u92 92),Z3298,Z3298⟩⟩,⟨⟨Z1128,Z4573,Z1128,Z1128⟩,⟨Z1993,(R (R Z5164 u14 14) u78 78),Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R Z5683 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3530,Z6614,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z6702,(R u1 Z18 1)⟩,⟨(R Z1173 u24 24),Z4652,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2041,(R (R (R Z5185 u14 14) u78 78) u126 126),Z2041,Z2041⟩,⟨Z2760,Z5720,Z2760,Z2760⟩⟩,⟨⟨Z292,Z3813,(R Z6890 u92 92),Z292⟩,⟨Z1426,(R Z4811 u126 126),Z1426,Z1426⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5301 u126 126),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u49 Z2895 49),Z5863,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4146 u14 14) u78 78),(R (R Z7502 u24 24) u88 88),(R Z746 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4902,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2433 u103 103),(R Z5393 u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3061,(R (R Z6232 u64 64) u74 74),Z3061,Z3061⟩⟩,⟨⟨Z986,Z4334,(R Z7706 u92 92),Z986⟩,⟨(R u108 Z1852 108),(R (R Z5120 u14 14) u78 78),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2591 49),Z5580,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3335,(R (R (R Z6490 u24 24) u64 64) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R (R Z6770 u68 68) u75 75),(R u1 Z37 1)⟩,⟨(R u93 Z1299 93),(R (R Z4751 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,Z5205,Z2070,Z2070⟩,⟨Z2791,(R Z5750 u126 126),Z2791,Z2791⟩⟩,⟨⟨Z332,Z3860,(R Z7030 u64 64),Z332⟩,⟨(R u93 Z1486 93),(R Z4836 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z5326,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2962,(R (R (R Z5982 u24 24) u68 68) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4170 u14 14) u78 78),(R (R Z7575 u24 24) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R (R (R Z5071 u14 14) u78 78) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z5434,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3100 u92 92),(R Z6286 u75 75),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z1015 u24 24),Z4424,(R Z7758 u64 64),(R Z1015 u24 24)⟩,⟨Z1936,(R (R (R Z5136 u14 14) u78 78) u126 126),Z1936,Z1936⟩,⟨Z2649,Z5614,Z2649,Z2649⟩,⟨Z3399,Z6534,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R (R (R Z6827 u24 24) u68 68) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z4767 u14 14) u78 78),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2121 109),Z5236,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2834 u103 103),(R Z5792 u103 103),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z376 u24 24),Z3884,Z7137,(R Z376 u24 24)⟩,⟨(R u29 Z1502 29),Z4858,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z5352,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3000,Z6050,Z3000,Z3000⟩⟩,⟨⟨Z922,Z4204,(R (R Z7643 u24 24) u88 88),Z922⟩,⟨Z1765,(R (R Z5087 u14 14) u78 78),Z1765,Z1765⟩,⟨Z2522,Z5489,Z2522,Z2522⟩,⟨(R Z3235 u64 64),Z6414,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4516,(R Z7807 u64 64),(R u93 Z1083 93)⟩,⟨Z1969,(R (R Z5152 u14 14) u78 78),Z1969,Z1969⟩,⟨Z2670,(R Z5650 u126 126),Z2670,Z2670⟩,⟨Z3493,Z6578,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3760,(R Z6850 u68 68),(R u1 Z195 1)⟩,⟨Z1386,Z4788,Z1386,Z1386⟩,⟨Z2205,Z5276,Z2205,Z2205⟩,⟨Z2868,(R Z5829 u103 103),Z2868,Z2868⟩⟩,⟨⟨(R Z483 u12 12),Z4040,(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),(R Z483 u12 12)⟩,⟨(R u29 Z1566 29),(R Z4878 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2381 u78 78) u126 126),Z5376,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3037,(R (R Z6124 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨Z959,Z4274,(R (R Z7675 u24 24) u88 88),Z959⟩,⟨Z1822,(R (R Z5104 u14 14) u78 78),Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z5531,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3309,(R (R Z6454 u24 24) u88 88),Z3309,Z3309⟩⟩,⟨⟨Z1140,Z4588,Z1140,Z1140⟩,⟨Z1999,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1999,Z1999⟩,⟨(R u113 Z2720 113),Z5697,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3538,Z6622,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z6712 u64 64),(R u65 Z22 65)⟩,⟨(R Z1196 u88 88),Z4684,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2046,(R (R Z5189 u14 14) u78 78),Z2046,Z2046⟩,⟨Z2772,(R Z5731 u103 103),Z2772,Z2772⟩⟩,⟨⟨(R Z297 u78 78),Z3823,(R (R (R Z6971 u24 24) u88 88) u92 92),(R Z297 u78 78)⟩,⟨(R Z1437 u12 12),Z4817,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u108 Z2279 108),(R Z5305 u126 126),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u113 Z2933 113),(R Z5868 u126 126),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4152 u14 14) u78 78),(R (R Z7507 u24 24) u88 88),(R u80 Z759 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5059 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5401 u126 126),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R (R Z6246 u24 24) u75 75) u88 88),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z992,Z4350,(R (R Z7731 u64 64) u92 92),Z992⟩,⟨(R u108 Z1861 108),(R (R Z5124 u14 14) u78 78),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2605 113),(R Z5586 u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3351,(R Z6502 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z6801 u68 68),(R u1 Z42 1)⟩,⟨Z1321,(R (R Z4755 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2075,Z5217,Z2075,Z2075⟩,⟨Z2801,Z5758,Z2801,Z2801⟩⟩,⟨⟨Z347,Z3868,(R (R Z7095 u24 24) u88 88),Z347⟩,⟨(R u93 Z1490 93),(R Z4841 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2304 45),Z5335,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2970,(R Z5992 u68 68),Z2970,Z2970⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4176 u14 14) u78 78),Z7609,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R (R Z5075 u14 14) u78 78),Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z5443,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6352,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4444,Z7773,(R (R Z1038 u68 68) u88 88)⟩,⟨Z1946,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1946,Z1946⟩,⟨Z2653,(R Z5629 u103 103),Z2653,Z2653⟩,⟨Z3424,Z6546,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R (R Z6831 u68 68) u92 92),(R u1 Z104 1)⟩,⟨Z1362,Z4771,Z1362,Z1362⟩,⟨Z2136,(R Z5245 u126 126),Z2136,Z2136⟩,⟨(R Z2838 u103 103),(R Z5800 u126 126),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z3979 u14 14) u78 78),(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),(R u80 Z381 80)⟩,⟨(R u29 Z1509 29),Z4863,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z5358,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3011,Z6062,Z3011,Z3011⟩⟩,⟨⟨Z926,Z4220,(R (R (R Z7651 u24 24) u64 64) u88 88),Z926⟩,⟨Z1787,(R (R Z5091 u14 14) u78 78),Z1787,Z1787⟩,⟨(R u49 Z2526 49),Z5502,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3255,Z6428,Z3255,Z3255⟩⟩,⟨⟨Z1102,Z4536,(R Z7816 u64 64),Z1102⟩,⟨Z1974,(R (R Z5156 u14 14) u78 78),Z1974,Z1974⟩,⟨Z2674,Z5658,Z2674,Z2674⟩,⟨Z3500,Z6592,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3764,(R Z6857 u68 68),(R u65 Z232 65)⟩,⟨(R Z1408 u92 92),Z4794,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2212 u44 44),(R Z5286 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2874,(R (R Z5835 u103 103) u126 126),Z2874,Z2874⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4126 u14 14) u78 78),(R (R (R Z7341 u24 24) u75 75) u88 88),(R Z533 u12 12)⟩,⟨(R u93 Z1580 93),(R Z4882 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),(R Z5380 u126 126),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3043,Z6156,Z3043,Z3043⟩⟩,⟨⟨Z968,Z4288,(R (R (R Z7681 u24 24) u64 64) u88 88),Z968⟩,⟨Z1830,(R (R Z5108 u14 14) u78 78),Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z5546,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3314 u126 126),(R (R Z6462 u24 24) u88 88),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z1144 u88 88),Z4604,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2003,(R (R Z5173 u14 14) u78 78),Z2003,Z2003⟩,⟨Z2736,Z5701,Z2736,Z2736⟩,⟨Z3563,Z6660,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R (R Z6737 u68 68) u92 92),(R u65 Z26 65)⟩,⟨Z1200,Z4697,Z1200,Z1200⟩,⟨Z2050,Z5193,Z2050,Z2050⟩,⟨(R Z2781 u126 126),Z5739,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z302,Z3830,(R (R Z6976 u24 24) u88 88),Z302⟩,⟨(R u29 Z1473 29),Z4825,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5310 u126 126),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2946,(R (R Z5907 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4161 u14 14) u78 78),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5063 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5409,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u108 Z3081 108),(R Z6258 u75 75),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z999,Z4366,Z7736,Z999⟩,⟨(R u45 Z1880 45),(R (R Z5128 u14 14) u78 78),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2615 113),Z5598,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3357,(R Z6516 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R (R Z6817 u64 64) u68 68),(R u65 Z67 65)⟩,⟨Z1328,(R (R Z4759 u14 14) u78 78),Z1328,Z1328⟩,⟨(R Z2081 u103 103),Z5223,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2810,(R Z5765 u103 103),Z2810,Z2810⟩⟩,⟨⟨(R Z351 u103 103),Z3876,(R (R Z7110 u24 24) u88 88),(R Z351 u103 103)⟩,⟨(R u93 Z1494 93),Z4845,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z5341,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2988,(R Z6008 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z883,(R (R (R Z4182 u14 14) u78 78) u126 126),(R (R (R Z7634 u24 24) u88 88) u92 92),Z883⟩,⟨Z1751,(R (R Z5079 u14 14) u78 78),Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z5451,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3180 u64 64),Z6384,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1042,Z4466,Z7785,Z1042⟩,⟨Z1951,(R (R Z5144 u14 14) u78 78),Z1951,Z1951⟩,⟨Z2661,Z5635,Z2661,Z2661⟩,⟨Z3460,Z6556,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3733,(R Z6839 u68 68),(R (R Z139 u68 68) u75 75)⟩,⟨Z1374,(R Z4776 u103 103),Z1374,Z1374⟩,⟨(R u108 Z2164 108),(R Z5256 u126 126),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2843,Z5808,Z2843,Z2843⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3990,(R Z7257 u74 74),(R (R Z402 u68 68) u88 88)⟩,⟨(R (R Z1552 u78 78) u126 126),Z4867,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u45 Z2331 45),Z5363,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,Z6080,Z3023,Z3023⟩⟩,⟨⟨Z931,Z4234,(R (R (R Z7659 u24 24) u64 64) u88 88),Z931⟩,⟨(R Z1812 u103 103),(R (R Z5096 u14 14) u78 78),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z5516,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3261,Z6442,Z3261,Z3261⟩⟩,⟨⟨(R Z1116 u24 24),Z4556,(R Z7847 u64 64),(R Z1116 u24 24)⟩,⟨Z1984,(R (R Z5160 u14 14) u78 78),Z1984,Z1984⟩,⟨Z2678,Z5669,Z2678,Z2678⟩,⟨Z3510,(R Z6600 u64 64),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z263,Z3773,(R Z6871 u68 68),Z263⟩,⟨(R Z1412 u75 75),Z4798,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 Z2220 108),(R (R Z5290 u103 103) u126 126),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2883,(R Z5845 u126 126),Z2883,Z2883⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4134 u14 14) u78 78),(R Z7356 u75 75),(R Z537 u12 12)⟩,⟨(R u93 Z1590 93),Z4890,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z5385,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3047,(R (R Z6192 u74 74) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z972,(R Z4306 u126 126),(R Z7688 u92 92),Z972⟩,⟨(R Z1839 u44 44),(R (R Z5112 u14 14) u78 78),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2577 49),(R Z5561 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3318,(R (R Z6474 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z1148,(R Z4624 u103 103),Z1148,Z1148⟩,⟨Z2033,(R (R Z5177 u14 14) u78 78),Z2033,Z2033⟩,⟨Z2748,(R Z5707 u126 126),Z2748,Z2748⟩,⟨Z3574,(R Z6672 u64 64),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,Z6694,(R u1 Z8 1)⟩,⟨(R Z1170 u24 24),(R Z4640 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2038,(R (R Z5182 u14 14) u78 78),Z2038,Z2038⟩,⟨Z2754,Z5716,Z2754,Z2754⟩⟩,⟨⟨Z285,Z3799,(R (R Z6882 u64 64) u68 68),Z285⟩,⟨Z1420,Z4804,Z1420,Z1420⟩,⟨(R u108 Z2271 108),Z5297,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z2891 u88 88),Z5856,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4142 u14 14) u78 78),(R (R Z7396 u64 64) u75 75),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),(R Z4899 u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),(R Z5390 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,(R Z6220 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z983,Z4316,(R Z7699 u92 92),Z983⟩,⟨Z1847,(R (R Z5117 u14 14) u78 78),Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z5577,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3328,(R (R Z6484 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R (R Z6766 u68 68) u75 75),(R u65 Z34 65)⟩,⟨(R u93 Z1287 93),Z4709,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2056,(R Z5200 u103 103),Z2056,Z2056⟩,⟨(R Z2786 u126 126),Z5746,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z320,Z3854,(R Z6984 u92 92),Z320⟩,⟨(R u29 Z1483 29),Z4831,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 Z2289 108),Z5317,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2958,(R (R Z5968 u68 68) u75 75),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4167 u14 14) u78 78),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5068 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2481 80),Z5419,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u108 Z3090 108),(R Z6278 u75 75),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4392 u103 103),Z7746,(R Z1010 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z5133 u14 14) u78 78),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2646,Z5605,Z2646,Z2646⟩,⟨Z3392,(R Z6528 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R (R (R Z6823 u24 24) u68 68) u88 88),(R u1 Z89 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z4764 u14 14) u78 78),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2110 109),Z5232,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2822,Z5782,Z2822,Z2822⟩⟩,⟨⟨Z360,Z3881,(R (R (R Z7117 u24 24) u64 64) u88 88),Z360⟩,⟨(R u93 Z1499 93),(R Z4851 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z5348,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2997 u126 126),Z6030,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z908,(R (R Z4188 u14 14) u78 78),(R (R (R Z7640 u24 24) u88 88) u92 92),Z908⟩,⟨Z1761,(R (R Z5084 u14 14) u78 78),Z1761,Z1761⟩,⟨(R u113 Z2518 113),(R Z5471 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3232 u64 64),(R Z6406 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4504,(R Z7796 u64 64),(R u93 Z1076 93)⟩,⟨Z1963,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1963,Z1963⟩,⟨Z2666,(R Z5645 u126 126),Z2666,Z2666⟩,⟨Z3488,(R Z6568 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3756,(R Z6846 u68 68),(R Z165 u12 12)⟩,⟨Z1383,(R Z4782 u126 126),Z1383,Z1383⟩,⟨(R Z2187 u74 74),(R Z5269 u103 103),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z5824 u103 103),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z479,(R Z4020 u103 103),(R (R (R Z7308 u24 24) u75 75) u88 88),Z479⟩,⟨(R u29 Z1557 29),Z4875,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2356 109),Z5373,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3032,Z6114,Z3032,Z3032⟩⟩,⟨⟨Z941,Z4254,(R (R Z7665 u24 24) u88 88),Z941⟩,⟨Z1818,(R (R Z5101 u14 14) u78 78),Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z5526,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3299,(R (R (R Z6450 u24 24) u88 88) u92 92),Z3299,Z3299⟩⟩,⟨⟨Z1131,Z4576,Z1131,Z1131⟩,⟨Z1995,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1995,Z1995⟩,⟨(R u113 Z2708 113),(R (R Z5685 u103 103) u126 126),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3531,Z6616,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z6704,(R u65 Z19 65)⟩,⟨Z1186,Z4664,Z1186,Z1186⟩,⟨Z2043,(R (R Z5186 u14 14) u78 78),Z2043,Z2043⟩,⟨Z2763,(R Z5727 u103 103),Z2763,Z2763⟩⟩,⟨⟨(R Z294 u78 78),Z3818,(R (R (R Z6905 u24 24) u74 74) u88 88),(R Z294 u78 78)⟩,⟨Z1428,Z4813,Z1428,Z1428⟩,⟨(R u108 Z2276 108),Z5302,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u113 Z2921 113),(R Z5864 u126 126),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4147 u14 14) u78 78),(R (R Z7503 u24 24) u88 88),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4903 u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,(R Z5394 u103 103),Z2435,Z2435⟩,⟨Z3067,(R Z6238 u75 75),Z3067,Z3067⟩⟩,⟨⟨Z988,Z4336,(R Z7709 u92 92),Z988⟩,⟨(R u108 Z1855 108),(R (R Z5121 u14 14) u78 78),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2602 113),Z5583,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3337,(R (R (R Z6492 u24 24) u64 64) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R (R Z6771 u68 68) u75 75),(R u1 Z38 1)⟩,⟨Z1304,(R (R Z4752 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2071,(R Z5206 u126 126),Z2071,Z2071⟩,⟨Z2795,(R Z5752 u126 126),Z2795,Z2795⟩⟩,⟨⟨Z334,Z3861,(R (R (R Z7041 u24 24) u74 74) u88 88),Z334⟩,⟨(R u93 Z1487 93),Z4838,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2300 45),Z5327,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2964,(R (R (R Z5984 u24 24) u68 68) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4171 u14 14) u78 78),(R (R Z7576 u24 24) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R Z5072 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u113 Z2506 113),(R Z5435 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3105,(R Z6288 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z1019,Z4426,Z7760,Z1019⟩,⟨Z1937,(R (R Z5137 u14 14) u78 78),Z1937,Z1937⟩,⟨Z2650,Z5620,Z2650,Z2650⟩,⟨Z3413,Z6536,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),(R u1 Z101 1)⟩,⟨(R Z1358 u74 74),Z4768,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2122 109),(R Z5239 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,(R Z5795 u103 103),Z2835,Z2835⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3885,(R Z7151 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1504 29),Z4859,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z5353,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3005,(R (R Z6054 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z923,Z4208,(R (R Z7644 u24 24) u88 88),Z923⟩,⟨Z1770,(R (R Z5088 u14 14) u78 78),Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z5499,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3237,Z6416,Z3237,Z3237⟩⟩,⟨⟨Z1091,Z4520,(R Z7811 u64 64),Z1091⟩,⟨Z1971,(R (R Z5153 u14 14) u78 78),Z1971,Z1971⟩,⟨Z2671,(R Z5652 u126 126),Z2671,Z2671⟩,⟨Z3495,Z6580,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3761,(R Z6853 u68 68),(R u1 Z207 1)⟩,⟨Z1401,Z4789,Z1401,Z1401⟩,⟨Z2209,(R Z5277 u103 103),Z2209,Z2209⟩,⟨Z2869,(R Z5831 u103 103),Z2869,Z2869⟩⟩,⟨⟨Z525,(R (R Z4122 u14 14) u78 78),(R (R (R Z7334 u24 24) u75 75) u88 88),Z525⟩,⟨(R u29 Z1567 29),(R Z4879 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z5377,Z2382,Z2382⟩,⟨Z3038,Z6136,Z3038,Z3038⟩⟩,⟨⟨Z960,Z4277,(R (R Z7676 u24 24) u88 88),Z960⟩,⟨Z1824,(R (R Z5105 u14 14) u78 78),Z1824,Z1824⟩,⟨(R u113 Z2555 113),(R Z5534 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3310,(R (R Z6456 u24 24) u88 88),Z3310,Z3310⟩⟩,⟨⟨Z1141,(R Z4590 u103 103),Z1141,Z1141⟩,⟨Z2000,(R (R (R Z5169 u14 14) u78 78) u103 103),Z2000,Z2000⟩,⟨(R u113 Z2726 113),Z5698,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3540,(R Z6626 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R (R (R Z6719 u24 24) u68 68) u88 88),(R u65 Z23 65)⟩,⟨(R Z1197 u88 88),Z4692,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2047,(R (R (R Z5190 u14 14) u78 78) u126 126),Z2047,Z2047⟩,⟨Z2773,Z5735,Z2773,Z2773⟩⟩,⟨⟨(R Z298 u78 78),Z3826,(R (R Z6972 u24 24) u88 88),(R Z298 u78 78)⟩,⟨(R u29 Z1468 29),(R Z4818 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2280 108),Z5306,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u113 Z2934 113),Z5870,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4156 u14 14) u78 78),(R (R Z7508 u24 24) u88 88),(R Z776 u75 75)⟩,⟨(R u80 Z1642 80),(R (R Z5060 u14 14) u78 78),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5402,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R (R Z6248 u24 24) u75 75) u88 88),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z993,Z4352,(R (R Z7732 u64 64) u92 92),Z993⟩,⟨(R Z1867 u68 68),(R (R (R Z5125 u14 14) u78 78) u126 126),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2612 113),Z5588,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3352,(R Z6504 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R (R Z6805 u64 64) u68 68),(R u1 Z43 1)⟩,⟨Z1322,(R (R Z4756 u14 14) u78 78),Z1322,Z1322⟩,⟨(R Z2077 u103 103),(R Z5220 u126 126),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2804,(R Z5762 u103 103),Z2804,Z2804⟩⟩,⟨⟨(R Z348 u103 103),Z3873,(R (R (R Z7107 u24 24) u88 88) u92 92),(R Z348 u103 103)⟩,⟨(R u93 Z1491 93),Z4842,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),Z5337,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2976,(R Z5996 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4177 u14 14) u78 78),(R Z7611 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R (R Z5076 u14 14) u78 78),Z1737,Z1737⟩,⟨(R u113 Z2510 113),(R Z5446 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6354 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4454,Z7774,(R (R Z1039 u68 68) u92 92)⟩,⟨Z1947,(R (R Z5141 u14 14) u78 78),Z1947,Z1947⟩,⟨Z2654,(R (R Z5630 u103 103) u126 126),Z2654,Z2654⟩,⟨Z3427,Z6548,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R (R Z6833 u68 68) u92 92),(R u65 Z126 65)⟩,⟨Z1368,Z4772,Z1368,Z1368⟩,⟨Z2145,Z5246,Z2145,Z2145⟩,⟨(R Z2839 u103 103),Z5801,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z383,(R (R Z3980 u14 14) u78 78),(R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88),Z383⟩,⟨(R u93 Z1527 93),Z4864,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),Z5360,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3012,Z6066,Z3012,Z3012⟩⟩,⟨⟨Z927,(R Z4224 u103 103),(R (R Z7652 u24 24) u88 88),Z927⟩,⟨Z1788,(R (R Z5093 u14 14) u78 78),Z1788,Z1788⟩,⟨(R u49 Z2527 49),Z5503,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3258,Z6432,Z3258,Z3258⟩⟩,⟨⟨Z1105,Z4540,(R Z7817 u64 64),Z1105⟩,⟨Z1975,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1975,Z1975⟩,⟨Z2675,Z5659,Z2675,Z2675⟩,⟨Z3503,Z6594,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3765,(R Z6860 u68 68),(R u65 Z233 65)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4795,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R Z2214 u44 44),(R Z5287 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2877,(R Z5836 u103 103),Z2877,Z2877⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4128 u14 14) u78 78),(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),(R Z534 u12 12)⟩,⟨(R u93 Z1581 93),(R Z4887 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z5381,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3044,(R Z6180 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z969,Z4296,(R (R (R Z7684 u24 24) u64 64) u88 88),Z969⟩,⟨Z1831,(R (R Z5109 u14 14) u78 78),Z1831,Z1831⟩,⟨Z2574,(R Z5551 u103 103),Z2574,Z2574⟩,⟨Z3315,(R (R Z6464 u24 24) u88 88),Z3315,Z3315⟩⟩,⟨⟨(R Z1145 u88 88),Z4608,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2030,(R (R Z5174 u14 14) u78 78),Z2030,Z2030⟩,⟨Z2743,Z5702,Z2743,Z2743⟩,⟨Z3564,Z6664,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R Z6740 u68 68),(R u65 Z27 65)⟩,⟨Z1254,Z4698,Z1254,Z1254⟩,⟨Z2051,Z5194,Z2051,Z2051⟩,⟨(R Z2782 u126 126),(R Z5741 u126 126),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z307,Z3831,(R (R Z6977 u24 24) u88 88),Z307⟩,⟨(R u29 Z1474 29),Z4826,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5311,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2950,Z5942,Z2950,Z2950⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4162 u14 14) u78 78),(R Z7516 u92 92),(R u80 Z811 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5064 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z5410 u126 126),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3083,(R Z6262 u75 75),Z3083,Z3083⟩⟩,⟨⟨Z1003,Z4372,Z7738,Z1003⟩,⟨(R u45 Z1886 45),(R (R Z5129 u14 14) u78 78),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2616 113),(R Z5600 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3359,(R Z6518 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),(R u65 Z68 65)⟩,⟨Z1329,(R (R (R Z4760 u14 14) u78 78) u103 103),Z1329,Z1329⟩,⟨Z2082,(R Z5227 u103 103),Z2082,Z2082⟩,⟨Z2815,(R (R Z5766 u103 103) u126 126),Z2815,Z2815⟩⟩,⟨⟨(R Z352 u103 103),Z3877,(R (R Z7112 u24 24) u88 88),(R Z352 u103 103)⟩,⟨(R u93 Z1495 93),Z4846,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z5342,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,(R Z6016 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z894,(R (R (R Z4183 u14 14) u78 78) u126 126),(R (R (R Z7635 u24 24) u88 88) u92 92),Z894⟩,⟨Z1755,(R (R (R Z5080 u14 14) u78 78) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z5453,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3181 u64 64),Z6392,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4476,(R Z7786 u64 64),(R u29 Z1044 29)⟩,⟨Z1954,(R (R Z5145 u14 14) u78 78),Z1954,Z1954⟩,⟨Z2662,(R Z5636 u126 126),Z2662,Z2662⟩,⟨Z3462,Z6560,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z160,Z3735,(R Z6840 u68 68),Z160⟩,⟨Z1376,Z4777,Z1376,Z1376⟩,⟨(R u108 Z2165 108),(R Z5260 u103 103),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2846,(R Z5809 u126 126),Z2846,Z2846⟩⟩,⟨⟨Z406,Z3998,(R Z7259 u74 74),Z406⟩,⟨Z1553,(R Z4868 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z5368,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,Z6090,Z3026,Z3026⟩⟩,⟨⟨Z932,Z4236,(R (R Z7661 u24 24) u88 88),Z932⟩,⟨(R Z1813 u103 103),(R (R Z5097 u14 14) u78 78),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z5518,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3263,Z6444,Z3263,Z3263⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4560 u103 103),(R Z7852 u64 64),(R Z1117 u24 24)⟩,⟨Z1987,(R (R Z5161 u14 14) u78 78),Z1987,Z1987⟩,⟨Z2679,(R Z5670 u126 126),Z2679,Z2679⟩,⟨Z3512,Z6606,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z270,Z3774,(R Z6872 u68 68),Z270⟩,⟨Z1414,Z4799,Z1414,Z1414⟩,⟨(R u108 Z2223 108),(R Z5291 u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2887,Z5846,Z2887,Z2887⟩⟩,⟨⟨Z618,(R (R Z4136 u14 14) u78 78),(R Z7371 u75 75),Z618⟩,⟨(R u93 Z1591 93),Z4894,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2396 45),Z5386,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3048,(R Z6194 u74 74),Z3048,Z3048⟩⟩,⟨⟨Z979,(R Z4308 u126 126),(R Z7689 u92 92),Z979⟩,⟨(R Z1840 u44 44),(R (R (R Z5113 u14 14) u78 78) u126 126),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2578 49),(R Z5563 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3319,(R (R Z6476 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z1161,(R Z4628 u103 103),Z1161,Z1161⟩,⟨Z2034,(R (R Z5178 u14 14) u78 78),Z2034,Z2034⟩,⟨Z2749,(R Z5709 u103 103),Z2749,Z2749⟩,⟨Z3575,Z6680,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,Z6696,(R u1 Z9 1)⟩,⟨(R Z1171 u24 24),(R (R Z4644 u103 103) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2039,(R (R Z5183 u14 14) u78 78),Z2039,Z2039⟩,⟨Z2757,(R Z5717 u103 103),Z2757,Z2757⟩⟩,⟨⟨Z286,Z3800,(R (R Z6883 u64 64) u68 68),Z286⟩,⟨Z1422,(R Z4805 u103 103),Z1422,Z1422⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5298,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z2892 u88 88),Z5857,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z724,(R (R Z4144 u14 14) u78 78),(R (R Z7489 u24 24) u88 88),Z724⟩,⟨Z1606,Z4900,Z1606,Z1606⟩,⟨(R u109 Z2421 109),(R Z5391 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3054,(R Z6224 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z984,Z4318,(R Z7700 u92 92),Z984⟩,⟨(R u108 Z1849 108),(R (R Z5118 u14 14) u78 78),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2589 49),Z5578,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3331,(R (R Z6486 u24 24) u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),Z35⟩,⟨(R u93 Z1292 93),(R Z4716 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,Z5203,Z2068,Z2068⟩,⟨Z2787,(R Z5748 u126 126),Z2787,Z2787⟩⟩,⟨⟨Z321,Z3857,Z6995,Z321⟩,⟨(R u93 Z1484 93),Z4834,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z5320,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2959,(R Z5978 u68 68),Z2959,Z2959⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4168 u14 14) u78 78),(R (R Z7570 u24 24) u88 88),(R u80 Z823 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5069 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z5426,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u108 Z3092 108),(R Z6280 u75 75),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z1012 u24 24),Z4412,(R Z7747 u64 64),(R Z1012 u24 24)⟩,⟨Z1924,(R (R Z5134 u14 14) u78 78),Z1924,Z1924⟩,⟨Z2647,(R Z5606 u126 126),Z2647,Z2647⟩,⟨Z3395,(R (R Z6530 u64 64) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R (R (R Z6825 u24 24) u68 68) u88 88),(R u1 Z90 1)⟩,⟨(R Z1355 u92 92),(R (R Z4765 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2115 109),(R Z5233 u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,(R Z5789 u103 103),Z2828,Z2828⟩⟩,⟨⟨Z366,Z3882,(R Z7120 u92 92),Z366⟩,⟨Z1500,Z4852,Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R Z5350 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2998 u126 126),(R Z6038 u75 75),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z920,Z4194,(R (R (R Z7641 u24 24) u88 88) u92 92),Z920⟩,⟨Z1762,(R (R Z5085 u14 14) u78 78),Z1762,Z1762⟩,⟨(R u113 Z2519 113),Z5476,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3233 u64 64),(R Z6408 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4510,Z7805,(R u93 Z1077 93)⟩,⟨Z1965,(R (R Z5150 u14 14) u78 78),Z1965,Z1965⟩,⟨Z2667,Z5646,Z2667,Z2667⟩,⟨Z3489,Z6570,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3758,(R (R Z6847 u64 64) u68 68),(R Z166 u12 12)⟩,⟨Z1384,Z4783,Z1384,Z1384⟩,⟨Z2189,Z5271,Z2189,Z2189⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z5827 u103 103),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4028,(R (R (R Z7320 u24 24) u75 75) u88 88),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1564 29),(R Z4876 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),(R Z5374 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3034,Z6118,Z3034,Z3034⟩⟩,⟨⟨Z953,Z4256,(R (R (R Z7666 u24 24) u64 64) u88 88),Z953⟩,⟨Z1819,(R (R Z5102 u14 14) u78 78),Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z5527,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3300,(R (R (R Z6451 u24 24) u88 88) u92 92),Z3300,Z3300⟩⟩,⟨⟨Z1138,Z4580,Z1138,Z1138⟩,⟨Z1996,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R Z5686 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3533,Z6618,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R Z6706 u64 64),(R u65 Z20 65)⟩,⟨Z1193,(R Z4668 u126 126),Z1193,Z1193⟩,⟨Z2044,(R (R Z5187 u14 14) u78 78),Z2044,Z2044⟩,⟨Z2764,(R Z5728 u103 103),Z2764,Z2764⟩⟩,⟨⟨(R Z295 u78 78),Z3820,(R (R Z6947 u24 24) u88 88),(R Z295 u78 78)⟩,⟨Z1431,Z4814,Z1431,Z1431⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5303,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u113 Z2927 113),(R Z5866 u126 126),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4148 u14 14) u78 78),(R (R Z7504 u24 24) u88 88),(R Z748 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5057 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5396 u103 103),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6242 u75 75),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z989,(R Z4338 u103 103),(R (R Z7711 u64 64) u92 92),Z989⟩,⟨Z1856,(R (R Z5122 u14 14) u78 78),Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R Z5584 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3339,(R Z6496 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R (R Z6773 u68 68) u75 75),(R u1 Z39 1)⟩,⟨Z1307,(R (R Z4753 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2072,Z5207,Z2072,Z2072⟩,⟨Z2796,(R Z5753 u103 103),Z2796,Z2796⟩⟩,⟨⟨Z340,Z3864,(R (R (R Z7056 u24 24) u75 75) u88 88),Z340⟩,⟨(R u93 Z1488 93),Z4839,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2301 45),Z5330,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2965,(R (R Z5986 u68 68) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4172 u14 14) u78 78),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,(R (R Z5073 u14 14) u78 78),Z1734,Z1734⟩,⟨(R u113 Z2507 113),Z5438,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6292 u64 64) u75 75),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4432,(R Z7762 u64 64),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1940,(R (R Z5138 u14 14) u78 78),Z1940,Z1940⟩,⟨Z2651,(R Z5627 u103 103),Z2651,Z2651⟩,⟨Z3417,Z6538,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R (R Z6829 u68 68) u92 92),(R u1 Z102 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4769,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2128 109),Z5242,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2836 u103 103),Z5797,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3886,(R Z7166 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1505 29),(R Z4860 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z5356,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3006,(R (R Z6056 u24 24) u88 88),Z3006,Z3006⟩⟩,⟨⟨Z924,Z4212,(R (R Z7646 u24 24) u88 88),Z924⟩,⟨Z1782,(R (R Z5089 u14 14) u78 78),Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z5500,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3242,Z6420,Z3242,Z3242⟩⟩,⟨⟨Z1095,(R Z4524 u103 103),(R Z7814 u64 64),Z1095⟩,⟨Z1972,(R (R Z5154 u14 14) u78 78),Z1972,Z1972⟩,⟨Z2672,Z5653,Z2672,Z2672⟩,⟨Z3496,Z6584,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3762,(R Z6854 u68 68),(R u65 Z221 65)⟩,⟨Z1404,Z4790,Z1404,Z1404⟩,⟨(R Z2210 u44 44),(R Z5283 u126 126),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2871,(R Z5832 u103 103),Z2871,Z2871⟩⟩,⟨⟨Z528,(R (R Z4123 u14 14) u78 78),(R (R (R Z7335 u24 24) u75 75) u88 88),Z528⟩,⟨(R u29 Z1568 29),(R Z4880 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z5378,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3041,Z6140,Z3041,Z3041⟩⟩,⟨⟨Z962,Z4280,(R (R (R Z7677 u24 24) u64 64) u88 88),Z962⟩,⟨Z1825,(R (R Z5106 u14 14) u78 78),Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z5537,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3311 u126 126),(R (R Z6458 u24 24) u88 88),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨(R Z1142 u88 88),(R Z4592 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2001,(R (R (R (R Z5170 u14 14) u78 78) u103 103) u126 126),Z2001,Z2001⟩,⟨Z2731,Z5699,Z2731,Z2731⟩,⟨Z3542,(R Z6628 u64 64),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R (R Z6720 u68 68) u92 92),(R u65 Z24 65)⟩,⟨(R Z1198 u88 88),Z4694,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2048,(R (R Z5191 u14 14) u78 78),Z2048,Z2048⟩,⟨Z2776,(R Z5736 u126 126),Z2776,Z2776⟩⟩,⟨⟨(R Z299 u78 78),Z3827,(R (R Z6973 u24 24) u88 88),(R Z299 u78 78)⟩,⟨(R u29 Z1470 29),Z4822,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5307,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u113 Z2939 113),Z5879,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R Z4159 u14 14) u78 78) u103 103),(R (R Z7509 u24 24) u88 88),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u80 Z1648 80),(R (R Z5061 u14 14) u78 78),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5403,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3079,(R (R Z6252 u75 75) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z997,Z4356,Z7733,Z997⟩,⟨Z1871,(R (R Z5126 u14 14) u78 78),Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z5591,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3353,(R Z6510 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R (R (R Z6806 u24 24) u68 68) u88 88),(R u1 Z44 1)⟩,⟨Z1323,(R (R Z4757 u14 14) u78 78),Z1323,Z1323⟩,⟨(R Z2078 u103 103),Z5221,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2807,(R Z5763 u103 103),Z2807,Z2807⟩⟩,⟨⟨(R Z349 u103 103),Z3874,(R (R Z7108 u24 24) u88 88),(R Z349 u103 103)⟩,⟨(R u93 Z1492 93),Z4843,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),Z5339,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2982,(R Z6000 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4178 u14 14) u78 78),(R Z7622 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R (R Z5077 u14 14) u78 78),Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z5449,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6356 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4460,(R Z7775 u64 64),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1948,(R (R Z5142 u14 14) u78 78),Z1948,Z1948⟩,⟨Z2659,(R Z5631 u103 103),Z2659,Z2659⟩,⟨Z3428,Z6552,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R (R Z6834 u68 68) u92 92),(R u65 Z127 65)⟩,⟨Z1369,Z4773,Z1369,Z1369⟩,⟨Z2156,Z5253,Z2156,Z2156⟩,⟨Z2840,Z5803,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z388 80),Z3984,(R Z7248 u74 74),(R u80 Z388 80)⟩,⟨(R u93 Z1528 93),Z4865,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,(R Z5361 u126 126),Z2329,Z2329⟩,⟨Z3016,Z6070,Z3016,Z3016⟩⟩,⟨⟨Z929,Z4228,(R (R Z7654 u24 24) u88 88),Z929⟩,⟨Z1789,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2528 49),Z5505,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3259,Z6434,Z3259,Z3259⟩⟩,⟨⟨Z1112,Z4542,(R Z7841 u64 64),Z1112⟩,⟨Z1976,(R (R Z5158 u14 14) u78 78),Z1976,Z1976⟩,⟨Z2676,(R Z5661 u126 126),Z2676,Z2676⟩,⟨Z3505,Z6596,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z244,Z3767,(R Z6861 u68 68),Z244⟩,⟨(R (R Z1410 u75 75) u92 92),Z4796,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 Z2217 108),(R Z5288 u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2878,Z5843,Z2878,Z2878⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4130 u14 14) u78 78),(R (R (R Z7352 u64 64) u75 75) u92 92),(R Z535 u12 12)⟩,⟨(R u93 Z1582 93),Z4888,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),Z5383,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3045,(R (R (R Z6186 u24 24) u74 74) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z970,Z4298,(R (R (R Z7686 u24 24) u64 64) u88 88),Z970⟩,⟨Z1834,(R (R Z5110 u14 14) u78 78),Z1834,Z1834⟩,⟨Z2575,Z5555,Z2575,Z2575⟩,⟨(R Z3316 u126 126),(R (R Z6470 u24 24) u88 88),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z1146,(R Z4616 u126 126),Z1146,Z1146⟩,⟨Z2031,(R (R Z5175 u14 14) u78 78),Z2031,Z2031⟩,⟨Z2744,Z5704,Z2744,Z2744⟩,⟨Z3566,Z6666,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R (R Z6754 u68 68) u74 74),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),Z4700,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2053,Z5195,Z2053,Z2053⟩,⟨Z2783,Z5743,Z2783,Z2783⟩⟩,⟨⟨Z308,Z3842,(R (R Z6978 u24 24) u88 88),Z308⟩,⟨(R u29 Z1475 29),Z4827,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5312 u126 126),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2952,Z5946,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4164 u14 14) u78 78),Z7526,(R u80 Z812 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2478 108),Z5411,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u108 Z3084 108),(R Z6270 u75 75),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z1004,Z4381,(R Z7740 u64 64),Z1004⟩,⟨Z1894,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1894,Z1894⟩,⟨(R u113 Z2617 113),Z5601,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3373,(R Z6520 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R (R (R Z6819 u24 24) u68 68) u88 88),(R u65 Z71 65)⟩,⟨Z1330,(R (R Z4761 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2083,Z5228,Z2083,Z2083⟩,⟨Z2817,(R Z5767 u103 103),Z2817,Z2817⟩⟩,⟨⟨Z353,Z3878,(R (R Z7114 u24 24) u88 88),Z353⟩,⟨(R u93 Z1496 93),(R Z4847 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z5343,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2993 u126 126),(R Z6020 u68 68),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z905,(R (R (R Z4184 u14 14) u78 78) u126 126),(R (R (R Z7637 u24 24) u88 88) u92 92),Z905⟩,⟨Z1756,(R (R Z5081 u14 14) u78 78),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z5458,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3182 u64 64),(R Z6400 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4484 u103 103),Z7788,(R u29 Z1057 29)⟩,⟨Z1960,(R (R (R Z5146 u14 14) u78 78) u126 126),Z1960,Z1960⟩,⟨Z2663,Z5637,Z2663,Z2663⟩,⟨Z3463,Z6562,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3737,(R Z6842 u68 68),(R Z162 u12 12)⟩,⟨Z1380,Z4779,Z1380,Z1380⟩,⟨(R u108 Z2173 108),Z5262,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2852,Z5811,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),Z4008,(R Z7269 u74 74),(R u1 Z408 1)⟩,⟨(R u29 Z1554 29),Z4872,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z5369,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3029,Z6092,Z3029,Z3029⟩⟩,⟨⟨Z933,Z4244,(R (R Z7662 u24 24) u88 88),Z933⟩,⟨(R Z1814 u103 103),(R (R Z5098 u14 14) u78 78),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),Z5521,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3295,(R Z6446 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R Z1119 u24 24),Z4564,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1989,(R (R Z5162 u14 14) u78 78),Z1989,Z1989⟩,⟨Z2680,Z5671,Z2680,Z2680⟩,⟨Z3524,Z6608,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z276,Z3793,(R (R Z6873 u64 64) u68 68),Z276⟩,⟨Z1415,Z4800,Z1415,Z1415⟩,⟨(R Z2241 u75 75),Z5294,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z2888 u88 88),Z5853,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4137 u14 14) u78 78),(R Z7374 u75 75),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1592 93),Z4895,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2397 45),Z5387,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3049,(R Z6196 u74 74),Z3049,Z3049⟩⟩,⟨⟨Z980,Z4310,(R Z7691 u92 92),Z980⟩,⟨(R Z1843 u44 44),(R (R Z5114 u14 14) u78 78),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2579 49),(R Z5565 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3320,(R (R Z6478 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z1164,(R Z4630 u103 103),Z1164,Z1164⟩,⟨Z2035,(R (R Z5179 u14 14) u78 78),Z2035,Z2035⟩,⟨Z2750,Z5712,Z2750,Z2750⟩,⟨Z3577,(R Z6688 u64 64),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R Z6698 u64 64),(R u1 Z15 1)⟩,⟨(R Z1172 u24 24),(R Z4648 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2040,(R (R Z5184 u14 14) u78 78),Z2040,Z2040⟩,⟨Z2758,Z5718,Z2758,Z2758⟩⟩,⟨⟨Z289,Z3811,(R (R Z6889 u24 24) u88 88),Z289⟩,⟨Z1424,Z4809,Z1424,Z1424⟩,⟨(R u108 Z2274 108),Z5299,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2893,Z5859,Z2893,Z2893⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4145 u14 14) u78 78),(R (R (R Z7501 u24 24) u88 88) u92 92),(R Z745 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4901 u126 126),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2424 109),(R Z5392 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3056,(R (R Z6230 u64 64) u74 74),Z3056,Z3056⟩⟩,⟨⟨Z985,Z4320,(R (R Z7704 u64 64) u92 92),Z985⟩,⟨Z1850,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R Z5579 u126 126),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3333,(R (R Z6488 u24 24) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R (R Z6769 u68 68) u75 75),(R u1 Z36 1)⟩,⟨(R u93 Z1293 93),Z4728,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2069,Z5204,Z2069,Z2069⟩,⟨Z2789,Z5749,Z2789,Z2789⟩⟩,⟨⟨Z329,Z3858,(R Z7015 u64 64),Z329⟩,⟨(R u93 Z1485 93),Z4835,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z5322,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2961,(R Z5980 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4169 u14 14) u78 78),(R (R Z7572 u24 24) u88 88),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5070 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),Z5432,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u108 Z3095 108),(R Z6284 u75 75),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R Z1014 u24 24),Z4418,Z7757,(R Z1014 u24 24)⟩,⟨Z1930,(R (R Z5135 u14 14) u78 78),Z1930,Z1930⟩,⟨Z2648,(R Z5609 u103 103),Z2648,Z2648⟩,⟨Z3397,(R (R Z6532 u64 64) u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R (R (R Z6826 u24 24) u68 68) u88 88),(R u1 Z91 1)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R (R Z4766 u14 14) u78 78) u126 126),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2116 109),Z5234,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2831,(R Z5791 u103 103),Z2831,Z2831⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3883,Z7129,(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),(R Z4857 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z5351,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,Z6046,Z2999,Z2999⟩⟩,⟨⟨Z921,Z4200,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z921⟩,⟨Z1763,(R (R (R Z5086 u14 14) u78 78) u126 126),Z1763,Z1763⟩,⟨(R u113 Z2521 113),(R Z5483 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3234 u64 64),Z6412,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4512,Z7806,(R u93 Z1082 93)⟩,⟨Z1966,(R (R Z5151 u14 14) u78 78),Z1966,Z1966⟩,⟨Z2669,(R Z5648 u126 126),Z2669,Z2669⟩,⟨Z3491,Z6572,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3759,(R Z6848 u68 68),(R Z167 u12 12)⟩,⟨Z1385,Z4785,Z1385,Z1385⟩,⟨Z2204,Z5273,Z2204,Z2204⟩,⟨Z2867,(R Z5828 u103 103),Z2867,Z2867⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4036,(R Z7323 u75 75),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1565 29),(R Z4877 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),Z5375,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3035,(R (R Z6122 u24 24) u88 88),Z3035,Z3035⟩⟩,⟨⟨Z954,Z4265,(R (R Z7674 u24 24) u88 88),Z954⟩,⟨Z1821,(R (R Z5103 u14 14) u78 78),Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z5529,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3308,(R (R (R Z6452 u24 24) u88 88) u92 92),Z3308,Z3308⟩⟩,⟨⟨Z1139,(R Z4584 u126 126),Z1139,Z1139⟩,⟨Z1998,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1998,Z1998⟩,⟨(R u113 Z2719 113),Z5694,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3536,Z6620,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z6708 u64 64),(R u65 Z21 65)⟩,⟨(R Z1195 u88 88),Z4680,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2045,(R (R (R Z5188 u14 14) u78 78) u126 126),Z2045,Z2045⟩,⟨Z2770,(R Z5729 u103 103),Z2770,Z2770⟩⟩,⟨⟨Z296,Z3821,(R (R Z6959 u24 24) u88 88),Z296⟩,⟨(R Z1434 u12 12),Z4816,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5304,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u113 Z2928 113),Z5867,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z750,(R (R Z4151 u14 14) u78 78),(R (R Z7506 u24 24) u88 88),Z750⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5058 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5399,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6244 u75 75),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z991,(R Z4340 u103 103),(R (R Z7722 u64 64) u92 92),Z991⟩,⟨(R u108 Z1858 108),(R (R Z5123 u14 14) u78 78),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2604 113),Z5585,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3341,(R Z6500 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R (R (R Z6794 u24 24) u68 68) u88 88),(R u1 Z41 1)⟩,⟨Z1316,(R (R Z4754 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2073,(R Z5214 u103 103),Z2073,Z2073⟩,⟨Z2797,Z5757,Z2797,Z2797⟩⟩,⟨⟨Z343,Z3866,(R (R Z7083 u24 24) u88 88),Z343⟩,⟨(R u93 Z1489 93),Z4840,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),(R Z5332 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2966,(R (R Z5988 u68 68) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4174 u14 14) u78 78),(R (R Z7587 u64 64) u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,(R (R Z5074 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u113 Z2508 113),(R Z5441 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6350,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4440 u103 103),Z7770,(R (R Z1037 u88 88) u92 92)⟩,⟨Z1943,(R (R Z5139 u14 14) u78 78),Z1943,Z1943⟩,⟨Z2652,(R Z5628 u103 103),Z2652,Z2652⟩,⟨Z3422,Z6540,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R (R Z6830 u68 68) u92 92),(R u1 Z103 1)⟩,⟨Z1360,Z4770,Z1360,Z1360⟩,⟨Z2133,Z5244,Z2133,Z2133⟩,⟨(R Z2837 u103 103),Z5798,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z3978 u14 14) u78 78),(R (R (R Z7203 u24 24) u74 74) u88 88),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1507 29),Z4861,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z5357,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3009,(R Z6058 u92 92),Z3009,Z3009⟩⟩,⟨⟨Z925,Z4216,(R (R Z7649 u24 24) u88 88),Z925⟩,⟨Z1783,(R (R Z5090 u14 14) u78 78),Z1783,Z1783⟩,⟨(R u49 Z2525 49),(R Z5501 u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3245,Z6426,Z3245,Z3245⟩⟩,⟨⟨Z1101,Z4526,Z7815,Z1101⟩,⟨Z1973,(R (R (R Z5155 u14 14) u78 78) u126 126),Z1973,Z1973⟩,⟨Z2673,(R Z5655 u103 103),Z2673,Z2673⟩,⟨Z3498,Z6588,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3763,(R (R Z6855 u64 64) u68 68),(R u65 Z227 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z4791 u103 103),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R Z2211 u44 44),(R Z5285 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2872,(R Z5834 u103 103),Z2872,Z2872⟩⟩,⟨⟨Z531,(R (R Z4124 u14 14) u78 78),(R (R (R Z7337 u24 24) u75 75) u88 88),Z531⟩,⟨(R u29 Z1569 29),(R (R Z4881 u103 103) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2384 45),Z5379,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3042,Z6148,Z3042,Z3042⟩⟩,⟨⟨Z967,(R Z4284 u103 103),(R (R Z7680 u24 24) u88 88),Z967⟩,⟨Z1828,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z5539,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3313 u126 126),(R (R Z6460 u24 24) u88 88),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R Z1143 u88 88),Z4596,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2002,(R (R (R Z5171 u14 14) u78 78) u103 103),Z2002,Z2002⟩,⟨Z2734,(R Z5700 u126 126),Z2734,Z2734⟩,⟨Z3543,Z6656,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R (R (R Z6736 u24 24) u68 68) u88 88),(R u65 Z25 65)⟩,⟨(R Z1199 u88 88),Z4696,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2049,(R (R (R Z5192 u14 14) u78 78) u126 126),Z2049,Z2049⟩,⟨Z2779,Z5738,Z2779,Z2779⟩⟩,⟨⟨Z300,Z3829,(R (R Z6974 u24 24) u88 88),Z300⟩,⟨(R u29 Z1471 29),(R Z4824 u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2282 108),Z5309,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2942,(R Z5890 u75 75),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R Z4160 u14 14) u78 78) u103 103),(R (R Z7510 u24 24) u88 88),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5062 u14 14) u78 78),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5408,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3080,(R Z6256 u75 75),Z3080,Z3080⟩⟩,⟨⟨Z998,(R Z4364 u126 126),Z7735,Z998⟩,⟨(R u45 Z1873 45),(R (R Z5127 u14 14) u78 78),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),Z5593,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3355,(R Z6512 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R Z6809 u68 68),(R u1 Z45 1)⟩,⟨Z1327,(R (R Z4758 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2080 u103 103),Z5222,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2809,(R Z5764 u103 103),Z2809,Z2809⟩⟩,⟨⟨(R Z350 u103 103),Z3875,(R (R Z7109 u24 24) u88 88),(R Z350 u103 103)⟩,⟨(R u93 Z1493 93),Z4844,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z5340,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2987,(R Z6006 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4180 u14 14) u78 78),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,(R (R Z5078 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u113 Z2512 113),Z5450,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3179 u64 64),(R Z6360 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4462 u126 126),Z7784,(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1950,(R (R Z5143 u14 14) u78 78),Z1950,Z1950⟩,⟨Z2660,Z5633,Z2660,Z2660⟩,⟨Z3430,Z6554,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R (R (R Z6838 u64 64) u68 68) u92 92),(R u65 Z130 65)⟩,⟨Z1370,Z4774,Z1370,Z1370⟩,⟨(R Z2157 u44 44),Z5254,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2841,Z5807,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z394 80),Z3986,(R Z7249 u74 74),(R u80 Z394 80)⟩,⟨(R u93 Z1531 93),(R Z4866 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),Z5362,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3018,Z6078,Z3018,Z3018⟩⟩,⟨⟨Z930,Z4232,(R (R Z7657 u24 24) u88 88),Z930⟩,⟨Z1791,(R (R Z5095 u14 14) u78 78),Z1791,Z1791⟩,⟨(R u49 Z2529 49),(R Z5513 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3260,Z6436,Z3260,Z3260⟩⟩,⟨⟨Z1114,(R Z4546 u126 126),(R Z7842 u64 64),Z1114⟩,⟨Z1983,(R (R Z5159 u14 14) u78 78),Z1983,Z1983⟩,⟨Z2677,(R Z5664 u103 103),Z2677,Z2677⟩,⟨Z3506,(R Z6598 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z247,Z3769,(R (R Z6862 u64 64) u68 68),Z247⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4797 u126 126),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 Z2218 108),(R Z5289 u103 103),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2880,Z5844,Z2880,Z2880⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4132 u14 14) u78 78),(R Z7354 u75 75),(R Z536 u12 12)⟩,⟨(R u93 Z1583 93),Z4889,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),Z5384,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,(R (R (R Z6188 u24 24) u74 74) u88 88),Z3046,Z3046⟩⟩,⟨⟨Z971,Z4300,(R (R (R Z7687 u24 24) u64 64) u88 88),Z971⟩,⟨Z1837,(R (R Z5111 u14 14) u78 78),Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z5558,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3317,(R (R Z6472 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z1147 u88 88),Z4618,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2032,(R (R (R Z5176 u14 14) u78 78) u126 126),Z2032,Z2032⟩,⟨Z2745,(R Z5705 u126 126),Z2745,Z2745⟩,⟨Z3572,Z6668,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,(R (R Z6755 u68 68) u74 74),(R u65 Z29 65)⟩,⟨(R u93 Z1281 93),Z4706,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2054,Z5196,Z2054,Z2054⟩,⟨(R Z2784 u126 126),Z5744,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z309,Z3848,(R (R Z6979 u24 24) u88 88),Z309⟩,⟨(R u29 Z1476 29),Z4828,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5314,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2953,Z5947,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4165 u14 14) u78 78),Z7533,(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5066 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z5415 u126 126),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u108 Z3086 108),(R Z6272 u75 75),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z1005,Z4384,Z7742,Z1005⟩,⟨(R u109 Z1905 109),(R (R Z5131 u14 14) u78 78),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z5603,Z2628,Z2628⟩,⟨Z3375,(R Z6524 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3677,(R (R (R Z6820 u24 24) u68 68) u88 88),(R (R Z87 u68 68) u74 74)⟩,⟨Z1342,(R (R Z4762 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u45 Z2084 45),Z5230,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2818,Z5774,Z2818,Z2818⟩⟩,⟨⟨Z354,Z3879,(R (R Z7115 u24 24) u88 88),Z354⟩,⟨(R u93 Z1497 93),Z4848,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z5345,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2994 u126 126),(R Z6024 u68 68),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z906,(R (R Z4186 u14 14) u78 78),(R (R (R Z7638 u24 24) u88 88) u92 92),Z906⟩,⟨Z1759,(R (R Z5082 u14 14) u78 78),Z1759,Z1759⟩,⟨(R u113 Z2516 113),Z5459,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3183,(R (R Z6402 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z1065,Z4492,(R Z7790 u64 64),Z1065⟩,⟨Z1961,(R (R Z5147 u14 14) u78 78),Z1961,Z1961⟩,⟨Z2664,Z5643,Z2664,Z2664⟩,⟨Z3464,Z6564,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3738,(R Z6843 u68 68),(R Z163 u12 12)⟩,⟨Z1381,Z4780,Z1381,Z1381⟩,⟨(R u108 Z2174 108),Z5263,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2861 u64 64),(R Z5820 u103 103),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4012,(R (R Z7271 u64 64) u74 74),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1555 29),Z4873,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),Z5370,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3030,Z6094,Z3030,Z3030⟩⟩,⟨⟨Z934,(R Z4248 u126 126),(R (R Z7663 u24 24) u88 88),Z934⟩,⟨Z1815,(R (R Z5099 u14 14) u78 78),Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z5522,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3297,(R Z6448 u64 64),Z3297,Z3297⟩⟩,⟨⟨Z1127,Z4568,Z1127,Z1127⟩,⟨Z1990,(R (R (R Z5163 u14 14) u78 78) u126 126),Z1990,Z1990⟩,⟨Z2681,(R Z5682 u103 103),Z2681,Z2681⟩,⟨Z3528,Z6612,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z277,Z3794,(R Z6875 u68 68),Z277⟩,⟨Z1417,Z4801,Z1417,Z1417⟩,⟨(R u108 Z2269 108),Z5295,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2889 u88 88),Z5854,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4138 u14 14) u78 78),(R (R Z7376 u64 64) u75 75),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z4897,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2398 45),(R Z5388 u126 126),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3050,(R Z6212 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z981,Z4312,(R Z7692 u92 92),Z981⟩,⟨Z1845,(R (R Z5115 u14 14) u78 78),Z1845,Z1845⟩,⟨(R u49 Z2586 49),Z5569,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3325,(R (R Z6480 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1167,(R Z4632 u103 103),Z1167,Z1167⟩,⟨Z2036,(R (R Z5180 u14 14) u78 78),Z2036,Z2036⟩,⟨Z2751,Z5714,Z2751,Z2751⟩,⟨Z3579,Z6690,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38601 ok38601)

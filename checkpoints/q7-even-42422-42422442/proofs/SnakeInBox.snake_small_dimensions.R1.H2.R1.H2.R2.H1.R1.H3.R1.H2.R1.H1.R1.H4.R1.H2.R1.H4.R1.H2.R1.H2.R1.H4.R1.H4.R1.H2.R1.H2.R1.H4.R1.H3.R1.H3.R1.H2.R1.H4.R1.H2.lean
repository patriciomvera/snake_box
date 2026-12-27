import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s21033 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008906378532012048) (lf 90117) (lf 90117)) (node (lf 31339638579237) (lf 9298167936022699835476) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056403) (lf 7969669057857863204878) (lf 2056403) (lf 2056403)) (lf 3359007)) (node (node (lf 109960357789828) (lf 9371900838335818137628) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228309039) (lf 137998641856532) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1107975676205924388) (lf 1990819) (lf 1990819)) (lf 3359063)) (node (node (lf 954862087519248516) (lf 900819985864507432) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 119310502125705) (lf 138004547862608) (lf 119310502125705) (lf 119310502125705)) (lf 17114718443) (lf 1008895937198424092)) (node (node (lf 319523) (lf 954875276826345518) (lf 319523) (lf 319523)) (node (lf 134705007239381) (lf 7969885227341442498568) (lf 134705007239381) (lf 134705007239381)) (lf 7852597305) (lf 1135019264605519939))) (node (node (node (lf 7158066364012550996100) (lf 1144031961552699408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134152566751396) (lf 85221278416904) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101305045) (lf 1107963581578018830) (lf 15101305045) (lf 15101305045)) (lf 3375405)) (node (node (lf 42333143965709) (lf 1144001175226744862) (lf 42333143965709) (lf 42333143965709)) (node (lf 97926681115943860034904130) (lf 1130494776941264932) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 91264834273318) (lf 15906676901) (lf 15906676901)) (lf 3309923)) (node (node (lf 963870386419851410) (lf 1008922871206674472) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1679437) (lf 5239505895649074839560) (lf 1679437) (lf 1679437)) (lf 16577880243) (lf 1144003926154002462)) (node (node (lf 30239724216359) (lf 7822320306140008218676) (lf 30239724216359) (lf 30239724216359)) (node (lf 135804250415303) (lf 9076437672385918910476) (lf 135804250415303) (lf 135804250415303)) (lf 139105000128748) (lf 1135030259721961539))) (node (node (node (lf 13221601413) (lf 918820090991149084) (lf 13221601413) (lf 13221601413)) (node (lf 100617260679318) (lf 666609712476880908) (lf 100617260679318) (lf 100617260679318)) (node (lf 8523603999) (lf 972858889278521364) (lf 8523603999) (lf 8523603999)) (lf 3391803)) (node (node (lf 9961448974183116652550) (lf 8265042151815214858270) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 14430052551) (lf 1130537658029604902) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 972885277557784644) (lf 16577847527) (lf 16577847527)) (lf 3539325)) (node (node (lf 1261056277933637640) (lf 900819985864507436) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1062970472097415308) (lf 8707502788712033533960) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1135041812513849524) (lf 112161125400620)) (node (node (lf 57727112241161) (lf 9371846809433940754486) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510288981) (lf 7969732107153134878732) (lf 6510288981) (lf 6510288981)) (lf 3187075) (lf 1134992876326060048))) (node (node (node (lf 13355786375) (lf 1134992876326207516) (lf 13355786375) (lf 13355786375)) (node (lf 516147) (lf 1062934733606715404) (lf 516147) (lf 516147)) (node (lf 15101305049) (lf 1062931982679736342) (lf 15101305049) (lf 15101305049)) (lf 3408201)) (node (node (lf 12013707411) (lf 3087368232) (lf 12013707411) (lf 12013707411)) (node (lf 57729259986953) (lf 1130522266879852612) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 9076861061328427384936) (lf 15906726059) (lf 15906726059)) (lf 123158389325840)) (node (node (lf 10537312397) (lf 1135024762163740716) (lf 10537312397) (lf 10537312397)) (node (lf 1728595) (lf 747672308692598792) (lf 1728595) (lf 1728595)) (lf 1144050111280365782) (lf 1008905279020490804)) (node (node (lf 61026049810471) (lf 8265105225299742343240) (lf 61026049810471) (lf 61026049810471)) (node (lf 778323) (lf 7969876222341210996748) (lf 778323) (lf 778323)) (lf 3211535) (lf 139646432772112)))) (node (node (node (node (lf 1204357) (lf 1008916274136809488) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 9371954913417183887446) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956932425629850) (lf 7231862345302922264590) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490079)) (node (node (lf 13422895236) (lf 9298167905236374257692) (lf 13422895236) (lf 13422895236)) (node (lf 8523341871) (lf 1130531059751780372) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 8560172045895129923620) (lf 7852597349) (lf 7852597349)) (lf 3359067)) (node (node (lf 3691241495) (lf 1144014369366392872) (lf 3691241495) (lf 3691241495)) (node (lf 128106595131529) (lf 1062968269717995608) (lf 128106595131529) (lf 128106595131529)) (lf 2089199) (lf 1135014318951071772)) (node (node (lf 1466531) (lf 1144026463994478638) (lf 1466531) (lf 1466531)) (node (lf 134704470204565) (lf 1062924286098538504) (lf 134704470204565) (lf 134704470204565)) (lf 7047159865) (lf 1144026468625399884))) (node (node (node (lf 2483101701) (lf 711654505716105244) (lf 2483101701) (lf 2483101701)) (node (lf 31339772698647) (lf 85221278613512) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804045) (lf 9076770939857856561166) (lf 14832804045) (lf 14832804045)) (lf 3359023)) (node (node (lf 112710479093899) (lf 1008893184392396830) (lf 112710479093899) (lf 112710479093899)) (node (lf 117111747322053) (lf 972867687720615972) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 8707908129171172032550) (lf 7449944167) (lf 7449944167)) (lf 3342697)) (node (node (lf 3825393685) (lf 1135030259721961512) (lf 3825393685) (lf 3825393685)) (node (lf 44535388872717) (lf 6124949611188743929864) (lf 44535388872717) (lf 44535388872717)) (lf 8389566517) (lf 112161125400616)) (node (node (lf 88859811120682653817520134) (lf 9371846808334429126708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076798002144061571270) (lf 666609714423037964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089087) (lf 1144037463741677664))) (node (node (node (lf 1105927) (lf 85764994334748) (lf 1105927) (lf 1105927)) (node (lf 3825655861) (lf 1130494775330652172) (lf 3825655861) (lf 3825655861)) (node (lf 1827031) (lf 1098959680724140052) (lf 1827031) (lf 1827031)) (lf 3350935)) (node (node (lf 9346855575561) (lf 8265060166213724373022) (lf 9346855575561) (lf 9346855575561)) (node (lf 14430036103) (lf 118757658394680) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 8707836088069808390212) (lf 16577781927) (lf 16577781927)) (lf 89620666875920)) (node (node (lf 253979) (lf 954873077803057196) (lf 253979) (lf 253979)) (node (lf 122059348295822) (lf 666607515399782408) (lf 122059348295822) (lf 122059348295822)) (lf 8523800663) (lf 138546787147820)) (node (node (lf 57728185999369) (lf 8265105215404137693238) (lf 57728185999369) (lf 57728185999369)) (node (lf 729161) (lf 7231871351402665394188) (lf 729161) (lf 729161)) (lf 3326211) (lf 86864505847824))) (node (node (node (lf 11208417415) (lf 9371756723147742019612) (lf 11208417415) (lf 11208417415)) (node (lf 1466539) (lf 1107970729880502284) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 747687701855387684) (lf 1892581) (lf 1892581)) (lf 3440973)) (node (node (lf 5704491029) (lf 123151745122344) (lf 5704491029) (lf 5704491029)) (node (lf 57730333745221) (lf 1130534361507938372) (lf 57730333745221) (lf 57730333745221)) (lf 68726792478797) (lf 139648916504592)) (node (node (lf 10551816850382935736334) (lf 1144052852273938476) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16309199059) (lf 74772159856648) (lf 16309199059) (lf 16309199059)) (lf 1144050110474928310) (lf 918844280247222339)) (node (node (lf 11142328850567594852366) (lf 9371954905720602493000) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 679963) (lf 1098955282677628940) (lf 679963) (lf 679963)) (lf 3440913) (lf 117653515894800)))) (node (node (node (node (lf 1204359) (lf 963882476215304208) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337380) (lf 698134917183275016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402717) (lf 8560027918612425900046) (lf 8389402717) (lf 8389402717)) (lf 3162407)) (node (node (lf 11476770955) (lf 86864505929758) (lf 11476770955) (lf 11476770955)) (node (lf 614467) (lf 1130538756333289492) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 972867685371740196) (lf 7315693605) (lf 7315693605)) (lf 3539291)) (node (node (lf 47832447049751) (lf 1008916274136809512) (lf 47832447049751) (lf 47832447049751)) (node (lf 1044953874296258696) (lf 1062977065811017832) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1958125) (lf 900806791725080606)) (node (node (lf 55528894341157) (lf 1008923970718318638) (lf 55528894341157) (lf 55528894341157)) (node (lf 9003002017000365523092) (lf 5460875833932270125068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2072827) (lf 1135023662652096579))) (node (node (node (lf 4630683653) (lf 7526983236581629083676) (lf 4630683653) (lf 4630683653)) (node (lf 93694038668630720082395158) (lf 1130531058946473992) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832738461) (lf 675621313334919188) (lf 14832738461) (lf 14832738461)) (lf 3391797)) (node (node (lf 112159649513604) (lf 1008893184392413214) (lf 112159649513604) (lf 112159649513604)) (node (lf 8412670172896167502018) (lf 91269867438118) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 118753162035256) (lf 7449927719) (lf 7449927719)) (lf 3424633)) (node (node (lf 5973155863) (lf 112155286683692) (lf 5973155863) (lf 5973155863)) (node (lf 100344237589254090412032012) (lf 7969624018563054534664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104664576181) (lf 123156241842216)) (node (node (lf 126455045701766) (lf 9371900851529957670964) (lf 126455045701766) (lf 126455045701766)) (node (lf 1777753) (lf 6051207673089068548108) (lf 1777753) (lf 1777753)) (lf 140204511772894) (lf 85764591550480))) (node (node (node (lf 2617368583) (lf 918820090991181852) (lf 2617368583) (lf 2617368583)) (node (lf 466999) (lf 1130511268005314572) (lf 466999) (lf 466999)) (node (lf 1826975) (lf 738672806019235862) (lf 1826975) (lf 1826975)) (lf 3227973)) (node (node (lf 1224988445433233416) (lf 9298113863140357341214) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 48933166964805) (lf 129752774836280) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047028777) (lf 1062958370958999622) (lf 7047028777) (lf 7047028777)) (lf 4496654352)) (node (node (lf 1269907) (lf 1144024264971190316) (lf 1269907) (lf 1269907)) (node (lf 53331750395977) (lf 675614714654539784) (lf 53331750395977) (lf 53331750395977)) (lf 69826975031351) (lf 109964249595950)) (node (node (lf 1400875) (lf 9372080996614564446262) (lf 1400875) (lf 1400875)) (node (lf 123709622493385) (lf 76971183112204) (lf 123709622493385) (lf 123709622493385)) (lf 3211529) (lf 1134993975837704208))) (node (node (node (lf 1140924423) (lf 7527172387765978988572) (lf 1140924423) (lf 1140924423)) (node (lf 2056347) (lf 1130511268139532302) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 7969741127546529169444) (lf 1876131) (lf 1876131)) (lf 3178833)) (node (node (lf 117108525670547) (lf 138546786975784) (lf 117108525670547) (lf 117108525670547)) (node (lf 48933703852041) (lf 1130531063107223622) (lf 48933703852041) (lf 48933703852041)) (lf 15906726093) (lf 89620667007004)) (node (node (lf 10671546511) (lf 900819985864507438) (lf 10671546511) (lf 10671546511)) (node (lf 64327135043605) (lf 1071931485487300616) (lf 64327135043605) (lf 64327135043605)) (lf 974953) (lf 1008916274136809539)) (node (node (lf 3557187603) (lf 9371900864724097204300) (lf 3557187603) (lf 3557187603)) (node (lf 1810635) (lf 5534689832924518449166) (lf 1810635) (lf 1810635)) (lf 3408153) (lf 117653515911184)))) (node (node (node (node (lf 1335435) (lf 1008922871206674448) (lf 1335435) (lf 1335435)) (node (lf 134702322573477) (lf 1130484879457419272) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820701) (lf 78070694739982) (lf 6241820701) (lf 6241820701)) (lf 3326247)) (node (node (lf 1155085) (lf 918821190502776862) (lf 1155085) (lf 1155085)) (node (lf 1663171) (lf 137998776270870) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1098968476817162276) (lf 15638241477) (lf 15638241477)) (lf 3440993)) (node (node (lf 118209782210711) (lf 963882476215304232) (lf 118209782210711) (lf 118209782210711)) (node (lf 15772262603) (lf 1130534364192292972) (lf 15772262603) (lf 15772262603)) (lf 16577896691) (lf 963857187447791646)) (node (node (lf 125356406513826) (lf 1144037459110920238) (lf 125356406513826) (lf 125356406513826)) (node (lf 103366625961301253300994070) (lf 639588116658765836) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2072701) (lf 1135024762163740739))) (node (node (node (lf 11074084997) (lf 85764860084252) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123407757334) (lf 1130537656016338952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523620447) (lf 738671708118220820) (lf 8523620447) (lf 8523620447)) (lf 3359031)) (node (node (lf 25839664226315) (lf 8264952079822667284510) (lf 25839664226315) (lf 25839664226315)) (node (lf 1630279) (lf 1044926383417786406) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1108015258624950328) (lf 16040927463) (lf 16040927463)) (lf 3219847)) (node (node (lf 5973155849) (lf 139646432821292) (lf 5973155849) (lf 5973155849)) (node (lf 1062970472097464516) (lf 6051171642093026263048) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104664330421) (lf 139648916504616)) (node (node (lf 22542605918217) (lf 9372080995515052818484) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973401673) (lf 738667308461096972) (lf 5973401673) (lf 5973401673)) (lf 8523849825) (lf 900805692213133328))) (node (node (node (lf 4765048839) (lf 1134992876326191132) (lf 4765048839) (lf 4765048839)) (node (lf 466985) (lf 137998105182220) (lf 466985) (lf 466985)) (node (lf 6510321745) (lf 8560027923010472411158) (lf 6510321745) (lf 6510321745)) (lf 3227975)) (node (node (lf 1225023080250834952) (lf 9371909846634584522782) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 57729796874311) (lf 1130512371275055172) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541542600) (lf 1062968266563715152) (lf 128108541542600) (lf 128108541542600)) (lf 112163272884240)) (node (node (lf 10478164980977407000588) (lf 1144026463994478636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1513262256791060552) (lf 6125057697579801018376) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 140204310323415) (lf 138549404860462)) (node (node (lf 11068532865973856059428) (lf 9298077857433082495048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 123159866671304) (lf 1071933684510556172) (lf 123159866671304) (lf 123159866671304)) (lf 3457291) (lf 109955994943504))) (node (node (node (lf 40134926016521) (lf 8265060165114212745244) (lf 40134926016521) (lf 40134926016521)) (node (lf 8389107765) (lf 1130533258372415502) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 90165322645540) (lf 1892515) (lf 1892515)) (lf 3424597)) (node (node (lf 810733704834072708) (lf 918833285130780712) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 119310502125765) (lf 1130538759688732742) (lf 119310502125765) (lf 119310502125765)) (lf 1135037413930598604) (lf 918823944650850332)) (node (node (lf 1843359) (lf 918844280247222318) (lf 1843359) (lf 1843359)) (node (lf 102762974708232082422267924) (lf 7969876220142187741192) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986683961) (lf 954875276826345539)) (node (node (lf 16308936883) (lf 9371954907919625748556) (lf 16308936883) (lf 16308936883)) (node (lf 1827019) (lf 675618013189423118) (lf 1827019) (lf 1827019)) (lf 3440925) (lf 1008905279020367888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144014369366392848) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140480991253) (lf 9371954912317672259668) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728667) (lf 8559964868217642598414) (lf 1728667) (lf 1728667)) (lf 3408159)) (node (node (lf 109960357789828) (lf 8265105201110486532124) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228309023) (lf 1130511268542185492) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 7305793448880598712356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408215)) (node (node (lf 1237015) (lf 918834384642424872) (lf 1237015) (lf 1237015)) (node (lf 128106595147913) (lf 138005084799056) (lf 128106595147913) (lf 128106595147913)) (lf 1958123) (lf 1008892084880957468)) (node (node (lf 1351843) (lf 963882476215304238) (lf 1351843) (lf 1351843)) (node (lf 134704738771141) (lf 8560181037701221892104) (lf 134704738771141) (lf 134704738771141)) (lf 860249) (lf 1135019269370642508))) (node (node (node (lf 1089541) (lf 1135030259721961488) (lf 1089541) (lf 1089541)) (node (lf 134152566751380) (lf 137997836550152) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101305037) (lf 972855590743834638) (lf 15101305037) (lf 15101305037)) (lf 3391789)) (node (node (lf 42334217707533) (lf 900806791724892190) (lf 42334217707533) (lf 42334217707533)) (node (lf 97926090784102505085681668) (lf 90170355810340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 1044926379994841126) (lf 16443547845) (lf 16443547845)) (lf 3178857)) (node (node (lf 963870385950048390) (lf 1135023662652096552) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535388921925) (lf 5460866824533992112136) (lf 44535388921925) (lf 44535388921925)) (lf 9224480056519836713138) (lf 1144001175226966046)) (node (node (lf 25841275035655) (lf 7896107282434980642868) (lf 25841275035655) (lf 25841275035655)) (node (lf 119311441649815) (lf 5534689831825006821388) (lf 119311441649815) (lf 119311441649815)) (lf 139105000128732) (lf 1135030264486920288))) (node (node (node (lf 11074183301) (lf 954848888546983964) (lf 11074183301) (lf 11074183301)) (node (lf 135252212596902) (lf 666609718919331852) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101321431) (lf 1062930883168108564) (lf 15101321431) (lf 15101321431)) (lf 3440955)) (node (node (lf 10671480971) (lf 9298059819944828796958) (lf 10671480971) (lf 10671480971)) (node (lf 15503794375) (lf 138001863180344) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 1044942872669454404) (lf 16040911047) (lf 16040911047)) (lf 3359103)) (node (node (lf 1261056277933621256) (lf 918834384642424876) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 13624729743) (lf 9002650693891923230728) (lf 13624729743) (lf 13624729743)) (lf 1103514964915290292) (lf 112155286855724)) (node (node (lf 31338833158153) (lf 8265060179407863906358) (lf 31338833158153) (lf 31338833158153)) (node (lf 5973385289) (lf 8560027917512914272268) (lf 5973385289) (lf 5973385289)) (lf 3195139) (lf 1144000075715018768))) (node (node (node (lf 10134610055) (lf 1144000075715166236) (lf 10134610055) (lf 10134610055)) (node (lf 1007679) (lf 1130533258238197772) (lf 1007679) (lf 1007679)) (node (lf 123709958095064) (lf 1107967979624529942) (lf 123709958095064) (lf 123709958095064)) (lf 3457353)) (node (node (lf 12013723795) (lf 98959536521256) (lf 12013723795) (lf 12013723795)) (node (lf 48933703852101) (lf 1130531062973005892) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943787) (lf 9076870070726705397868) (lf 16040943787) (lf 16040943787)) (lf 138549404860432)) (node (node (lf 14832345237) (lf 1144031961552699436) (lf 14832345237) (lf 14832345237)) (node (lf 5839167571) (lf 8560036922513145774088) (lf 5839167571) (lf 5839167571)) (lf 1144050111280365750) (lf 1008913530995081268)) (node (node (lf 61026049777679) (lf 9298122893429356281928) (lf 61026049777679) (lf 61026049777679)) (node (lf 778315) (lf 972854491232206860) (lf 778315) (lf 778315)) (lf 3244303) (lf 3087368208)))) (node (node (node (node (lf 1335429) (lf 1135017065582231568) (lf 1335429) (lf 1335429)) (node (lf 64325255864341) (lf 9372081014206750490710) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 7305649321597894688782) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 1006739467) (lf 9371954881531346681884) (lf 1006739467) (lf 1006739467)) (node (lf 8523341855) (lf 1130533258775068692) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 891802891542118436) (lf 7047258181) (lf 7047258181)) (lf 3391835)) (node (node (lf 5838725143) (lf 918844280247222312) (lf 5838725143) (lf 5838725143)) (node (lf 128107668906121) (lf 1130533263338471512) (lf 128107668906121) (lf 128107668906121)) (lf 17114718443) (lf 1144003926019784732)) (node (node (lf 1351717) (lf 1008922871206674478) (lf 1351717) (lf 1351717)) (node (lf 9003002018649834406084) (lf 8560262102494514708488) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872483031964266987576) (lf 963886874261880899))) (node (node (node (lf 4630585349) (lf 711654505984540700) (lf 4630585349) (lf 4630585349)) (node (lf 65424767508519) (lf 137997836746760) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353237) (lf 9076861011850404134926) (lf 16980353237) (lf 16980353237)) (lf 3408175)) (node (node (lf 112710479093893) (lf 1144001175226777630) (lf 112710479093893) (lf 112710479093893)) (node (lf 125907840344261) (lf 1044925283906158628) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 9076861025044543668262) (lf 7047274567) (lf 7047274567)) (lf 3342703)) (node (node (lf 5972877333) (lf 1144037459110920232) (lf 5972877333) (lf 5972877333)) (node (lf 59928820162573) (lf 630578718380752904) (lf 59928820162573) (lf 59928820162573)) (lf 7852433461) (lf 112163272884264)) (node (node (lf 88859811120685952352403462) (lf 8265060178308352278580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8191327264458147414166) (lf 666609716033650700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523800687) (lf 1144052852273938499))) (node (node (node (lf 1006706695) (lf 810733698323677212) (lf 1006706695) (lf 1006706695)) (node (lf 3825655861) (lf 85221546852364) (lf 3825655861) (lf 3825655861)) (node (lf 17114587351) (lf 9002983966861419020308) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 44531361898509) (lf 9298077834343338311710) (lf 44531361898509) (lf 44531361898509)) (node (lf 8486466154191170060422) (lf 138003205521464) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 9076861041537218084932) (lf 15503777959) (lf 15503777959)) (lf 85766403489808)) (node (node (lf 221195) (lf 963880277192015916) (lf 221195) (lf 221195)) (node (lf 130855441318030) (lf 666607517010395144) (lf 130855441318030) (lf 130855441318030)) (lf 8523800631) (lf 139648916504620)) (node (node (lf 10920724715757726105608) (lf 9371909859828724056118) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 123709622509781) (lf 747674509326467084) (lf 123709622509781) (lf 123709622509781)) (lf 3449251) (lf 900806791724777488))) (node (node (node (lf 13355901063) (lf 7379517370382741323804) (lf 13355901063) (lf 13355901063)) (node (lf 1466523) (lf 1130485979371716622) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 7231871364596804927524) (lf 1925349) (lf 1925349)) (lf 3457357)) (node (node (lf 5704687637) (lf 139646432804904) (lf 5704687637) (lf 5704687637)) (node (lf 48933166948361) (lf 1130537660042870852) (lf 48933166948361) (lf 48933166948361)) (lf 59930564993069) (lf 139646432993296)) (node (node (lf 10551960965571011592206) (lf 918833285130780718) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1744981) (lf 972852292208754696) (lf 1744981) (lf 1744981)) (lf 9372058511608756486326) (lf 918844288233209928)) (node (node (lf 11142328850567594819598) (lf 9372081006510169096264) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608356753915930) (lf 8707836057283482812428) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457297) (lf 123151745122320)))) (node (node (node (node (lf 1335431) (lf 1008918473160097808) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337364) (lf 1130480481410842632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321693) (lf 747675607227482126) (lf 6510321693) (lf 6510321693)) (lf 3211559)) (node (node (lf 11476787339) (lf 810734797835272222) (lf 11476787339) (lf 11476787339)) (node (lf 680003) (lf 85222217941014) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1044925280483409956) (lf 7852564549) (lf 7852564549)) (lf 3318163)) (node (node (lf 118208171532435) (lf 1135017065582231592) (lf 118208171532435) (lf 118208171532435)) (node (lf 1044953874296242312) (lf 1130533264412213352) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1958121) (lf 900827138461597726)) (node (node (lf 88255274378863047984037892) (lf 1135024762163740718) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1761367) (lf 5534662810227242549260) (lf 1761367) (lf 1761367)) (lf 2089211) (lf 1144030862041055299))) (node (node (node (lf 4630814725) (lf 7822131141761518780444) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855654) (lf 1062934733338279944) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353181) (lf 7969669061156398088212) (lf 16980353181) (lf 16980353181)) (lf 3424565)) (node (node (lf 112160656171146) (lf 1134993975837835294) (lf 112160656171146) (lf 112160656171146)) (node (lf 8412634141899923931268) (lf 137999849816102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 127550328799288) (lf 7986798663) (lf 7986798663)) (lf 3449251)) (node (node (lf 3825377289) (lf 116553870065708) (lf 3825377289) (lf 3825377289)) (node (lf 100344827939109294114947084) (lf 8559919828922833928200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 134706483601589) (lf 123158389325864)) (node (node (lf 1035927981061849222) (lf 8265105214304626065460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973401685) (lf 675616913677795340) (lf 5973401685) (lf 5973401685)) (lf 140204511707358) (lf 85764859985936))) (node (node (node (lf 4764852231) (lf 954848888547016732) (lf 4764852231) (lf 4764852231)) (node (lf 3825639465) (lf 891789700288266252) (lf 3825639465) (lf 3825639465)) (node (lf 17114587295) (lf 7231862349700968775702) (lf 17114587295) (lf 17114587295)) (lf 3342661)) (node (node (lf 10035389073414974177288) (lf 9371900839435329765406) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 57729259987013) (lf 138004547862584) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 8560262136579375169606) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 13086588944)) (node (node (lf 1269899) (lf 954875276826345516) (lf 1269899) (lf 1269899)) (node (lf 44535388905489) (lf 675614716265152520) (lf 44535388905489) (lf 44535388905489)) (lf 140204310421719) (lf 123156241842222)) (node (node (lf 3154485291) (lf 7822338331533634011208) (lf 3154485291) (lf 3154485291)) (node (lf 123159866687700) (lf 972854491232010252) (lf 123159866687700) (lf 123159866687700)) (lf 3293449) (lf 1144001175226662928))) (node (node (node (lf 1140924421) (lf 7822320292945868685340) (lf 1140924421) (lf 1140924421)) (node (lf 137450900242586) (lf 85221681266702) (lf 137450900242586) (lf 137450900242586)) (node (lf 1925351) (lf 8560036937906308562980) (lf 1925351) (lf 1925351)) (lf 3244369)) (node (node (lf 99516339626117) (lf 139646432821288) (lf 99516339626117) (lf 99516339626117)) (node (lf 57729796874249) (lf 1062958374113345606) (lf 57729796874249) (lf 57729796874249)) (lf 16980484325) (lf 107212853051420)) (node (node (lf 999886538786652302) (lf 963870381587218478) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 102762974726248130400632900) (lf 1107960283043135496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974905) (lf 1135017065582231619)) (node (node (lf 7717953587) (lf 8265105227498765598796) (lf 7717953587) (lf 7717953587)) (node (lf 2056413) (lf 666610813934665742) (lf 2056413) (lf 2056413)) (lf 3424537) (lf 123151745138704)))) (node (node (node (node (lf 1597579) (lf 1144030862041055248) (lf 1597579) (lf 1597579)) (node (lf 134702322573461) (lf 738675560167014408) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369933) (lf 972855590743638030) (lf 8389369933) (lf 8389369933)) (lf 3375401)) (node (node (lf 24740152582155) (lf 963857187447570462) (lf 24740152582155) (lf 24740152582155)) (node (lf 1728707) (lf 1044920335768289302) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1107975676206120996) (lf 15638241445) (lf 15638241445)) (lf 3473761)) (node (node (lf 118209782145159) (lf 1008918473160097832) (lf 118209782145159) (lf 118209782145159)) (node (lf 13758980235) (lf 1130537662727225452) (lf 13758980235) (lf 13758980235)) (lf 16443662547) (lf 1008893184392585246)) (node (node (lf 125355399856260) (lf 1144052852273938478) (lf 125355399856260) (lf 125355399856260)) (node (lf 103367511432038939215151126) (lf 639588118269378572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389566573) (lf 1144031961552699459))) (node (node (node (lf 13221568645) (lf 85764994301980) (lf 13221568645) (lf 13221568645)) (node (lf 100617327796375) (lf 1130538755527983112) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338079) (lf 7969732111551181389844) (lf 6510338079) (lf 6510338079)) (lf 3408183)) (node (node (lf 25839664226311) (lf 7379517371482252951582) (lf 25839664226311) (lf 25839664226311)) (node (lf 12027664485213765386246) (lf 1130531060959739942) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 891820483728162884) (lf 16577798375) (lf 16577798375)) (lf 3391869)) (node (node (lf 1261038683465875464) (lf 900818886352863276) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 990904631520952460) (lf 6124958618387998687240) (lf 990904631520952460) (lf 990904631520952460)) (lf 134705544077493) (lf 139651063988264)) (node (node (lf 57727112241189) (lf 7527172402059630149686) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973401673) (lf 7231862344203410636812) (lf 5973401673) (lf 5973401673)) (lf 1040481) (lf 954848888546885648))) (node (node (node (lf 9597689991) (lf 1144000075715149852) (lf 9597689991) (lf 9597689991)) (node (lf 516157) (lf 972854491231772684) (lf 516157) (lf 516157)) (node (lf 6510288977) (lf 82468741251094) (lf 6510288977) (lf 6510288977)) (lf 3293511)) (node (node (lf 1204243) (lf 9298167906335885885470) (lf 1204243) (lf 1204243)) (node (lf 44535120453641) (lf 107762542051396) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 1062977062656868432) (lf 7449976939) (lf 7449976939)) (lf 116553870237712)) (node (node (lf 10478164998020038606868) (lf 1008922871206674476) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12396644407632368042000) (lf 738665109437841416) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 140204310323383) (lf 138546787147822)) (node (node (lf 11068532857727317475340) (lf 9371864833728054919240) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 778333) (lf 1098955282677432332) (lf 778333) (lf 778333)) (lf 3178765) (lf 112155286634512))) (node (node (node (lf 4899282953) (lf 9298077833243826683932) (lf 4899282953) (lf 4899282953)) (node (lf 4094009373) (lf 738675560972320788) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 972867685371543588) (lf 1990891) (lf 1990891)) (lf 3473749)) (node (node (lf 954848892909928580) (lf 954862082686615592) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 128106595147973) (lf 138003205521488) (lf 128106595147973) (lf 128106595147973)) (lf 1957999) (lf 918820090991370268)) (node (node (lf 1843357) (lf 954873077803057198) (lf 1843357) (lf 1843357)) (node (lf 102762974726248130400518164) (lf 8560172030501967134728) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 958569) (lf 963882476215304259)) (node (node (lf 16308953267) (lf 9372081008709192351820) (lf 16308953267) (lf 16308953267)) (node (lf 2056415) (lf 7231799294908138962958) (lf 2056415) (lf 2056415)) (lf 3473693) (lf 1144013269854748688))))) (node (node (node (node (node (lf 1106053) (lf 918844280247222288) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 9372081013107238862932) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056395) (lf 6125057700878335901710) (lf 2056395) (lf 2056395)) (lf 3440927)) (node (node (lf 109960357789828) (lf 9298122869240100470812) (lf 109960357789828) (lf 109960357789828)) (node (lf 8523341879) (lf 137998642053140) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 882795692287361060) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 2080563219) (lf 963870381587218472) (lf 2080563219) (lf 2080563219)) (node (lf 128107668906181) (lf 138005219033168) (lf 128107668906181) (lf 128107668906181)) (lf 17114718439) (lf 1008913529384468508)) (node (node (lf 1368227) (lf 1008918473160097838) (lf 1368227) (lf 1368227)) (node (lf 119311307415701) (lf 972852292208951304) (lf 119311307415701) (lf 119311307415701)) (lf 860217) (lf 1144026463994478627))) (node (node (node (lf 872488965) (lf 1144037459110920208) (lf 872488965) (lf 872488965)) (node (lf 134152566636692) (lf 1130511267736879112) (lf 134152566636692) (lf 134152566636692)) (node (lf 16980386013) (lf 8560262105793049591822) (lf 16980386013) (lf 16980386013)) (lf 3457325)) (node (node (lf 42334217805837) (lf 918821190502809630) (lf 42334217805837) (lf 42334217805837)) (node (lf 97926681079912863791333380) (lf 137999715598372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1062940778772758566) (lf 16443547813) (lf 16443547813)) (lf 3211625)) (node (node (lf 963870386419851398) (lf 1008923970718318632) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 59928820162635) (lf 5534653800828964536328) (lf 59928820162635) (lf 59928820162635)) (lf 2007157) (lf 10939105320)) (node (node (lf 56628003282983) (lf 8265042163909842763828) (lf 56628003282983) (lf 56628003282983)) (node (lf 135804250415255) (lf 6051198665889813790732) (lf 135804250415255) (lf 135804250415255)) (lf 139105000063196) (lf 1144037461594194016))) (node (node (node (lf 13221666949) (lf 1008892084880736284) (lf 13221666949) (lf 13221666949)) (node (lf 135252212596886) (lf 1130484879725854732) (lf 135252212596886) (lf 135252212596886)) (node (lf 1843423) (lf 1098959680723943444) (lf 1843423) (lf 1843423)) (lf 3473723)) (node (node (lf 10671480967) (lf 9371846796239801221150) (lf 10671480967) (lf 10671480967)) (node (lf 118210990497927) (lf 138001997414456) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1062957271447371844) (lf 16040911015) (lf 16040911015)) (lf 3383707)) (node (node (lf 1269787) (lf 1008906378532012076) (lf 1269787) (lf 1269787)) (node (lf 16040648847) (lf 5534689829625983565832) (lf 16040648847) (lf 16040648847)) (lf 1135041811574325428) (lf 123156241842220)) (node (node (lf 57728185999397) (lf 9371864823832450269238) (lf 57728185999397) (lf 57728185999397)) (node (lf 729173) (lf 8781388846397831544844) (lf 729173) (lf 729173)) (lf 3219847) (lf 86864103194640))) (node (node (node (lf 11208351879) (lf 7379508363183486566428) (lf 11208351879) (lf 11208351879)) (node (lf 417835) (lf 1071941932861472780) (lf 417835) (lf 417835)) (node (lf 843877) (lf 9076770944255903072278) (lf 843877) (lf 843877)) (lf 3375437)) (node (node (lf 1220629) (lf 109955994976296) (lf 1220629) (lf 1220629)) (node (lf 57729796874309) (lf 1062957274601717828) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 9076897092324469669996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 138546787147792)) (node (node (lf 990878240020267148) (lf 1135030259721961516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704933395) (lf 8707610875103090622472) (lf 5704933395) (lf 5704933395)) (lf 1144050111280234678) (lf 918834384642531382)) (node (node (lf 11142112669538808283150) (lf 9371909869724328706120) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1007711) (lf 1044912086343876620) (lf 1007711) (lf 1007711)) (lf 3375377) (lf 109955994976272)))) (node (node (node (node (lf 1597573) (lf 1144024264971190288) (lf 1597573) (lf 1597573)) (node (lf 64324987297813) (lf 9372081019704308629600) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321749) (lf 738668409583337486) (lf 6510321749) (lf 6510321749)) (lf 3178789)) (node (node (lf 80396297311661228071944203) (lf 9372080982320913285148) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 565315) (lf 1130534358286712852) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 7969885242734605287460) (lf 7047258149) (lf 7047258149)) (lf 3440987)) (node (node (lf 3691175943) (lf 954873077803057192) (lf 3691175943) (lf 3691175943)) (node (lf 1044953874296258756) (lf 1130537661385048152) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 17114718439) (lf 1144000075715338268)) (node (node (lf 29140078370853) (lf 1135023662652096558) (lf 29140078370853) (lf 29140078370853)) (node (lf 8117540287063797563540) (lf 8707908112678497615880) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1024123) (lf 1008922871206674499))) (node (node (node (lf 1409392645) (lf 6641539521041959993372) (lf 1409392645) (lf 1409392645)) (node (lf 30239992635415) (lf 1130522262853320712) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803997) (lf 6051207677487115059220) (lf 14832803997) (lf 14832803997)) (lf 3457327)) (node (node (lf 85771370446980) (lf 918821190502826014) (lf 85771370446980) (lf 85771370446980)) (node (lf 117111478853765) (lf 1062939682415673380) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 1062957271447273528) (lf 7047274535) (lf 7047274535)) (lf 3482023)) (node (node (lf 3825393673) (lf 1144052852273938472) (lf 3825393673) (lf 3825393673)) (node (lf 59928551661581) (lf 7231754255613330292744) (lf 59928551661581) (lf 59928551661581)) (lf 68727329169461) (lf 116561319460904)) (node (node (lf 100066766635142) (lf 9371864822732938641460) (lf 100066766635142) (lf 100066766635142)) (node (lf 9076798002144061571222) (lf 7969660049559096819724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 115457101795695841518534718) (lf 1144052856904466556))) (node (node (node (lf 2617319431) (lf 819740897712635932) (lf 2617319431) (lf 2617319431)) (node (lf 3825655849) (lf 137998104985612) (lf 3825655849) (lf 3825655849)) (node (lf 14967038111) (lf 9076861015148939018260) (lf 14967038111) (lf 14967038111)) (lf 3178821)) (node (node (lf 44531361898505) (lf 9371864810638310735902) (lf 44531361898505) (lf 44531361898505)) (node (lf 1646665) (lf 127553751547960) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 972886377069412422) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 107212852920336)) (node (node (lf 1286299) (lf 1008916274136809516) (lf 1286299) (lf 1286299)) (node (lf 130856783528078) (lf 7969660047360073564168) (lf 130856783528078) (lf 130856783528078)) (lf 7986667575) (lf 139646432993324)) (node (node (lf 10920940896786378440740) (lf 9298167919530025418806) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 119311441764553) (lf 8707610877302113878028) (lf 119311441764553) (lf 119311441764553)) (lf 3514795) (lf 918821190502694928))) (node (node (node (lf 13356032135) (lf 7527091322972686172188) (lf 13356032135) (lf 13356032135)) (node (lf 2056371) (lf 1130494775464869902) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 7305658340891777351716) (lf 1990885) (lf 1990885)) (lf 3490125)) (node (node (lf 46732801187861) (lf 112155286683688) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259970569) (lf 1130538759554515012) (lf 57729259970569) (lf 57729259970569)) (lf 68726792233005) (lf 139651063988240)) (node (node (lf 10551960982613777399830) (lf 1008905279020367918) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 64327403610181) (lf 1044909887320424456) (lf 64327403610181) (lf 64327403610181)) (lf 7986913385) (lf 954873077803057219)) (node (node (lf 1466419) (lf 8265096220299510841420) (lf 1466419) (lf 1466419)) (node (lf 1827037) (lf 8707908114877520871436) (lf 1827037) (lf 1827037)) (lf 3490065) (lf 138546786959376)))) (node (node (node (node (lf 1597575) (lf 1135019264605519888) (lf 1597575) (lf 1597575)) (node (lf 93091568025196665124454420) (lf 698136016694919176) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241820749) (lf 882783596854050830) (lf 6241820749) (lf 6241820749)) (lf 3227943)) (node (node (lf 13624270987) (lf 819741997224230942) (lf 13624270987) (lf 13624270987)) (node (lf 1614019) (lf 137998776074262) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1062939679261327396) (lf 6778560549) (lf 6778560549)) (lf 3375457)) (node (node (lf 118209782145171) (lf 1144024264971190312) (lf 118209782145171) (lf 118209782145171)) (node (lf 1663051) (lf 1130537662458789992) (lf 1663051) (lf 1663051)) (lf 1941737) (lf 918821190502998046)) (node (node (lf 88255274414891845003001860) (lf 1144031961552699438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 65426780905495) (lf 6051171644292049518604) (lf 65426780905495) (lf 65426780905495)) (lf 2056435) (lf 1144030866671910996))) (node (node (node (lf 9463472261) (lf 8264852999531353325596) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855638) (lf 1130533257969762312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 8707538824106122330132) (lf 1826911) (lf 1826911)) (lf 3473717)) (node (node (lf 112160656171140) (lf 1144001175226794014) (lf 112160656171140) (lf 112160656171140)) (node (lf 8412670170696942895236) (lf 1130511269750145062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 129749620490296) (lf 7986798631) (lf 7986798631)) (lf 3539321)) (node (node (lf 5972860937) (lf 123151745138732) (lf 5972860937) (lf 5972860937)) (node (lf 100344827939107644646129676) (lf 8707493781512778776584) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104664461525) (lf 138549404860456)) (node (node (lf 1035927981061849222) (lf 9298167918430513791028) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973401685) (lf 675616915288408076) (lf 5973401685) (lf 5973401685)) (lf 1148555360443678942) (lf 85764994203664))) (node (node (node (lf 2617434119) (lf 963856087935975452) (lf 2617434119) (lf 2617434119)) (node (lf 3825639465) (lf 1130512367516958732) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 738672807629848598) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 1225023080250851340) (lf 8265105202209998159902) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 40136939708425) (lf 138005084799032) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 9076861042636729712710) (lf 15638257865) (lf 15638257865)) (lf 98966985670672)) (node (node (lf 1286173) (lf 1008918473160097836) (lf 1286173) (lf 1286173)) (node (lf 53331750395921) (lf 7969669054559328321544) (lf 53331750395921) (lf 53331750395921)) (lf 140204310421687) (lf 123151745310766)) (node (node (lf 128654337392778) (lf 7896125307828606435400) (lf 128654337392778) (lf 128654337392778)) (node (lf 119311374647496) (lf 1044912086343680012) (lf 119311374647496) (lf 119311374647496)) (lf 3326217) (lf 2953117712))) (node (node (node (lf 2751602697) (lf 9298059818845317169180) (lf 2751602697) (lf 2751602697)) (node (lf 4094074925) (lf 1130531059349127182) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 882795691481956388) (lf 1990887) (lf 1990887)) (lf 3375445)) (node (node (lf 117108525670533) (lf 819754091852234792) (lf 117108525670533) (lf 117108525670533)) (node (lf 57730333745161) (lf 1130533262130511942) (lf 57730333745161) (lf 57730333745161)) (lf 15906676941) (lf 900805692213452828)) (node (node (lf 1302685) (lf 1008906378532012078) (lf 1302685) (lf 1302685)) (node (lf 102762089264516544363790356) (lf 7305793433487435923464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986815065) (lf 1144024264971190339)) (node (node (lf 12282405043) (lf 9371909871923351961676) (lf 12282405043) (lf 12282405043)) (node (lf 1810587) (lf 6051207674188580175886) (lf 1810587) (lf 1810587)) (lf 3375389) (lf 139646432821264)))) (node (node (node (node (lf 1335443) (lf 1008923970718318608) (lf 1335443) (lf 1335443)) (node (lf 134702322458773) (lf 747682759421771784) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241755165) (lf 1044913185855307790) (lf 6241755165) (lf 6241755165)) (lf 3457321)) (node (node (lf 24740152582149) (lf 1008893184392364062) (lf 24740152582149) (lf 24740152582149)) (node (lf 1613893) (lf 1062934734277804054) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8560262117887677497380) (lf 16443613413) (lf 16443613413)) (lf 3514795)) (node (node (lf 819742003734659206) (lf 1135019264605519912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1925323) (lf 1108015261108060268) (lf 1925323) (lf 1925323)) (lf 16443662515) (lf 1008913529518686238)) (node (node (lf 1026919682161262724) (lf 8264961099116549947444) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119311441748167) (lf 7969633027961332547596) (lf 119311441748167) (lf 119311441748167)) (lf 8389501021) (lf 1135030259721961507))) (node (node (node (lf 10000375941) (lf 810733698323644444) (lf 10000375941) (lf 10000375941)) (node (lf 135801968418983) (lf 698136016963354636) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523604055) (lf 8560027921910960783380) (lf 8523604055) (lf 8523604055)) (lf 3424567)) (node (node (lf 25840603766799) (lf 8264961087021922041886) (lf 25840603766799) (lf 25840603766799)) (node (lf 12027736542807803314182) (lf 1062940781927301158) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 7969885260326791331908) (lf 15638257863) (lf 15638257863)) (lf 3416479)) (node (node (lf 1261056275651919880) (lf 1008905279020367916) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1062962225558880396) (lf 639585917635510280) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1135041812513980628) (lf 109955995164716)) (node (node (lf 31338833174537) (lf 8265042165009354391606) (lf 31338833174537) (lf 31338833174537)) (node (lf 729175) (lf 7305649320498383061004) (lf 729175) (lf 729175)) (lf 1024097) (lf 963856087935844368))) (node (node (node (lf 10134560903) (lf 918820090991198236) (lf 10134560903) (lf 10134560903)) (node (lf 499763) (lf 972854493581082636) (lf 499763) (lf 499763)) (node (lf 12986944728738600517712) (lf 972859988790149142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342663)) (node (node (lf 1543675923) (lf 9371954882630858309662) (lf 1543675923) (lf 1543675923)) (node (lf 57730333745223) (lf 138001863278660) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 1108015258624950352) (lf 16040960235) (lf 16040960235)) (lf 117653516083216)) (node (node (lf 10478164998020038606860) (lf 1144030862041055276) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1513254010118275088) (lf 738665111048454152) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 140204310192311) (lf 139648916504622)) (node (node (lf 11068532865973856059404) (lf 9298113886230101524552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 761939) (lf 1107962482066391052) (lf 761939) (lf 761939)) (lf 3195149) (lf 123151745089552))) (node (node (node (lf 79791760605864921497911300) (lf 9371864809538799108124) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8389107757) (lf 1130493676355878932) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 1044925280483213348) (lf 1925315) (lf 1925315)) (lf 3490133)) (node (node (lf 954862087519248530) (lf 1008905279020367912) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 110514274869385) (lf 138004279394384) (lf 110514274869385) (lf 110514274869385)) (lf 69826438324271) (lf 954848888547205148)) (node (node (lf 15033680028) (lf 1008916274136809518) (lf 15033680028) (lf 15033680028)) (node (lf 119311307530437) (lf 8707745983091911983112) (lf 119311307530437) (lf 119311307530437)) (lf 958521) (lf 1008918473160097827)) (node (node (lf 8929043885775664726162) (lf 9298122900026426048596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826971) (lf 7305586271203111387150) (lf 1826971) (lf 1826971)) (lf 3490077) (lf 900819985864507408))))) (node (node (node (node (node (lf 1138821) (lf 954873077803057168) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 9298167937122211463254) (lf 31339638464533) (lf 31339638464533)) (node (lf 1663131) (lf 738668407972724750) (lf 1663131) (lf 1663131)) (lf 3473695)) (node (node (lf 13422895238) (lf 9371909845535072895004) (lf 13422895238) (lf 13422895238)) (node (lf 4228243487) (lf 1044920335634071572) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 7969876235535350530084) (lf 7315726437) (lf 7315726437)) (lf 3539287)) (node (node (lf 3691175955) (lf 1008906378532012072) (lf 3691175955) (lf 3691175955)) (node (lf 119310502109321) (lf 1130531064315183192) (lf 119310502109321) (lf 119310502109321)) (lf 1958119) (lf 1134992876326379548)) (node (node (lf 1400995) (lf 1135019264605519918) (lf 1400995) (lf 1400995)) (node (lf 134704738771093) (lf 1044909887320621064) (lf 134704738771093) (lf 134704738771093)) (lf 729145) (lf 1144026463994478659))) (node (node (node (lf 1409359877) (lf 1144052852273938448) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 1130512367248523272) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 9002983963562884136974) (lf 15101304989) (lf 15101304989)) (lf 3506477)) (node (node (lf 81000833945388945089052676) (lf 954849988058644510) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97926681115941660810297348) (lf 972867689868099620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1044926379995037734) (lf 15369543845) (lf 15369543845)) (lf 3309929)) (node (node (lf 1543675913) (lf 1144031961552699432) (lf 1543675913) (lf 1543675913)) (node (lf 59928820162629) (lf 6051162634893771505672) (lf 59928820162629) (lf 59928820162629)) (lf 8389566549) (lf 109964249595944)) (node (node (lf 88859811084653856798556166) (lf 9298059832039456702516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135804116066455) (lf 6124985642184786214924) (lf 135804116066455) (lf 135804116066455)) (lf 1139548161054703836) (lf 1144037459110920259))) (node (node (node (lf 13221798021) (lf 1144000075715117084) (lf 13221798021) (lf 13221798021)) (node (lf 135252212498582) (lf 1130493675819008012) (lf 135252212498582) (lf 135252212498582)) (node (lf 17114603743) (lf 7969876226739257507860) (lf 17114603743) (lf 17114603743)) (lf 3506491)) (node (node (lf 86871016292486) (lf 7822338308443889827870) (lf 86871016292486) (lf 86871016292486)) (node (lf 15503909063) (lf 16844980280) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 8560262135479863541828) (lf 16577781959) (lf 16577781959)) (lf 3539327)) (node (node (lf 237595) (lf 918844280247222316) (lf 237595) (lf 237595)) (node (lf 130856783528134) (lf 6051198663690790535176) (lf 130856783528134) (lf 130856783528134)) (lf 2023543) (lf 123158389325868)) (node (node (lf 57727112224777) (lf 8265096208204882935862) (lf 57727112224777) (lf 57727112224777)) (node (lf 794713) (lf 747674507715854348) (lf 794713) (lf 794713)) (lf 3293443) (lf 86864371630096))) (node (node (node (lf 13355835527) (lf 8264952078723155656732) (lf 13355835527) (lf 13355835527)) (node (lf 94905178124558540946620442) (lf 1130537656284774412) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 106994141370981130044981282) (lf 9076861016248450646038) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391821)) (node (node (lf 3557007381) (lf 112155286667304) (lf 3557007381) (lf 3557007381)) (node (lf 44535120437257) (lf 1130533261996294212) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 139646432731152)) (node (node (lf 1302559) (lf 1144037459110920236) (lf 1302559) (lf 1302559)) (node (lf 14430150867) (lf 882780298319167496) (lf 14430150867) (lf 14430150867)) (lf 1112522164304265398) (lf 1008906378532118582)) (node (node (lf 11142328850567594852390) (lf 9298167929425630068808) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 680011) (lf 1062926485121794060) (lf 680011) (lf 680011)) (lf 3408145) (lf 116553870049296)))) (node (node (node (node (lf 1138823) (lf 954875276826345488) (lf 1138823) (lf 1138823)) (node (lf 93089501971846011145191444) (lf 129752774959212) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510321741) (lf 7969732108252646506510) (lf 6510321741) (lf 6510321741)) (lf 3195173)) (node (node (lf 9597722763) (lf 86864371712030) (lf 9597722763) (lf 9597722763)) (node (lf 581699) (lf 1130537656821645332) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 8560181053094384680996) (lf 7315693637) (lf 7315693637)) (lf 3473755)) (node (node (lf 5838921751) (lf 963880277192015912) (lf 5838921751) (lf 5838921751)) (node (lf 1044945627757707400) (lf 1130538760896692312) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040960233) (lf 1144021518205829148)) (node (node (lf 29140078338053) (lf 1144030862041055278) (lf 29140078338053) (lf 29140078338053)) (node (lf 9003002018649834406036) (lf 9076861008551869251592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1040507) (lf 1008922877850550356))) (node (node (node (lf 4630618117) (lf 6715326497336932417564) (lf 4630618117) (lf 4630618117)) (node (lf 65424633159703) (lf 1044920334828765192) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353229) (lf 675621311724306452) (lf 16980353229) (lf 16980353229)) (lf 3375413)) (node (node (lf 918820095354028164) (lf 954849988058660894) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 125908377247941) (lf 1130537657895387172) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 1044943972181000248) (lf 7449927751) (lf 7449927751)) (lf 3252619)) (node (node (lf 5972877321) (lf 98959536537644) (lf 5972877321) (lf 5972877321)) (node (lf 100344827939109294114947140) (lf 630578719991365640) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104664576213) (lf 117660831105064)) (node (node (lf 126456052375714) (lf 8265096207105371308084) (lf 126456052375714) (lf 126456052375714)) (node (lf 9076798001593970114710) (lf 9002677717688710758412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204511772910) (lf 711654505045000208))) (node (node (node (lf 4764803079) (lf 900805692213264412) (lf 4764803079) (lf 4764803079)) (node (lf 3825655849) (lf 882790748511567884) (lf 3825655849) (lf 3825655849)) (node (lf 2089183) (lf 6125057705276382412822) (lf 2089183) (lf 2089183)) (lf 3195205)) (node (node (lf 44531361882121) (lf 8265096195010743402526) (lf 44531361882121) (lf 44531361882121)) (node (lf 44535120453701) (lf 138004279394360) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1044943972181082182) (lf 1908841) (lf 1908841)) (lf 86865915133968)) (node (node (lf 1302683) (lf 1135017065582231596) (lf 1302683) (lf 1302683)) (node (lf 130856783495310) (lf 8707529810309797806088) (lf 130856783495310) (lf 130856783495310)) (lf 65428660084791) (lf 139651063988268)) (node (node (lf 10920940896786378424328) (lf 9371954895824997842998) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 123709622509769) (lf 882782497342423052) (lf 123709622509769) (lf 123709622509769)) (lf 3178761) (lf 1008893184392282128))) (node (node (node (lf 1122313) (lf 8264961085922410414108) (lf 1122313) (lf 1122313)) (node (lf 1400987) (lf 78073580421134) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 747687703466000420) (lf 1876163) (lf 1876163)) (lf 3539277)) (node (node (lf 99516339626131) (lf 123151745138728) (lf 99516339626131) (lf 99516339626131)) (node (lf 57730333810761) (lf 138001997496390) (lf 57730333810761) (lf 57730333810761)) (lf 16980484331) (lf 711654507528044572)) (node (node (lf 10551960982613777399822) (lf 1144013269854748718) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933972254741) (lf 1062924286098341896) (lf 48933972254741) (lf 48933972254741)) (lf 7986913337) (lf 963880277192015939)) (node (node (lf 3691421747) (lf 9298113888429124780108) (lf 3691421747) (lf 3691421747)) (node (lf 1810643) (lf 9076861010750892507148) (lf 1810643) (lf 1810643)) (lf 3375385) (lf 139646432804880)))) (node (node (node (node (lf 1204363) (lf 1144026463994478608) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593222676) (lf 1130481580922486792) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8389369941) (lf 891790796243009550) (lf 8389369941) (lf 8389369941)) (lf 3309863)) (node (node (lf 13624500363) (lf 900806791724859422) (lf 13624500363) (lf 13624500363)) (node (lf 1630403) (lf 1130511268676403222) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1071946878650286116) (lf 16443580645) (lf 16443580645)) (lf 3408225)) (node (node (lf 118208171532423) (lf 954875276826345512) (lf 118208171532423) (lf 118208171532423)) (node (lf 1679563) (lf 1071986464089030764) (lf 1679563) (lf 1679563)) (lf 15973843176) (lf 954849988058832926)) (node (node (lf 98967120789636) (lf 1135030259721961518) (lf 98967120789636) (lf 98967120789636)) (node (lf 103367511432038939215151174) (lf 6124958620587021942796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056427) (lf 1008923970718318659))) (node (node (node (lf 10000343173) (lf 9371657643955939688476) (lf 10000343173) (lf 10000343173)) (node (lf 93696104703966975552176150) (lf 1130534357481406472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510338135) (lf 738671706507608084) (lf 6510338135) (lf 6510338135)) (lf 3506485)) (node (node (lf 1171471) (lf 7379508364282998194206) (lf 1171471) (lf 1171471)) (node (lf 8412670172895966150788) (lf 1130512369261789222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 1062977062656868408) (lf 6912794663) (lf 6912794663)) (lf 3187075)) (node (node (lf 5973155861) (lf 138546786975788) (lf 5973155861) (lf 5973155861)) (node (lf 130305886822541) (lf 5534662808028219293704) (lf 130305886822541) (lf 130305886822541)) (lf 139104664461493) (lf 138551552344104)) (node (node (lf 31338833174565) (lf 9371954894725486215220) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510288983) (lf 6125057699778824273932) (lf 6510288983) (lf 6510288983)) (lf 1040509) (lf 819740897712504848))) (node (node (node (lf 4764917767) (lf 1008892084880769052) (lf 4764917767) (lf 4764917767)) (node (lf 466997) (lf 85221547048972) (lf 466997) (lf 466997)) (node (lf 6510338129) (lf 7969732112650693017622) (lf 6510338129) (lf 6510338129)) (lf 3211591)) (node (node (lf 1225023080250851336) (lf 9298122870339612098590) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 48933703852103) (lf 138005219033144) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241481) (lf 1044953867785797712) (lf 15638241481) (lf 15638241481)) (lf 109964249595920)) (node (node (lf 10478020865789331144716) (lf 1135019264605519916) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 53331750363153) (lf 8707538817509052563464) (lf 53331750363153) (lf 53331750363153)) (lf 135805995245751) (lf 123158389325870)) (node (node (lf 11068316684945203691532) (lf 8265060189303468556360) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 123159866687688) (lf 1062926485121597452) (lf 123159866687688) (lf 123159866687688)) (lf 3358987) (lf 3087335440))) (node (node (node (lf 4899086345) (lf 9371846795140289593372) (lf 4899086345) (lf 4899086345)) (node (lf 4094074909) (lf 1062934733740933134) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 891802890870915108) (lf 1892547) (lf 1892547)) (lf 3391829)) (node (node (lf 117110136348821) (lf 900818886352863272) (lf 117110136348821) (lf 117110136348821)) (node (lf 99135164195684672269221896) (lf 1130534361642156102) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16980484301) (lf 900827138327379996)) (node (node (lf 15100797085) (lf 1144014369366392878) (lf 15100797085) (lf 15100797085)) (node (lf 102762974726248130400632852) (lf 882780299124572168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986815033) (lf 1144024269602144328)) (node (node (lf 12148170899) (lf 9298167931624653324364) (lf 12148170899) (lf 12148170899)) (node (lf 1827027) (lf 6124994650483552600078) (lf 1827027) (lf 1827027)) (lf 3391773) (lf 900818886352863248)))) (node (node (node (node (lf 1597587) (lf 1135024762163740688) (lf 1597587) (lf 1597587)) (node (lf 99517749035156) (lf 1130494775062216712) (lf 99517749035156) (lf 99517749035156)) (node (lf 8389369885) (lf 1098956382189060110) (lf 8389369885) (lf 8389369885)) (lf 3506473)) (node (node (lf 24740957921293) (lf 1134993975837786142) (lf 24740957921293) (lf 24740957921293)) (node (lf 46734412161093) (lf 747687708499165220) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 9076861023945032040484) (lf 15906676933) (lf 15906676933)) (lf 3162467)) (node (node (lf 963857191810515078) (lf 1144026463994478632) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1663115) (lf 1130538762775740532) (lf 1663115) (lf 1663115)) (lf 16577880275) (lf 1134993975838007326)) (node (node (lf 1368103) (lf 7527172400960118521908) (lf 1368103) (lf 1368103)) (node (lf 122610110881991) (lf 8559928838321111941132) (lf 122610110881991) (lf 122610110881991)) (lf 114852565098911132447113276) (lf 1135030262339436640))) (node (node (node (lf 11074117765) (lf 900805692213231644) (lf 11074117765) (lf 11074117765)) (node (lf 135801968320663) (lf 1130481581190922252) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 81369229623316) (lf 6376054815) (lf 6376054815)) (lf 3359035)) (node (node (lf 9961376916589078724614) (lf 7822320294045380313118) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 98531217821732469624815622) (lf 1130533259983028262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 8560181070686570725444) (lf 15638257831) (lf 15638257831)) (lf 3473789)) (node (node (lf 1261056277933637652) (lf 1144013269854748716) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1062970472097464460) (lf 8559928836122088685576) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1135041812513980596) (lf 109964249595948)) (node (node (lf 57728185999399) (lf 9298059833138968330294) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510288981) (lf 738667310071709708) (lf 6510288981) (lf 6510288981)) (lf 3162371) (lf 1008892084880637968))) (node (node (node (lf 11208302727) (lf 1008892084880785436) (lf 11208302727) (lf 11208302727)) (node (lf 499755) (lf 1130531059214909452) (lf 499755) (lf 499755)) (node (lf 15101321433) (lf 1044917583901818902) (lf 15101321433) (lf 15101321433)) (lf 3375433)) (node (node (lf 10134659219) (lf 9372080983420424912926) (lf 10134659219) (lf 10134659219)) (node (lf 48933166964745) (lf 972885279906660420) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 9076861052532334362712) (lf 15906726091) (lf 15906726091)) (lf 123151745310736)) (node (node (lf 85837127663780156267462668) (lf 1008923970718318636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1513262256791027728) (lf 8560027915313891016712) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 135805189939383) (lf 139646432993326)) (node (node (lf 11068532865973856010252) (lf 9371900862525073948744) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 761931) (lf 882782498147827724) (lf 761931) (lf 761931)) (lf 3162383) (lf 138546786926608))) (node (node (node (lf 9195012228) (lf 8265096193911231774748) (lf 9195012228) (lf 9195012228)) (node (lf 8389107741) (lf 85222083723284) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 1071946878650089508) (lf 1925283) (lf 1925283)) (lf 3539285)) (node (node (lf 954862087049461892) (lf 1135006070465789992) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 128107668906183) (lf 129752774836304) (lf 128107668906183) (lf 128107668906183)) (lf 1648378493627318318) (lf 963856087936163868)) (node (node (lf 303139) (lf 1135017065582231598) (lf 303139) (lf 303139)) (node (lf 134704738771155) (lf 891787498379329544) (lf 134704738771155) (lf 134704738771155)) (lf 7852597337) (lf 1008918473160097859)) (node (node (lf 1482805) (lf 9371909876321398472788) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 675618014800035854) (lf 1728715) (lf 1728715)) (lf 3522845) (lf 918834384642424848))))))
set_option maxRecDepth 524288 in
private def p21033 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30e22b7c56f1931174e1c28d9083671b1431f8266804f06cc013806116ba01ac6c940278366009c6494493888a118a0bbc5190ac1009e0138c7900ba31546d3830b0111009e63c8c8b16ba366c63c8049000a364c034806318de3034013828f026630e40bb80c90caa2efc35b8d8b0c9a124a0bbc4b7037a0604013828f00fa18442e885d319361ae434983a50c9e185c2498d8d0b660f4c11381770241124e2498d949b5f119415e4081806e02026d6c38707b1369e0988c90836706cc5ae8da719250ad614a82b49b4f31e4044830b192204dc61c8d9d806e01fa6bfc64f0d7201646d34d6b806a01fa259c035010106ce64984b31b3a06ca309c229035108be14a80410c2506ce6458d7f18f201d40d9812d0266315461c80df0926362c5df80c91a5a30346378171045e047c1d28c9a89270e141c38493190908be026822b1b1a1864324865d045d06ce03a81b28cb712f414b865a836706cc6ce8c8a8cb70bfc6b5422f809e352a0d9c0730366326c0278d2d18de08bc62a8dad177e03246068d4b0cb61a4c30b8d8d044e347a117c28f045e0e546c68d859b0a196a6d6c04f0caa1adc3268d7f051e36b463c4613866e0aca0d9c1b3191631e46978d9a8af3112420441b398f2366c0d98c6f18f204b40998c5518720e942bc8d59177e05c40648c0c8af3009c147804d0c26363411382290af1184e30986b90c9e36b6096813318aa30e406f803d02c2365407d4d2f852e12ec17f8d2e9b5712bc15e4d9f81260752308c04d045606a430886b70b9e367c03e4493892632626d0c51d04e508f611e82728967324c6d084b29b5312f417d849909b136866d08c789b4f195c6a54da5807a058404880ac9b47058407d4da1837a34b46374d4f8302013425a8d4e9b3f009c6cd4d91852a36422bcc13318aa30e41d285788967324c2598d9d98f2363e6c78d9b827232426ccc5ed0c05363e25e829705fe0b2c1d08c9b0ae631e2259cc8b1b1e12cc6494d97825a31526c8c0451b2136360c084b7035112ce0138d8d193612cc69f4d9586d60e141538c849b1b363463781b38366364e62a812d18f106ce25f8185047e06ca6c6c04f004e363403e4027804600ac0138c39190a0e1414a84991b230c1415a4d8f9922161c63c4d8d8baa192432e8d4a9b17058401e85b29b13001400a84a307060ad26c3c5650ace13046104d858d26185a6abcd570c99360e15e8d819a7a1a8a6bfcc91027231e215dc28f057535f61b782a69af70f6416083d29aa300f40b08d50872b12cc1ca82be9af31a4c2e94d7780ba02126bac0350ad135ce24b84d880ab060402a4d71807235be03080849adb18542f1c6af0bc535ae1d182ca9ad3001408f4055895a01540d44d6788920b041d44d6587e60fb42d84125806a01fc00780b08243049400881209ac7060c01f81968a8b0c5c1a445418a8a11b42a04d618d7e18963568624812b0d3c1a38095018d195632a8d4a9abf074c0f44d5d811e02b229fc519094614fa6adc0a317cd356606f811e984b161461246a98c921aa26abc6b70caa0af26aac0f70445354e04780c68ad3023c05845658aca11d42b441b5899206d231ec6b30c79354604780ae9a7f013c69f4d4f845606a26a6c0130905352e25b82bd851e0af26a4c28f00b20afa6a3c1f504e5351602280fa9a87061426284829a831a7c2e746719a7a19c269fc28f057a01f432a86b70b9d1ac617982d9144d081e56a8207151d19e635986788a3f120c2ca851f08111836001860d0d6e16fa2e5c5cb0d610a9614682a49a7b1adc32a451b8b2a146a69dc28d09160b94152451b8a36102269cc5390b4516ce06f80fa816b114c2d940b38166001c05a4d3786aa035269ac42905520cea68ec593089615742d84c2982920a0c084816c984f14d429784828b4b164c22385b1098210942d284dd020130862238d16983f0e6c67e86048b8b10bc2d241018b22168c2d28519093a120a07ec0fd00120402044c089000a021a2e1c0030b8a170a2f9c6b30be515d626784cb0aea307c6148c1b074e08fc2b385810a32309a60fc4cb0b1215fc6108c1f074e3472699c4990561064e24681929a630e1c1e94d2f87420b2a696c185097e06c268ec23f1a3934ae0fd82729a5307d41214d2782e2031c00b811e8af3037c09145758aea30942bb8c1a8aeb15e42ba8c1c8b6b164c2da4d25852a060c0238020843308641394d2388521022690c4a7008e0aca68fc171023a005c063460f8d72183a68ec5190acd038607082729a37108c68cc3170675343e20f841312c9180668786009a2f164c2d94d158b2606d426284c90b69344e0c281b481c7038c08e4d11862e0d32687c6c50d2903c607a80f100413436214838c9a17061426581b49a13146429e4d0788460cea682c4251a0716442d24d018d72193a340c6c50d0133fe2f686968c471af43114cfd8b961a1267dc6330d6617e22d7c5930b5d33e632786b90d4917de0c3818904e517b635e85f68b9b17342f646318d7a18c214dc2990536102267bc3b306c60dda67ac147083e056a34fc6b70c2117062e0869f08cd18b6356862c8c531b143144cf381be0082678c367071d1aee35e86ba99df1b1430046098d3a1822361c6c50d8533b62e685fc99d7051c04f815d19d30354272c5f70d7a179a137c4e504de1022673c31d068d) (ReplayFast.packedGroup 6 0x31ca06dc053004e02241668c850cae196468085dd0bc619cc06d8105193a0c1c64480a7178600d46b5800f024a02b41908161187a00c4151836b02f60f4a082c105004d0a8632c86730cae3404150835906d611541e94105859a0414642865d0c32195c68080530bb6184c63d83071aae31d401a8d6b091600442ef8d3b054200c41b58da3186d176e2c28c50820b014c02e8c911a72002401d8123044e2efc0df8d5681b7022415c83b1061a00ec69c858318b204c463e4003804e0224166800318e631b4638806105fa31aa001c0270112000c06d8105191e0c0464e4105989e0414180858518ed041662b8c8d00c235ac5e080cb0209036e64880db01962f041808bbc800701440c08089059a009c2c18c8f00c20bf46b5807f19122f0c2ed8023006e022c1948c59000630f26c4cc8f0b1231da68ac3271a75320e699835c81b7036c638cc6d060231c206dcc4f00ba060402880db0602362464740db80a2060464e80db1781313e62783011905313e64682fd190d2ede2c28c7a8bc331b463885e1189e04c463445e180ba324469c8bb70012008c065811f02ce1782616c1610159029e06580a6981b30b4018836f0546177e1908124805b177c0164bc58a262f12016cbb1005a30b21adc42308c502fe18b8338814f022c0178329017e029c1ad816702aa11540be410580a230340828d149b13036c5de4d15851a01440c08d14981b022c60686bc9a73017403f4d0b8d26124a635cd6b176e032c22d8c6b176e342c69c45df82562e922edc5db1785036e146808b0d7a00bc06d864c8bb70ca4017808b01960a342ef80db06d60dbc2ed8c3d014e00dc0aa85b28bbf0a34065808b0652036c2ef46118c8a17d2001c28d01ba0dbc00185df8c9a0a8a06dc5df000602fc06d861099070c1c6414d858b0a31a26c1c423067135f619080b09a2b022c0178d149aaf31f45dc8d5718e91af601786bc9ae711440b944d9897613626b7c229177d05de25d81769a2b345435e4d6d87fe0cea6abc02f0d7a12ac6ab4d4b80be1ab269cc02f0d7a0d6c699c6730ca1349e24f86849a43114c0b94d1f86520a922f0c053176e31ac685808b017e17842f18d010cb236bc1524d1580061932606cc0d017d342e5db832918d533ae0fa821e993733e464b4c99992e122c01886a51a020a9a338c6711909325e24584d2992b130c16546718ce20d7a5dfcc850d8b361464546bd865234ea016c02d06de0ca415146b9893e0aca35bc52309051ace1fb83ff06911abe0608d6d034d1ab626281b08d270fb434946a1888a151234ec4cb05951a4e1f883488d2309ec675468f807a2efa346c0631a4d1a2e0318d1e8cfb061468a426f8b2e09ba1cac28f0729064e0bf81928c9f164469c45a58b4a30820adc14702b505a60a4816882df05240b7459f8b1a167a0cac17f032905760a3815c82bf051c0af4157828e055a0acc14702b10a8614682a085470a34151416d829205b20b5c14902d506ae0c081aa857f0a3c15f41a78302069a2d6c58f0b59192e174864e8c17192c30545ff8c9617fa336c69d0cf9192634e866c8b9319242e445d58c9217522e3c6930b8d16fe35685be8cd71ab433546638d5a198a30ec6ad0c3917ae35685ea8c671acc31946438d7a190a2ebc6bd0bad199e35e86668c8b1b14322408d8d8a023231cc6c50c7119ce35786728bbb1ae42ee40038d6e000a233c6a108cd0fae34883ea8d131a341f546478d1e0faa322c68907d5190e34583ea84cf191c13346418c86099a2ecc64504cd175e3208266811b175c04645bf8bb20232001c5bf0005171e2e380028b9317240014c9380a636aa648c05d1ad5322e02c8d8c990b01646a545c58b22171263cc2951a65148e2ca852283ab061c0ea45b18b2616c20d8c185036106be0c281ae82cb05340b2419d830606720ccc1830331066e0c1819a835b06140d642b7852a0ada2d1c5910b4516862c885a085970a5c16541fd831207f20cbc183032d05ce0a781728b4f16442d342b3852a0aca158c2950561021e26380868c7f061c31f4c6f80ca34b205ac593016931560368d0a98730a546904477804211dc0d84c0d8bbe1932327c0310c9d2efe0b08b5d81f21aae00b80ac8d53017c03f422f893e08ba2fec5fd04ce1a7432346198c921862309c1bf0c251a1618b833e8cef360c269465b862e0d1a32ac6bd0ced193e146848b1af90a9e14682a6835306040d44613830212b4309463f89c2367a013c02718f108fe064807c836b01a40c2823f036915be25582bc89ff0e5c1f586850d661a3226dc4ab1b05009e2c28026874f175435484d2869f01ac32d4087852e01ac1d382ca804f0d3c26d8c39006e021c01382cd1ade0d3a26dc4db192204dc63c44db9926021c1a780611a5e326c63c856f1926021c25e8027059a35ca1a7cc79010e2d741a78b5d18f2324c6c78086869f01ac6cb4087810e0d3c5ae805f18de017462a8c790452322c043834f16ba017c63784b70302016c60680491926144c28a8c97192a078c26d84ff03550d3e0438c8b004e0b5464282cd05be32446c48c990afa31e21a5c34b07f20d3a308c167023d177e35b85de810f31e404385871921021e01382cd0c22021c5ae4611991631e40138c9305aa32142e9861089ff13fc30c86490d55174e24c85d28c2f113c14d46118266)) (q (ReplayFast.packedGroup 6 0x57a480c67702751f6633585fa8d4f12940cc46778bda17c2325c043032d185624d81988c1f06640cb8469000a06c22e9c0a3017a05bc69b84e38bd6181a1a0c06319e506ae6a38542832701940d54029891a00a42e885cf0c1e1a7c0c98195068209d40e984ad009a0d040d481ef050207a431685d8888f111c2d84219800e024c10c819c890b0194356446b807e066a1d1c4a70ced0e7e28e81fc871300140cd421d8086129410e819c809f138c0ea40018002013c2898ce0809f161465c402d88f611ac2a1400180023384671864b073e0e2464f848d0952134c5de8c67073e18545f78ce300023384254864b005a2e3c3538d79009d08fe012804b047d0e264808cdf074635e4353839f0c2a2fbc671800119c212a4325802d171e325c2698ccb090a122466e804719ca174c1c18cd507120ad21d1cbbd18ce0e7c30a8bef19c6000467084a90c9600b45c7804f976e0124026804f1956335466e805119960e8c3ec8cde87470e8c17c869c8fb300b43ec8b8e976f0e7c0168b8f0c2a2fbc012864b00fa033c66e490180022eda33bc04705690e9e01284a9019e0e9c03e439f800233840168677171d0e761cf839d081118560008ce1005a2e3c30a867785e6337230ac00119c219dc64f848d1202338c254864b005a2e3c26986a50c1e06540ff868f0c2a313233bc03f0ced24060168b8f005200ac64f8ccb094e30223ecc139197119de0008ce1033612945df465d895219da323c3330c3319ac3234495892a0a9230ac1331971178e24a8d1e800333742f18ccb005a2e3c0008bef0c96033c194833d0fb5178e30c800117de192c671802d171e337406787d905f63354257c4af0ba700940678d3e834f07d412240c186521f6a000ccdd005a2e3c65c8001195631bc61580cd178a2fd40168b8f18de30ac025864b19c60304665802b00fa173c69e8c930cb903060168b8f0ba604cc62640019972192c671802d171e01342588901185603340f181a70c2a178c0608001180a0b9c17881331996337c2e98c4c920300b45c78cb90c96023c5e28901181a335417f8bf4981b192c6b78c0d18cd24060478901181b05c4605c063018d24060cf8cb918ce091c1148900978b00b45c782db178a3352604c02d171e008c014819b193d3016258804d019a078c03e8d41034d197666a802d171e301432e8c66980b00b45c7834f19722fd609c8cde8c3300b45c78bc50c3233525e2c02d171e36a466582e719b9192e3258ce1005a2e3c5de8c67178a32ac0de8cb8978b01a46964bbd805a2e3c32ec12d1971192e0168b8f039232e230cc2db19b9177e33c86888af300e404245758936066a270c3670af10afe2148684857b360415f402d857a138465585751a9600b41a54081894e066a016c4e11956017c0168bef006a020c1808bbc805b0204626857518563374065808905fa0c041818ccb19be3384016864a89c3186466f82bd010231342708ce10cba01742ef8ccb00620dbc044830319aa321432b8d01054e121424a8c9f178700e40cd465d98ce020462686190256337a270c4e10c330af40408c4d01120c1c180830b1996335466e8ce10062321432b8d011a761af4190812517dd184e01c81968bbb112468842bd859a0222040c2bd19aa01842ee8cdf0602020215ec0370d5232ac04485dd19be0c2c67085751856014c25582cd057a197430c8d9d00ba319c3098cb8977f15ec67245dd806e177469c8c66977b0c0c2708ce0976f160c67045dd826232e22baccb90aea177464f8bb180b6178601c807e8bbb07140db8ce118de32aa2bac05b0bba15d4665803b060e020a2bac5dd0bb602241668301061633546708cdd095615d22eec05b19be177462684e119c231bc65585df199600c41b785db0072327c24a8089059a0c0c1538d7f19a9177e01d83090105177602d8d9c8bb7016c03f4575806a01445f744e199be162465c4389859a0be464b8cca868312b40e081a6867b0cf41f8834083571314689405199361af2001c089000601440d58c0b09c22fd4180838889c30c0c60883010ae90e266078131180d0d7e09b8ba480a3000c02882a380be34b2150c4e101b5014602881ab8572000c02f86ad0695029e26481b080a3000c04482cd004e06ac1d88301189e029c02f8d6b177a032c02841ab811206ac5db80a68357000c02f8d89020b132c0d840dd87120ada06dc09103a9029e0538c8f06163232053c30106063272028c6bd005b0ca4641400381120b340138003180a014460580a7181e0c2c1838c11181200b419485df1729029e2c38c0680a30c041818c0f0b063042016c48b05423212001c089059a009c001830b06060c242f0808900060c24181830b059a009c028802d191a321c14784b7190a195c32c865d0bba178c3398619014e2f0401a8d6b1922003c62b8d7d01b603746168c3a81bb01440c080dd0062170c05c81ab045231ea06dcc850cb219cc1ae402d81120c24166802701b612dc642865d0c32041406582a306be00b401b807f001e30b45d88131177100b625b8c850cae340432e861901960d7c0168c0d026204ac61b402d8196321432b8d0100590d7e028805d192234e40048123044e06ac0f18bc485472eec6488c53026231d2082c0db004e02241668c850cb219cc1e3835e81b70224181858718ed000e00180db1b0a) (q (ReplayFast.packedGroup 6 0xe9a549c111150f10fc0b64a7b883e32e253bc0a303b919260ee83330c92189a530c5030a0e120a51ec449069928ce0518cdc8433054c10c45d3850e174a26dc2cf09b5286e2168a1a8bab11142ea42fd85b20bf2517c4ad14790f7e1ef8c9c877f10341df405185ca0142357c3170d5d05ae21f816a829709dc5df408d829602322dfc14b0b7d13d613d84f4945311146884495888a0d6a232c27f08c90e562118684806700cc24a40dd84fa314a02bc0570729020625180dc808f011c0404a1d8866168a27ac41d09e9286e08284a1033a03d40b24a0f882e03a413f815a8d6f106465c434f883a0d3a357cd270675197608c8d728bc7307c0b640d782de138c06b45d5869a0fc423145d1887e042c0b645cf88a616c225ac5090169119620f815c88070c5c11c833e874f04240b4423984720d321a7c0a102b908e66a98067068d08de11c8261046d037602280dc860710a418b84e085fb016432e42fb85f628bc2c28a2085f71454012426f80b60d22114c0151a9905160738156820b00fc63b40c1808631da03ec02501821454082811d00f904161148a2f143a06fc510407d880e041463b800507fa01f2082c0c1020a28840a28515145d0416082851504dd04160608515020908fe17d8a1b143a06dc5104229845208fa17dc2fb038606f454f42fb956206e4551426f959a071c55141058392041211fcacd03822ac2114c1c9037a2ae20a2c1c50392286a082ca2f03862aaa060c0c100ba05440a683fd07ea053c08f808902fa0f3c23140c1820a00dc060814d07fa0fd40a7808902fa0c2c23141058a2a030401c8105028a2b3455581b7157105160a281c5037e2a7a0a2caa303762ac2082cd4b028a08a45498a7f0256041456442299a9600e40e28a7b020a04dc553414595362a1c0948acc81830304566808b155606dc3548ab88183022c06081c503761aa455840c1954606fc3548a9e811700e463b4025804a2bfa043c03701f501f6356834c804b00940258a6080ab054c0a780c68097101c0a683f502a602cc0568041067100a605b8348804b012c53b8025023a2af2012c08b14660154012808b1466033c0258a77080e0fd404c833f02a2054c0148d2501822b92014c0631af100960458a33004a033c0258a0f028a2ab40438b1105e6071c2468229157a01341d3802900f908a60258a77023b01943568a28810f012c53b808718de2af2043caad023a2b94043808b146606e4114408789320a540458a33080e0fd404c833f07fa09ac20182cd05b60bc404382b318f22bcc584826f000a002c25e8d2f07061ada114c08b1466013401280cf080e0fd404c833f029a01f42e78d3d1a7e0bec6428af2823b022c5198025019e012c53b82e70bc6194c63785d5157a01340dc807c8117012c6c08a768097047420383f501320cfc0258a3307fa02dc1a4808b15ca0ca406582cd06062c4464186bc823b101c1fa8099067e012c51983fd016e0d240458ae5069a032c0a6822905ca34fa045c0610076355c17e84710565012e05b840707fa0d34568804b0d5a01a40968a9c80972af40258055837a2b42025cabd0096032c04586af162e021c11f8d4100a9021e179822880ab022c065804b157a1abc58b8087153a047402a82298a262c4208ec22915a1021e55e8025009636141a7823f0ba2173c6808d3d190a2bcc043869f0352089c08e408788ca12b425a8b11163a021c17d8d1f15c90d3e16d82f305e22bcc588834f161104762e78d3d02a2053c6428af300d60472357c1e309621aba6c2c0b7080e0ff46c28d8d8a260d326c4c44102dd361655e81c1162136060a9814f00b6031a539c4c7059528f624381c109a528a620383fd00da0d1a082c40707fa0224180834680db01b40824a11947a284406480cb1451284650880cd14ad28f650a8a3d019e29ca6bec5b70fc112be16d84ae9af32a740968ad09adf0a5c1a34d5782a2054c14a803b004134fe40287b9014a1f924b5c0e712d51f8e05287e288f711ec27c4d3782a2053407d4d2d8b56276a239c47309f12b6e3f2884f0142251a527cadb06560c9c5274adb94ae0cb456d416b821605aa327c42b0c9d13d6052815c89e313c427a84829a27104c5df4cf38226045c0104ce586ce0f341c64ce3852a0a6419c4ce189e613bc2414cdf8a6214dc2414cdd80ea036266ac47508d2150a665c413197101e603c80d887ff02ac0b241df87fe0fe41d641db83be097c0ed4cb984f6027c0ae4cab99862e1c16a8cce873b0e741a44c9f8866340a64ec3e706460dd264dc4e71a05324e27b8338992315246284c8f8a5214ac4ee4c8d8b7616f44f54c8980ca06b234ec0870d3a090a63dc6330421095613a818d04aa085a63bc4a1033531d62278d1698e301a40d6419989420662636c58f0b1a27aa635c1a103c9319e3138ced02bd316631481e88cdb066431bc4a50942169a1f4c2130c5e18dc0d9866d07d20dda1dfc3bf06ed315e0e981dc98a713b420d859e989f188c3188c4e98a30d8c1d9839a989f07741328212989b07d411142b5893e0ad261ec4250b4530ee31e8604898b13140d74c2d8bfe19fa615c3670755303e1638482981b06841194c098a4e14a44d04bf5898215825f7c4e706652f1628d8542977f039c0ad4bbd8cf20dca1bfc37f08112ede0f781b28fb31f641984b8f81da) (ReplayFast.packedGroup 6 0x27c13d81d309ee27b42fd85f90bd6189433c80d501a207742738d03081601d448d8921064e05fe07483c506f502ee4ad841901d202e627b89550142373447485fb00ea17ac068407383fe02dc05d80b90f46074c04f827b0b22053c2fb84f713da17ec2fc86250be619e40ee81d709ce124468183ed07e2102c0b9810300e61e3c6bc407382fe03a41e2813d06ee01d4039829306ca06523d1c0b712b6106407483c51ae6040c27b89551b9a23a42fc80750f4532160f182190a72149449a898b013e106407486b7078a17ec2fc85eb0be619e46e9844d190a05cc6c5c0b701a201d44774c858206046409f825112e9280e21483388f4b07d44e647a38be604f20f1cc5303c5183612c8140832b18340ca41e383c6176644485b71115037613e80dd1ac229da0f1cc85028e34bc0e9827b013e078c3d18a0d1252163c144807501a217ac2f385fb0bb2188c0ab81ed1b66075a3d1c09f1b5e1e7e03a8db883c705f46428d2f013e074c05b8a030a7614cc3d2879f0f4624a4530845104b234440598bd903c62f1c3d4c06d06951e9613d8a7b0bf6189453b85b70f4a1ea46f089f8940702dc0be8d2f0a4a280c4948a0100ea35cc20c80e90d6e040c2fc85f30cf204ec67b824d1b4e281a501cc85016e05f42928d8b05120e2432e8a029b1705f46428d2f04f6027c0e98a7b0bf618940eb818b03ba139c53b85f50b1a02dc0a381b303da087c2db89f91ae616cc6c58045067937862288a611a21369e32e89cc9a5f25942db8966990b05f429289970ea61d5c42f8935190a027c2fc867911de01d46d780b71a5e14ec29985b7133202d42808505090534be42f841f1316374c074844d02e6040c08c8901049a25d268fc19f1b810e6e03a80bd01a10e261408289139d097e1438cef0c5205bc0f484351b4d086612f839b0a6e14c429c8ddd03a6164427b80b31a5e222c41a8d1f10f2211455e80a30c0e17ac31680d103ca06f40dc8b9917720e2410c4d2f89ee37740e9859104f6027c4f685f50bf633bc31485eb0c4a07740eb84e71a060fb41f883f50bee34bc38e889d1bc207940dc80d09bc302dc6bcca61069934be05e8abd03ca03440dc892a93db09ec35b89ec8737097c29b85310a721d4c3ab898b073614362868c748737217c35b85f519de22c44cc828b088205b40818d89016e17ec2f58681013e1d5c3a98a6109ee2614697807912fa0d2c03682c11b8226444ba854d06c60ecc088839a84bf215c27b80b318a613dc4aa893511520a1c4b38abd0c0617b41a7825f0c0e18b42f580a1126a22a414380bd0a6e164447480d103ca35e40cf81a103722e644a28bb91b82018c10c4ddf9906075a6dec5ff1b7901960fa8dc100ca09126eec2870512237224bc49d092e145a5b1c5b711b92d864b2809f11112d665b08b59038a2d8a1c6c40107e60e326edc0cf167937662fa828919de2af26ebc54d06c6178e21f85e28a1b142c28646778cee050a6eac4191ba935366a689209bab03a40ad4db3831636ca6bcc34f0142097c6bc4dd39316217c4c880e919ed37466ce8037002203ea6e7c44f1a2e16c4285831a8a1b143466f4dcd814205626e5c27f069d372613f8cf49b8f0b0c1a54dc586c6178a6e1c2d316fd37060fa82409b7f314c6dd4dbd8d82167a6ddc5b7133136e62db892a843308640634db7858236ae2248346967f2ce459e81c5167d280e504888b1406107c50780e91b5501962648065036136d627d834a9b63016c6d8807e9b67039410f4db1800e031a6d7c46509ca03426d5cc2d19ed240613f890119e92d0e31c85f496832d0c2cd8b409b4f13ec68b4da38a8e16b26cfc10302e5366e30380bd0c5a079258bc6290c72079c2d5823283d707ac13281e503ce02dc2d58b1702e507ae1188233020616ac0b980b703d5365e08c824498ab042411a4a9f885a2a7a262c4c518a936562208c289b2710c43424c5598aa32241a54d6f81ca35ba6c8c1e504ca08c20c9c4530325363e4cb88db074e27326a0cd411399361631286069b0322a455e89349af303440de81e49adf02640ab440789ce16821f2c99712ca074c1f284b511b501e61a9807887cb33bc05e840707ca05ba6abc29b020106d60c58220832706d40c98aa29a9b262c0d089c68b8b02dc0f244f789ee17126a0c9290342265a697c8ef017a2272693c2c1069534960c58224880f05246778629080e06ca55ec4411579347e41a80bd10bd32762e68626990b24d453d885e83c309940f0823287ff0a1c0b740f381e60ffa54dc0bd050e2a6a641c6250bf531e643788450342303413281e498b3354c002856898a7113c60fc5091a2d2efe122806903612c7629e8222953b074c54e8a7a81df03bc0798020962f040c11b4b11808e087a555c42915552c26154833c8cfb0dc464c41b5836a19f40328d208327064c33e806902e52bfe087813e95e7272408588bc8a4707e42914ae58442088c021819a95a31d143a3848283ef07dc0104a9d98b217d2203c1e5045a05a218dc55b15390c6618c831b03a9012e1fa840700960cfa566c03f0ae92b260fc8272957b02f40b749ed90fe0d3c4f64ab9853235ba558c07f061d2ab602082b68247005c09141ad80be06b2555c2a906712a9e04981d49547114c2da4a9f81ee059254ec555090529de2768a76953710fc0b743a7817a)))) (q (q (ReplayFast.packedGroup 6 0x10c11041b582c206d23cfc00f000a02c23abc441051605b23a9c5390856169a3a2c28b1b111c7626a82c3061d1c1630b8039043d1c06087810911a91afe1548d0c8c3f0c7427045b5889616d230dca9f01ee06d2118cc3b0461185e10f81ab0335024e2ca8ac8809f024c02743599a660d6201acd6b006a003c05640f3886203ca304c36707220e3c1e6822e8bd333bc314816903ca040c2ecc19f0481143629c8d548807181412ec5f3027d08661a6834b063a303a0dac1ab08d6087a0d7c525036906ae10f84a50445037613e81dd1ac2167a05cc4e70d0901ce06e8abc80cb01cc0a680650b2210cc50e80b90bee164430b850c817301cc0ba80b91bba019450e85310866327c3278591029a13dc277821903a617dc28881ab0e3a233c464889d19c20f14051807504b206bc06885e50bd218a42f981e50282067c0d081031b8222f20d7c0b7035d06ae28a814d02ea08646ee849d09ce02f412e81ab054218fc0ea8165001e08746ce84031236028c271cb9f0b0a2e62201c075167d097605e81d309c6180c30386050c4617ac316863d0806028c0ee80d104ba01d449589070a96042412882348433377424e88a912ce256c5688d81078a18142f98219035618fc28888e900ea09640d7c1af069508664a2810904a2050403a88e8817301940398a1d0a62327c3278175126a26644c583c511620a2c3ab875309ee33844c280a30a2223bc03a8259035e0d2c05b80b91b1106be6bd82c301122daa0b1c43f076a3712032cc5300c90376304826680cb01cc0ba821900e605d406e861f00ca05240b181ed03ea1afc0e98ddd09c61764301858d04fa175a0b1c22109422b92032c61f00e603740ba80651162236c46e8ddd00e605d444e8075035e07d4110822315ca010c0b081630936186c34288c88c37028c2768bed17ae2cd40df86a9179906be44e8075117a0934458889d117a068413e81d3035e07b458b861b0c42072c53b818b1192089421881610d0906be458889d117a06841118ae502c2058c2348685035e23240518bc680cb1afc05e807302ea377430f81d301ba019430186070c0a18b431e81e909f61c040fa822115ca126c28b47018c4602f40e9814900e617642c6827d14ee175c20181ed0442088c02381610679019605e8abd02d2138c506892b020607d403a8dc100ca091426481b100be2d0235fcdbb132d187e6298d2e81bb314c039817501ba08665b188da81bb01cc0ba8525043203742738d2f0c3e026454f80a3017a074c6ee849d0d7e07d428887010c0e18b40f2819f1a12090a380c0bd157a2a6c0b489f91412040c18b806514791afe05e81d31bba138c2ec86030c0e09f435d862d0b3e079420b8d4c8c3f02f40e98ddd0c3e09f40ee86210c4a33bc35f816f07b6167a24bc3c3053e0dcc1f3832e81bb314c06e41eb863209ca06ec07301ba02640ba8d2f014607ac6c988c883d7037469780a30432074c03981751bba026454f80bd03d607d438086070c5a07940f4819f09f6090c28c84970a791c0655e8d9313f107ae0e98ddd0a4a17646c981ea8807246c20189c289c72af41d389ce880704240d0824d1b2103766298073043214940ba84e30c3e074c06e870116c601cc21884e30c3e074c6ee80bd0f3e03442f28cef0c5205bc0f4843509f6100a30fcddd11b6283430f89288e0337744fc88c91236187e55e80bd07c9176646d8d8f1a82366a271cddd1152259c47480bd1b020f9603a80b883d703742db89f88173138c068407380e607ac2d183ed0b42187c0f580730b4213cc05c88570b4610bc43c80a301661c14380888b0a22211457281f903ea338443783e50a96093c5ee43e587e20fb42638346817307ac039864f0b4213dc27383e50bb202e230fc5111a2d176613d809f03a627b41c4cc8303b902e603981eb0b46102c1f883ed0b4213cc32787470e8a256c57280e9017202dc1c443e580e607ac2d183f107da168427b864f126a027c4f685fb0bd614446c5834c871307e46bc41eb98a607aa119c1191b8107ae2ec8219028e01cc0f5896516c209ec0e9823303da0e243d2896503a60a040d9858f07ca28321c4c27b0bea18840ab861f03ad08ce13d82210446062c072838883d708640a380730b1a09fc0f5809f03a629ec2fa85fb0c4a075c0c5822103da07d40d98281050e08cc45e41eb84fe01cc0f581f50446039467a85f90be616dc4b38d1d12be23a41de87a384b201d40a141eb843201cc0f5817c8f1f027c248c1d303ad0e266ef81568467051c2c6827f03d6027c0e98a7b0bea17ec31281d7031608840f681b318a60e220f5c8e9128a01d41268281034212440f6878f0c7208cc2a385cf03d6259a3c7c27f0bea186c67a81cb0c3f039469241eb850218a431c845103d5124613f82210446062c07281cb19ea33b430f42199b7e265a0f1c0411ab903566a980051ab901ce6298072817709645cc407383c614dc2988539043201cc42f888b10fe0a241e280bb01a905c60fa8d9681ab217c42b84f7016621e4051884500ea09640688b2b17a62e642f28089061605c403286290c722f542b88c78817716440a785f7016e35cc43f83c510ae1c1427b8a61016621e4051884504b22f645e985ab07a60e945ee407383c6086429b85310a721494642807301aa02ea0bfc41902fd0656193803281ab) (q (ReplayFast.packedGroup 6 0x5dc2a3857d0e5e249c2a589051bba090a2bec5470b2e16542c9826d0a92153439d89090486350c6cb4177894a165c2c884f90b262c4c0bb8000895f0dac2558c9884570ce42c885930afa08ac19486b0845715f425783390b22164c11583270d61240e2558c968457087448c822b14ce04144818a4c94cf2b4c2c08b1292332c6c0828a668457087402189190b220c9c48e859b045515f62be84ae950b166c48e4a458b22166c489402f805e2b5a2bec21d160615f45634a19893611ac5314919893611ac63b8a629207160452f48f986c6177c67b46c58572365a115cad50e56165c2ca826d0306126c24184bf0976090c5608b1f0456240a2bcc591123a164c2db891e895f12bc54288f906720cec1f9840107220e3425286c50af22a2247cc32706522a2c0828a448d8b164c485891f079a24640bb8549152115e6255846b00a22912257c339150a1b142ca85910a7a2a1415c833b0b2e16542c8826d03062a3c1118579033a003401c803f090628641878a45095e12e454646c587e616441368401094212940d58a8b151e0e441938917123a14b447c46b1923e16dc48e43a3894a0e8a2bcc913121a14b447b4571837a353a1d1c5950b2208741d144a7922a16dc48943a3871a14f219dc2cd094e15c461c833b07460b6c16a8adc874728ac1678a248677129c166857118720e8c5138ad905ce2bba19cc40507e60cec08283388ae315c4566840507e6011c19d45718ae2129c1d186c5146115c61d184a70d6228ac1708aee894f129c02d83fb074610141a444a7859a15e21d1c2cd074635c46f143a39b8a12f41d1804715c50e8e6e282cd05ea15dc1d1857107f60a5c0c183f30b2e101413884a70a3e2c3c1c1857b163d15de2ca859315c215dc6e68aec8aef15dc5614de38306371451284a707f60a5c1f98597080a09c428f8a3b097a28c451582cd07460bbc51683830ada28e26e2cdc505ca0bb41668d711455371625e8dc514620b346b844bd8306126c25e456b8b2a164c263856a959f2b3c5618ad50cfa2a026f0c02b1a29369e2cb8595052e369a6eecd43068d0e961d285950b2613242b04dd38b2a164c6e6c4c7074215826e2c2e715f91b166e28af08ac716542c985610ac60e4c11386c49b8b0b6c57e46c58d8a352225ec5970b2a0a5c25e4d6d807e15a256bc32d054915ae1d0856a891716142b88ad689132c142bb8ac686b3122c2448aea832b06541938358885310a46b683909ac303a412e8dd48807042461482490805348e18b8d229a9312dc6a449ed802227b267fc15919fe1172678c421079633c20adc27702b52cfe59f8d609a2710746e64c4f84ee344a1cec44907391a7613a8c4e80d701ac34e4dbf96f20b945c54dbd84f6057223bc18508ed10e621c843b086e23626ddc43908761f4a034c0691ab10ffe05e83fe9b730fec202834c9b6711241d54daf801e00140564d7d9afa1f7a6d3c4cb09052ab619b8aac802f005c00480b09b3710cc2d342ab861e0a5415584829b2f0fec20283469b2701dc0a044cd858613326c8c5bb1af5363e1768cc09b17053c6a34d8988261a4236cc6d906a21b5a6c0c4a109f135ee40b8351101930361f68c0c9af303ec30b447b88da11ea6b5c0a1105511ce2348472870310442078814800f001c00280c686ff0e041bf4c818bda13d2527cccd19ae0b845c24025949e0092556c49f155931ce300816c98d3028c04f883096b3164c6a341c3838631a45af81bb038e2d62634c1c3039206fc5ac4b5f96b6070463441c396be31cc0db81c316b131ce65181b916d92d7e63e8c73037a2d7a568c52715a107de2fb81f704e530361f88346963b0a046064519844614640d58b1c8247003c0914c7f98fe16ac6404d53850e1742686c1d303cd326e02381991ac60cf262ac3f5193601f2612c42b184e168a60dc3bd0216100c2e84b418a562d02579c2851a191c063808af294030a0c62a45878b0e28044da45878a52354a2c1c587183a160c60d45878b0e3092114cc7b0452120a5eac0170022031a114c2290036031a59fcb3f03922f526b0cc07183a071c59f4d5d9826301c0dd8c1c83fb14840fe4b8f84ee10645c74d55817a035a55ec289157921fe073887e9aa7149c4d74d4d8d4e06642d040379b3a00dc00880fe9a83358c0cb8039165505160a281da880f14942034d33885a1382259c79f0965147e263851e9a5f0d4c06c4d2581d633da686cd950a963156302863d18a934261e4814299f70a0c14589ce99eb074c13a85d698ab07bc1248c54990b09e42cf4c838492084a5a0c27716822f3263dc0190026031a2ecc26503da17640f24c79849208d261dc52b19ed28062958a00976f0a045db4aff877a2bfa5b0c27701ce2d840a54c2383f6090a10ac5250429304627385250b3d21fe075887e968303b45a0464198f61902607c52b042512f625e848297bb17f40ab4bd9885603f45d4425d84ba17e25aec03d16b9240607389008f1f1e3c0a2c62719da05125eac1c3182117a614385e88f1f06343c742118c6208425e9c41f02952f3613b841901da056a5b1c03701f12a4e1418a9296c317e4319820e968333ec1094b178012004403f4ae5817a36ba568c41f04fe36f42324ac997a22da40648c18947b2f4c2c18bd493db001407d498b98462f8c0648b8491bb16cc30b47a58446) (ReplayFast.packedGroup 6 0x2dfa028c2eb00a106066e580a10fb105de2fc867906e9015e37080650ec5014e284834680a30a5c14a82f105be32ea026c0eb01ce210a01cc8fb01d220f2018c48d09a500be03287dc80530f442314001808e00a40368001005212f401c8031067600bc571802b091e0c9c15286510ce60d7401484bd007200c419c80cd019e29d46b68a5e805f000401c8031067216440178ab5038201341958a5108d635b42528a7115d603342cd87de809b00a425e803900de0ce419d890b06260ec42bb402f867600e400080311bc234043528a2f005212f40c04001805212f414b85970b2a060c1218b1300022c64261802f09050006121802900a2090c018800115ce0ca45318029097a2c4c01c802b06720cec0e08c051ada29e2000c339000205dc5734001805212f419c8053007200ac0378029097a00c402b83130672164c69d864d0d3e09b448f824304da00a401c822b157e12b402681a9044e152c2b58000845700a40c18da7094a08aa136c039067207240bb8ad28457374c58d856d0001015e01484bd00720ce419d890b02ee2c4c0e0805180da2afa014c339005201440bb8af480a300a456c805115e200c401c806f061e0ce419d832712160724562405180522b64018805115ea0c9c01c802b0676123c152864d0d3e126c2cb8595030615d40068483097612fc57c8ab70ae22b1201cc031067200a40c18039093612f456c805115ea0c9c6cb85970b2a12e424185910b26015a028c029097a2b6424d803106720cec2cb85950b22164c0c181050a1e295457b832900ae120c25d84d51a5a2be201cc02900a2289c01c807f080a0fec137405186720144115826d02ee28d2136c26d06720e8c138857f02ee2c6a138c2970b2e101413883fb07e6060c5858b0d094215b428f8b0e8457014419c805382ee2c4a028c05100c21782028c051052e165c2ca8183146228dc2618483094a28e42b6857f1476374c51640518062014c5188a25095208ac5098051054e01b450f42a7837e288a115c4fb067235b46dc40539ae22f0c252822b0602014c5868581159508ae01c819b094a08ac136c3011ae108ae58a803115c60c9c19c83f30b221004583838b06da166c4f740538afe162456a403180522bbc25e8afd006200a457784bd15fa0a5c2cb840504e20fec1f98183094a147c2444031960615b42bf8b051ba62bea014c0310052014c57e822b16061604563422b894a066c01c8ac7039228aa029c2b90a26365a014c6c50a2600a2017c4a50af62c6a014c02f0d8a00c419c82b9080a0fec1158053005209b46b68a49037e2932136ca6d147e07040928a1680530ae420283fb0051014e15c840507f6297c01f8569069100be362805305720cec20283fb048608ac1368b131576123c6bf802e84db0fec20282b90d8a08ac02986bd0c9a34f419d85950b2606046a4839317ea122a121c33902ed060655d85851565015e3c485b70f05014e36280530a262b8a029cadd06720cec02b8a7100a61964339817715ce0604528846b094a2bac2c08ac283030cac065835c82ef165c2c88d8080af00c456181c917622892018c339067600c402b8a83043a05dc57184ab06b2060452884d30d4634f40298d5114e1014e029856e830300c402b8a83043a2bac0218add0672164463b8ae706562a120bbc33b0306126c121405780620ce42cb859100ae3604573405786720cec2c880571226242c27688e480af00c40bb8ae309560cec15c830d00ae11a4252818115da09b42b18ab484db03941d28acf02522a5a0c0c03102ee2b8c24384ab0676134c3518339057210141fd85910b2606043628ab5045712141a4405782ee0ae4187803115c6121c255833b09a61a8c19c85910b26015c57686c50302352c55a41819a7a1a7c1478181191635242a785510b8224b4274891e80af00c40bb8ae3090e2b742cb85950306015c24184c909822ad417e8ae880af00c456e833900ae1caa0bbc03109362b7419c857900af0cac2358a5080630ce419d85970b2a060c0bb826d093600c4193890b0e5615f2018c26d093605dc247822b0062039419d818306de0dc41b5838d054e19345638d3d026628ac01c830b1aee136454c805716090dc62ca85910a790dbe07285970b2a0fcc2008391160629141b8872d0af909b60bb822b0062039419c833b07e6100413684a507220dbc25584a70cfa2c0a253cd1519f2240a1b7cafd162a0c9c1b8891684db05dc115803106760dbc235826c86df05dc19c82b906762bf4193890b17860c3a136c48f0956134c3528d011a2a00bc52c417784560cec2ca8591030605dc58084a104862bf42558c9906d60dc429e8b028487165c2ca85910b26129c26a84830e6e16dc39d417782ee0e8c11580e502ee0e3415c833b0486133c186890d06de0dc45864243845603940bb838d06720ae419d84af12320dc4486872d061a1ac450c417784560ce419d8177048609b4257891906e2243439686b114322c4a358c5970b2a060c08284a114be15f626a8482895f03941f980990652059448b80e9108109b62558051045605dc12180e50b2209b448c8371124614a411188fa848716542c884a50a7905de11580e506720cec1f98401072212bc0c183fb0b2a10142cb833b057212940bb83cd0e4e120c283834682ef129415c8597080a16541fd859304da))) (q (ReplayFast.packedGroup 6 0x61c03f8d8d0385006600581850026060c00e80190bee01fc11f401d8312007439a80bb098500660058019015a0fcc0c483fd003a0614009818307ea14542888db918f605e403f81c309a50fd60c28685097629242b78a4d14c606dc39a872509da1ca21f9c3f307ea17da05dc00b003202b400e8189096e0ff423f847908e212040bc82290b6e1d2c390870b017a027c05d8738896f1d642db875c8053108401443fd803a1b8c2db86e9031313c41fe8c1e830f007439a817b09860534278401d896e002c00e81890306061c26e84b8830f061c36a857d0b2217dc25b800b003a15fc07c8a7e8aff061c25b80e70d9115f60c385910bee0fd42d1857d04ae1b522bec00b097214e469b44dd89ba08821fcc421092508ee11d827287ef0fe41fb8d351ade1afa076c41901da0dda1b4c3691a4515e6349868b075515de620812716d50ece14183b280e7106403942fd81da0bf2113c2e5044d136621084d88ae306146d3456f8002291a2b6c5911aad15ae13085d88433112410c456984a22bfa2b1c27d14ed01e6051807883c30a040f0455988960f042d844af895e13dc2ac45618896058a2acc40f0b76314c48f437186ce0f341b844af882216ec629892c830f061c25784b702f9154e21d85d28a7b09dc1a744b98312060c10f4187896e12e42c8800b030e004c0c4817918f601fc5088272897714f425d454f81ce2ea2257c14f095d14f604f80a10e810ece08483b28a3f110c1e58462810b0f2c042450f813e055a278c5930bed13a61018cf489bb14e407d44db8866059226cc3d10925134e39a84c38e7216e439844c18aa2129a25ec52504250216210808489771bc405186f88973002c00c80ac896f0534257c5910bed12ae03b8d08894f07bc63c43ed89de345c1f68d0289370a542d744978ab216d2247c0a30142216a246c8250a962002245c48b16a6316c0998c308917122c5a5812d187d122e094812716d112260328808890b11241608544890709746e443b38766375a23ec58d082e190a23bcd8503b911be2c8830288d7105424b43c18ab2154c10343a388760ffa1c6c09f0712332a1b8c2c11b65058e2d883411a2d023e0858162801b023c01e800c86db011c045833c8683130468184dd02010c6e06884e502b90b5621d8c7308b90b4e0208aad056e128c2d3400d801a0d020fbc00d03ed0a6e0068c2481df00340774219801a086214cc00d14c10a5e0068dce852b003418d4271801a33ca136c00d19c108ae00684f0841b003466f40f1801a03c2105c00d184d082600685a4820300340804207801a120a010c00d0041016625b805909b600c20acc001040e05645524207800207140df8aa082b307140dd8ab2818f00040638aa5155e082c53e40c7840e08241068a80816311a42b04083991e30244d3407381d20562026c18d03b500e6026803880af00246b4405380a6015c5f1832717c1015e195832d1981014e66c8beb06523322028c6790cd100961c38a1c803f09ec6ea401b8516174200ac1490b1e0a2c039400d804a0a5c0068299068e113c029805709ee0e32006c05300ae08ac136822b052e00540068295018e006c6688cc501062e2416a829a80371454115805308fa11bc00f8015001a006c16984f900a231dc058808308ee009c1b6872704e20f02169c0c704560a5c14a8cd1198a336c169829b8ed61cfc006801b0162356c36b40c7804a139c063851684570a5c00a800d052a2ac4063c515018e009414b81a9981a340a063c0530746015a057c2d905e62dd2029c1a9004b014c02b817b004a014c02b8511045500962378015001a009428986ad03361cac03f81c2804b1214235805300ae031c23e846f001a0a5400d846108be02bc27c802505360dc405280a10da50dc614a837114c60c9c528448588d6014c02b80c7001a006c230845f015e1b34384847d08de0a5427c86f3004a13b40518a63053511ae0298057018e1184200c5111a050f065e581bb17c90e961b180e907be19121b8c0c714ae2964230845f0535014e2dd805284db1b641aa83570ed5014e288805304da1e24376800d00360dc438780af01421d3c14a805304da1e241aa8bdf17ce13b43d68d0308561e5414f8777052e005400682950a262ac21b8c05308aa01441b8426f878209ba136c26d0747014c1c6c5bb06e316f43d6436f826630ca1b6c297052a0db465582d305c30b845bb436d852e0a5465d8227199d0d766ea80e90ced0d6622e866b0d350d2607584028677180422e433981ce04fa029c2970532113c02942d1850e3552152ccef07fd01462198297002a003414a84f7193e28740ba82d102ca145403f830f054a10d402b83391b5a014219cc6d70e7e1dac38985d30ea10bf620c8c3a84db10bc136405788de003402b81ff0e8e06743708015001a1ccc03f818d00ea094c5ad42d1801a006c27b80b08573133c18742a7817a2cfa152c591029a10cc14d42718dee1dac052873e84df03a467f426d85320a546494243884a124a063c493052e005414c801b07da0d240bc80c6810b110c231405180a20b3400a800d010901460288297052a090c5bc8b81059e2e12121c297052a090c16d82e71979090e14b829519820b54666422b8846338a0d4c445157101460288297052a06a2113c2ed1b8506a60d48b7505ae2dda0d4c2e305a2) (q (ReplayFast.packedGroup 6 0x5dc02884808303014421e84410dfe05d438c4177830205dc1fb817905ee0ef42db84c309ee1c7a17bc54905261da438a83b90516042c2f1418182ee01443bd818102f21c620c0c05107ee1dbc2c7844105161b741e48077030213dc3cc4181828e0a34149828f0522107c13f86430976198417b4177828e10740c0817902ed06061de858f05260a3c148843d0a9213fa0bbc58f00a20fdc3b7871907561b72028c17700a206041e583b1051a0a4c36d841901d20dd433f85ff003e1b420bbc05102f61b2a028c18107960ec41d6805102ee0cd43bc856f0cc219541fc8478866b05dc028818107960ec419a856f0cc2199c25c828d0522028420e8330866b01440c083b1066a11c433d817b07f20fac383447182ee01440c083b10af905de02883ad03020f2c1d883f70ed21db419a81770ee50cd620a818107620a3414982911a0a30f4273852509e101461fb818107960eb4238847f00a20d4c0bd86fb0e860fe4616801e80a30eb40c083b107ee0a3414982910ed21dcc28484151a0a30f405184e70a4a014419a447f87ee06041e583ad08e20ec423f817782ee05ec37a447f87ee06041e583ad08e20ec41a9817708f305ec37d44718ab21de21d6c18107960eb462984f70f2616dc3c843ad83020ec41d68177075a0fe433f85ff09ee007c3a443f9883206041d8847e87d70a341498488875b05ec0c083b118a605e427b870d0dde1c1c220814908e10eae1a98441083a0eb20c0c3ab08860fdc149829118a605ec0c08463010a102c212817907d6051c1fc86cf0dd61b6c37284410b1e184450743f986a61c443b9877518da1104145827f09750fae2bc86f48303314c1d58293052206040bc86cb0d9e1bac0a3841d0882163c32285f509ea1b420c0cc530756110c0bc8180875b0a341498291028e028423c41818642134c25b83ad0e1a06043d543ad864212dc14682930522163c1d6814701420cc4332866f0c8a17fc22084650e3d0eb62c783f7051a0a4c147829108fa1bd40a4844100ee191432f82f707f20f0c37e4181851a0a440c043ab88860eac1f78462875712540bc871507d604243b2810308860eb41d584c70aba155c3c385b70f02062468243eb892a05e438a844307d6314c3c343eb8b1e110414583eb0816118a25bc4b70e0e10743c0442785260a3c21345818a560de22bfc6ff07761bd22bec6630add15e61a986ca8adf0a34147807705ed15661a9876c8a130fdc39e44f1865e0146028837289bb0ab467244d3884a118a1fbc17907ed109e1e0868307310fde1fb84270d9d126e335833487ef126c1fb4177883e0a3414980e902ee283a24dc509184111fe146829309b90fde213849b07ee05e438f43f788fe05e421384d30e2e0f44210846304fe107c0a3858d05260a4421a86450bea0fdc6e5871489a7107c2bc449b884a109c61e81790a4a1c8c213828d05260a3c24984d907620f3c0bd87170e321bbc20c83730a9210f41cb86810ce911fe213847d82f205ec3774427884e109423f44798c320cc2213c42709361364146829302f611e43c586ff082e15ba23cc58d076a1bf420f8558876b10fc0a4829305220ed423e84f0884f11e424d858d0886118c1f7840b058236cc0818427051611041f5442788f2134c04284270f25134e22184d2884f11e42218463084e102c24d857909a61c322bcc28d052615be074856d141d0fae0a4829305220fac305816c893711e424d87990886118c0428423084e1e443c087070dca03a4205828d0526344c2b6c5f90cf20f141ba449b88f2124c21f840b08421e441da842f09361a0a2b0c55d1acd15660a48293052210fc1de864309e31a0c21744d38582124c68e83ef0af112ee0a4829305220fac30585ff02de032c0ae44b7883e106c37d447f88f2124a238c41708e111e61e883cf076211fc32a8479096e12ec261810109a51376074837489a70a3461e852502fe05ec38644c3887e10bc343860b003512ee25b83cf07a211fc32a8479076210fc21786870c16042c08087570f2512de1e783d108fe195423c83b1087e126c25b8791083e12e60bd86fc896f0524149829108fa10640bd8706893710fc21786870c1605241e082630ba111e61d8828d05261e2c23c87990913149c20b837288f3122423c447f87a20f3c1d8868308fe0f6c217878b09131064240447f87a20f3c23f8441087e314c3cd448182f61bfa23fc683076205241498291085e1e2c238879908f219d4322858f02021e6a23cc3b1051a0a4c1b983750a4a03a450e86fe88e30a3414982910b1a149c5de8688885f0a4c147810b07310ff62268c2a86f701d4129814286f30de41ee837a87f7019441143f5850231aa1f9c14b1686129a1e0c2910526190a1a0c42f00150aae24489a48537111432d416382c6039c075887282c7219407489a08017002c0b142998016158214bc00b0ab10036005800c852b002c24d427180160f02136c00b068108fe00582aa8457002c14d40ef801603ba10cc00b043108a60058298841b002c14b420b80160a52104c00b0ad9081e00582708313002c1364187801608aa0c2c00b041903c600580f08307002c10541018016082205dc00b020100860058206803b002c01040199b42168a009c3cb0929002e23f847908e2061400580130902060c00c814d02ea17dc11483fb080a) (ReplayFast.packedGroup 6 0x264c1468177066a235c05e8c5314162af430186070bda17ac222817b110a0e5c03980d113fa01dc01489e2872f027c4b04391861617521c7c08903850df62ca8d2a86eb082c2e7400b801617221acc00b08cd0d1600585c6858b002c2e14291858a0a4219bc6ab023d0a46146817902ee0cdc13f81470b1a314c1a2837506b229ec14380bd03a617d40d98cef03da17a414843758b6e258a1b9c37d1a45035e03b80d686b316dc4ca43458b6e2362148c2911396265414183a6856b0e5415a8d1a866f314c2db8886866b05e414640d389ca034a198c1d30ac50b4e03b8d2e858b05ec14642b5800e0ad214bc5bb14150a3614b828d18a6282214bc5bd051a314c5054293817a0a1c03a80d685232af46ca8972851b16ec2db8a0680d3069c0348d2882ef314c3f488210b6e207c0bb8d0509ce13dc408828d0f7a09ec05284f50bf6189462b87f0851b05ec0bbc17718a620820bbc5bb103901465008c28804b142c14b400b98a600940bb84f70b760f1c3c3800b0b42340c292842b0525002e005802508260a3414884e700a10a4e005802508260a3414987870f261d341b9828f985a13d20bbc1770b7a00920bbc0250b76314c3d540518e9a029427a849b0bf50096028800b0dbe009420f87a1083a05da012c05105220a4c62987a70b1e002c0a3828f0c8a17d4005805100ca0092147c051051e1e3462987a7001610d4220843d0e361e5c1b380650ec2052c07385f90be6095c2558771079a0b046b38c2b0a8e040c08c8767050a0fca147c05100160a34149841901d21b7c03287610ada2f32131c3171a6908be2ff8bcc83bf137c681418183de092c5a041178a020fb2020caa306ce114c1a28d20804b052c3b0400b80a2002c0208025078a1e3207bc2c1062e36aa012c0510082002c01283bd0f2d00960208051045e1e9c1b3800b07620f243b8856100a2010408b871b0292002c1e48771045e1e9c2258703029a10b42c9836708120ec43b382830212094414c87a10b1a009407280f70ec207bc2948279042618bc31c81b3094e07442a3827303be0ea416280e2804b01040288703085a08bc3d3829900160f243b8844b004a339436f80650a7e16c208bc04100a2002c1e48771045e1e9c2258703029a10b42c983670812045c00583b1008201441e481810ee108be02080510e060cd4028804106b20144020800b078a1e3432787610e0628742978c9f077a1e5c1b383c90ee20ec40c48af30ece157c6b3400d86ce121418b86bf001a34d208bc31f022d060616083fc822f10b408b820701e21372020c3c7001500962168367072d002e13185bb04c60a3c00580510f2e009412b804081930d9c21683990a721d4c07b8a9f045e0e42012c05102ea1c6c012878d05a603ac020c76100ca1b7a012c05102ea1c6c36f80650ec200945798766804b014401286df02ea1c6c22081490b1e01041e0860306e90106028842d0dbe0d9c0a6804119ca0e443b883b506ce01440c0877f0f420d4c2c8856f0892138418e865f030633bc2af82c70eae040c1d7404180a210b40b28367029a0104064838f09460cc40c082b30f421644270831d1ace157c0c1433180a211bc19b87a10606167458540c980a20e0c1978358804b01440ba871b029a0394169878d004a1b7c0a4858f08820f04301874505220a4c32285ef02861994028828d0772032406683310efd009602880e502ea1c6c22082d30f1a03dc3b084030ece10b40a683b903021e842c8844909c20c7c078811b0592009461543b980a20ed623783598b6e1e82169c4410292163c028828d06b21e8416980510cea33bc36f8375957a1d521acc2930522105c2ef828d0526105c1ba4263851e002c028835904c61e843cb83ad0f4d0cbe26d84330c12366a131c28f06b20cbc62987ab193e28740ba84f709ce1c8c3c3874d029210ec375840f051a0a4c14883550146098c323838701022b7a197c28f06b20a34149829118a61eac3c98c9f143a103427b84e70a4a1e1c1b9867b0cd60cbc1aa86ea875b10cc14c43ab8a0a125a1a2c345075d0e6621983670a7203dc1cbc3cd071d0de6219839686b316f41ac41718aba05c21acc05118a61e9a147c0510e06314c2dd870c84c7103c146829106b2136a0c0c0510822106c3bf400b83020de4131810b00160de4131810b0731098e1bc818104c60a3c1ccc1750b76314c391428f84c6002e37e86ef0b761c34229800b0b7a1c1a005c42b0015098e1478293086e0e64343860b029205b413184270816103c20883aa8683113c1a043ab82da0a1c3ab83ab0f0e13dc3d543ab8eb60e5e227800a86f3014438183790f4e01441cb84b50e350e5e028843f085e1a1c30586df15361d521bcc43d00a20a4c1478549072e1a1c0ba860b00361c6a0c0c05103020eac381833582ea1c6a169c33506f1011621982d309b6011404082b7093e366a1d5c5bb07550d6604c835906610eae0c083ab0e1a060425a86ee8757314c1d54237834208da1d5c1750e450cd62928a1c85ef03ac2c0418180a20a4c1488149087e042c21783b50d0e33f4305816d04c61a2420684150f4205de27b877e80a305dc02883f705260a3c629879b0eea05e439186eb087e042c1dd83990d0e182c54d875e82ef05dc23e828b05ee05dc0c0805107ee042c0b6860519fa10bc0bd857e85ef))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec213416d831a009a0a8c5bb0fdd046e1d6817c822b1ebc05287c682271edc051884c821b16ec44640ef829613d449f40c385020684686400b98a6002c064840f018503262dd89888187002c04085bb0fea0f1c49c83550146030c4318c9f09ce0fac51988f28187028c1aa84f5004617ec2f6898f0cd61a5c046c42b08ba340c1f18bee810316f42dd899a8017314c005840f011a02040ba845907b616ec4668293095d023620785bb053102062078413006716ec43e402b8b762562011c355014203a4137807307c60f842fd85f90cd619e4011400b98a6002a011c333080e0dda005c5bb004625640e9881708e20f1c040839708ae0d5c005887d029a05d42198c9f143a086c06484e709e60ffc4d683d70c06181412b8275063e188c2f980c303ba27c406780eb0285002e3c2809f197209ec1c685f50bf617e427385eb0c4a19e468185a103ae10ac1d3852513e2077c05b837702fe03441f38365006600ac038808d0016194a040c1d3067623340ba887d19720e342fc85ed09ce19e434b8d030b421174215852507c227c40ef8376804716ec23884790046028c2a98355010205d464f83c709ce0fac51988a0810316ec2388023010211e4051855306aa074c22a80b3106e0f1c0a7844d01de04342738d030b420fc408982c11b6e1a4c28385030a2603140c281b1108e35340a8411387b221dc03b808916610436051835507d6041e519884681df16441b3864f085610244348d03062a09d42738648810311e40e9838d09ce340c1aa84f50bf617ac6c480b701460b4c51983a71229008e2dd847108f202041a8839708ae116c01187c3029a10cc0ba8c9f143a032427784f307ae0c7c0ea80c306fa0d22061c37118160fda011c2c108921b9c0e985910726051c0aa80a509ea09ec05985f50bf617e46768cef0cf203bc3e9814f0226206c07483df022a200c1e4828104a23584081810d020e05cc05b80c501860ce42df81f704e6008c0f682c504ce195c15d8a52822b053c224865d0672362c13987fb03da095c5a04113879a044a077c2c1050e05bc0b680b702060d2c1d3826d022902062dd847108f211f43e181750fa60a1c64f84f309ce05d46dd87d3143a10cc0a68591078e117416a86950d2e040c0848cef0cce1954401816f016e020426d809905420ccc6a3831507ad02062248a1d0a4a327c27984ef09ce10cc0a6859101ca02041fb881b08d60efc4068361058203bc204811519aa046a23ec0a509ea17ec2fc85ed0cd619e434b83c708ba0f8c1f0833309ce340c2d0842b0a4a206c07483be88f31fbc1aa83c7067622ac0ba885b085a11e406c807511d511e62f383eb0bda139c0398d0308562572238c5bb01c616ec23882a7084e087423c8175077111e6051835509ea17ec2f58cdd077511c62dd846688df119427a896888cf0a9c2a98426889f13d40528388889716f44e844278b7a25a21e0c5bd13710ee62de888c871709ec1ae4381828e17f465c4237849a08da19cc04f19ce2a9a164c16702f90ab662989888533102c1c08299102d086e0ba88cc840f028c6b540f18b22105418f842b029a0f0416382c9030603c20fec2570671044e1b38d6706e210ac2c8814f022604641dc83c1063e07541038273055a109c0fe821b07150df61be8542886b01cc499442f885e02840518848885f1f8c3da442d891e1f0c05287ee884f10ac26e4397872e35ea006c3cd001910560a68d32804b009463a42e984ee0ba21dac25907690bde1e282f685231664148426984d2186a1b4c59506d1100e142810f09810e3613d838c87ef14bc29a83f687fb039430b4097812e07521f7c10306e109c608b832f030a0fbc2d084f3031209c429143f985160fe208ac4490229032664f84ef09e6287422480c9008a03ba1fcc2c1089233bc361816f02da02dc0818d270d6613ec6d183ae865f06142d140f181e20cba1fbc22904310fb629b85a087d7103c2f385eb0cce1a6c19983e308b906760ce8043007e136a1ebc44907722f12020c1190aba01021e4c81b0ff61f0c0c0880286931f4c40d87fb0692200a1e0c5970c3d0eee2dd85bd1259038e2de89fa80c7018c07143b98b2210ac270426f882609ba1dac25104ae23d21d4cd4b0f510e9e160869282a3009c0a881c5036e329a0a8ccb303763282070c15101c10cee21d833b074503fe5ea800701fd0ba60f780e7190508fe17a82e916ed082626b823e83bf03a44f8411b83be082208ac6b3075d007608d811500390e66293837685c332ac11382e119750e5e1ab835513b50d1e206840f13e1093e1278b1c854f16ec2de8826843b16ec2de88de83c7078c01484331a0613dc0bd817502ee087462c8105024a14541a3892511aa0a9c4c8434789ee0e5a10ec1e3005228742198d0302f605340bb84db043a13bc27b8511068e0e5c4d9892512be27cc129818d01462ee21cbc35518a60d662dd89f4868f1644032821b030a0d5c1aa827313aa18fc6e341e382ea00a427b81e3002e1e7c08f8161024a122a1a2c3d307ae0e0c38e822a83c700a426d8029143a10cc681817b02ea05dc28a8c531a62078c504892511aa2644220829283c70f1c658858519ad06460f180be81df14c40c282290e3a371c1618d7500b60d1c26d831f01dd063e0c781910669057613b815c866b0d141ac40298522) (q (ReplayFast.packedGroup 6 0x75c0c683ba854f314c00784f718a60a9a154c5f90be60dea0aecce902b90a660e98380852f20ac0c6882882db09ec0b641f7882e07da146c281055108fe21e8c9084530ec411f41eb83d625b200cc595003106c627b81b10561044e089886c841f083c0eb4225885a205a103c433193e13bc19741b5840e31a445240d78706035a0c3c299101d06160508184801707fc00540f784f60e246de40f380ae2372070c3171555035e02383850449024e07080fa80d30b6c669404f86de2d52015c00518ed002e00583b703d6013c22a80f7050e042c2e886050be6035c0fa8229005601a41dd82a702fa01d407983fd027901a601581f507261154034855b0aaa061c025817d012610c40da833e80d307d40d380690437015c30b40d7801607ac02780f7050e174430285f302160edc1468c5301ae0a9c10d83ba851b013c0058393024203dc08583b708aa193c1e9828d0aca31942b98c5c851b0d0401540f784520b72005c00b0452314c14b400b80160b8a06bc5bb0895002e00584f703d60a1c21d8c5301ee00341538c8d017a035a07bc00b18a613dc153800b18a613dc07b8411081a16ec50240f788760ffc303862d017a002c143816f078e357c14684fb01ee323206bc35701ad0b8e00584f7009e0b76629821c8553074c635428d86ae0cea114c4f7005508261548b09182210a20f5c02b09ee314c040404f896a013c00784f70101013e25a804f062a036627b800e809f12d4027800f09ee05d40864093880a07aa027c00f0b7613dc153845504120a340b78ccb0bf617ac04f814f01b20d5c646848501ee0b0405b85030a0e013c04980d081b3332c2fd85eb013e104c34880d9016e01dc2428c8c84130c5c2098437076e05bc0e98ccb071a17e42f685f30d2e11741ab84e7076e323455585bd140a03a43d183ba801b00341b840b9813202e2049c09300de082411442d58a0e0c5c1b48229055f061c1578a0283cf09d420e816d04ca2d820e6c0b70ad506960d281e70952073214acc6f0f51072603d8b5a838308fc14a40b58a2202d20dec1c1037a06fc0e48b64837b32a40de8b8c847f0b5411f80ee85ab0b8c17782f116f5070665b8b6f03823292162cb87149e0b745bf42959b7e2e120cec19d1151038e454819d1171037e06f8d44811b001407c4045887a0112019c033016a023428280e285270a2c2a4808e84e3074c137c27b089d093e2eb863b049d09b647e81ef120d09764cc89cf034224aa126c011000a35e20cec18d1139045e2198637033902361d582708067045c0198d650ab60232108cb8f185a0bf2105ca650b5629a20fbc3630731075622083f883072af46c2833082db02946ef84f482a302dc6da4107813e2e92077ccc319ae0bac5c340c982160322071c5cf020e159a064c151029500ce08b832f08d200ca046c555041606241f640338a0a0a52015cc53001f00ac0ba800f0b7600ac019841113f60d1c00589f5076e0f7420588cd021602344e282a1135a11646818959123e286c0b6408d850615342f14033805605d42dd800f119a00ac07184331a06164400589f5029a115440b8033135a193c4f883d3076627146a385150c7e032405e8582806716ec00780e30056205c00589f5119a042c21989591a0613bc27985a30a4a0edc21b845504ea095c48f818d057602342f883970caa03bc01940e3801e038a019cd2513e100ae0c181d5076e003c01985bb102e038c32789f1123e00ac12c8075071507560c1800f076e00cc2dd89ad102e313c07385f90be61e8c48f41858ffe027c4a140e38b76038a0c1c00b001e0d620a8c0e704b9041e05a85010b9e053c2c98521020e09ca091c27f09da074c227410783aa2a9c091400f98a6003a022c10f0aa23142011c24d03422f1a007c02302ea008c2dd800b087207dc20781e3076e01140078355020d003e22a864f07a6078c1db8c9f09de05342c881851036042c1d988031a8e075406d87e1001e136c12c8d5918b9011600581e3076e01141aa840f0872041e22e869b0bd61a642f9826f076e228419d88f2808b002c0fb8c9f09e606740f183b70872287429284ef081e11540c281510ff60524085827504ae1f840c6808d1b2203bc02283d31036321c55480eb064623e2077c52f030608a426a82c31b8e36c41a28310811b117416a869704c20842011c00b03ee16ec01183b7086e002c0fb840f08aa10b4059808d0c9e0f4c52e8a5b01de0edc21b840f04da17d42fc85ed0cf21a5c22e8355074a206a046c437076e10b4207808d01df216c3e1835508ba1a6c2f58106811b0edc21b840f01de17ec2fc85ed0c4a19e434b845d06aa05443fd8293103610ac68187e109ce0132011c40f12c6221c05284f5078e05dc2fd85ed06aa008c3358697011a27fa0fbc16f052e0edc162843702ea07da086c10d0b720ee20fbc40f066607dc1dc4333881e16e408681f789ea17b434b81f708b90b1614b821d058a119c04042c582160edc207828b05890a5e2de8296853f0a7c62343158b760f02162c1f705a9048e0918d20857701d430642a183ea143214cc7bb09ea1f9a149c52b1a49083e132820e84df28cc03a88ab04b2042c0a0426d89ea11bc039864f12b9099e2888c9e843701d4126814083ef0d5415341df84a209d40f780eb181d06c624f84a30b4106162dd87d282df) (ReplayFast.packedGroup 6 0x197405b822900ea0f02086c0c5073203b41fd84f50bf617ac2fa8629014201e416983c10556030c14682c102a101c607680c502be09dc1a7841d0bf217cc3198071021a10ec1748c5303c20d22086c0ed04ee0d3c2fd85eb0bea10740508147096a04ec169815d016e04341d384011a4d043618a833b05fa10f40e9810c827703b413b834f0bf217cc073816d016e03346b981030276092412983b682db12d40b680ec80e303b40af841d0142039c13b865d1a3a02dc038815d02db0d4c1a785f50c521074050822900ea0efc1c683bb06de0a240e981e9037a0b0427d84e7035101c613b834f0bea18a42fd841d0142039c240846f045a0d241eb828903a606f46af82290d220e040b681e509d612c4038832503e607c42df818e83c30a1412480e7093612ac2a5835507de0fca0afc45d064203b40628167011e02cc05181db1a9a094c0c68bb881db03b41b384b504c903b606283f702ea0e5c0738277096a13dc22c841d01da10ac1ef85a3014a14940af81b18bf218cc12a837a81db05d41cb84f708b210741a3858f018a0fdc12b80e704ee03f421b83c50a5606c4160847d051208bc36386b50cfe03b417b836107c20a74119847f091a07bc17485ad07d218bc31c81e084670f142268119075e0d742a3806f0572162a0d8c437078a13dc22c833307b206c414f40c5896a0312116c58f0b1a0d22062c065068e03142db84f706cd031622c822d0cba04640d38233018a029a116c175072e0f7c27a85f50c7218a413d8147068e163c23f828500f2074c0d9822d06f60b7c061422d83a6040c11685c51ae50b7e2d5823685af08dc1e042cf858a0b645c542c5844e01a417782d7170501a617982f100d1089e1628a4f05ea0b7c66740df870a037a057c2cf05c2089c057436587420be453942e786560c9c5e48bbb036e2f3a16dccad196a0ca45eb42cf85c20b6c17382cf17050b6e5bd82db197d08ee11d8c7086b301941ef42a992a2006c4a5420f81ce0aa46e4408f811e20ac0bc83aa811f059c04783ab010a0d62047c7b31056215408583ab077a023c62984d910b6213c00d86050b6e17cc42c8d930c9e095c425408f90aa0eac1078853011e0a4c42d435986b221241d58853187a040468284f7084a149442d84e710a20a4c42a87b3157a180c333865509260f3c427835308d50d6642c8c530b6e216a047c3ab088e151c424817910560a1c047420f82f220aa0edc38902ea0ee20dec27b18ce077203cc47900f2314c1a241458c1e066430a8613037901e603c84e7028a327c0ed4145877e11f40be806503d609d40c6817506c6027c073825302ae17ec2fc86250c66083a03cc3bf08fa11e403281eb031a09d403c817506c6027c0a2407988f211f41df847100f20d9427b81db8b6e11ba03cc06503d6063405181db0c42189c67785cd00f20c540ea801b06b112e60bd80d4896f05ec42e4191884606441ca442f885e027c42e44af9b5e32543504137826e30d4630813316ad04de09b8c43024e2dba09bc12d02522d3a09ac3f704a60dea027c135009e04e409b8b44826b2d4462e8135185d12a6216809f10f9129e629817507fa11fc1fb83470882014624680508947042c1dc42bd8b6e0e32018c2bd0061002e005887e84db002c136425d801609720cec00b0339126e00585868557002c155402f801600ba246c00b091906560058194892f002c380448f801633ea244c00b0ce1121600589c88903002c3ce447f8016200223ec00b0fe511e6005893488e3002c458446f8016265a233c00b13ed1176005888888b7002c3be44598016204a22bc00b12e91156005886e889f002c4ce444b8016270a21ec00b137910ee00589cc8873002c4e7443780162062214c00b119d109e00589c6882f002c4af441580162782209c00b1105104600588c0881f002c41a440d80162322204c00b1179101e00588b887fb002c3e743fb801624f21fcc00b13550fde00587f887db002c4d743eb801626ca1f3c00b13690f8e00589b687bf002c3f543dd801625121ebc00b12c90f4e00588a8879b002c4aa43c98016256a1e3c00b12490f0600588fc877f002c47743bb801623a21dcc00b11390ede0058906875b002c49443ab8016215a1d2c00b11150e8e00588788733002c433439780161efa1c6c00b12550e2e00589208713002c422437d8016246a1bdc00b0fb90dbe005891086cf002c4114365801626121b1c00b10bd0d66005899086af002c46d43558016279a1a8c00b13f10d260058a0c868f002c4124345801626621a0c00b12cd0cee00589e88673002c4eb433380162022191c00b13490c56005897c85fb002c4a642eb84f6143a171c38709290b7632783d484531074050831a804316542cb80208383070441c80a31081070604f80a111cd03be0e0822905ba03bc1738cc685bb0bcc6c740e38016038a153c00b07f50196005806484cb002c2db8824843b01d45ad421584ae12aa06cc0eb01ce2202007c41503c5002e62980d90016314c007831482df12140014081831a01340eb84e704ca08542d0400f98a60204007410d8b1e2eda05cc1d31bbd020662984f7010204340ba810d054e10c427b8c5302de0eec10e827503a606341d186030c46124405c81d88563358c3258164821b13dc1538c53021a09dc0408c4f0bf618940b781d3013e))) (q (ReplayFast.packedGroup 6 0x5ce08b80c282bb0d3c1aa84f70671045e0bd811709ee0d5462981cc822f05ec03c817508220ce419982ab017a0dbc17e818d014609d40e981d70c4233bc12f8745067503c60c88685095e28a2007c00f0b5203c421081170c9e057449d8173029e14f42fa8cef09260f2c154417382f603c20aec00f0fc9045e00785b7129d03c617e800f8882003c30180f106660ffc03c40f1801e180c0788085003600a2078c17b029e13d42fc8633001e180c327814f003602144d18c3d01ce149412a890e801f0c842f684f5029e16dc0b9815d05560ccc0ff811704ae003c26d84b306de063410e400f851617b427a814f0b6e05cc0ae82ab15e603ac12b80e51836105407a8591001e03c4224831f003a30ac6d68a1c82bb17b427a815c82e705ec1aa411b817a0a1c54d81690052042408d4163933e2f344e9415f82f6058a0aec17b029d01ae0ae814f13ca0ef419d806b1352039c13b825702be23140858c1b03fa120c13085f113d618c40b8c4bd1879057e0bc833a80d70cec0358179118901ae406815d029e27941de833b02162454044825900ea0aec2f785f119de17b45438a9302d6096c07580b7069e07d44ed8b5100d61a820aec17b067504560da81150f99043e0ad8895021e226a0adc10b02122412005c00b02ba0e62050c0a115b5053e0a78875011e13dc3dc80b3014220fc044825900ea2caa0a7cc530b6e21da08dcd1d01d71ff421e80eb137e04044e0811b10d605e445d894109ee26ec27a85f519de2af44b8411b82f610f2075c5b718a6270203fc07f0112018418640c380ca00ca00bc5b7002d00ce019817c816b16dc629834680670e5c05a80c307ee095c1b384f708b20dec01983de818702d41b383970c9e10dc074801709ee03ac22c828f07bd02d60a783970b6e0d1c2c984531a2e173c27d85010a8e057c1bd80b504b2030c6a3817102b62a9c0bb80e51a420ef4081848281870dec1ef847d03a609fc2c6814708fe064c14081a101863294127862b09da07b408d845882bf0e5c1ef83f70a52039c0d88bd282b707d40d5837481d70e5c20c836b02b6149467b80ea82b707d462687a513da16cc053cdc1014e069a08dc41f0bda06a46e4846509ce039404c8b11067903b65dc86a7028a166c5ed404587ae117423383ad006706340f3402f827603b41e64017805e005c21d8357096a0a9c1f3836700f20d24142822d03de05d422e827701ce0f5c0a3809f03a62f7200bc02f002e193c032843708fe0ff40ba8033072e0d1c1ac801f0bea1a0402280eb804205da00bc02f01d6014400b840902ea1152028c3d302ea023a00bc02f01d6043402884f701b6005a086c40702ea0e6206dc0ed014605d4206401781d600bc27b801702ea02cc06d81d300f1036e0ba8275049207bc06d84e70b42340c292842b01fa002c5208213148618bc5db836281b709d40ee84f702ea0e8c310863902ea314c0af83a50806104a00bc4f70b22103c0a68c9f143a13bc0868017073e036c139410d881e28742928c9f09ce09d412481ef09b6039410986350c4a01340ed40eb82aa05f402880eb089e13dc225853d0bf218cc073818507ba0084242810d0a4a09541db410d8b4610ac108842681d7014427b80eb07f60f3429e85f50c72314c01083410806105a075c4f702aa014407680eb07f213d42fa85fb0c7217ac1e0807501a202dc629810d08a205cc1f183eb0206154411b807881d709ec27b815501da02cc0f7824901ce055c2fc8633042614945ec85a280a313dc23f8459094e0fdc1cb81ef0492039c13b841d02b617e431982130a4a168c1ef842b03be10da017c1e1005e046c22085a909ee0144075842b1a06139c0d7844b08ae113c1ee8abd03a6028c13a847680a311fc02883f681d7046c01781af01d611fa0d7c4411852181431e810915e6152c16b81ea81d7115c1db844f084e2af407583c50c0a17cc3d1402f823611042d4806508fe11f40848c290c0a18f42468237005d046e08d8c53068e01942478439035e0f8c12e816903de0924118411b82ce042424b811b087107860f0843b06ce019457983e683c3314c1a441af868e02f41a241a98d76188c13e859f035e0762034c227058a01a41678b80816311b4058418f84ae09641e0416d880e094c1dc41518b6e234a08cc5b707c503b60768459014a0e5a076c0a3013e0e8a069c4a9044902860508d3f013e21c2062c3c513bd028609d8d3e80e32054020c5b7102d00860ba80ed018a01c40b6865d023202dc0c7815100820dc4010827f03520aac1fc8077069e02841a980d283532f4c2fc85f3035207362db833a8353039c10a415180e203140a8825700e2063c07380c501fa166424d85411889063e0b680711a3a063a0b6c07102da12d40c7416d82da01c40d48bd3036717e4319852905d106a603884b50b6e10e20c7c5b70749008618b844d029e0c0c1b482d50cb60b1c157802082db031403881518b6e12d41f1407182a2117403884f70745054603880ed02a2027c0b6415180e205440b6c3d709ee0f320aec0e907d905460a880c509ee0f9c13d814701ce055c2fa862918a613dc116834908de074c14481b3176e10ec32e81190399054613d8071018a119c1fc80e702ae17ec2fc86250c6602041be413b8142028c047407180e20436062839901da0fec13d810d089e) (q (ReplayFast.packedGroup 6 0x3bc1898000810303644b7407b825204c40968b4c80e7109400f4069975203f42158d030b4614541c38a3c80430194034840700e60f9c27b83f9083a0f040c78075004211441f583bd07f609ec65c85f9045217cc05b8d9f028101ce032806b98a60462034c1550591018605e827b00ea08a202fc0e7000209dc0ab85f90be6085202ec08f07760fec10783d680b7149c29489b0809b03340658b2a809301ec000403f862201a4000403385b62f3c1938bd080630c3c0578000803f019400bc0170066053400f80b5054e16446a3803103c6081c64f847508d2099c31f8218806300cc0ba83fd003e00c41a3803f06f20a9a01fc03302ea0ff40188347007e10dc1de8393003e005c0fa8599009219d40fb80e50a32086c0d3404999de354c23e403f803e005c019814d04d22d62018c017003e00cc14985b7086e0a84153401798a6005c1a3401f80660dec1fb8c53068e16dc1b3843307be063413a8a1d0a4a327c277866d0b2205d41fe828b0b1e04d40a4814d08fa074c00986410a2207b463f827301762a9c6e34013800202240e4400f801e018402e805f00b601240028c191826305c5fc84ad05b2065c6ae8c07094600c2007c06100ba017c02d8005195e3074651800f00f232cc0448013059a02f42444013832e038c63e400f98be01941fe8dc1021211fa000c04d02f2004c27b801f009a004c08080c5001e00040408117029e058c20e84f5029624ea007c80d001e201200fc117029e0204062804d00263414273801f004a000449d84f70a7a251a012c27b013e32e462b83db054a188200fc04d0002020408b814f003e057c1758949179a24ea00fc04d0026040400080c5022e053c00f802501ce26a4007899e804b020408b814f1a2625e200fc4f70027020408b814f00262f4c073803f0102045c0a7801317a6202a009c0010fee000408b814f0102269c232809f1275000600080130102045c0a7801f00e613dc08b80a0803f020408b814f09ee274c27a8948802700040628117029e02040098dc901ca013400f80eb03ea16dc28c8447141e277a00fc0130b6e0a0c08b814f0102004c23280991b9203940268a0f021209444ef8807088e372c2a389d3003e30a4302863d046a07b428c401f884610fc01486af0049004e0408117029e277400f894e8003004c041864f009a01ac4ec81f5000233ac17182208003020c08b8001019100fe175894e8003000401f80ad02a602446a340c98026193c4058117029e032404f894e8193004c041864f0002062c08b814f129e09ec0648d4703a2075c3108cef02b903265258259122501ae0408117029e13d44a74013810607d40408117029e372423280e5035616dc050804d041a004c0354083822e053c040808301ca3724075804d0c9e032408d880b0c0a344c2f989d9002615a44f140c9822e053c040808301ca3724327804d01920f2c4058d13092a2762064c117029e020404180e51b92193c07580c50212048409f89e28107031407580c9010604843278029022204fe075806b0aa215941288c62819301340648cf10a760092064c447027e361a062c081022e053c06488c3018a119209fc53303f2088a064c081022e053c06488b70c9e22fc00f88a28193020408b814f04ee039c0ab80c59146027c3e54081809a02040628179116e013406480c502f217e42f98117029e193c45f80e9078a1f2c3d18896818b013406481010bf217cc09f864f018a032409f85f519de1d5c08181711b2a03aa0b8c04d187a14c46828dc1034e13240c4413f809a03246828c3d093a040404085f90be617d467789a91b2a03ac27b899f11ee003c12c8cd502be150c0fd813e818b045c0a789df018a203448a814381d21e8a064cc530191046e461897f0236202a064c143019217d467781710b6e05720b8c143009a02140354143828605c40b985b713bd05ce0b88807019222fc2fa8cef023625ea0b8c117029e050c20f827f019217e433c85f519de03a41e2852703ee0ddc01483e102e23474075825118520d743e58075112d05c60a18117029e16dc1e280e90bf217cc40687a31229050e2fc85f3022e053c4ee880b01d20f143d18912819305e40264083810a0132040c04d0102108428f80830b3200a408b814f01ce020c20f82770bf2172c31985f3009a16dc2948257077a01ac06482170286111c2a381790b16071c44b40818106166402681ff022e057c07e80810a820f542948c4b077a0a42040c04d010234740ff811701fa057c0a78083083e166413b85ff0d8217e433c86330a8216dc29489df190a05fc12b8217032a3122041c081009a07fc2fc85f3022e05c40af80fd02e6150412b8083188905ce0ff804d02be341461e84f319aa150c0fd8257027f0134682842509de02ec24983b1027e040c1224171809a045c0a7842102e2095c073849309ee013461e8117070e02840598ba882e301342fa8cef02f205760ae8c5313d50576461804d0842006c0ae4081810203ac0f78117029e09dc0ff85f90c660134125818102e6057c0b889dc82e70204075804d0bf218cc2f98117029e108407382e90ad2149461e815d8a3e278a040c117029e06cc075404d809a0ccc08b814f02e60c8c13b8bd302b90136199817306460bf41b78117029e027c2fc86330bf61894073827704aa0134040859b06a9) (ReplayFast.packedGroup 6 0x2cc5938db11772008c012802f027602cc01c8075164e02cc0448003010a0f3c6e8835f178100e6017817c8047314c011802f004a00e403c838907760ee41c6841d1bb232e201cc03b004a00bc09d80b30072032c03b8b2e8073008c0c58025005e04ec05984d900ca02045958097011a2c8c01c812919d60484592408d81fa27b40464097879e0b04685408d9ab22c94053810e810301340968133027202340668b93172202045ce408d97562ed44c5808193da0f3c6ac40658046062c012802f027602cc0038bd500ca018e07d806f175200e4093821f19d6018c5d9406f825a04cc09c8ba3175a0f3c346406597aa001c011818b004a00bc09d80b301f62cac59180390252087c6758063164900ee6d88023011200bc012813b00de019401d802d017a20a444781d304de139c68284ed113d00b60178025027601bc03288f3005a0c041608243021100ee01780250276008c037806501662e6c01d80ca80cb01e41c483bb01420ee201dc0b30136144c2714023804a00bc09d80b300ea01946298025005e02cc09d803b00ea008c04b84d9013a1444682808d1b6200b41608109010100b60168d0a813b023404dcdb106960c042ea409780ea0094017813b0166144c03280971b620e4204bc2591655023659581c51665008e03a8025005e04ec059802300cb02240658b2e8047009401780b3027600ec03a8023165607140db8b331652144c14a402382762c5c6d88023173207140db8b9f05462e5a011c18b027602f4032829709b20ea4416808719d6008c417406589b20ea406c808701d22ea40db8ba680770094017807900ca038c14380bd007606e4046808f07f614f42fa8c5319de2af41a0408d83a606340f28399190218aa01dc07900ca038c05e802f004a04ec06885e50bce33bc2f68abd18a60e9427a8340805f05ec00f818f02f6007c0ba802f01c6062c0128079029a00ec0468c591b62314c595807507760f041c681d304ea2af40c180150c060eb410282030866340c273869c811b02f41438149003e2e64537868f024a2fcc59e812700ea05a41dd83c109d2180a01dc079017a028c1dd807518a60d0422082d101960ca4195808d182a2cf4184803b0d523572046cdb114462dbc28885150c7e2dc40e185ab098a08f45b9402f804a05540ba817b00f2007c01780bd011a0eec1fd807518a6094c1a08441157a0b4430385eb0c3a03440e781cb0656133c0cf81451aba36c45af408d82f601e40aa8175003e00bc05e8025014602346b181970c26192c0038b21172204cc5cc408d804a028c0bd807902aa05d400f802f017a063c6038c59177100be02880db03b605b403a8d41177204945ad4025811a009404683cd06fa116c0e9807518a60d442c78289005e05d42068149017a2af400f86030c0e0fe43118cf50bd618743168253031a09d40ec81f103e603440d281cf0396357c243809d0136068c069402f879a00bc1d1809184f61e3c010408d80f212dc156807911da05e4456808d0bea17e467785f30036260c04281d5130202d40a1408d9262027c0808465130d00960bd844518a605e4012887d011e21044188289012e074c03a80bd157a109461e8d0518aa181c302849309de13cc28a80190bd618b42f983b101220aec2a180d107ea07940818d1f022500960bc817b18a60094046891f12b2233403a80a184f602f4068831b0bca0f6c152402582f205ec04b84251a0a124c27384ef0a2a0ec404880250832028455e8115114a074c07b40a181d2180c30285ed0be61adc3d188e6812334142738c3d084a164405984450c9e136411583830cda022403b809105f600c40e1837f0686070444c80bd164100960758953157a3664012409782f605e404b85b710f5025e2db89571196247404f80bd07ca2af2040c08d00b6020448f88cd131227ec43e807515c90206030899b10c6263c49c84ed15a101860308837011e211c44680bd066201d431385cd01a10186040892d12d2018446f408188ca17ec2f58625066222ac1cd88ea80b7205c3f787c30fea048c413402d80f213640bd8179014202cc6298461079e00b4262856500b600a4084898f12ee0ecc45a405b98a601e42228c3d1a0a13bc2888515099a062400c8c55041623ca00cc51b012e0062016c07902f205ec01681f5049a03cc053402d80f200b4084808100b6266a016cc3d1a0a127466a802d0a8602ec28e8bbf1845020603c817b01fa028405981090a8202045d74109805201e407781790b6e22ca080c4f702021adc27a82eb1302193c4b5410189ee24c429e892f0c9e10d2077c01b0c0617b40bd80ef00ea0444080893702123722080c6030bda1adc080411182f616dc4304109803603a408085b7126d040630385eb0c0617b404f8a7b197213d4068898d0816261c05b84d91452144407840ef91e220ec53d88e081b3036446880eb8852341427388a709ee05ec463883304de074c45740d998a60542069c4fd06690006176800081970d4c00040c985ca0002062c2ef000102b62688000811b10b4056405985b20162039c073065d01660dd80588023004404640b587860002057cb3d167206dc59d407780ee0002050c42f027624c203dcb990ae62e82027c0a100f6013a056c0d312b10136564804d1bb62e62050c04f0aee04ac0978b488123132c25f80308107)))) (q (q (ReplayFast.packedGroup 6 0xc05b800b00020024006c317002234440098daf0a26007a001c00900060004211844308c60f3c03b800900060004211844308c60f3c044808500160c5c00e8a170019004668885110729000e00084f70052002c00a800902f2042c0b586070bd6008c0908003013212e40688a6b17f204e403b813318020f445f8803d1b4a024a001c001001205e400a84f70052042c011812102d6180c2f6849500222ffc5c980cf166e0db40448003035a0c04183830b17ee2ff45fd8059180500460058011000200240bc842309ee001c0c8801d1912346428a8c7709b2035c1c780248047000427b8029002a05ac30285f30c0e17ac30185ed0216002c0088009004600bc24a802d004e09ac08e8240805f02646d780d1014e01d4012402d8046000427b8029002a05ac30285f30c0617b4085800b002200240bc8423092a117c0138db10322007468c86af0a22145426c80d706e60a6c03b8025146215c40ac402787622ffc5c98bf9019e04f459b80e506da02240018ceb061600940e28c028047000427b8029002a05ac30185ed00160044004817900ae008c3468d39142200b40138494805b101418c8d470476326c0128075015d009e00080090016004421184f700260cfc683851501be2cfc6758025907a238c53d88fe8047015c6d78336804300d46d7801f8d5a070a00ac01f002a02dc000800902f213dc0bd8445062e344435080130a22144c0368395006a070c2db889e803f005405b8001001205e4629817b088a0c5c68886a11142004c288851300da0e5401a81c2802b00240bd8011000200240bc842309ee314c24983170026005425c8191003a3464288851509b2035c14d889300da0e3a00ac3170026111468880150a22144c4478395006a2cfa00ec0010012108c24981790972003c0c88d190a220be414d4015862e004c2228d1109f614442898395006a2cfc448889f105222841448a9c8027011c6c181051a0d00460ff8001001205e42118011002612e40038bd502f6111424983951a3203e4288829b00ce0be402a83d50706031c1b9401380220004004842302f611142498d110d42144405f82f901e10046000800902f213dc0bd83170846124c0ff8085079e150407e80c7001e28a41ce85110095003e06a82b4801b28541ce400b82f6002600f80790002002c0ba8431001a059404c800f033a02f40048075031a03442f28cef0e8a314c1a0400980f2002c0ba801f001e06740048279000210c40068165015202ac1dd81d30022314c1c64011817a07fc55e80150c0e09b410082030c5a15ac5f9801d0d19003e03c801f001209e40058175000210c40068165013207fc1588155001e0eec0ed81d3017a075c3108cef04be1d141c6400f80ea094c5ad80131b6205ba006c00b02ea007c0ff800d01fe00dc007801f03fe063a007c68f00990036072800b003e07fc0008431056205d403c8011031e003c0108287001a306c0f140218772038c10e400f8016004400f81ff000210c415881751b62003c071800d0005003e00581751b3a004400f81ff0002063c03c80bd001e14540b08b088023007c0ff808900ee004428a818f16da2da406280c916d60e145b34011801600040b082be8017002400f82790b1a01e40058389077600840a3841f03a629ec2fa85f9176e19e41db8011071614b469283c71a3a0af2008c3890776027c00f800900be107c03c81d3037a139c07080008017002c00f81ff000213dc0c6805d00ea094c011801101fa36745118a21077a0c0c20b4023811e007c03a800904a6240408181ff000213dc02e83b1009e007c004808f17a617fc360800109ee343c0ff805d04f200d40448209078a0f22005c009003e09e40ff80790002326c0138025004600d458b808916c600b41298c3704c6002a016c389077600840834025819e01d41c483bb017229ea011c01f16b6094c0ff83890776008404f8b4716ba2c9a010c0e70711007e00f806b0013000427b83d7075a01e403a800902ea10c41ab80bd003e0ac41f38253031a09d4010809902ca301c07f80f50bb62d6a010c0d1193a1242004c45d013e0242000c025005e02cc09d800102ce002403c80c3004200b40118d4d031e2ee4019818d00d2039c02840338186063c1c480e700d100b6010813b083600b41c483bb01ce074c27681bc805b008403a825301da2cac0c68b1716c6153c0284023875a0f9c129804480430084086400982f20006012802f027602cc0118039007600046d88c530112136404b802d0006184c0458bc31a0a2c5c043870500c202c40f6858f051201ec05e8829111e107413d8298800300ec01c8023004a00bc09d80b30012000402180cb019a00cc0238b95000e2f5426c8062806700cc09c805307a202040038bd501f601ba021c027008e010c0cd8575094a2f942bd8be88087010c5d5813300650006004803b0072008c012802f027602cc28a8065004e2f940238c7717be001c00084d90101019609d80b301961364040800717aa31dc03140098072008c012802f027602cc5938b2f008e032c5968327166a2cac28a8c770182020c004800516460f3c08f8129164900ee012802f027602cc03a803b008e01945958b2d165e0c9c59a8515166600c40df806d1651019601d8047004a00bc09d80b301160964019403b80ea008c012802f0276) (q (ReplayFast.packedGroup 4 0x1541b2811f0386091c1b987c502b60ed454a40158846145428981910bba03c2006c001002e05ec62980b3001a1454682801100320054038400b8002002a00ac0490112005400e8b7706562df200ec329065a2e2200ac0490112005459783271659006600685130002005c2228499056600140bc8da90129005604480491669004600b8d051af90036000801702f602cc00687d50fae1ec43ed81d3014a10740088d050fbe13b406e857b17d9004600087db002e05ec3d887d50fae074c273826e801b000400b8445001a145c044801908f611cc0bc801500da00441c78c770942001c10c4019801a000400b85170112139c03e8445084a30f40bc84ef08c600540368019071e06246a682c705b9005604a8031000a1ae2008c06d059600ac1c7400d8112000400b85111a0a003440a87ed02f61f0405280b3015a0124599400d800200346298040801b0224000801702f6144405980ad001a01245c3832b166500360248b8c801705e400b4009802e1f243e887cd03a613b40bd826f0f5d000e3e387e705261fba000c0150022000c05b800b00020024211844509261514180800c802b004400a8003017a02dc000800909ee314c04b801d11e5004600a8003017a000427b801f002223c462985b711e5007e2228008803b03bc01440118112) (ReplayFast.packedGroup 3 0x142228095000e0be42ea40138a2a000400b801500261754041807f02f2001a00ac001002e0d2c01881791b61004e000801702f20034161830100da000400b83cf02ee1454273800f09b211140bd8c53002a0d3418e80130332128403984f8802b0034180806d0002005c1e781770a2a139c00784d902f6314c0038c770027000c0e187d70f6209c43ed400f801a000400b844502f605e41ad8317001e144414d823905f2346a007c423032202fc17c86a0801b000400b817b18a6003427b817901120c5c0098015001e14441ca80211af9003e00b8317002611141ad8d11053608e4007806717aa01b468d808501ae))) (q (ReplayFast.packedGroup 2 0x17b467e823f030d00160008017001a13640bd800b0136001424985d507e230340338bd5000e36dc07d811f009d00160068001002e002c04d80050a2e314c0bd800f0022341405984d9088a0f3c18282ff069602543468c6f000e27b409b848b0aea0b9c0384005801e000400b800d09b2004c24f82b702f2) (q (ReplayFast.packedGroup 1 0xa003c0050a26000400b8493000e1a4c6d8803e800f000400b80050a223414007817b18a6003426c82c1000705dc02d80030012042c00d86030c0a) (ReplayFast.packedGroup 0 0x801702f2000400b80050a223414006800f09b205ec6298007079e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21033 : (runProg 6 (evenMask 217) (s21033,get4 s21033 0) p21033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h96 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u96 (R u88 Z1236 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1242 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1245 88) 96) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u92 := (R u96 (R u88 (R u80 Z1649 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s21033 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4844 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1309,Z5845,Z1309,Z1309⟩,⟨(R u109 Z2323 109),Z7061,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3460⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z5177,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1564 29),(R Z6192 u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R Z7520 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩,⟨⟨(R Z511 u76 76),(R Z5353 u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1853,(R Z6612 u104 104),Z1853,Z1853⟩,(R u120 Z2815 120),Z4170⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5552 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2174,Z6849,Z2174,Z2174⟩,(R u60 Z3067 60),Z4615⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4893 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5986 u92 92),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2356 109),(R Z7126 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3527⟩,⟨⟨Z262,(R Z5207 u84 84),Z262,Z262⟩,⟨Z1733,Z6352,Z1733,Z1733⟩,⟨(R u113 Z2555 113),(R (R Z7580 u92 92) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3773⟩,⟨⟨(R Z561 u76 76),(R Z5398 u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,(R u113 Z2934 113),Z4250⟩,⟨⟨Z941,Z5610,Z941,Z941⟩,⟨Z2223,Z6899,Z2223,Z2223⟩,(R (R Z3206 u94 94) u128 128),Z4703⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5079 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1407 u92 92) u95 95),Z6033,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u45 Z2398 45),(R Z7241 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3591⟩,⟨⟨(R Z323 u39 39),Z5272,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u103 Z1796 103),Z6440,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R Z7741 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3879⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5444 u86 86),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1976 u104 104),Z6743,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2995 u124 124),(R Z4334 u86 86)⟩,⟨⟨Z999,Z5671,Z999,Z999⟩,⟨(R u12 Z2255 12),Z6952,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3318,(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5113 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1473 29),Z6082,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u80 Z2474 80),(R Z7348 u92 92),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3653⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5313 u84 84) u86 86) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1828,Z6544,Z1828,Z1828⟩,⟨(R u113 Z2714 113),Z7835,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u80 Z708 80),(R Z5497 u86 86),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z2083,(R Z6807 u92 92),Z2083,Z2083⟩,(R Z3046 u124 124),Z4451⟩,⟨⟨Z1161,Z5774,Z1161,Z1161⟩,⟨(R u45 Z2302 45),Z6994,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3384,(R (R Z4798 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4863 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,Z5856,Z1322,Z1322⟩,⟨(R u109 Z2328 109),Z7085,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3465⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5185,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1568 29),Z6212,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z7525,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3733⟩,⟨⟨(R u12 Z518 12),(R Z5362 u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1860,Z6634,Z1860,Z1860⟩,(R u120 (R u103 Z2821 103) 120),Z4184⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5558 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2182,(R Z6858 u104 104),Z2182,Z2182⟩,(R u60 Z3072 60),Z4620⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5057 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1368,(R Z5998 u104 104),Z1368,Z1368⟩,⟨(R u109 Z2360 109),Z7156,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3536⟩,⟨⟨Z282,(R Z5217 u86 86),Z282,Z282⟩,⟨Z1749,Z6375,Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z7618,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3800⟩,⟨⟨(R u12 Z568 12),(R Z5410 u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1937,Z6718,Z1937,Z1937⟩,(R u60 Z2959 60),(R Z4278 u84 84)⟩,⟨⟨Z960,Z5616,Z960,Z960⟩,⟨Z2236,(R Z6906 u92 92),Z2236,Z2236⟩,Z3211,Z4708⟩⟩,⟨⟨⟨Z88,(R (R Z5088 u86 86) u87 87),Z88,Z88⟩,⟨(R u12 Z1416 12),Z6052,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7269 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3613⟩,⟨⟨Z354,Z5280,Z354,Z354⟩,⟨(R u103 Z1809 103),(R Z6506 u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),Z7749,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5466 u86 86),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6753 u92 92),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u60 Z3005 60),(R Z4363 u86 86)⟩,⟨⟨Z1009,Z5693,Z1009,Z1009⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6961,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,Z3327,(R (R Z4770 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5126,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1493 93),Z6094,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z7490 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3674⟩,⟨⟨(R u12 Z472 12),(R (R Z5322 u84 84) u86 86),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1832,Z6556,Z1832,Z1832⟩,Z2742,(R Z4046 u72 72)⟩,⟨⟨(R Z745 u16 16),(R Z5508 u86 86),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u109 Z2115 109),(R (R Z6831 u92 92) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3050 u124 124),Z4555⟩,⟨⟨(R Z1172 u24 24),Z5782,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2308 45),(R Z7013 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3394,(R (R Z4807 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4870 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1329,Z5954,Z1329,Z1329⟩,⟨(R u45 Z2332 45),Z7089,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3498⟩,⟨⟨(R u65 Z226 65),(R (R Z5194 u84 84) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6228,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7539 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3741⟩,⟨⟨Z531,(R Z5377 u84 84),Z531,Z531⟩,⟨(R Z1869 u104 104),Z6654,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u120 (R u88 Z2870 88) 120),Z4215⟩,⟨⟨Z901,(R Z5572 u87 87),Z901,Z901⟩,⟨Z2187,Z6884,Z2187,Z2187⟩,(R u109 (R u93 Z3141 93) 109),Z4667⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5064,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1381,Z6008,Z1381,Z1381⟩,⟨(R u109 Z2364 109),(R Z7180 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3564⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5230 u87 87),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1759,(R Z6406 u92 92),Z1759,Z1759⟩,⟨(R u49 Z2588 49),(R (R Z7705 u92 92) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3860⟩,⟨⟨(R u12 Z575 12),(R (R Z5422 u86 86) u87 87),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1946,Z6724,Z1946,Z1946⟩,Z2979,(R Z4294 u84 84)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5637,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2242,Z6918,Z2242,Z2242⟩,(R (R Z3260 u95 95) u128 128),(R (R Z4752 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5093 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6064,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7309 u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3635⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5296,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1820,(R Z6514 u92 92),Z1820,Z1820⟩,⟨(R u60 Z2648 60),(R Z7771 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R (R Z3991 u72 72) u86 86)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5472 u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z2041,(R Z6768 u92 92),Z2041,Z2041⟩,Z3018,(R Z4384 u87 87)⟩,⟨⟨Z1042,Z5707,Z1042,Z1042⟩,⟨Z2279,(R (R Z6984 u92 92) u104 104),Z2279,Z2279⟩,Z3352,(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z5148,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u93 Z1498 93),Z6132,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),Z7494,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3689⟩,⟨⟨Z492,(R (R Z5338 u84 84) u87 87),Z492,Z492⟩,⟨Z1836,Z6580,Z1836,Z1836⟩,(R u120 Z2763 120),(R Z4130 u86 86)⟩,⟨⟨(R u80 Z755 80),(R Z5522 u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z2156,(R Z6835 u92 92),Z2156,Z2156⟩,(R u64 (R u60 Z3057 60) 64),Z4571⟩,⟨⟨(R u29 Z1260 29),Z5801,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2315 109),Z7037,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3433,(R (R Z4820 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4884 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1342,Z5964,Z1342,Z1342⟩,⟨(R u45 Z2336 45),(R (R Z7120 u92 92) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3506⟩,⟨⟨Z247,(R Z5199 u84 84),Z247,Z247⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6264 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7543 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3760⟩,⟨⟨Z557,(R Z5384 u84 84),Z557,Z557⟩,⟨(R u109 Z1905 109),Z6676,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2921 113),Z4231⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5580 u87 87),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z2211,(R Z6890 u92 92),Z2211,Z2211⟩,Z3158,Z4687⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5073 u84 84) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1385,Z6020,Z1385,Z1385⟩,⟨(R u45 Z2385 45),(R Z7207 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3572⟩,⟨⟨Z303,Z5242,Z303,Z303⟩,⟨Z1765,Z6426,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R Z7725 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3868⟩,⟨⟨(R u12 Z585 12),(R (R Z5430 u86 86) u87 87),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1971 u104 104),Z6734,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2991,(R Z4310 u84 84)⟩,⟨⟨Z992,Z5652,Z992,Z992⟩,⟨(R u60 Z2250 60),(R Z6948 u92 92),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u64 Z3267 64),(R Z4758 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5100 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z6072 u104 104),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u64 Z2449 64),Z7314,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3645⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5302,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1824,Z6536,Z1824,Z1824⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7798 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(R Z4016 u72 72)⟩,⟨⟨(R Z693 u16 16),(R Z5480 u86 86),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z2051 u39 39) u56 56),Z6793,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,Z3042,(R Z4414 u87 87)⟩,⟨⟨(R Z1117 u24 24),Z5759,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6988 u92 92),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3366,(R (R Z4789 u72 72) u84 84)⟩⟩,⟨⟨⟨Z160,Z5160,Z160,Z160⟩,⟨(R u29 Z1507 29),Z6152,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),(R (R Z7514 u92 92) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3710⟩,⟨⟨(R Z506 u76 76),(R Z5343 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1846,Z6596,Z1846,Z1846⟩,(R Z2785 u86 86),Z4154⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R Z5542 u87 87),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z2160,Z6841,Z2160,Z2160⟩,(R u60 Z3062 60),Z4595⟩,⟨⟨(R u93 Z1287 93),Z5810,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2319 109),(R Z7057 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3454,(R Z4833 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4848 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1315,Z5846,Z1315,Z1315⟩,⟨(R u109 Z2324 109),Z7062,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3462⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z5178,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1565 29),Z6196,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z7522,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3718⟩,⟨⟨Z512,(R Z5354 u84 84),Z512,Z512⟩,⟨Z1854,(R Z6620 u104 104),Z1854,Z1854⟩,(R u120 (R u103 Z2816 103) 120),Z4171⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5553 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2176,Z6850,Z2176,Z2176⟩,(R u64 (R u60 Z3069 60) 64),Z4616⟩⟩,⟨⟨⟨Z35,(R Z4896 u72 72),Z35,Z35⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5988 u92 92),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2357 109),(R Z7145 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3528⟩,⟨⟨Z263,(R Z5212 u86 86),Z263,Z263⟩,⟨Z1734,(R Z6358 u92 92),Z1734,Z1734⟩,⟨(R u113 Z2556 113),(R Z7582 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3793⟩,⟨⟨(R Z562 u76 76),(R Z5401 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1925,Z6714,Z1925,Z1925⟩,Z2942,Z4251⟩,⟨⟨Z942,Z5611,Z942,Z942⟩,⟨Z2224,Z6901,Z2224,Z2224⟩,(R (R Z3207 u94 94) u128 128),Z4704⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5081 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1408 u92 92) u95 95),Z6035,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u109 Z2409 109),(R Z7243 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3593⟩,⟨⟨(R u103 Z341 103),Z5275,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u103 Z1797 103),(R Z6496 u92 92),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R Z7742 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3880⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5445 u86 86),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u103 Z2016 103),Z6745,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2996 u124 124),(R Z4335 u86 86)⟩,⟨⟨Z1003,Z5675,Z1003,Z1003⟩,⟨(R u12 Z2257 12),Z6953,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3319,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5114 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1476 29),Z6084,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7351 u92 92),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3656⟩,⟨⟨(R u65 Z446 65),(R (R Z5314 u84 84) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1829,Z6548,Z1829,Z1829⟩,⟨(R u113 Z2720 113),Z7844,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4042 u72 72)⟩,⟨⟨(R u80 Z710 80),(R Z5498 u86 86),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u45 Z2084 45),Z6812,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3047 u124 124),Z4452⟩,⟨⟨Z1167,Z5777,Z1167,Z1167⟩,⟨(R u45 Z2303 45),(R Z7009 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3385,(R (R (R Z4799 u72 72) u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4866 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1323,Z5862,Z1323,Z1323⟩,⟨Z2329,Z7086,Z2329,Z2329⟩,Z3467⟩,⟨⟨(R u1 Z195 1),Z5186,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1569 29),Z6216,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),(R Z7531 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3735⟩,⟨⟨(R u12 Z519 12),(R Z5373 u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1864,Z6636,Z1864,Z1864⟩,(R u103 Z2827 103),Z4186⟩,⟨⟨Z883,(R Z5567 u87 87),Z883,Z883⟩,⟨Z2183,Z6863,Z2183,Z2183⟩,(R u60 Z3076 60),Z4651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5058 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1369,(R Z6000 u104 104),Z1369,Z1369⟩,⟨(R u109 Z2361 109),Z7165,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3538⟩,⟨⟨Z291,(R Z5221 u86 86),Z291,Z291⟩,⟨Z1750,Z6378,Z1750,Z1750⟩,⟨(R u49 Z2578 49),Z7625,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3825⟩,⟨⟨(R u12 Z569 12),(R Z5411 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1940,(R Z6720 u92 92),Z1940,Z1940⟩,(R u60 Z2962 60),(R Z4280 u84 84)⟩,⟨⟨Z962,Z5620,Z962,Z962⟩,⟨Z2237,(R Z6909 u104 104),Z2237,Z2237⟩,(R u64 Z3216 64),Z4731⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5089 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u60 Z1417 60),(R Z6058 u92 92),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2420 109),Z7275,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3620⟩,⟨⟨Z357,Z5283,Z357,Z357⟩,⟨Z1815,(R Z6508 u92 92),Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z7761,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z3979 u72 72)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5467 u86 86),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6756 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u60 Z3006 60),(R Z4366 u86 86)⟩,⟨⟨(R Z1010 u24 24),Z5697,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2269,(R Z6963 u104 104),Z2269,Z2269⟩,Z3333,(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5128,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1494 93),Z6108,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z7491,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩,⟨⟨(R u12 Z475 12),(R (R Z5326 u84 84) u86 86),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1833,Z6560,Z1833,Z1833⟩,Z2744,(R Z4047 u72 72)⟩,⟨⟨(R Z746 u16 16),(R Z5512 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2136,(R Z6832 u92 92),Z2136,Z2136⟩,Z3051,Z4556⟩,⟨⟨(R Z1173 u24 24),Z5788,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2312 45),Z7017,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3395,(R (R Z4808 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4871 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1330,Z5956,Z1330,Z1330⟩,⟨(R u45 Z2333 45),(R Z7096 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3500⟩,⟨⟨(R u65 Z232 65),(R Z5195 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6250 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7540 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩,⟨⟨Z551,(R Z5380 u84 84),Z551,Z551⟩,⟨(R Z1870 u104 104),Z6656,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u120 (R u88 Z2873 88) 120),Z4216⟩,⟨⟨Z906,(R Z5575 u87 87),Z906,Z906⟩,⟨Z2189,Z6885,Z2189,Z2189⟩,(R u109 (R u93 Z3147 93) 109),Z4671⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5066,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1382,Z6010,Z1382,Z1382⟩,⟨(R u109 Z2365 109),Z7181,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3566⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z5233 u87 87),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1761,(R Z6408 u92 92),Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R (R Z7706 u92 92) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3861⟩,⟨⟨(R u12 Z579 12),(R (R Z5424 u86 86) u87 87),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1948,Z6725,Z1948,Z1948⟩,Z2982,(R Z4296 u84 84)⟩,⟨⟨(R Z986 u84 84),Z5638,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u60 Z2245 60),(R Z6921 u92 92),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R Z3261 u95 95) u128 128),(R (R Z4753 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5095 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u12 Z1427 12),Z6067,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2424 109),Z7310,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3641⟩,⟨⟨(R Z375 u16 16),Z5297,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1821,(R Z6516 u92 92),Z1821,Z1821⟩,⟨(R Z2651 u56 56),Z7776,(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5474 u86 86),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2043,(R Z6771 u104 104),Z2043,Z2043⟩,Z3037,(R Z4402 u87 87)⟩,⟨⟨(R u29 Z1044 29),Z5754,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6985 u92 92),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3357,(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z5150,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R Z6138 u104 104),(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨(R u113 Z2511 113),Z7495,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3691⟩,⟨⟨Z502,(R (R Z5339 u84 84) u87 87),Z502,Z502⟩,⟨Z1837,Z6582,Z1837,Z1837⟩,(R u120 Z2771 120),(R Z4132 u86 86)⟩,⟨⟨(R Z776 u95 95),(R Z5526 u87 87),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z2157,(R Z6837 u92 92),Z2157,Z2157⟩,(R u64 (R u60 Z3059 60) 64),Z4583⟩,⟨⟨(R u29 Z1261 29),Z5802,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2316 109),(R Z7042 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3434,(R (R Z4821 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4888 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1343,Z5974,Z1343,Z1343⟩,⟨(R u45 Z2337 45),(R Z7121 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3508⟩,⟨⟨Z250,(R Z5202 u84 84),Z250,Z250⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6270,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7544 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3761⟩,⟨⟨Z558,(R Z5385 u84 84),Z558,Z558⟩,⟨(R u109 Z1906 109),Z6680,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2927 113),Z4235⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5586 u87 87),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2212,(R Z6893 u104 104),Z2212,Z2212⟩,(R u64 Z3169 64),Z4691⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5074 u84 84) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1400,Z6024,Z1400,Z1400⟩,⟨(R u45 Z2386 45),Z7208,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3574⟩,⟨⟨Z306,Z5248,Z306,Z306⟩,⟨(R Z1787 u39 39),Z6428,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),(R Z7733 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3874⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5433 u86 86),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1972 u104 104),Z6735,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2992,(R Z4312 u84 84)⟩,⟨⟨Z993,Z5663,Z993,Z993⟩,⟨(R u12 Z2251 12),Z6949,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u64 (R u60 Z3270 60) 64),(R Z4761 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5101 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1468 29),Z6073,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u64 Z2452 64),(R (R Z7345 u92 92) u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3649⟩,⟨⟨Z406,Z5305,Z406,Z406⟩,⟨Z1825,(R Z6538 u104 104),Z1825,Z1825⟩,⟨(R u49 Z2682 49),(R Z7803 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4023 u72 72)⟩,⟨⟨(R Z694 u16 16),(R Z5489 u86 86),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z2052 u39 39),(R Z6795 u92 92),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3043,(R Z4415 u87 87)⟩,⟨⟨(R Z1118 u24 24),Z5760,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z2297 45),(R Z6989 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3372,(R (R Z4790 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5163,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1508 29),Z6178,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),(R Z7515 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3712⟩,⟨⟨(R Z507 u76 76),(R Z5345 u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1847,(R Z6604 u104 104),Z1847,Z1847⟩,Z2787,Z4155⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R Z5544 u87 87),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z2162,Z6842,Z2162,Z2162⟩,(R u64 (R u60 Z3063 60) 64),Z4599⟩,⟨⟨(R u93 Z1293 93),Z5816,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2320 109),Z7058,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3455,(R Z4837 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4859 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1316,Z5852,Z1316,Z1316⟩,⟨(R u109 Z2325 109),Z7082,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3463⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z5181,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1566 29),(R Z6204 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,(R Z7523 u104 104),Z2522,Z2522⟩,Z3719⟩,⟨⟨(R u12 Z513 12),(R Z5357 u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1858,(R Z6624 u104 104),Z1858,Z1858⟩,(R u120 Z2818 120),Z4172⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5554 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2177,(R Z6856 u104 104),Z2177,Z2177⟩,(R u64 (R u60 Z3070 60) 64),Z4617⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4897 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5992,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2358 109),Z7152,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3531⟩,⟨⟨Z267,(R Z5213 u86 86),Z267,Z267⟩,⟨Z1735,(R Z6360 u92 92),Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R Z7583 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3794⟩,⟨⟨(R Z563 u76 76),(R Z5403 u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1927,Z6715,Z1927,Z1927⟩,Z2946,(R (R Z4254 u84 84) u86 86)⟩,⟨⟨Z943,Z5612,Z943,Z943⟩,⟨Z2225,Z6903,Z2225,Z2225⟩,(R (R Z3208 u94 94) u128 128),Z4706⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5083 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1409 u92 92) u95 95),Z6036,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7245 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3594⟩,⟨⟨(R u103 Z344 103),Z5276,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1800,(R Z6500 u92 92),Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R Z7743 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3881⟩,⟨⟨Z618,(R Z5449 u86 86),Z618,Z618⟩,⟨(R u103 Z2022 103),Z6748,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2998 u124 124),(R Z4350 u86 86)⟩,⟨⟨Z1004,Z5679,Z1004,Z1004⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6955,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3320,(R (R Z4768 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5117,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1477 29),Z6086,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2490 49),Z7381,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3671⟩,⟨⟨Z459,(R (R Z5317 u84 84) u86 86),Z459,Z459⟩,⟨Z1830,Z6550,Z1830,Z1830⟩,⟨Z2731,Z7846,Z2731,Z2731⟩,(R Z4043 u72 72)⟩,⟨⟨(R Z722 u94 94),(R Z5501 u86 86),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u45 Z2090 45),Z6813,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R Z3048 u124 124),Z4479⟩,⟨⟨(R Z1169 u24 24),Z5778,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2304 45),(R Z7010 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3392,(R (R Z4803 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4867 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1327,Z5868,Z1327,Z1327⟩,⟨(R u45 Z2330 45),(R Z7087 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3488⟩,⟨⟨Z218,Z5192,Z218,Z218⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6220,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z7532,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3737⟩,⟨⟨(R u12 Z520 12),(R Z5375 u84 84),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R Z1865 u104 104),Z6644,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u103 Z2830 103),Z4187⟩,⟨⟨Z894,(R Z5570 u87 87),Z894,Z894⟩,⟨Z2184,Z6869,Z2184,Z2184⟩,(R u45 (R u29 Z3115 29) 45),Z4655⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5060,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1374,Z6004,Z1374,Z1374⟩,⟨(R u109 Z2362 109),Z7174,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3540⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z5226 u87 87),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1753,Z6382,Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R Z7692 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3830⟩,⟨⟨(R u12 Z573 12),(R Z5417 u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1943,Z6721,Z1943,Z1943⟩,Z2965,(R Z4288 u84 84)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5624,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2238,Z6910,Z2238,Z2238⟩,Z3237,Z4732⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5090 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u12 Z1421 12),(R Z6060 u92 92),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2421 109),Z7285,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3632⟩,⟨⟨Z360,Z5284,Z360,Z360⟩,⟨Z1818,(R Z6510 u92 92),Z1818,Z1818⟩,⟨Z2626,(R Z7769 u104 104),Z2626,Z2626⟩,(R Z3980 u72 72)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5468 u86 86),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6757,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u60 Z3009 60),(R Z4367 u86 86)⟩,⟨⟨(R Z1011 u24 24),Z5700,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2270,Z6966,Z2270,Z2270⟩,Z3337,(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5129,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1495 93),Z6120,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z7492,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3677⟩,⟨⟨Z478,(R (R Z5331 u84 84) u87 87),Z478,Z478⟩,⟨Z1834,Z6564,Z1834,Z1834⟩,Z2754,(R Z4048 u72 72)⟩,⟨⟨(R Z747 u16 16),(R Z5516 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2150,(R Z6833 u92 92),Z2150,Z2150⟩,(R u60 Z3054 60),Z4563⟩,⟨⟨Z1254,Z5797,Z1254,Z1254⟩,⟨(R u109 Z2313 109),Z7022,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3397,(R (R Z4811 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4874 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1332,Z5958,Z1332,Z1332⟩,⟨(R u45 Z2334 45),(R Z7118 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3501⟩,⟨⟨(R u65 Z233 65),(R Z5196 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6252 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7541 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3758⟩,⟨⟨Z554,(R Z5381 u84 84),Z554,Z554⟩,⟨Z1871,Z6664,Z1871,Z1871⟩,(R u120 (R u88 Z2879 88) 120),Z4219⟩,⟨⟨Z907,(R Z5576 u87 87),Z907,Z907⟩,⟨Z2209,Z6887,Z2209,Z2209⟩,(R u109 (R u93 Z3150 93) 109),Z4672⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5068,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1383,Z6012,Z1383,Z1383⟩,⟨Z2382,Z7183,Z2382,Z2382⟩,Z3568⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z5234 u87 87),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1762,Z6412,Z1762,Z1762⟩,⟨(R u49 Z2590 49),(R (R Z7707 u92 92) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3864⟩,⟨⟨(R u12 Z580 12),(R (R Z5426 u86 86) u87 87),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1949,Z6726,Z1949,Z1949⟩,Z2989,(R Z4306 u84 84)⟩,⟨⟨(R Z988 u87 87),Z5645,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u12 Z2246 12),(R Z6924 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R Z3263 u95 95),(R (R Z4754 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5096 u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u60 Z1428 60),Z6068,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2435,(R Z7312 u104 104),Z2435,Z2435⟩,Z3642⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5298,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1822,(R Z6524 u92 92),Z1822,Z1822⟩,⟨(R u120 Z2660 120),Z7789,(R u120 Z2660 120),(R u120 Z2660 120)⟩,(R Z3998 u72 72)⟩,⟨⟨Z671,(R Z5476 u86 86),Z671,Z671⟩,⟨Z2045,Z6772,Z2045,Z2045⟩,Z3038,(R Z4403 u87 87)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z5755,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6986 u92 92),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3359,(R (R (R Z4784 u72 72) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5155,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u29 Z1505 29),Z6148,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),(R Z7512 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3707⟩,⟨⟨Z503,(R Z5340 u84 84),Z503,Z503⟩,⟨Z1838,Z6584,Z1838,Z1838⟩,(R u120 Z2772 120),Z4151⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R Z5527 u87 87),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z2158,Z6839,Z2158,Z2158⟩,(R u60 Z3060 60),Z4587⟩,⟨⟨(R u93 Z1281 93),Z5806,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2317 109),Z7054,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3451,(R (R Z4825 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4889 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1353,Z5978,Z1353,Z1353⟩,⟨(R u45 Z2338 45),(R Z7122 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3512⟩,⟨⟨Z259,(R Z5203 u84 84),Z259,Z259⟩,⟨Z1712,Z6274,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z7546,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3763⟩,⟨⟨(R Z559 u76 76),(R Z5388 u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6682,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2928 113),Z4236⟩,⟨⟨(R Z933 u84 84),Z5593,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2217,Z6894,Z2217,Z2217⟩,(R u64 Z3172 64),Z4701⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5075 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1401,Z6030,Z1401,Z1401⟩,⟨(R u45 Z2394 45),Z7209,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3575⟩,⟨⟨Z308,Z5253,Z308,Z308⟩,⟨(R Z1788 u39 39),Z6430,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),Z7734,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3875⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5438 u86 86),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1973 u104 104),(R Z6737 u92 92),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2993 u124 124),(R Z4331 u86 86)⟩,⟨⟨Z997,Z5667,Z997,Z997⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6950,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R u64 (R u60 Z3276 60) 64),(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5106 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1469 29),Z6075,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2457 u16 16),(R Z7346 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3651⟩,⟨⟨(R u1 Z408 1),Z5306,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1826,(R Z6540 u104 104),Z1826,Z1826⟩,⟨(R u113 Z2708 113),(R Z7810 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4027 u72 72)⟩,⟨⟨(R Z695 u16 16),(R Z5493 u86 86),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6798 u104 104),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3044,(R Z4418 u87 87)⟩,⟨⟨(R Z1119 u24 24),Z5772,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z2298 45),(R Z6990 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3373,(R (R Z4794 u72 72) u84 84)⟩⟩,⟨⟨⟨Z164,Z5164,Z164,Z164⟩,⟨(R u29 Z1509 29),Z6180,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),(R Z7516 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3713⟩,⟨⟨(R Z508 u76 76),(R Z5347 u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1848,(R Z6608 u104 104),Z1848,Z1848⟩,Z2802,Z4163⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z5546 u87 87),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z2164,Z6843,Z2164,Z2164⟩,(R u64 (R u60 Z3065 60) 64),Z4601⟩,⟨⟨Z1304,Z5841,Z1304,Z1304⟩,⟨(R u109 Z2321 109),Z7059,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3456,(R Z4839 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4861 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1321,Z5855,Z1321,Z1321⟩,⟨(R u109 Z2326 109),(R Z7084 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3464⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5182,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1567 29),Z6210,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z7524,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3724⟩,⟨⟨(R u12 Z515 12),(R Z5358 u84 84),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1859,Z6632,Z1859,Z1859⟩,(R u120 (R u103 Z2819 103) 120),Z4183⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5557 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2178,(R Z6857 u104 104),Z2178,Z2178⟩,(R u64 (R u60 Z3071 60) 64),Z4619⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4903 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,Z5996,Z1360,Z1360⟩,⟨(R u109 Z2359 109),Z7155,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3533⟩,⟨⟨Z269,(R Z5215 u86 86),Z269,Z269⟩,⟨Z1736,Z6374,Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R Z7606 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3799⟩,⟨⟨(R u12 Z567 12),(R Z5407 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1936,Z6717,Z1936,Z1936⟩,(R u60 Z2958 60),(R Z4276 u84 84)⟩,⟨⟨Z959,Z5615,Z959,Z959⟩,⟨Z2235,Z6904,Z2235,Z2235⟩,(R Z3209 u94 94),Z4707⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5087 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1411 u92 92) u95 95),Z6048,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u109 Z2411 109),Z7250,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3595⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5278,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u103 Z1808 103),(R (R Z6504 u92 92) u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z7748,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3886⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5464 u86 86),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6750,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2999,(R Z4352 u86 86)⟩,⟨⟨Z1005,Z5688,Z1005,Z1005⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6960 u92 92),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3325,(R (R Z4769 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5122,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1483 29),Z6092,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2505 49),Z7390,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3672⟩,⟨⟨(R u12 Z471 12),(R (R Z5318 u84 84) u86 86),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1831,Z6552,Z1831,Z1831⟩,Z2734,(R Z4045 u72 72)⟩,⟨⟨Z724,(R Z5502 u86 86),Z724,Z724⟩,⟨(R u109 Z2110 109),(R Z6829 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3049 u124 124),Z4495⟩,⟨⟨(R Z1170 u24 24),Z5781,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2306 45),(R Z7011 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3393,(R (R Z4806 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4869 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1328,Z5935,Z1328,Z1328⟩,⟨(R u45 Z2331 45),Z7088,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489⟩,⟨⟨(R u65 Z221 65),(R (R Z5193 u84 84) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6224,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z7533,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3738⟩,⟨⟨(R u12 Z522 12),(R Z5376 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1867 u104 104),Z6648,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u120 Z2867 120),Z4188⟩,⟨⟨Z900,(R Z5571 u87 87),Z900,Z900⟩,⟨Z2185,Z6876,Z2185,Z2185⟩,(R u45 (R u29 Z3121 29) 45),Z4656⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5061,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1380,Z6006,Z1380,Z1380⟩,⟨(R u109 Z2363 109),(R Z7177 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3563⟩,⟨⟨(R Z295 u72 72),(R Z5228 u87 87),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1755,Z6392,Z1755,Z1755⟩,⟨(R u49 Z2587 49),(R Z7699 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3854⟩,⟨⟨(R u12 Z574 12),(R (R Z5418 u86 86) u87 87),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1945,(R Z6723 u104 104),Z1945,Z1945⟩,Z2978,(R Z4292 u84 84)⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z5633,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2241,Z6914,Z2241,Z2241⟩,(R (R Z3259 u95 95) u128 128),(R Z4751 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5092 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u60 Z1422 60),Z6062,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7307,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3633⟩,⟨⟨Z366,Z5293,Z366,Z366⟩,⟨Z1819,(R Z6512 u92 92),Z1819,Z1819⟩,⟨Z2628,(R Z7770 u104 104),Z2628,Z2628⟩,(R Z3983 u72 72)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5471 u86 86),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6759,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z3015,(R Z4368 u86 86)⟩,⟨⟨(R Z1015 u24 24),Z5701,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2273,(R Z6982 u92 92),Z2273,Z2273⟩,Z3351,(R Z4779 u72 72)⟩⟩,⟨⟨⟨Z141,Z5133,Z141,Z141⟩,⟨(R u93 Z1496 93),(R Z6127 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R Z7493 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3679⟩,⟨⟨Z491,(R (R Z5335 u84 84) u87 87),Z491,Z491⟩,⟨Z1835,(R Z6572 u104 104),Z1835,Z1835⟩,(R u120 Z2762 120),Z4123⟩,⟨⟨(R Z748 u16 16),(R Z5520 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2151,(R Z6834 u92 92),Z2151,Z2151⟩,(R u60 Z3056 60),Z4567⟩,⟨⟨(R u29 Z1255 29),Z5800,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2314 109),Z7029,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3432,(R (R Z4812 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4875 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1333,Z5960,Z1333,Z1333⟩,⟨(R u45 Z2335 45),(R Z7119 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3505⟩,⟨⟨(R u65 Z239 65),(R Z5198 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6256,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7542 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3759⟩,⟨⟨Z556,(R Z5383 u84 84),Z556,Z556⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6674,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128),Z4227⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z5579 u87 87),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z2210,Z6888,Z2210,Z2210⟩,(R u109 (R u93 Z3151 93) 109),Z4675⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5072,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1384,Z6016,Z1384,Z1384⟩,⟨(R u45 Z2383 45),(R Z7204 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3569⟩,⟨⟨Z300,Z5237,Z300,Z300⟩,⟨Z1763,Z6416,Z1763,Z1763⟩,⟨(R u49 Z2591 49),(R Z7718 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3866⟩,⟨⟨(R u12 Z581 12),(R (R Z5429 u86 86) u87 87),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1969,Z6732,Z1969,Z1969⟩,Z2990,(R Z4308 u84 84)⟩,⟨⟨Z991,Z5646,Z991,Z991⟩,⟨(R u12 Z2249 12),Z6946,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u64 (R u60 Z3265 60) 64),(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5097 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z6070 u104 104),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u64 Z2443 64),Z7313,(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3644⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5301,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1823,(R Z6528 u92 92),Z1823,Z1823⟩,⟨(R u120 Z2666 120),(R Z7797 u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(R Z4012 u72 72)⟩,⟨⟨(R Z692 u16 16),(R Z5479 u86 86),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z2048,Z6774,Z2048,Z2048⟩,Z3041,(R Z4404 u87 87)⟩,⟨⟨(R Z1116 u24 24),Z5756,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6987 u92 92),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3361,(R (R (R Z4785 u72 72) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5156,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u29 Z1506 29),Z6150,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),(R Z7513 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3708⟩,⟨⟨Z504,(R Z5342 u84 84),Z504,Z504⟩,⟨Z1840,Z6588,Z1840,Z1840⟩,(R u120 Z2774 120),Z4152⟩,⟨⟨(R u80 Z807 80),(R Z5531 u87 87),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z2159,(R Z6840 u104 104),Z2159,Z2159⟩,(R u60 Z3061 60),Z4588⟩,⟨⟨(R u93 Z1286 93),Z5809,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2318 109),Z7055,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3452,(R Z4828 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4892 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5980,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2339 45),(R Z7125 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3514⟩,⟨⟨Z261,(R Z5206 u84 84),Z261,Z261⟩,⟨Z1723,Z6350,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z7559,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3765⟩,⟨⟨(R Z560 u76 76),(R Z5389 u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6704,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2933 113),Z4247⟩,⟨⟨Z936,Z5608,Z936,Z936⟩,⟨Z2220,Z6895,Z2220,Z2220⟩,Z3183,Z4702⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5078 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1406,Z6032,Z1406,Z1406⟩,⟨(R u45 Z2395 45),(R (R Z7240 u92 92) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3589⟩,⟨⟨(R Z322 u39 39),Z5270,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1789,Z6432,Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z7735,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3877⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5442 u86 86),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R Z1974 u104 104),Z6742,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2994 u124 124),(R Z4332 u86 86)⟩,⟨⟨Z998,Z5670,Z998,Z998⟩,⟨(R u60 Z2254 60),(R Z6951 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3317,(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5110 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1470 29),Z6080,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2468 80),(R Z7347 u92 92),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3652⟩,⟨⟨(R u65 Z434 65),Z5312,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1827,Z6543,Z1827,Z1827⟩,⟨(R u113 Z2713 113),Z7825,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4031 u72 72)⟩,⟨⟨Z696,(R Z5494 u86 86),Z696,Z696⟩,⟨(R (R Z2055 u39 39) u56 56),Z6800,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3045,(R Z4419 u87 87)⟩,⟨⟨(R Z1121 u24 24),Z5773,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z2299 45),(R Z6993 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3382,(R (R Z4797 u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5173,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1510 29),(R Z6190 u92 92),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2517 113),(R Z7518 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3715⟩,⟨⟨(R Z509 u76 76),(R Z5350 u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1852,(R Z6610 u104 104),Z1852,Z1852⟩,(R (R Z2810 u39 39) u56 56),Z4167⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5549 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2165,(R Z6848 u104 104),Z2165,Z2165⟩,(R u60 Z3066 60),Z4603⟩,⟨⟨Z1307,Z5842,Z1307,Z1307⟩,⟨(R u109 Z2322 109),(R Z7060 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3458,(R Z4840 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21033 ok21033)

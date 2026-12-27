import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s28612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 1153049061244076102) (lf 57349)) (node (lf 7852171285) (lf 1144052852273938499) (lf 7852171285) (lf 7852171285)) (node (lf 134705007206597) (lf 9372026953419035902006) (lf 134705007206597) (lf 134705007206597)) (node (lf 7449960495) (lf 17181925456) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570207763) (lf 918821190502998046) (lf 5570207763) (lf 5570207763)) (node (lf 1564843) (lf 7822203205952626606120) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 8265105231896812109908) (lf 1810635) (lf 1810635)) (node (lf 1135041812513849524) (lf 1071946878649925640) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10551960982613777367054) (lf 963865983540813870) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172896167502018) (lf 810742498980167724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843843) (lf 138005084798988) (lf 843843) (lf 843843)) (node (lf 141304358953199) (lf 1108015258624950284) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11342766245) (lf 963880284506996808) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 8855392014166615818286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454227529) (lf 1130531060959739942) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260711) (lf 8560036937906308562980) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3260777) (lf 9003056061838852423768) (lf 1597587)) (node (lf 7986405415) (lf 6641611579735509680158) (lf 7986405415) (lf 7986405415)) (node (lf 103367511432038939215151174) (lf 1135019264605519936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856946257) (lf 1071984265065775208) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 98966046916740) (lf 1144001175226966046) (lf 98966046916740) (lf 98966046916740)) (node (lf 499757) (lf 819747499211669544) (lf 499757) (lf 499757)) (node (lf 8389402717) (lf 1135030259722158176) (lf 8389402717) (lf 8389402717)) (node (lf 113038991888536552793096246) (lf 140750776483848) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88253503491431971867082756) (lf 98966986227764) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035937878814244998) (lf 7822338316140471222316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 138005219033102) (lf 1990851) (lf 1990851)) (node (lf 141304291885280) (lf 1071947978161569806) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 59926403915789) (lf 1080976071694614604) (lf 59926403915789) (lf 59926403915789)) (node (lf 5033746447) (lf 8855256909476329340980) (lf 5033746447) (lf 5033746447)) (node (lf 1080992019110461608) (lf 1044942876092203076) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375425) (lf 1107975676206120996) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3162487) (lf 9076870070726705397868) (lf 1105927)) (node (lf 450613) (lf 963857187447767070) (lf 450613) (lf 450613)) (node (lf 9076770979996205891734) (lf 1144037459110920256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248952557) (lf 140754334629998) (lf 17248952557) (lf 17248952557))) (node (node (lf 100615985488007) (lf 92369916461096) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341871) (lf 9371846801737359360040) (lf 8523341871) (lf 8523341871)) (node (lf 794719) (lf 107762541953032) (lf 794719) (lf 794719)) (node (lf 66528440295513) (lf 140753461166088) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 30239724216359) (lf 109955995164736) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 1135001672419835948) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1130538756333289492) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 1062977062656868366) (lf 3178761) (lf 3178761))) (node (node (lf 11142328850567594852366) (lf 116561319755860) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192781) (lf 9371864822732938641460) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792478765) (lf 972886379418288198) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408201) (lf 8707908129171172032550) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9740205152082650513412) (lf 3408255) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 991297) (lf 9371909846634584522782) (lf 991297) (lf 991297)) (node (lf 103972048137830297584173128) (lf 1135017065582624840) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 68727597867093) (lf 127550328258568) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5972860937) (lf 1008900885470511148) (lf 5972860937) (lf 5972860937)) (node (lf 1630403) (lf 1008898683561574440) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 138005084798984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347516) (lf 882796790993436684) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6715398561535624495238) (lf 131948912074816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127556839325892) (lf 900815587818078254) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986798663) (lf 1130511269615927332) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 7305658333195195957270) (lf 3490077) (lf 3490077))) (node (node (lf 1974441) (lf 1135030262339436640) (lf 1974441) (lf 1974441)) (node (lf 46734814781461) (lf 963870381587300406) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057627309) (lf 140754334302278) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375445) (lf 8560262135479863541828) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1044953867785797712) (lf 1106053)) (node (lf 134702322573461) (lf 6715371534432717832222) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 954873077803057216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203907735783) (lf 1130533263338471512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013707411) (lf 963857187447791646) (lf 12013707411) (lf 12013707411)) (node (lf 1466523) (lf 783718702192640040) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1080980466855444564) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 1062940778772611080) (lf 2023543) (lf 2023543))) (node (node (lf 1835166) (lf 1135002774548742190) (lf 1835166) (lf 1835166)) (node (lf 8412670172895966150788) (lf 7896026213243641315372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 138001863180302) (lf 1892581) (lf 1892581)) (node (lf 141304358887615) (lf 1044916484389896206) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127554691580068) (lf 1080973874818842696) (lf 127554691580068) (lf 127554691580068)) (node (lf 120960038027460) (lf 963865985822670894) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528037642281) (lf 1130537658029604902) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391789) (lf 7305793448880598712356) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1153051261475323992) (lf 1409359877)) (node (lf 93696104730988573316399126) (lf 9371729702649489375262) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215052822) (lf 1080980466318344256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1657386792662171752) (lf 140753058881640) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 954862087049461892) (lf 810740302842593320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091061) (lf 963862685005905960) (lf 16980091061) (lf 16980091061)) (node (lf 761941) (lf 10401972232) (lf 761941) (lf 761941)) (node (lf 140204310323415) (lf 130849266335752) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88255274414894044026257412) (lf 107214598045750) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 9371864818334892130348) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 1130485979774369812) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 972886377069330446) (lf 3162371) (lf 3162371))) (node (node (lf 15906218155) (lf 1135019264605519939) (lf 15906218155) (lf 15906218155)) (node (lf 12322848423588385046542) (lf 954862082686713908) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1080992018976014504) (lf 1130533261996294212) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522881) (lf 8781695104366632828964) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 1153056760509939822) (lf 4764803079)) (node (lf 8120705079) (lf 1134993975837982750) (lf 8120705079) (lf 8120705079)) (node (lf 5973401685) (lf 138546787582016) (lf 5973401685) (lf 5973401685)) (node (lf 7986913395) (lf 140754334695542) (lf 7986913395) (lf 7986913395))) (node (node (lf 819742003734659206) (lf 783720904101576748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 8855355982071061905448) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 138001997414408) (lf 8523604055) (lf 8523604055)) (node (lf 8121131113) (lf 118753161494540) (lf 8121131113) (lf 8121131113))) (node (node (lf 56628540203047) (lf 112163272884288) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 7527082325669036064814) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 1130494776001740822) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 1108016358136594446) (lf 3326217) (lf 3326217))) (node (node (lf 12819226791) (lf 1144030866671910996) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 9371909858729212428340) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429645) (lf 1130531063107223622) (lf 68726792429645) (lf 68726792429645)) (node (lf 3457357) (lf 1153052357631524902) (lf 3457357) (lf 3457357)))) (node (node (node (lf 3020005387) (lf 3539327) (lf 3020005387) (lf 3020005387)) (node (lf 1007677) (lf 1134993975838441502) (lf 1007677) (lf 1007677)) (node (lf 123709622493385) (lf 9298113888429124780108) (lf 123709622493385) (lf 123709622493385)) (node (lf 112434676557187077582389332) (lf 1071938082556772360) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1302683) (lf 107213927415852) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 9372026945722454507560) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 17181925384) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224719085) (lf 140750642249740) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486322024707295297670) (lf 8053612608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 630859) (lf 1008901980485582894) (lf 630859) (lf 630859)) (node (lf 16577798375) (lf 1130522264732368932) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 1153030366324899862) (lf 3440927) (lf 3440927))) (node (node (lf 3691405331) (lf 1135039058432458864) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632900) (lf 1135007169977516086) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127393965) (lf 127553751547984) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359063) (lf 1153049061109858372) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1062977062656868432) (lf 1597573)) (node (lf 846776247694688404) (lf 8264898036627138740254) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9003002018649834291348) (lf 109959216431168) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144046262788374758) (lf 1130537661385048152) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 172051) (lf 1080950779504255006) (lf 172051) (lf 172051)) (node (lf 9224227824150015983770) (lf 7527082322370501181480) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1008923972329013334) (lf 2056403) (lf 2056403)) (node (lf 69827109511223) (lf 972885277557686280) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 417827) (lf 98966985769012) (lf 417827) (lf 417827)) (node (lf 5839052807) (lf 954857684640202796) (lf 5839052807) (lf 5839052807)) (node (lf 1876131) (lf 16844980238) (lf 1876131) (lf 1876131)) (node (lf 9445881521099197104318) (lf 891802890870751246) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7181033515) (lf 1144024264971190339) (lf 7181033515) (lf 7181033515)) (node (lf 129757137707204) (lf 9298167915131978907694) (lf 129757137707204) (lf 129757137707204)) (node (lf 108807751488355205487820840) (lf 891820486613844036) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506479) (lf 8560181053094384680996) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 1153056759033544792) (lf 2483134469)) (node (lf 135801968320663) (lf 810734802398773278) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 1008923970718318656) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107241) (lf 1099008061853302892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691241495) (lf 900827139132686376) (lf 3691241495) (lf 3691241495)) (node (lf 4362592311) (lf 1134999473396121640) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 85222083428360) (lf 15101305045) (lf 15101305045)) (node (lf 1144050111280365782) (lf 140751984590856) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 125906229469349) (lf 1008913531129298998) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852103) (lf 9371900847131911159852) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852630117) (lf 1130512368053829652) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 118753162035214) (lf 3260675) (lf 3260675))) (node (node (lf 1062952877763674276) (lf 963886874261880899) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879004368910) (lf 98964100087860) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16040960235) (lf 1130538759554515012) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 882796791798988838) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (node (lf 4362510377) (lf 9298059819944828796958) (lf 4362510377) (lf 4362510377)) (node (lf 5973401673) (lf 918844283200045128) (lf 5973401673) (lf 5973401673)) (node (lf 16577896691) (lf 108856348868616) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386419851398) (lf 94562496806956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1144019320927797406) (lf 954855488033030184) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8523603999) (lf 138003205521416) (lf 8523603999) (lf 8523603999)) (node (lf 1024123) (lf 738671705165299724) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120682653817520134) (lf 117658683621440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877828) (lf 9371756733043346669614) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041038983332) (lf 1130531059885998102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211535) (lf 738671708118220820) (lf 3211535) (lf 3211535))) (node (node (lf 1433773) (lf 117655797940291) (lf 1433773) (lf 1433773)) (node (lf 16309199059) (lf 9298239976024551850036) (lf 16309199059) (lf 16309199059)) (node (lf 132507057873101) (lf 1071965571220619334) (lf 132507057873101) (lf 132507057873101)) (node (lf 3408207) (lf 8781541999571487998020) (lf 3408207) (lf 3408207)))) (node (node (node (lf 5167751181) (lf 783715955963707422) (lf 5167751181) (lf 5167751181)) (node (lf 417835) (lf 8855211866882985787432) (lf 417835) (lf 417835)) (node (lf 123159866671304) (lf 9298122895628379537484) (lf 123159866671304) (lf 123159866671304)) (node (lf 139104664576181) (lf 972859988789870600) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 156136825651220) (lf 810743601377476654) (lf 156136825651220) (lf 156136825651220)) (node (lf 97926681115941660810297348) (lf 6715398563727063498796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474265) (lf 138001997414412) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445872513900345000124) (lf 140750776483852) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112241189) (lf 138551552344128) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 1144009971319963694) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 1130537657895387172) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 1071939182068891670) (lf 3178789) (lf 3178789))) (node (node (lf 16308936883) (lf 1144046255204073539) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530437) (lf 8855355989767643299894) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298240007368015970476) (lf 129750627352656) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3490135) (lf 1044943972181082182) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1108015258624950352) (lf 1597575)) (node (lf 9002857884217955877012) (lf 774706001621647390) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 963882476215304256) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144046262788341934) (lf 140751984877656) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5704687637) (lf 1134996726899245086) (lf 5704687637) (lf 5704687637)) (node (lf 532541) (lf 7379517376979811090472) (lf 532541) (lf 532541)) (node (lf 9224371956932425629850) (lf 1144031961552978006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975260727) (lf 108857020432392) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1466531) (lf 954862087988478004) (lf 1466531) (lf 1466531)) (node (lf 127007083520135) (lf 94566053576748) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892515) (lf 129752774836238) (lf 1892515) (lf 1892515)) (node (lf 141304358904033) (lf 140748494503950) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11745452171) (lf 963882476215304259) (lf 11745452171) (lf 11745452171)) (node (lf 7449747527) (lf 1144009971320422446) (lf 7449747527) (lf 7449747527)) (node (lf 108807751488355205353373736) (lf 138001863278660) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391803) (lf 1044925280483409956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3178869) (lf 1153052362060709992) (lf 4630814725)) (node (lf 1107986125593821334) (lf 819742001653530654) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804116066455) (lf 1144031961552699456) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194345) (lf 1130538762238869612) (lf 16175194345) (lf 16175194345))) (node (node (lf 47832447049751) (lf 1008898686447255592) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 7896107275837910876200) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 90170355646472) (lf 16980353237) (lf 16980353237)) (node (lf 1144050110474928310) (lf 140753058463752) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8412490009117514285188) (lf 107214598504502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964745) (lf 9371909854331165917228) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 1062934734143586324) (lf 7852564517) (lf 7852564517)) (node (lf 3449251) (lf 17180524558) (lf 3449251) (lf 3449251))) (node (node (lf 61026049777679) (lf 1080980466318344259) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 900818889574252596) (lf 6510223433) (lf 6510223433)) (node (lf 9224444023324234301610) (lf 108862053679174) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 1044926379995037734) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 8120606761) (lf 918821193455861790) (lf 8120606761) (lf 8120606761)) (node (lf 8120901717) (lf 9371909869724328706120) (lf 8120901717) (lf 8120901717)) (node (lf 9224480056519836713138) (lf 91262015356936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 188425) (lf 918841537910636588) (lf 188425) (lf 188425)) (node (lf 581699) (lf 963862687287787560) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 138004547862536) (lf 17114587351) (lf 17114587351)) (node (lf 2089211) (lf 891802890870751244) (lf 2089211) (lf 2089211))) (node (node (lf 100616656707719) (lf 123156241842240) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906183) (lf 8855256906177794457646) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274567) (lf 1130538756467507222) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 8781623037976501747732) (lf 3375389) (lf 3375389))) (node (node (lf 1974447) (lf 1080987066810892384) (lf 1974447) (lf 1974447)) (node (lf 8929188018558074372242) (lf 9372080995515052818484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104396091621) (lf 1107994368239648838) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244369) (lf 1071964470836330564) (lf 3244369) (lf 3244369)))) (node (node (node (lf 3154239495) (lf 86865915412510) (lf 3154239495) (lf 3154239495)) (node (lf 1548459) (lf 6715398561528040243240) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 9372026965513663807564) (lf 778315) (lf 778315)) (node (lf 139104664330421) (lf 891802890870751240) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 34636696838159) (lf 900815587818102830) (lf 34636696838159) (lf 34636696838159)) (node (lf 112713432342661) (lf 783720901215895596) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942040) (lf 138004279394316) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 14093884496544902529118) (lf 1062968266563715084) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2751766537) (lf 918844288233209928) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 9371846805035894243374) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 1130512369261789222) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 9076861016248450646038) (lf 3326245) (lf 3326245))) (node (node (lf 1482805) (lf 138551552344184) (lf 1482805) (lf 1482805)) (node (lf 134705007239381) (lf 8855401025763917086774) (lf 134705007239381) (lf 134705007239381)) (node (lf 8523751535) (lf 138005084799056) (lf 8523751535) (lf 8523751535)) (node (lf 3391835) (lf 8560262136579375169606) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 9076861042636729712710) (lf 90119)) (node (lf 64324987297813) (lf 1144052856904466556) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 1135007169977974838) (lf 121510330671253) (lf 121510330671253)) (node (lf 7449927727) (lf 1044953869060997208) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570224147) (lf 918841536971112478) (lf 5570224147) (lf 5570224147)) (node (lf 1564827) (lf 7895990182247599030312) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 8855401042256591503444) (lf 2056413) (lf 2056413)) (node (lf 1103514964915290292) (lf 140748494503944) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12819095703) (lf 1008901984982138926) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 9297969755648862617644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876611) (lf 17181925388) (lf 876611) (lf 876611)) (node (lf 141304358953183) (lf 140753326931980) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 128104447402149) (lf 1008916280780783688) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 954858786567913518) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500738633) (lf 1062940781927301158) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309863) (lf 8707610890496253411364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 9076843038133824847960) (lf 7158066364012550996100)) (node (lf 7986405399) (lf 783713200876404766) (lf 7986405399) (lf 7986405399)) (node (lf 103366625961301253300994070) (lf 1144026463994478656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856913489) (lf 1130534363923857512) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 116558232961156) (lf 1144021518340046878) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389107757) (lf 900812289283194920) (lf 8389107757) (lf 8389107757)) (node (lf 794717) (lf 1144037459111116896) (lf 794717) (lf 794717)) (node (lf 140204310421719) (lf 118753162035208) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414894044227608610) (lf 107214464286772) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466154191170060422) (lf 7896125292435443646508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 17181138958) (lf 1990819) (lf 1990819)) (node (lf 1157564759124345056) (lf 107757508788238) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 11068532865973856059428) (lf 1080976073842098252) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7449698319) (lf 819754096281436212) (lf 7449698319) (lf 7449698319)) (node (lf 8855486620552901755048) (lf 1044942873944719428) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408193) (lf 140748494864420) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1153052362329145452) (lf 1006706695)) (node (lf 8120623157) (lf 1008893184392560670) (lf 8120623157) (lf 8120623157)) (node (lf 9076798002144061472918) (lf 131949449314368) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248952553) (lf 1130538762775740532) (lf 17248952553) (lf 17248952553))) (node (node (lf 118208171532423) (lf 107213658980392) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341855) (lf 7822338313941447966760) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 138001863180296) (lf 8523620447) (lf 8523620447)) (node (lf 8121147497) (lf 90162369511436) (lf 8121147497) (lf 8121147497))) (node (node (lf 25841275035655) (lf 109964249595968) (lf 25841275035655) (lf 25841275035655)) (node (lf 57730333745221) (lf 1144008871808794668) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 140747891441684) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 1071984262045827086) (lf 3211529) (lf 3211529))) (node (node (lf 11142328850567594819598) (lf 1135023662652096579) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192777) (lf 9371900851529957670964) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930637) (lf 1130522267014070342) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424585) (lf 8781695105466144456742) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 991273) (lf 1080950780041494558) (lf 991273) (lf 991273)) (node (lf 123709622509781) (lf 1144024264971583560) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727597867061) (lf 130849265795080) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 729109) (lf 1008913530458210348) (lf 729109) (lf 729109)) (node (lf 1663171) (lf 9298167911833444024360) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 135250333057032) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675216444) (lf 891803990382395404) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8486322024707362447522) (lf 131954482479168) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127557845983430) (lf 918829986595995694) (lf 127557845983430) (lf 127557845983430)) (node (lf 7986798631) (lf 891802896575283236) (lf 7986798631) (lf 7986798631)) (node (lf 3522845) (lf 882787995705966614) (lf 3522845) (lf 3522845))) (node (node (lf 131953073684648) (lf 1144037463741677664) (lf 131953073684648) (lf 131953073684648)) (node (lf 64327403610181) (lf 1008906378532094006) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590605) (lf 118757658394704) (lf 139104127590605) (lf 139104127590605)) (node (lf 3391829) (lf 8707836088069808390212) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1062968266563715152) (lf 1138821)) (node (lf 103915996881045) (lf 756691603112132638) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 963880277192015936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203907735727) (lf 1071975466825269336) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 963877533244899358) (lf 14161191059) (lf 14161191059)) (node (lf 2056371) (lf 9297942731852075089960) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 9372026969911710318676) (lf 2056415) (lf 2056415)) (node (lf 69827109511283) (lf 140748628738056) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 303139) (lf 1135002771931029550) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 819749698234925100) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 108862053597198) (lf 1925349) (lf 1925349)) (node (lf 9445881521099734106334) (lf 891795194289242126) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1400875) (lf 109959216431171) (lf 1400875) (lf 1400875)) (node (lf 129756131049668) (lf 9298122879135705120814) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129453998121) (lf 1130538757541249062) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457325) (lf 882795692287361060) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 9076870059731589120088) (lf 2483101701)) (node (lf 135801968418967) (lf 810734798640676894) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415315) (lf 116556286296128) (lf 135804250415315) (lf 135804250415315)) (node (lf 1657386792662171728) (lf 140754334580840) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 116560313360516) (lf 92369916002344) (lf 116560313360516) (lf 116560313360516)) (node (lf 16980091053) (lf 1008898681950699560) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 16844423176) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323383) (lf 17180524552) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517413531813) (lf 918834384642531382) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964805) (lf 8855392013067104190508) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 1130493676355878932) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 1044943972181000206) (lf 3187075) (lf 3187075))) (node (node (lf 12684992677) (lf 1135019269370642508) (lf 12684992677) (lf 12684992677)) (node (lf 12322920481182422974478) (lf 963869282075672628) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1925227) (lf 1130534361507938372) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 1153049058962374692) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1153056760912593012) (lf 1543626759)) (node (lf 450601) (lf 1144001175226941470) (lf 450601) (lf 450601)) (node (lf 66526963769431) (lf 139646433427520) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852679251) (lf 939622408) (lf 7852679251) (lf 7852679251))) (node (node (lf 963857191810515078) (lf 878301994438541356) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 918826691014000680) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 10402529288) (lf 6376054815) (lf 6376054815)) (node (lf 8121131097) (lf 127550328258572) (lf 8121131097) (lf 8121131097))) (node (node (lf 88858040197222780681601030) (lf 116553870213155) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 8855247898978539700270) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547845) (lf 1130512368188047382) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 140753461166094) (lf 3178765) (lf 3178765))) (node (node (lf 16040452263) (lf 1008923977362178134) (lf 16040452263) (lf 16040452263)) (node (lf 7718232147) (lf 1008905280631341108) (lf 7718232147) (lf 7718232147)) (node (lf 68726792233005) (lf 1062958374113345606) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490125) (lf 891820483728162884) (lf 3490125) (lf 3490125)))) (node (node (node (lf 5167489035) (lf 112163272884259) (lf 5167489035) (lf 5167489035)) (node (lf 516147) (lf 1144001175227400222) (lf 516147) (lf 516147)) (node (lf 123159866687700) (lf 9371900864724097204300) (lf 123159866687700) (lf 123159866687700)) (node (lf 112434676557187077582389300) (lf 140747420631048) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1269907) (lf 1135001672419401772) (lf 1269907) (lf 1269907)) (node (lf 46734412128261) (lf 1134999473396580392) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401323098192) (lf 137998641561612) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224653533) (lf 108857020432396) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1384489) (lf 13087211584) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 1080959575597252654) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 1044925283906158628) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 972859988790345750) (lf 3473695) (lf 3473695))) (node (node (lf 7717969971) (lf 1135039055815114819) (lf 7717969971) (lf 7717969971)) (node (lf 102762089264516544363790356) (lf 1144014369366474806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298240007368016167116) (lf 127551604064336) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408215) (lf 9003074065242245660740) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1071984262045827152) (lf 1138823)) (node (lf 1098981675319574692) (lf 8855193846986918133790) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761367) (lf 1135017065582231616) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017710) (lf 1108004263844298840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 172037) (lf 1080971123556745246) (lf 172037) (lf 172037)) (node (lf 1548349) (lf 810740299956912168) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1080981566367072342) (lf 1728667) (lf 1728667)) (node (lf 66528440279127) (lf 1044942872669356040) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1351843) (lf 98960543318068) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 963864884029161516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 138003205521422) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 90165322481678) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745468587) (lf 1144024269602144328) (lf 11745468587) (lf 11745468587)) (node (lf 5436432455) (lf 9371954891426951331886) (lf 5436432455) (lf 5436432455)) (node (lf 108807456308923179341512744) (lf 1130512371275055172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522863) (lf 8781541981979301953572) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 9076861061328427384936) (lf 4630618117)) (node (lf 855784546461073558) (lf 9371756724247253647390) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441649815) (lf 1080981565829988416) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419363565) (lf 1130537662727225452) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838725143) (lf 918826688060915747) (lf 5838725143) (lf 5838725143)) (node (lf 4362592303) (lf 1144006672785080360) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 137998641561608) (lf 15101305037) (lf 15101305037)) (node (lf 1144050111280365750) (lf 1062977062656868360) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99517413499013) (lf 1080963977066709046) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 8855401020266358947884) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 137998642053140) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 127550328799246) (lf 3293443) (lf 3293443))) (node (node (lf 1433647) (lf 963886881576763476) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1135006070465888308) (lf 5436448841) (lf 5436448841)) (node (lf 15906726091) (lf 140750642962500) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 891803991053746214) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 532533) (lf 9371846796239801221150) (lf 532533) (lf 532533)) (node (lf 8120901719) (lf 954873080219074632) (lf 8120901719) (lf 8120901719)) (node (lf 16443662547) (lf 5368807432) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675913) (lf 107213926957100) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028284) (lf 9298113868637915480104) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321431) (lf 127553751547912) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 1107967979624251404) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120685952352403462) (lf 117653516083264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135164195684672269221896) (lf 819750793988456494) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 1062934734277804054) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 972858889278717972) (lf 3244303) (lf 3244303))) (node (node (lf 16174669997) (lf 117660831383638) (lf 16174669997) (lf 16174669997)) (node (lf 14295916691) (lf 9372026952319524274228) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639757) (lf 1130534361642156102) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457359) (lf 1153030369411907652) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9887797121270128132100) (lf 783713201077731358) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11585104751533025017898) (lf 774711502937882664) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 778333) (lf 9371909871923351961676) (lf 778333) (lf 778333)) (node (lf 134706483601589) (lf 1071939182068416520) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 156136825651212) (lf 95668450885678) (lf 156136825651212) (lf 156136825651212)) (node (lf 97926681115943859833552900) (lf 783720897457799212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305049) (lf 16844980236) (lf 15101305049) (lf 15101305049)) (node (lf 9445872513899808129212) (lf 118753162035212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2751782921) (lf 139648916504640) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 7896107279136445759534) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 1130538757407031332) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 140747555340310) (lf 3195173) (lf 3195173))) (node (node (lf 12282388627) (lf 1144046259834699888) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771155) (lf 918834387595395126) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298226494919463764140) (lf 138004547862608) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3539287) (lf 1062958370958999622) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 140753326932048) (lf 1204363)) (node (lf 1098981675319459988) (lf 7527046288075924013086) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 65426781003847) (lf 1008918473160097856) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144045712696983726) (lf 140754334449752) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5704687637) (lf 1134993975838007326) (lf 5704687637) (lf 5704687637)) (node (lf 8389140541) (lf 7527091329569755938856) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 9372081014206750490710) (lf 1810525) (lf 1810525)) (node (lf 65428660084791) (lf 972886377069330440) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1351717) (lf 963869282075697204) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 1135001672419377196) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 130852286480398) (lf 1990891) (lf 1990891)) (node (lf 141304224686305) (lf 891803990382395406) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15772016811) (lf 963882483530252364) (lf 15772016811) (lf 15772016811)) (node (lf 5436399631) (lf 9372080992216517935150) (lf 5436399631) (lf 5436399631)) (node (lf 132506789404873) (lf 972885282054144068) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 1062939679261327396) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3195253) (lf 9076897090125446414440) (lf 11074183301)) (node (lf 1107989974220062870) (lf 900806791725056030) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571270) (lf 1080987063388209216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248952559) (lf 140754334613612) (lf 17248952559) (lf 17248952559))) (node (node (lf 100615985488019) (lf 1008913530189774888) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 8265042157312772997160) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 137999715434504) (lf 16980353229) (lf 16980353229)) (node (lf 9372058511608756486326) (lf 1108015258624950280) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8412526037914533249156) (lf 1135007169977540662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 1008900882584829996) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1130533258775068692) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 1044953867785797646) (lf 3482023) (lf 3482023))) (node (node (lf 11142112669538808283150) (lf 1080980471888609364) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583965257) (lf 9371846808334429126708) (lf 7583965257) (lf 7583965257)) (node (lf 1941613) (lf 108859906195526) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 1071947978161913894) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 991285) (lf 9298077834343338311710) (lf 991285) (lf 991285)) (node (lf 6510288969) (lf 1008916275747618888) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 108856348885000) (lf 2007157) (lf 2007157))) (node (node (lf 5972877321) (lf 954857684640227372) (lf 5972877321) (lf 5972877321)) (node (lf 614467) (lf 9298122875837170237480) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 130852286480392) (lf 14967038111) (lf 14967038111)) (node (lf 2056435) (lf 90165322481676) (lf 2056435) (lf 2056435))) (node (node (lf 127005875314855) (lf 123151745310784) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906181) (lf 819750797746552878) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 140754333909014) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 1153040261795479572) (lf 3391773) (lf 3391773))) (node (node (lf 1417385) (lf 1080987068958376032) (lf 1417385) (lf 1417385)) (node (lf 1744981) (lf 900819985864589366) (lf 1744981) (lf 1744981)) (node (lf 132507057823949) (lf 1130538759688732742) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162451) (lf 1098986069003206724) (lf 3162451) (lf 3162451)))) (node (node (node (lf 3154370575) (lf 107212987432990) (lf 3154370575) (lf 3154370575)) (node (lf 1548443) (lf 783718698434543656) (lf 1548443) (lf 1548443)) (node (lf 12765696389844770111562) (lf 1135019264605880396) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 134705544077493) (lf 90165322481672) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1288081172555022350) (lf 900827139535339566) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 125908377247941) (lf 9297942734051098345516) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 129752774836236) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 1071975465952673804) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7046766629) (lf 954873077803057219) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162573) (lf 918829989548884014) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 137999850012710) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 1153052356557783062) (lf 3162407) (lf 3162407))) (node (node (lf 4094074917) (lf 139648916504696) (lf 4094074917) (lf 4094074917)) (node (lf 134704738771141) (lf 9371909859828724056118) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826572574767) (lf 138005219033168) (lf 69826572574767) (lf 69826572574767)) (node (lf 3440987) (lf 8781623065464292442182) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548871) (lf 3375457) (lf 1153051260267364422) (lf 548871)) (node (lf 99517816152213) (lf 6346436652957855711262) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 1144014369366933558) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523735087) (lf 1130531064315183192) (lf 8523735087) (lf 8523735087))) (node (node (lf 10109185075051545919507) (lf 954849988058832926) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 2056383) (lf 8264925063722461151272) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 963886876543598676) (lf 1810587) (lf 1810587)) (node (lf 9298262528114529304756) (lf 891803990382395400) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 999903581552459926) (lf 1080959579020197934) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412634141899923931268) (lf 9371756731943835041836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942147) (lf 137999715434510) (lf 942147) (lf 942147)) (node (lf 141304358953151) (lf 140753461166092) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15637749927) (lf 1080973872671359048) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629957) (lf 9371900848231422787630) (lf 130306960629957) (lf 130306960629957)) (node (lf 57731139051561) (lf 1130533259983028262) (lf 57731139051561) (lf 57731139051561)) (node (lf 3326247) (lf 8781397866791225835556) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3342697) (lf 1153049062452035672) (lf 1089541)) (node (lf 65424633258023) (lf 7822203200455068467230) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 963886874261880896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695761) (lf 1130537662458789992) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 116560313360530) (lf 774711505823563816) (lf 116560313360530) (lf 116560313360530)) (node (lf 1024061) (lf 918826688061112360) (lf 1024061) (lf 1024061)) (node (lf 6241820749) (lf 1144046255204139120) (lf 6241820749) (lf 6241820749)) (node (lf 140204310421687) (lf 127550328799240) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274378863047984037892) (lf 100066497396790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 918828890037256236) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 17181925390) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304291786976) (lf 1071964470836232206) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 11068532865973856059404) (lf 112158239719491) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449665551) (lf 900818886352961588) (lf 7449665551) (lf 7449665551)) (node (lf 1049465172316979368) (lf 1130531062973005892) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473729) (lf 1153040262869221412) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543577607) (lf 3277175) (lf 9076897092324469669996) (lf 1543577607)) (node (lf 4362526761) (lf 1080950779504230430) (lf 4362526761) (lf 4362526761)) (node (lf 1777753) (lf 1135039055815114816) (lf 1777753) (lf 1777753)) (node (lf 1153054011731837160) (lf 140753863925876) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782210711) (lf 1134999476013858856) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 7896125290236420390952) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 108862053597192) (lf 6510338079) (lf 6510338079)) (node (lf 8121147481) (lf 91262015356940) (lf 8121147481) (lf 8121147481))) (node (node (lf 56628003282983) (lf 112155286831139) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166948361) (lf 9372080991117006307372) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 140754333892628) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 140753058463758) (lf 3227913) (lf 3227913))) (node (node (lf 11745452199) (lf 1135023667417153620) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078755400) (lf 8855401024664405458996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68727060930605) (lf 1044943975603830854) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457353) (lf 1153049059096592422) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 516157) (lf 9298239963929923944478) (lf 516157) (lf 516157)) (node (lf 119311441764553) (lf 8855392030659290234956) (lf 119311441764553) (lf 119311441764553)) (node (lf 66528305913909) (lf 17179983880) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 729097) (lf 1080958479508570156) (lf 729097) (lf 729097)) (node (lf 1728707) (lf 9371954888128416448552) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 138005219033096) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050138345532) (lf 972885277557686284) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486285992611741450374) (lf 8053588003) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127557845983428) (lf 954858784151830574) (lf 127557845983428) (lf 127557845983428)) (node (lf 6912794663) (lf 1130512369127571492) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 8781532967083465801750) (lf 3359007) (lf 3359007))) (node (node (lf 1466419) (lf 131949449314371) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1080963973643763766) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127590573) (lf 118755510911056) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424597) (lf 8781623064364780814404) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1071975465952673872) (lf 1204357)) (node (lf 134702859460757) (lf 7379454321087469649950) (lf 134702859460757) (lf 134702859460757)) (node (lf 9002984002601856041108) (lf 1008916274136809536) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773485231) (lf 1130534362850115672) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 1008895937332641822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1400987) (lf 810740296198815784) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1135023662652391508) (lf 1826971) (lf 1826971)) (node (lf 66528440377431) (lf 891820483057057800) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 319523) (lf 1135014320159031342) (lf 319523) (lf 319523)) (node (lf 5839069255) (lf 900814488306450476) (lf 5839069255) (lf 5839069255)) (node (lf 1990885) (lf 138001997414414) (lf 1990885) (lf 1990885)) (node (lf 9445881521099734106302) (lf 82468740972558) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3154485291) (lf 109964249989192) (lf 3154485291) (lf 3154485291)) (node (lf 129757137707210) (lf 8855446057362144362542) (lf 129757137707210) (lf 129757137707210)) (node (lf 66527500509225) (lf 140754334040102) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359023) (lf 8560172045895129923620) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 1153052360986968152) (lf 4630585349)) (node (lf 105015642742935) (lf 7527082316872943042590) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 1135023662652096576) (lf 119311441748119) (lf 119311441748119)) (node (lf 1657386792662138960) (lf 1071986464089030764) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1237015) (lf 92363473551400) (lf 1237015) (lf 1237015)) (node (lf 138551150149804) (lf 1080956277062369320) (lf 138551150149804) (lf 138551150149804)) (node (lf 761933) (lf 10401988616) (lf 761933) (lf 761933)) (node (lf 140204310192311) (lf 1044953867785797640) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125905692598437) (lf 954863182198366262) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 954857687056285740) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1130494775867523092) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 1071965570347876366) (lf 3195139) (lf 3195139))) (node (node (lf 15906218149) (lf 1144026463994478659) (lf 15906218149) (lf 15906218149)) (node (lf 12322920488879407054862) (lf 1008905279020466228) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449976939) (lf 1098986069473263684) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 9076861023945032040484) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 8120623145) (lf 8855337962174994251806) (lf 8120623145) (lf 8120623145)) (node (lf 6510288983) (lf 1144052852273938496) (lf 6510288983) (lf 6510288983)) (node (lf 7852679219) (lf 81365202731016) (lf 7852679219) (lf 7852679219))) (node (node (lf 963870386419851410) (lf 94562295316515) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 9298077839840896450600) (lf 17114325167) (lf 17114325167)) (node (lf 1040479) (lf 16844980232) (lf 1040479) (lf 1040479)) (node (lf 8121032793) (lf 130849265795084) (lf 8121032793) (lf 8121032793))) (node (node (lf 88859811120685952419553314) (lf 116553870237760) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874249) (lf 810743598491795502) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 137998776270870) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 7969669061156398088212) (lf 3195149) (lf 3195149))) (node (node (lf 1071961176664260774) (lf 1080981565829988419) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 9371954894725486215220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 110016382146554406048989228) (lf 1130533262130511942) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3539277) (lf 7969885260326791331908) (lf 3539277) (lf 3539277)))) (node (node (node (lf 3020005381) (lf 774708756708950046) (lf 3020005381) (lf 3020005381)) (node (lf 516139) (lf 774711499179786280) (lf 516139) (lf 516139)) (node (lf 119311374647496) (lf 8855401037858544992332) (lf 119311374647496) (lf 119311374647496)) (node (lf 112434528969722038816768052) (lf 747680004065902600) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269899) (lf 1135014320024813612) (lf 1269899) (lf 1269899)) (node (lf 97926090784102505085681668) (lf 1144006672785539112) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321433) (lf 90170355646476) (lf 15101321433) (lf 15101321433)) (node (lf 9445872513900345131228) (lf 1044943972181000204) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2751782949) (lf 138549404860480) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 95665565204526) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 1130531060825522212) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 1044917583902015510) (lf 3490079) (lf 3490079))) (node (node (lf 12282405043) (lf 1135039060579942512) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 900819989085880374) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368016167084) (lf 138004279394384) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424599) (lf 9076861041537218084932) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1099005860212703312) (lf 1204359)) (node (lf 1098981675319574676) (lf 756691606870229022) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426915254343) (lf 1144024264971190336) (lf 65426915254343) (lf 65426915254343)) (node (lf 1080995317913796782) (lf 1130538760896692312) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 434197) (lf 86869472206878) (lf 434197) (lf 434197)) (node (lf 4362575925) (lf 9371756729744811786280) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 9298239994716249522262) (lf 2056395) (lf 2056395)) (node (lf 66528440148023) (lf 1071964470836232200) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1368227) (lf 107214463828020) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 1008900880973955116) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 127553751547918) (lf 1990887) (lf 1990887)) (node (lf 141304359002353) (lf 1044925280483049486) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11611234443) (lf 954875276826345539) (lf 11611234443) (lf 11611234443)) (node (lf 5436432399) (lf 1080959576134516782) (lf 5436432399) (lf 5436432399)) (node (lf 108807751456828358694338600) (lf 107762542051396) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 1153030367264423972) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 1153051262549065832) (lf 2483200005)) (node (lf 1107989974220161190) (lf 819741997895434270) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804250415255) (lf 117655797940288) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175194349) (lf 1108015261108060268) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838659591) (lf 918841537642201128) (lf 5838659591) (lf 5838659591)) (node (lf 4362592287) (lf 7527172394363048755240) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 85222217662472) (lf 16980386013) (lf 16980386013)) (node (lf 1144050111280234678) (lf 1071984262045827080) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 125906229436549) (lf 100066497855542) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 963864886311043116) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 1130522263658627092) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 129749620490254) (lf 3326211) (lf 3326211))) (node (node (lf 25841409253391) (lf 1008922877850550356) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223437) (lf 1144013269854847028) (lf 6510223437) (lf 6510223437)) (node (lf 15906726059) (lf 140750642700356) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 8560181054193896308774) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 8120705077) (lf 7896125284738862252062) (lf 8120705077) (lf 8120705077)) (node (lf 6510288981) (lf 963880279473832008) (lf 6510288981) (lf 6510288981)) (node (lf 16577880275) (lf 127550328242184) (lf 16577880275) (lf 16577880275))) (node (node (lf 188437) (lf 900814488306286627) (lf 188437) (lf 188437)) (node (lf 1597507) (lf 8265105207707556298792) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 138004279394312) (lf 17114603743) (lf 17114603743)) (node (lf 1007723) (lf 747687700647411724) (lf 1007723) (lf 1007723))) (node (node (lf 100617059377319) (lf 117660831105088) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125765) (lf 7527091332868290822190) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 1130533258909286422) (lf 7449944167) (lf 7449944167)) (node (lf 3424531) (lf 1062930883168305172) (lf 3424531) (lf 3424531))) (node (node (lf 1433769) (lf 1135024762163740739) (lf 1433769) (lf 1433769)) (node (lf 16309215443) (lf 1135006070466347060) (lf 16309215443) (lf 16309215443)) (node (lf 139104127639725) (lf 1098987168984891462) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539279) (lf 972885277557784644) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2080497675) (lf 810734798842003486) (lf 2080497675) (lf 2080497675)) (node (lf 1564861) (lf 9297933724652820332584) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 1008918474770874444) (lf 761939) (lf 761939)) (node (lf 139104664461525) (lf 140747554865160) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279072875734794252) (lf 95662008434734) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 117111747322053) (lf 7822203208151649861676) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248821469) (lf 118757658394636) (lf 17248821469) (lf 17248821469)) (node (lf 9335178535360133824700) (lf 127550328799244) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7046766631) (lf 139646432993344) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710733) (lf 8855337970971087274030) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781959) (lf 140754334023716) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 8781623039076013375510) (lf 3227941) (lf 3227941))) (node (node (lf 16308953267) (lf 138549404860536) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 9371864823832450269238) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298240007367613317292) (lf 130852286480464) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3277145) (lf 1071965570347958342) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 140753461166160) (lf 1597579)) (node (lf 1499191) (lf 774706005379743774) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 1080976068271767616) (lf 65426781003799) (lf 65426781003799)) (node (lf 1974385) (lf 1062977065811017832) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 1135014319085289502) (lf 117110136283283) (lf 117110136283283)) (node (lf 499765) (lf 8264961092519480180776) (lf 499765) (lf 499765)) (node (lf 6510321749) (lf 1080987063925211232) (lf 6510321749) (lf 6510321749)) (node (lf 69826975031351) (lf 1044943972181000200) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078370853) (lf 1008905283517022260) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789314) (lf 1144008871808335916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 138004682096654) (lf 1925315) (lf 1925315)) (node (lf 1157564759124345056) (lf 91264834125838) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 8633859947400709554314) (lf 1008918477656555596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005647) (lf 819754092523339828) (lf 6376005647) (lf 6376005647)) (node (lf 132506789159081) (lf 972885279906660420) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522875) (lf 1071946878650286116) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3228021) (lf 1153055660595642472) (lf 13221666949)) (node (lf 9076653868811560468630) (lf 918821190502973470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 123153356161088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419347177) (lf 1130537662861443182) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171532435) (lf 1080956280485314600) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 900812292504485928) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 91269867290632) (lf 1826911) (lf 1826911)) (node (lf 66528440393833) (lf 140753326931976) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8412526040113556504708) (lf 1144014371850010678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 1080958476622889004) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906709733) (lf 1130534358286712852) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 1071975465952673806) (lf 3514795) (lf 3514795))) (node (node (lf 11142328850567594852390) (lf 116559172272212) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7584096337) (lf 7896125296833490157620) (lf 7584096337) (lf 7584096337)) (node (lf 68727060930667) (lf 138001997496390) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342663) (lf 8781623047872106397734) (lf 3342663) (lf 3342663)))) (node (node (node (lf 108862792450183) (lf 3359103) (lf 108862792450183) (lf 108862792450183)) (node (lf 532521) (lf 954849990474891294) (lf 532521) (lf 532521)) (node (lf 8120967257) (lf 1080973869785677896) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867123) (lf 5368823816) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 729111) (lf 954870334929666092) (lf 729111) (lf 729111)) (node (lf 680003) (lf 9371909852132142661672) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 138004682096648) (lf 17114587295) (lf 17114587295)) (node (lf 2056427) (lf 1062939679260966924) (lf 2056427) (lf 2056427))) (node (node (lf 127005875364007) (lf 123158389325888) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874296258756) (lf 9297978763947629002798) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449927751) (lf 747687708499165220) (lf 7449927751) (lf 7449927751)) (node (lf 3440925) (lf 9076861015148939018260) (lf 3440925) (lf 3440925))) (node (node (lf 16174653609) (lf 123153356161091) (lf 16174653609) (lf 16174653609)) (node (lf 48933972369477) (lf 918834384642506806) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104396091597) (lf 140750777180230) (lf 139104396091597) (lf 139104396091597)) (node (lf 3277139) (lf 1107993268392165444) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9961448981879698046982) (lf 900806791725080606) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056381) (lf 7379481348182792060968) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 1144026463994839116) (lf 1827037) (lf 1827037)) (node (lf 1135041812513980628) (lf 1044925280483049480) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1288081174635470870) (lf 954858784151855150) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 117111747289221) (lf 9371729710346070769708) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 138004547862540) (lf 942181) (lf 942181)) (node (lf 14093884496544365527102) (lf 140751984590860) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112224777) (lf 954873085252239432) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 9298077843139431333934) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 1130522264866586662) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 7305658340891777351716) (lf 3211559) (lf 3211559))) (node (node (lf 3557072917) (lf 139646433427523) (lf 3557072917) (lf 3557072917)) (node (lf 119311307415701) (lf 1008906380142968886) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584210991) (lf 17181139024) (lf 7584210991) (lf 7584210991)) (node (lf 3473755) (lf 1153040265150922822) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 1153052359779008582) (lf 77978150488493595035746308)) (node (lf 134702322573477) (lf 6420223629252828135454) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 918844280247222336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735787) (lf 1062968269717995608) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 954870333990141982) (lf 10134659219) (lf 10134659219)) (node (lf 1466539) (lf 8855220874082240544808) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 9371954912317672259668) (lf 1827027) (lf 1827027)) (node (lf 1135041811574325428) (lf 1044926379994693640) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1843359) (lf 107214061633582) (lf 1843359) (lf 1843359)) (node (lf 8412670170696942895236) (lf 819749694476828716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 137999849668622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358887647) (lf 972858889278226446) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15637749925) (lf 1080973869248479299) (lf 15637749925) (lf 15637749925)) (node (lf 1062970472097464516) (lf 8855401021365870575662) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66528037642313) (lf 1130534359494672422) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375405) (lf 1153012775078117412) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3359083) (lf 9076861052532334362712) (lf 872488965)) (node (lf 65424633159703) (lf 783713204634501150) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511405016791359471638) (lf 1008922871206674496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577312605488510992464) (lf 1130538761970434152) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954862087049461892) (lf 878296496611885096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 954855485616947240) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1144052852273938552) (lf 8389369941) (lf 8389369941)) (node (lf 135805995245751) (lf 129749620490248) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88255274414891845003001860) (lf 100060054945846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 9298077842039919706156) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 698140415546802196) (lf 1876069) (lf 1876069)) (node (lf 141304157569248) (lf 108857020432398) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 11611234469) (lf 112163273244748) (lf 11611234469) (lf 11611234469)) (node (lf 12322920488879407054918) (lf 918833285130879028) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1080992019110232232) (lf 1062957274601717828) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3506497) (lf 8707908128071660404772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3342711) (lf 1153056760375722092) (lf 2617319431)) (node (lf 532535) (lf 86869472182302) (lf 532535) (lf 532535)) (node (lf 66526426882133) (lf 1144046255204073536) (lf 66526426882133) (lf 66526426882133)) (node (lf 1990771) (lf 140754334679156) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145159) (lf 1135014319756378152) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 8265060171711282511912) (lf 12819292319) (lf 12819292319)) (node (lf 778327) (lf 108859906113544) (lf 778327) (lf 778327)) (node (lf 66528306077785) (lf 108856348885004) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 30239724199943) (lf 112155286855744) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 810743594733699118) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1130493676490096662) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 1108015258624950286) (lf 3293449) (lf 3293449))) (node (node (lf 16040452267) (lf 1144030862041055299) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 963869284357554228) (lf 1728595) (lf 1728595)) (node (lf 62129722466349) (lf 1044943973456347206) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391821) (lf 9076861025044543668262) (lf 3391821) (lf 3391821)))) (node (node (node (lf 111062084173963) (lf 3506559) (lf 111062084173963) (lf 111062084173963)) (node (lf 499755) (lf 9372026940224896368670) (lf 499755) (lf 499755)) (node (lf 123709622509769) (lf 954875279242330188) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329169461) (lf 675621309442588680) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1261056275651919880) (lf 1080971124496269356) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1613893) (lf 1080956277599633448) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 17181138952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 114852565098911132447113276) (lf 1044942872669356044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486322021408760414342) (lf 10939727936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 963865983540789294) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 137999715794980) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 891795194960723990) (lf 3408159) (lf 3408159))) (node (node (lf 3691421747) (lf 131954482544752) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 100063611715638) (lf 64327135043605) (lf 64327135043605)) (node (lf 130307497500845) (lf 138003205521488) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539285) (lf 1153040265016705092) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 140751984590928) (lf 1335429)) (node (lf 134702322458773) (lf 7527028273677414498334) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 1080973869248479296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773452463) (lf 1098997064589541464) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 1080953531370700830) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 7379508369780556333096) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1144030862041350228) (lf 1728715) (lf 1728715)) (node (lf 69827109511255) (lf 107757508788232) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 352291) (lf 1144009971319988270) (lf 352291) (lf 352291)) (node (lf 6912925767) (lf 918828887084367916) (lf 6912925767) (lf 6912925767)) (node (lf 1876163) (lf 10402529294) (lf 1876163) (lf 1876163)) (node (lf 9445881521099733975230) (lf 747687700647411726) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3154468875) (lf 1135017070347386952) (lf 3154468875) (lf 3154468875)) (node (lf 1062970472097464516) (lf 1008901982096457774) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 108807751488355205487820872) (lf 891820488761327684) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457327) (lf 891802891542118436) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 9076897081329353392216) (lf 1409392645)) (node (lf 135802505322647) (lf 8855247890182446678046) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653084887) (lf 1144030862041055296) (lf 135804653084887) (lf 135804653084887)) (node (lf 1657386792527921232) (lf 1130534364192292972) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 2080563207) (lf 107213658521640) (lf 2080563207) (lf 2080563207)) (node (lf 1564735) (lf 92367030321192) (lf 1564735) (lf 1564735)) (node (lf 1024093) (lf 16844439560) (lf 1024093) (lf 1024093)) (node (lf 135805189939383) (lf 1071975465952673800) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99517145063557) (lf 963870381587324982) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 9298113870836938735660) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 882790749048438804) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 140750776483854) (lf 3219847) (lf 3219847))) (node (node (lf 15906349229) (lf 1144026468625399884) (lf 15906349229) (lf 15906349229)) (node (lf 12322920488879407022094) (lf 1080962874132135988) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 109412288176133265261412394) (lf 1107993268728021060) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3195205) (lf 1153052357497307172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (node (lf 991287) (lf 900806794946347038) (lf 991287) (lf 991287)) (node (lf 66526426882121) (lf 8855355999663247949896) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986896979) (lf 91262015340552) (lf 7986896979) (lf 7986896979))) (node (node (lf 963870385950048390) (lf 94568939257900) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325151) (lf 9371864816135868874792) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 118757658394632) (lf 778271) (lf 778271)) (node (lf 2056315) (lf 17179983884) (lf 2056315) (lf 2056315))) (node (node (lf 88859811084653856798556166) (lf 116561319460928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745161) (lf 9297969756748374245422) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 1130522263792844822) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 1153003977911222292) (lf 3244301) (lf 3244301))) (node (node (lf 11745468585) (lf 1080981571400237142) (lf 11745468585) (lf 11745468585)) (node (lf 14430150867) (lf 1080962874669400116) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091627) (lf 1071965573368102982) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359055) (lf 8560181070686570725444) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5167489029) (lf 878296495940796446) (lf 5167489029) (lf 5167489029)) (node (lf 1007679) (lf 7895981175048344272936) (lf 1007679) (lf 1007679)) (node (lf 123159866687688) (lf 963882478497087564) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664576213) (lf 891795194289242120) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 156136825323532) (lf 1144021519279570988) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681079912863791333380) (lf 6641611587432091074604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821471) (lf 138001863180300) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513900345131196) (lf 1071965570347876364) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 22542605918217) (lf 138546787147840) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053954476615417994) (lf 1135002771931004974) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577847527) (lf 1062939682415673380) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 1062931982679932950) (lf 3522847) (lf 3522847))) (node (node (lf 12148170899) (lf 1144046257687216240) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 8265060179407863906358) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8855504637150434525356) (lf 129752774836304) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3473751) (lf 972886377069412422) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 140753058463824) (lf 1335431)) (node (lf 1098977826827436180) (lf 9297915704756752678942) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 954875276826345536) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144046262788374702) (lf 140751985139800) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 696341) (lf 107212987891742) (lf 696341) (lf 696341)) (node (lf 4362575917) (lf 819747495453573160) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 1135024762164019286) (lf 1663131) (lf 1663131)) (node (lf 69826975260759) (lf 140750642249736) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1400995) (lf 918841538447507508) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 1080958476085624876) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 138004279394318) (lf 1892547) (lf 1892547)) (node (lf 141304359002337) (lf 1071946878649925646) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15772000427) (lf 954875284275494988) (lf 15772000427) (lf 15772000427)) (node (lf 6376005703) (lf 1135002771931463726) (lf 6376005703) (lf 6376005703)) (node (lf 108807751488355205487591464) (lf 107760394567748) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359035) (lf 972867685371740196) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 9076870068527682142312) (lf 4630683653)) (node (lf 1107989974220161174) (lf 7527091324072197799966) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116164759) (lf 1135024762163740736) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303419363561) (lf 1108015258960576620) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5838921751) (lf 954870334661230632) (lf 5838921751) (lf 5838921751)) (node (lf 8523358271) (lf 7822320299542938452008) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 137998775795720) (lf 14832804045) (lf 14832804045)) (node (lf 1112522164304265398) (lf 1099005860212703240) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526040113757855906) (lf 100063611740214) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745223) (lf 9298122878036193493036) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 1130531059751780372) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 135247849717774) (lf 3350935) (lf 3350935))) (node (node (lf 34637770711055) (lf 1080980469741125716) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 7896107282434980642868) (lf 7583965261) (lf 7583965261)) (node (lf 16040943819) (lf 140754334285892) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 8781541983078813581350) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 434217) (lf 8855355976573503766558) (lf 434217) (lf 434217)) (node (lf 5973385289) (lf 9298122893429356281928) (lf 5973385289) (lf 5973385289)) (node (lf 16577880243) (lf 90162369511432) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972877333) (lf 900827139401121836) (lf 5972877333) (lf 5972877333)) (node (lf 565315) (lf 8855401018067335692328) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 129752774836232) (lf 15101321375) (lf 15101321375)) (node (lf 2072827) (lf 882795691481792524) (lf 2072827) (lf 2072827))) (node (node (lf 127005338443943) (lf 123151745286179) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147973) (lf 7896026214343152943150) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 1130534358420930582) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 8560262109091584475156) (lf 3424537) (lf 3424537))) (node (node (lf 16174669993) (lf 1144031961552699459) (lf 16174669993) (lf 16174669993)) (node (lf 14430134419) (lf 1144013269855305780) (lf 14430134419) (lf 14430134419)) (node (lf 130307900154029) (lf 1130537660177088582) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211601) (lf 1044942872669454404) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2080497671) (lf 89620801388574) (lf 2080497671) (lf 2080497671)) (node (lf 1548467) (lf 6641611585233067819048) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 1080976068808933452) (lf 778323) (lf 778323)) (node (lf 139104664461493) (lf 747687700647411720) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 107214061174830) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 7895990184446622285868) (lf 125907840344261) (lf 125907840344261)) (node (lf 17248821465) (lf 138003205521420) (lf 17248821465) (lf 17248821465)) (node (lf 2089087) (lf 17180524556) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241161) (lf 139651063988288) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 900815591039369262) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 1130511269750145062) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1153040261929697302) (lf 3309861) (lf 3309861))) (node (node (lf 8929043885775664726162) (lf 138546787582019) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 954863184614424630) (lf 117112149942421) (lf 117112149942421)) (node (lf 1957999) (lf 138004682096720) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 140750776565830) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 8781695132953935151192) (lf 1335443)) (node (lf 3691307031) (lf 9297933719155262193694) (lf 3691307031) (lf 3691307031)) (node (lf 65426780905495) (lf 112158239719488) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856946281) (lf 1130533264412213352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283269) (lf 1144003926154002462) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107765) (lf 8855256902879259574312) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 9372026976508780085344) (lf 6510321741) (lf 6510321741)) (node (lf 113039213253971786519593014) (lf 1071965570347876360) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 24741763391493) (lf 1080962874132160564) (lf 24741763391493) (lf 24741763391493)) (node (lf 963880284776317062) (lf 900814491527741484) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 138005084798990) (lf 1925283) (lf 1925283)) (node (lf 141304291885296) (lf 1044926379994693646) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1417261) (lf 1008918479804039244) (lf 1417261) (lf 1417261)) (node (lf 7449747471) (lf 7379517383576880857140) (lf 7449747471) (lf 7449747471)) (node (lf 1080992019110461640) (lf 1130522266879852612) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3350935) (lf 1098968476817162276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3342709) (lf 1153056760107286632) (lf 13221798021)) (node (lf 4362526773) (lf 954849988058808350) (lf 4362526773) (lf 4362526773)) (node (lf 9076798002144061571222) (lf 1135030259721961536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175177961) (lf 1130538762373087342) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782145171) (lf 1080971124227833896) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243487) (lf 9298059825442386935848) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 137999849668616) (lf 6510338135) (lf 6510338135)) (node (lf 8121147509) (lf 1108016358136594440) (lf 8121147509) (lf 8121147509))) (node (node (lf 1368103) (lf 109955995140131) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 9372026947921477763116) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1130537656821645332) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 140751984590862) (lf 3547567) (lf 3547567))) (node (node (lf 11142328842320922066958) (lf 116556286296131) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843418185) (lf 918833288083767348) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792478797) (lf 972886381565771846) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375433) (lf 1153040263003439142) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4899282953) (lf 3383707) (lf 4899282953) (lf 4899282953)) (node (lf 8120705065) (lf 963857189729648670) (lf 8120705065) (lf 8120705065)) (node (lf 8120901705) (lf 9372026963314640552008) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867109) (lf 118753161494536) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 172041) (lf 963864884029186092) (lf 172041) (lf 172041)) (node (lf 1614019) (lf 8855446054063609479208) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 134150821412872) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 1071946878649925644) (lf 2072701) (lf 2072701))) (node (node (lf 127005875298439) (lf 131952334995520) (lf 127005875298439) (lf 127005875298439)) (node (lf 118760746303684) (lf 9371765740242601426990) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449927719) (lf 1130494776941264932) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 738672807629848598) (lf 3473693) (lf 3473693))) (node (node (lf 1974445) (lf 123158389522528) (lf 1974445) (lf 1974445)) (node (lf 48933972369429) (lf 954863182198341686) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104396091565) (lf 140750776918086) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342675) (lf 140750642348100) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1543675923) (lf 900827138461597726) (lf 1543675923) (lf 1543675923)) (node (lf 1564851) (lf 7527055300772736909352) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 9372081008709192351820) (lf 1810643) (lf 1810643)) (node (lf 1135041812513980596) (lf 1062939679260966920) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1288081174635470862) (lf 954870335063883822) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 125907840311429) (lf 810742495222071340) (lf 125907840311429) (lf 125907840311429)) (node (lf 827459) (lf 138004682096652) (lf 827459) (lf 827459)) (node (lf 115457101795695841518534718) (lf 1071984262045827084) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046766601) (lf 963880277192015939) (lf 7046766601) (lf 7046766601)) (node (lf 100344827939109294114947140) (lf 9371864819434403758126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642341) (lf 1044926383417786406) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227943) (lf 747687703466000420) (lf 3227943) (lf 3227943))) (node (node (lf 7852171301) (lf 139651063988344) (lf 7852171301) (lf 7852171301)) (node (lf 134704738771093) (lf 1080963974181027894) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438324271) (lf 17180876880) (lf 69826438324271) (lf 69826438324271)) (node (lf 3490139) (lf 9003056051943247773766) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p28612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c3a48747231a21343cf88030c7220543de87831f3a46442d686470a0d464616c810d0aca0544189821d08261ada8c6c565021a0b643a187490e8e21343cf8803102a1ef43c18313029e104c0d9918d0d6d1ede7c78f9700923e848c587b7231f212c3a0917ea2a71c042b2810d05b2454c35a851b0826184c18981b30f76460c0a7518d8a36191c30a85070b5a3e728c5c2d90ac2105418950f1839643c28c4c6490d4145c68b88784a303460423547b9a16e1ee28c3c059230b03647af518390061e0a8c0c4f71f4545fe76d8060a2fb14a42ca517b8ade1aec28d861aa2f3146c33e43e385ae14dc1f182f0890f03947cb44438d66183429244418882121c22150d380b6434a8bbc3cf087d45d6328854b0a49204e16f8812a2e7089c13b51718f3e20942c8516f864e0d542ca916d8a5a3e2a76dc02b004e3b6a8b5c561083e0c4a11dc8030e8d08e611c827f0475446e085911a84ef043413b477f821a08840ba81512272165a3a9c07d0efe210c3a9431d88660c8a13bc55b00a2054210dc2e1063904be097809f042f086c13b8216a16b016c85a4b0388620c72343c68717660a8c57f468785360a5414b8b0281a3120c23e82c90e1d0336068801501990946128868184c609745d845f58d0e143434045f18bea142c2f8516984fa09d438b8710a2cf12cc1c8478b906e1e2a8b2c5590b29458e0c681c0a2c3153c09e43f787ee12628afc6510cfd4576328854b0cfd456e1628232a2b3021c065506f83821b4c83751558f3e20923c4d1550f11455e2a390a4824b042c01881a102491ae636c86d70e411ad635a85150d714556429886090c715dc0b4479d90d209cc3d5879c8f2b218c4248794a2a715bc38086b2a2a31acc35882310879453e1e886589077213441d514d822e0654011514b844205428a4c0170a4940be36486cd205d451e16c8055062545160f68290a28700f40515141822a15cc292513f8c321d0289ec0610ee71dcc89dc84d0e8544e630c881c90bb01843db884b0e811f8642e885f0fc144de1a68333199144d60fe8d3ea2670fa442a87e590921f92835c6d120d5195629286db0caa1262898c2d9021a1dec3db81510d2a0c4a897c35b0b3d44b62b385a0a257093c1308bdaa2530b5c177512790961eda892c485092e0e22891c2211531448608581248dc31b4437046538db6194a88fc2d70a5a0cfc177511d8e9e1dd2329c6530931446e0fe852f006a049a88cc52d0686165288bc6790de1445604380a2a22713741678710a207440c2725111896e0bd41c4510f8db21364356870ea21b0aec05880fca2170afc03d80fea1cf0acc87351098cea19bc29251078546172c372510589ce440e1699101901a203c3d350ff8956170c83550fd884a43ee39c87688de712ec379472f877a17e480e40ab8dae1bc437986510a8a1492052c0a5001a02aa181c03d06051cb6003872f0e590c9602c8324a1f3139c37e90f7a0ba20123abc8490ead0c9617084390aea0c9287ac2cd0e2543ce297812488030b2438643f587ea100424c50f1822a15b40c28164a1df1a8427e8594a1db14fc2d050eb896e0e32874c1ed0469439e14d82d2a1cb00f4871c405014d438604380ce8e271b6438950df85be044c01f8022a1bb0f3c24c50db9a3a346c24c50d98ef2207a856c54f007e0c123bcc84d0ee51cde2b590d683931cdc3bc406781da019a0e2c1c9038a0a423fac82f0fe91d968568764863f0b8418f50d785c20c82869c2e121a54336866876487530ea4838c73b0ed51f4e83887d2a1ab1b640b485730aee1c4a869c579064143462bb8166a19f021c06450cd90be2012865c4b7081143261708324a18f42bc27350c585c215e419250c3822a15e40b450c1879e103a3a7c8430e9d42fe38a8c1c8f9f217c3e7482d908620b285ec4b3071142ee25a82a921731b5c37950b7909a1eba85ac57902cd1fa642f87e8a1671d6c403473b8e761f4a858c8530f1142be4288806a15b217c42747f1901e1fc239cc7390fd91ece3d988030eed42ae25d838e8e1b1b6438650a98f5e213440f50a78cc60a7c37150a58b6217b2851d0950c5542862b78610a13f15a42cf45a98a121aca2d3c5a70a1216a284ec5150a36184284dc5090a16184284cc73d10b1425e2fc90910c5a425642e885f1061424e83d85c510ae18ac41ac73b106941ee150907aa1231b4c26685f90df1421e14e9086a11f08f414381cca11b045c08c8290a0b71b4c2fc905aa1171b5c15585e90de942262c4862ca0e71b4483950878da212bc33186e2a10b1e8c3adc8530eb5420e17182e5093142061e48424a0ff04cc0d85069a0d218ba83ec08f0cb6102a83dc4af0b8a1b9283cc1ed0327064c1538290a0ef12bc078507590a21e8a839c4af0dc5204e2a583068f531dc430cc84b0ef5185e30b85130c311cfe39f87a88f271cfc3c9472b8e56204c283506fa0de1bf2838c83710c941be432878f906e1e3a3c6c85f0f1941b61e7840aa0d718ac3729069906621464298850a0c71b4c83150678f42419642f8764a0c7133c2fc82c30dfa418607f905f90ce1db6407876ca0bb217c42e505b856e133437e905985a61d8642e885f0f411cf639e8760a0af0ef482ac4c109cd414e2519051853203c2827c4c5056a03f2826c36b070d13ae1de83b518ed13a6275847309d1) (q (ReplayFast.packedGroup 6 0x5420b0c1611f1d05a60e5886282c339ec02480d302c23dfc2438f5f02d210d42098fa10d860884877416982c23dfc73d80490d3e1d1c0b488031f421e0c30d469f9cf601248bf4169821a034c2ac87490e8e1e7c40188250f0605440a7821d036605a48be85971f3618742fe8f9d0ade18020b4c0d30d9246cc7cf856f1f3a17f48c8859307f645b20b0c1691cf6012406984871ebe015c8d18fa10d86469c08a80d30ab22094423919322ca165c0b2816109fa15cc10e91b50d3d3e8e06986c91f3e3e8c32891b78e021ac20b4c0d30afa062473d8049231a05a48d3c79f0e9245fa8d1d19310c505a602b811501a6156441288472326218c7d086c3234e45948be85971f3e13f4293852d1f363e2c1fd91b702d214548d18fa2a36f187410e815b0d3e18048dac5f91f39218e02b81150462218a8c9c1cb232546ce06986c90d6e19447cf50ef8ab604340a887850f3e209442390eea363039473d51af882e0c4a8d6c059064546ae210847b0fdb1fb442487faa34f14ac35e9164a34b16c43808610a323034c2cb85930d92149c2948f9f23223e8a8d0c82310061d1c03050c580b643128aac74922aa164a8cfd1550e910c7602c831ca30f0b8402c843906453e6625b840a81a739ec8cf9187233e034c19387371f3143e626190f890572134415519f9f1e034c8cf8f97067239ea8cfce7b1f1e034c7cc832f1f163d448c7c541231d20fe3c2866d0f3e20fa7a8c0df1ea1463e1fe918e8f2f217c3cb8272a31b3d7c243c0d91cf5034e0698487230e39ea190c56b0641121e7cc848701a544be28985a08ef7194435844879cf63e3c24380410012461402b8f7f01be3d440b9877b05b201843a1884d0f5e4454897918ca16b146c30a40d381a639ea208c11521691036206847f082145e602a9178a32f0b7c18351958a1618528c8d1a51f35460e11186a0a25f0ff41ff912f1f1545e68c584430c37043430d514b8b5a173218ec56b05c20d6418e4d678a2e1464011469b85b2089c8b591810887460c3dd43218a82110a069cf9901a60c846b3832102d6149c2b685a501ca3e5c1ac869aa25f14dc7cf47b78092462a2d5c18523290c868cb8f8f00920c842b685691efe3e843db877b0b560182190cf8f225e1edc7d080490ef601843a388030f060c847bf822123010c861908527030a45e2897d12f1f1d44c63188600a25f121c02483210a4e13fc27d877b00c21d243a3879f10061ef43c18313082644c47bf91910ca244ba898c527226244be7cf85371f16468489751318ca2469c35b43219f3614cc7c582df226215ac19051319f3614cc7c585311f3e149c27d8f8f0092452c2b685691efe3e843db877b06b60fec8c780611ea21d044259131012e314a8a5c0491f3614cc7c585311f3e13fc27d914b1f2e45fc3a4879f0f7a462c7d0865109fe13ec3a487470f3e200c3de8783062646442098417233e3dfa8a5c0490ef60d6c1fd80610e921e7c3de8313082611b2069cf992296034a8d4c3570b45205642688150a0d465631f85a082cf04540b35153907221064258840a297465c34d4d6782e63dfa34dcf8f02e646547bf40d39f32465c0694647821a011c30dc5632295110e1ab859e885f0b5c01682f081a7034c7cc842f08863dfa300c5b10c2916ae3a3822110061e0c8c044439f1e3b6c2b2810d00920b6403087430e921d1c426879f100620543de8783062646040a781b308863e8434d85070b5618047ce85618c62159c30a44438aca04340a781b305b2191a217c4871f3215b408a80d3085e087430d442f9f1e01243bd80610e921e7c3de8743109a1ebc8a982d90ac21dec2b681150a7a359c8d3816912722fb41ad8f8b05e20f6c2178f9f07ce3d4406c91a91ebd10be32891a50d6e1acc221842f059a1c428c7c2df231d454e8a98f8e8c8f15a48c8851b0c8e141c3008f9d0c6218528bcd1a10b41454e02482d901ca3e5c3bd80610e861d243a38741109a1e7c401884b102a1ef43c191791efe04342b29181029e44c410e8fa10ad2464432385070c023e747d1863122a545e602480e51f2e1dec0308743109a1ebc2b6877b05b214f48d0912f1f160bc417783db06e246ac7d086bf1f3e3e8c37491790bd546ae8d380d901be3d7c7a891a9886a43828d3c2312309469632891a38dd219f28d0c63d1f45467e35b82311ebd034e7cc919701a546763ad8766a337066c148432186ae0c8289dd13b0f5d466601683e2a32f121c2b582e106b20c82069cf9b1f323e3c0698486a32b43c48c9cf9d074a3c4a8c7c03d231d4606086856502a1034e024877b00c21d243cf87bd05b2034c2b0cfa10ac20c4c20980490ef601843a1884d0f5e0b6406f8f51230246361ed83fd05e23e2a069c0d31efe46142b681150462186e0c2816681a701243bd80610e8e200c3c187490f3e1ef416c810d0aca034c7d0916b02a23d7c10e861a8ef7009401680292325186e7d08565021a0b646b387430e921d1c426879f100620543de8783062605440a784130d3606cc06685070b5616b47ce85670c2a186c31b82cf09ba1c3a069c565021a01243bd8f5f01a61d1c8c68803043a1e0c0a840d380c2034c012802d23273d447c583fd05be15048c7c35b060d1dee2b2810d0092464c10e8151231e1dea8c9c43501be033c0438f50a31b15a42b2810d05b2) (ReplayFast.packedGroup 6 0x3d748208ebb0c2a146c28591a307fe1a0a820d041231a411c81991c122d23eb48e6852f0aaa46b42c951cda3823c048c68ebb104608ec8e48f46a39708ec8e151c9804e010c0305169a082411c8199169235b188c80c5169a392409c8d6823b104647048209047206615548c68f9f0b263fb4293852b203200fc822839907f6400c8b49196a393039475d51ad9d7646b48e08ebb1e02009c8c68060a38f1b3488c51c5807e465a8e1c02700c1455601385550c46455403051c1a08e40cc75d91bf869a40628dec03d10251f7e1c087c90fbd46260ff9188a08f410475d9047064e3d1c1d280d920063de48dcc0590e6d46be29d9128a08f410482381851f8e3aec7808027231a157c7a351898a72049a823d04723123eb480c83271d763c0401391af231a41040308743216e46cc8dc8feca36714ec8395189a08246248d951bb8bfa053a8d9d1b30a86077c2d051b986ae0e6480151898ad646228dbc36b0b7146d60f68236a367150c09c803b23633d7406f8ebaa35f3aec8d6c0431e8d41ee10f8a988abf157c02381b900c244fc0a75047a0f6411a8c6d18d2081469e1a29026a31b46348198f47074a400c75d91a701b23de28d3cebb063a468e0729026a3270d0480c519181b23aea8c6c17f1d75462680183a51e8d461e1ab8304a30b15e40b2474b8e521d2c03951818fca1fda86cc039065a049c86c9164a2db45b440f517f8a8604e284ec5672139059e0b3816502760f9409c51758a9e04ea8b7c54f027145b63bc8126a2d718ec8235169864e0d547f690190c463e7a1c8c55b02ee053a1c5c38b09020e427c4cf8910bd45861638236a2a307e405243f780a60fda8a7c4e50f36201a0fac1f51efd446e2028308a22f117488b484b8ade212a88bc44d1925444e26f8108a21f14f42d0510b86ee447a883c639225943fe1648290a1e71d6c82950ef8fba1d6286ac65105e1434604e808ca18714ac364859490bf00cc42f50ad8a6e1d1a853c3fd232d427631b859e8ef715a43bd47b98f720c4a849c4b7211f1024845c48f071116663ec87b08b2f166427d859690271014409477f8d861dfa83dc6430b4d359626e810480cf0db40334d639ac6359424c5079858a423a839c37922513e268548f9e90a7214c7c8833f1f113e8e26f846e9f433e7c2968037103e42dc3a34f9f8a5a164a7cec5710645110e2218f8e9f1b13dc237485f86f2447a429c33306523e32426c5470609212e84e86b090930e6c422c3991e2d210e0e5857302c920de2bc8322905f15dc8a8477f8ab61dfa414c6d121fd209e36890928e93156c3a4481b822a43522d5c53d0b55206616f91748d37015434d481785b245aa407c10b21e52036368910690071b5c88b46e78da21b9a091c10b024504a608581288243042c09041278216049a176c2d705d90bce16b82f282a704340a9414b821a052a189c2d90625053e086814e829b04340a646ff8da61bfa37dc6d30df51be636986f890031b4483d47ab8da2429a371c6d10dc51b9636886e48dfb1b4c37e476f8f561dba3b1c7ab0ec51f6e40787da8f97203c406479f901e1f2a39ac79f0e691cce40187328f77200c3dd47fd906e1ff23e4c8370f911f1641b87c4810b212404247c390921f0a3cdc8530f351cc642987308f8f214c3e345af90be16ba3eec85f0fb91d5641787548fff20bc42247d990861f623a6c84d0e991e6642587988e53212c39445af904e16ba3fec8290b5d141e40d85068ff7206428347f9902e141a23dc80108f51fde3fd847a8fbf1ff423d47dd8fee11ea3edc7ff08f51e6e3fc847a879b1f7c1e647998fb60f323aac7dd079909ce3cd82728e631e6413940858eaa0212003c731000d1ca639480068e671ccc00347358e6a001a7cdc51b0bd93e5e2b8821a9f1f01548c047b786721eda7c5c11322c13dfe36d914e824b14d40924f5f89aa45a2379c6d70de53d46267910a9e2705ec88d430385be0c0a046c0eb0119196636d8658833b045c0ce470b8db21c2a387c6d90e1d1c4636c871082cb04540b24163822a058a1b7c2e306dd04f6089813c8277044c09d4137822604da09cc11302710c2616f83088b731b742dc46f18dae1bc2377c6d70ddd1bb636b86ec86470b8419141f7823207da1ecc2e507b1041607481048deb1b5c37a4e7b854a41ca182c2df06090c0616f830082c3015c0b04b038aea461a431c2c9221d211e36c9112904b016c86147ed85be42b23dec4bb2115121e1e7843a82a3156c086848702a1082610482908f5f187c2c747858d7a46221f2c2c520f10f863cf878485e315bc8db42ef806e0b643be8785109a1e7c3d787bd05de0bc418983e507c2131c1b4847b0fda10923a4c1750d86186c243d1390b29058608a823121a1034e0698e7b02fe0582183c5751605058673d80d302c20d1c7c582df069e3e5c19d8f8f064e1d241fe803d060e14242438f5f086646b23f1c05b21ad1d267a88e7a8807214c3f143f785b246ba0b0c16123623e5a0b4c40307ed058673d816102d210cc8c2474785ae0bc20b4ce7b0e8e05a48bf8e7a82d339ec0b4874780863c4a0b4c16105c2034c3a487470f3e200c4128783231a01640b48fa10aae1b0c30d916f1efe15e4191416981a615d48c3884722de15542ad8f9d02d23dfa423c0d323663e8c10e82311f3a3dfc2aa869f821a))) (q (q (ReplayFast.packedGroup 6 0x13ec2ad85631c3a38d4581835720e6369a18ec335069a0d2c6e58e1d063a381a064c0eb01d20e6c6e58059019148de0b98d82a46b134407f45998b3244a2919c52902ee164a918c4af054a1b928c2cd0b073e0e6c6e750db80b64612687c34d0a5e05f48aa4d0b892e123424284931a1e436c1cc8d0a90271344409905f221948be02b80d91aa548b66628333199548ae2b88600a4530dcc3ee52278a7a168a912c333067e363a2b0c5b10ac136861948da0a23b1dcc090485da23a01ca0c1c56d0306168209ec03b02791ede024885d0f6d488e9118347069a3652911cccb067e3302910c6330ade469290fc70f0c2148760248312a437155c3608594a43303ac07484330195359e07580ed1acd485e1be83472251485690a8db9069636fa90ac3350672378a909ccc1007e32e28f7c4c523dd16762ce8360a42302cc07d42258dfe08940de480389720aa4401520f80e203ca906c5d10bb614928fec3b5093e01c407987c923f9482e2a38545080d482636e85b70931481e2518f46a40b02f40618022a3e7177425d83cf08ca0bd48f98407209a4422901c4c30da6128c3cd5201879e1194204413d841e04f28ffc2df05c60e1a8fec49f070147ee2ec85cf0a4947e633886770a491fc626187f121ee13928fbc4bf098630e28fac36506be15ac86447f1857a1fc28f9c59b062a0d728f8c48f091210fa8f7c0ff23db433427251eb859e1c928f4cfd71d4a0cbc7f84fe986820cfc75c4fa79fbe3a5c1a68fe89f070f2422483ec9cff39fc7d381771f0504f62a6813ca3cf136438751e58bba0e1a8f1c3c90fb9478638c91df8c160b3438851dd80f618140e051db8ec21bea0b1c57702c5476625087aaa3af162481c51bfa37e21528eac5fb23a70b0c26886fc8fc7152409c43ad83821f8c1d65019811e40628e8c4ab0dc9473e369869103ce1e7437d51cd83821e463b68790a38f05040dd47f189861fc28e2c18d03492036255880c87030da41c051c18792111c21251bf8fca0fb28d8c7330ff541162649044a35b0adc37d5047899a411a75dc85b1d7546a614f86670dc5469e3cf8424a1e312d415584d50e2e0b2485c870f0e22175487850a38556428a8d1c4cf0586411a8cfc5fb0df9464e0f68214a32312241c6518f8a8e465a8c6c1590465204e2688812a2d741d43724737891e0e321bfc73706fd1e563ca86faa2d30da41bf50a3896a428a8a8c57302c543c62b780aaa1c7417437e50ad8ec61f9a851c71b1fd9411e2fc86fca08b1a3c37d5033899e01ec08050278256084a80cc65b0429400e1b483ac9fdb177c85c4feb80b2433a7e3d0a30df93eb683883ac9ec315d410d47d38fa60e9a7aec6050df93d1e04a80f09e03129c33086e29d77198473d4e6f8fb6219a736c7e507d10fce1f984989c6f1a7437d4813857a1fc634886fa8fc71e4c3ea47c98f921d7a3cfc7f110cd1cde3cf88588d8f0dbc24c4683807a21321f1c3ff0be908de0568689046d0f7603d8a8685df016418f4045808a0bbc02a80531cd90bbe0228e8500a239ba022c045008e01247b042738a8246a20fdc53f0a823faa0f9c03923121ecc1f14089811207da0dbc4d50e1d06d61f390ac82070874177869e810b1cdc4098ebb1e8e010c3638fed005a01843a086190e861de485b82d72362023c3418fc7021a38dc0818273043a08e411a81f30d3e3e3c0a580ad03ca07b427d855b200606d40db874720660f6c18e80a7204e00ec1ee8f011f5a018c09381fb010909ce3f191b1010e204c75d8f4700861b1c7f6802d00c21d0c85b8f5d200601640678433204e0f8c82282732032411c0524f5d9eba3d1a7bcc55b238d040e4098ebb1e8e010c3638fed005a01843a086190d063f1c07280d9204e3de408190e3043a1a7c7c7855b20060c7481950e3a362021c4098ebb1e8e010c3638fed005a01843a091270d063f1c06480cd00b2104c80185650625406613988131d763d1c02186c71fda00b403087430ef246c40fc901884e71b1c7f691b10a7614b47d69033030e4102042c273010a1cb280cc127041e3eb2409c6c71fda464c75d46c78d8e3c0239bc6831f8e05cc75d46c7a36200f43418fc71e8e3aec39b903302ee156c80c8813208a14ac8719027069e1b1c8e4919f0b29438e39b9033236200f480c8813208a14ac3418fc71d7605dc7a3802700860ff48cb854f1f5a438c3a191bf00c1438e75d80270ef2454409350199e8e438c81383552031438e3418fc71d761cdc819855b1e8e05dc19391c90e821864021869f0476208c87150b58a2a42d2871c6831f8e156c75d8177236200f410f86cd1ef21654043852f0a563eb4822820f21c51cde7a3901923620d5c8c790271d761cdc02c80db1ef1429e2a791c4a08f3aec01683db07fe469c3a3504180761534107813a9c730d5485343098a9e00fc1844683a0823aec3418e390c72411a71cd041039615cc8ca9041039615cc0b58165001238e40b1504782fe40ca71cc16b1d76410471c8e3502f23eb409c813b0356069c0f682910592185a341d0410d0640cc87880570fc746447bc4683a08215cc7a38ebb0d06411c193833b0fc6400a823cebb23923c02341d041039615cc7a386831f5a06040b2805b2033400c7aec39b20311a0e820916b2082072c75d85730a5e00ac3a18779024e07e48c490451e26) (ReplayFast.packedGroup 6 0xb4a470c8e111c614924ecc9d913b614928a4c1ef004544fe7a882bf239944f632d8218a1b31aac86c513186d60db40ce512f83e20a4288dcf8904314466148908d032e149200dc01b019d43f66568cd7108d43e626e82cf0e2543963078524a1b31a9429250c7832e46da839ce7b011e196c206502f8c1a46da813c2c70521406626580fc9f17170c8e84f89850e06c27bcc1ed22c13d1e1a691549c731b4c87c466b865a19aa71bc55b246538d615091fc8f6f0ce43db453b8a764362718c33f1f113716160919e8c7f155431f41378a5604da68ccdc51a3138b626592109c430a747a34e1d82ea3de2703c2a7204d1b5601891b28b5f1b542d7479985ba1e623aac2dd0ea90f3616e83cc8ffb1b543fe4def854234e267bc4d119ed336e15e8cda8f730a943dc4de9894e46a2139c56b04e5372e1a29198836b00dc0da4817807a38e2183c2e1060d16ae2b685aa80a7014c40b4dbf8d8640ba334c54b0cd136e601f916e906f016c41b4da7807e3e2a6b2c2c320ca41746b24d9ba34643dc82b4d6589a233dc07e8689015a10fa6a9c49f0782139a69cc4ad241d33ee251829d08ba1394859920699ef0b0c37d4cf5854a12bc3ad885101e2406473d4ce3894e025c15280f099bf05548ad4cdb899238da669c4d505921c3a667c4b309f1332e26184e4998b12fc660c4a309c932f667b8cf5093132e687e80fc996b132c05980fc9963139487b86fa995b1374167870e99530da4252847a90770a6c78047b9895e03ca3d7c5e90de5106e20d879a8d830b3c6b2438587060e1424c466b8ab200b4296866b22ca116422987b90e8d19ae016881f103a42dc8938747089248721c8c047072119a601e911a8c7f14a43d742038c6a48aa0dcc5b1029715c430841378aae1af42ca40a9819202a43208ce68153332c0548cc5073632b2054c0a9026e15c466d8283091a15d43898ce30af232f4146828900b232b40e68cb5047a06e4113814a826f02a42b88cdb0aea338c2bc8cbd0aa604dc66981831ace080c90c8ccf0d8232b40dc804d029e186440e9119242614bc66586230b21080e0548571050612342ba871319c615e41448cb5047a32b465e822719b60a3414181b9039a052e5af85f916b102a60548d5281db0bd41b240a99a7233ec09b8cd30296338c2ab80c90b62060c05485450dd217b40d6863f19721de4297881f0d861652054cccb1a7204dc669814b19c6155c06485b1030603ac144849301da337c32c86bd0a5619242ca881f0ef220ec31f866919520b7c2a38d830a4a17bc2f690df001e0bd436f8cb90cd607e410180a9196132a66698ce30aae1af42958595103e42dc6548cca8cd304dc669814b19c6155c66f86bd1a72060c2958595103e1de431f883b216e192424982890cb203242d886691953330442f8ca88cd30b7c2a385250bda003c36f918f07b619a269cccfb0296338c06485b1026e334c141828909260c9c91682e1195a332c91183490a8e333c65480630d8634e432c8d830a4a45041918cbd086632d411e8227126934e60648ca90a8e1ba48de85ed0bd632c40cf863f06e200bc42e4cfb829603242d8848d0506487a31fc13719a6060c064819f035a32a465c8031101d0d5e10f81508297339c8d280c8826f34e4064856b0b5632f42b580c90c7e14f40c18ccb195a01341cf8d9b19b606cc2d881371b4e32e41ac8ccf02960d5c3be8cfb1981052e0c1814f0296158c6718325043e32d26d3c56b0b3d33ee19e8cfa826f061c09b4cfb807242dc3bc91af1b4e0dc40cf8cfa9b370e7c8988cda9b1f366c6df8db9067a363a6cdcdcb1b360cc46ca4dcb86560ca46f147b38a761eca6e2d2251b720cb46ca47b380721eca6d3c0390a7644826d0c3a51b71360e00c91488f6744a43d991209adf123414187170e211dce3b9880e8f53431c37241378ace16c431f853d04f60a2408987a9035a00ec00881370bda47e410a4d6b80ae032a6aec03f0f51060e0c180c89a733314656839b1995345631a8d6e830705ac24b84851a7215243d481ad007e0e246ae81831a29357631f912f19f534566b58cd302ea32f20c1cd3902d61ea400488430306354c6ae8d1502fe37a26aec17f1c4134561cf817f1a29354e6658cad073e336a0c1c5490c7e060a69cc16b1aba34e46a98d8319a534e60b58d5d1a72360e29e863f1aff15b42d04d5d9aba32e40b68cbc9adf15cc0e586009abb05e40b98d5c9a7305fc69c4d6b82fe05cc6bf4d5382f605fc65c4d3999a605e46b54d199bd236846e24cfb8c7e14f42f74cd78ade18523d4c1ad0fc503260648dee8e9f1d3c3a244fb8f524482064c0c919f50c7629d803904ef44f489040c9819234620fdc16f00c1032666b82770192009c07581fb063a05ac0c08185239235bc70e87430a5e42dc3bc81272366462478981f91b4e38c48728d38863b48bc42140c99b0605cc0644277873e38b2064c39f1c5a07ec8e4913f019107ee19a834d0682372c70e8da70c720c82064c0630086360c1cf8e2d0192354c0868027092e12141c68283051247243a190b70ef20e6c6e58571043e1a7c13b85011c3a1cb431c807f1a7208cc0fd8d6f030e09cc54d83791b4d07ee24b8485071a46cc8c48da703f600f48c340c99b06009c0219237063a47243a18741216e0e6c6e584fb0c321a7c10e80c889f7)) (q (ReplayFast.packedGroup 6 0xc8a5afc2b705660ac45af53379d220cfc756533588ba113459a5333842646f4108533185461b8a997c2a101e54c36150930ca65b15d435d532b8eb6338a994d09910194c9e15a8cb4a64b201c273432380b20c8a991c5790a494c8611b884ea63f117422d8c62a63b058421d531b891e12042055319854203c298bc2a90de94c562618ccb056e438e8718804a627130c8d64f7f83e23dfa045c08b01454c461b082df05ee1492987c2b71c714c361528b1aa1a30f4c86852f383e24bca985c3471fa9409e0749026a613177c9565307853203ca982c4a1093a27120a4c29b02910c0e853838a86031fb418083030a96085a981c53f0a86084a3cac6910d3a30d2114c79504514c06833928aa5ff0adc88152fd88aa113461252fb855247e437a4cb1898632c297cc2210d862a820f7c1ef051607c492350d183de434297bc2bf14f54bd615a82d2a5e719cc7bf43f988ba113422d8c5487e70fe41f95119854e4462978cc1f1bde2c62973c75b1bdd4b8e7f7900906763a8a504d2e325ce28541248a08a3db13148f680fca1ff43643894f818db207b487f4e779f0205fc0ba8e769f033e040b681791ced3e067c081731cf94bbe22e845508b6314a976c4a1093e3082975cb6d14f616345b045158a2a142433e5075853641d491652e989ce433407f52e784be091451c52e588ba115461552e39416291c1268a34990b113422e845519094b8625f9102a5bf12fc21052dd889a117461a401b8026006a842cdef210a4a2a379c2cf0de51e268e287891b890f4603885c707a14b6e15f8cb4a5b314f485252cb8a9a19fa962d2cb17962eb2927d24f02fe4b12379c0e90db2423437952d789b645da5e5d2cb04c22f2a93fc29b0dc919562ba8654a4030b0c93f904499bf0b140aa82c309a2337c90082348f5f0aac3d752d585560a42969c5490bd54b462ea85e521b149a616786d901d2423485c85d524d14b3e28c851f0c214b3614c82d2a10f4afc84c8de884e309c40f29086993f4b3464f8b92a59b18142fc8b8ca597094c964c25b187948ae164922aa4f315ac2924c9f8bfa327a69cc3c907d51d7e163927887a347143af8d3883ef0f4c1e881f6a10f08d409f81bc8387421c96041bf838609b40df52c78b760e2a962c1791e294b0e94f848f2221421e3b1885b210d4b062578e20a57f0a74254809b01e14af61e78689087d45d63ad80f0807f00fc8ba52bb8a7e19fa95cc48907114ade15b9046a1cb183487252b581821b02959c00901454ac615491550de94abe26882c301f94ab6154867909721bd291ac2c32469432e17e809f21950e3e25b838f091e103a955c7630fe54aa69548bfd17c54aa65fe824f18792a7654e8be304962aaa745c1751d154a9e18a83628333066403352a58536416a951c51b0a261ada950c465079e4a7e17a90caa53b15142f64135826a085a830d1d305861344830529b84224a2409c52998a9217b28cdc6dd23354a5e1e78465096e0bd420352958a7a168428985eca527030405d8022a523216439e926aa25f1b6c89750dd896e4372640c45919011bce25d86f30ba649a2947c0ad0d8116a632885a90cf94a363cf8420a5170a5c169499d933a267c011423789a20b0c832905d046d4a26108854d04294a1e02c80cea31b0b1c8c6502783da409a942c18d24ed046e10982910236062c0d1525d8996112492e46e78956170c3735155842615248aa5283a2620a42940c4bb0bba1bd293fc8670eda32d20d2c75f0349052615b82d2828f05240a391b09ebb0b047ae51a58572469293ec4db020941d683a82d287df12a41f741c1858217ec0e043ef812e11641f7527b812e3aea93cc4db018a041293bc5fd227d3a1e39e88669cef39dc0bd8e86a4eb12442418408a4e709844ef527189ba420a92ac56724a932e62658cb8a4d712a4935526f808e1a7a936c4a9053249ae04b80f0a4d31b5c656884709ba15bc9095225a44a2aac1318c3ca4cf025c7c152658a2e147430852638022008405152618ae6184a92fc2a70cee179437752018d1202b49005077854a41da92ec3c91971496e0b090f8a3fb0b0c26891fd23a549661968e98a4af07b4119513d854a44f28e6c2a5095e473292ac5690e2548ce9198e8aa4a711ac8185251905a1732927ce5702f63982926ce2b02fe33a2925ce6502fe3d12924c5690d653aee15290770ec63aea923c3d9093149161609044a4870814148524190b21cf4671523f9d1605e47c3523d8bee1c428c6c0c1231948ee2648dc4a4730b2c0c950818892420291bc4ab06f61b92919ce8302e23ae289ed0771cf6023c89e4a9d84ba091c54e522f839608d240dc4dd059e206a916c29b0dc548ae3568712a44b098412e8ae0a4470a9c7c48210a43f183c87a521d8a92086290cc6890e25484e84180aaa4231774379520f8bee1a2487c4f5d899a3d72900ccf723fb417c07e423799ee08dc07e5149823245228e8c60b108d473637290990f7146ce23e9190a35f1b740cb8290a353466483b51a583ca1e5a3c5c4af054a1e2c078519f886a11aa3c5d0991cf51d7e3c5875e82cb0bd4900405780ae05925fec261048e2ff28ccd08505a5465617a838aa31f1e848c3d0651ea145be28491949037206c02b8104a2c30a1c13c8212a2b707c432c51558426085401d813893b720d43d248e38562) (ReplayFast.packedGroup 6 0x207430c814f0366078430b47818a9e1b6c36b814a827b0cec02486d90e921dfc294852b0c3a0d5c30b8e33039e04f43c145ff829a153c02286db0dae32fc3c0814b00aa4db40b5827d0516338429586c90bfe429c1ed83fd196608541008da703ba2054672861b0c9220fa40ac6d70db21a242b7843519ba35645e88baf17a6476c5e245ff80aa0c9c3a485fe8f034db40b58cd1066e45e42ffcce50ade087e66e83a5195d05369b685530a9e0b7c0b586dd092a0a3c245828509061b641458113043e32fc664810d0caa15c411a8ce519ba1b0c1108d590f0233442ff881506ae300466c937d103a1864302814c902b077409e80e3196517fe672816b0db23384295864917fe24dc602859103ae207c5ad85ff10291e0613e828b102e0d5465990a707f6338410a82011b4e07745d0421f8f02087c6e683570c82378210fc781043e153c16f86dd092a0a3c2458483022619545ba8cb703c20d5a65bcd85010a3824023834f0efd2dd613e828b102e0d5485383fb042a369c0d687828f0305ac10f804516ea01643c0936d0916153c08982df09061b7424a828f0caa14a42a98cb70ffe35260728d7c996f039470a4b758a5205ac10f936d0aa601146bc80470ffe376c5ba881d0c321a7c10e8cb701ca370a65bc6d9086a1ad25bad36d0aa614a43ff8ddb0ade374c71b937d064e0d3c36490a71b860fec6eb47ff8d8645c4323421fa6da0b9c30e83570f7635e46e680470a52187c6e9856f1bb61d24193834f214e087c1fe80df1a611eee9b6854f05be1b7424a828f0916120c08986550ae21eec71f861f01091eee9b6857105ce1eec7178d870a52011c3a4834f043e205c06f8d3c8f77187c0728e09102e1e0e06f8d3a8f0310cc1aa831e8d432de42fc8b748d371b649324053804e14a490b405186fa44a2022c187008a0144029938282970fec33e4053808a0144029878302960d5c361855700a205ac3238619103a4df420c414b8d8601440b5861d0296165c193834d068e366485380d90f75052e40e86190c8e1e0a029c04500a205ac0a5805309fb361c31d8d8c80a7014c023877f069a03646a6414b80a60d5c0a58529083303646aa414b8d86155c2c8881d0c32052c32384fd1b0d052e3c180470e91014e36185570c3a0d5c20c8d851a92361c29484fd0b2a20748938053029513f619d814b829635e220cc61d06ae1b0c2ab80470c36186440e80d91aae35548be833b0296352a1abc6dd0dae0d5a0a5c6dd0db2052a10fcdc31b3e38342b8936c80a3061c0b58cd5197e32dc361821f00a2356466e857119921a6c9c0833719a101460b591730c3220743c087ff00a20884361855b0efe164419384fd0a5a14ac3508cc319c2106485383fb19a1356636e86d70c3a187c66c8357835a4a6210fc16b22e6186440e855b0dba1b6c36c811326da330c29682050b22332430e82e10a4a152466c861f0c223372022c18705160a14119816b0db61b64022821f19ca15d4359421f8f060d5c2ba821e86af011c17086dd0db61b64089936d0a4a149c2a6937f27060d5c35d843127090d5e6ac8e430d920d5a9c2c6db09161b6424886b3087d4e0e06c8d50a6ff1b6c36c937f1c4e369435d8345086238129bfc6db0db20d3c1a38db11b3e34a621886ba808b0a2c1428233008a34a26a7c33b068e364a694c6db0db234a43598ce49a53036436d86d90d663562022c045197e1e0e06c8d48808b01142b78ce5043f03646ac4045808a061c1458285046615ec3c1821f1a96355c1cc8d4c8f77039406f8d4f07fa34a23c1c553030e05ac24584910d3e1e0c3dd937f082610f49c18d4b01b233229c1c313064e4e0419d8d5126d2035485383fd1a6d4e061938cd5196e0cb406a8cc319660ff4853537f8db21ad29bec5290c3e16429bdce05067633429bccdb7065e33a29bbd37719a2370c1978d9ea6ef4ddc66183391b254dde195834519914dd61ff867c902f153c40b53738d8639229b8c43305dd4dbe2ba84390d754db636e86db02260b7c2a78524a6d715642ad8d78a6d337246d2832f19a916661bb85330b320f12009c01306dd1ea61e085c30f510816296832d22c902261028088a6cf156c2ca5365896e422e845840ea6c717ec71c5361856a1314882528580f64a129afc2a30b8a1ea287fc2c521fd4d7601685330e8d04a601a85390251064e1538193235e18529a9c21d1f1d3d6e7ad8eb101c639aa7adc0e501be3d6a91fd23f02e64d4a9add35b1fee3f4c19e8ffca6b74d6c7f38329201d4d6e185833126b507ee01581faa28f15948a3535b9fbe0cac7fb5175a2ea21828d4c29b23514d668cc9052a3b70adc26491db02914d5e2588406a6ab1d6c83b535382da3a0a632c48f0902101a595cb2b0b963192959c4b7080d005600a92b2a0db12c4231906ca2370a9c095911aa6a312bc27090af1cf54d3e4038851258f4b1c918534da0ee467407e534b9c42467465a53498d7e48b29a3c29b0b8a45ac94553458c5620d4405534388ba13a29a0c5dd0e2a1bb299fc56b043546de2e991b6a67b178c33a86f4a6770b0c8224fad80f63eb23cec6d3031a1e746e25339897e112c272527780f649da8dfcde90cce46fa986c68f085119ae024866aa40f0a64986502f833640ba14ec29d240d473e15e91ce8f5312843d450e38986438c27243238866)))) (q (q (q (ReplayFast.packedGroup 6 0xc9c01d85a70076125424185e11b720e222f0c495090617841c645cd8b9a04c43a4ccd51b920cd46f646499a9e33241968cc28b9b04c4281d137199a0cec6de41318a061d240298327026236942c2c7ed0b0700ec24a84831aba0e32098c749064e0d341a781310b0a160c0bb85cd21a635da2e6c1130a9e17fc6bd4585836a1b0c24582e10226120c36e8495051e153c32a8dfa836b1b6c36c8d9f0d8606d46d845839b324db42b88df726da154c01d858526fa160a2c2c7ed06e200ec6dc819f103e20ac2c285ad0c3e17322c2c03b0b0735746f941318e920b8419386dd092a0a3c24584830226149c2c285830bfe19546bd8d9900760a1414590a702620fec11a8e150b03088455045038e92014c193803b19aa330c6dc87ed0a06161429485810b0633642f08ae68a071d24661936d0ae2337424582e10226120c36e8495051e153c32a8ce5064e429c1ed87ed06e200ec01f81f91b72067c0298cd50c92140c2828ccd0692188c66883fb19c21af4336883d105a17343bf464982261d24661854f0bfe32fc9b6857119ba122c17084830dba1254147865519ca014c66a8ccd021a0c9c85383db26da154c01d803f03f20d2466883fb19c21af4324866d10721cac2d6877f9aba33623a4c749067e0d1c666474980a61d2466a40538226150c0294749868237b235dc6db0db215d469446b9805a442a2ffc6dd0db60b84991403b830200ea295c4350a0d04f6854813c8a0f1b6c36c857704621aea1f0c6db0db20f82217c55921850f862bb86b086af33341a48cd0836b15d421886b0827b14b41a3842e826314ac6fc412da1524d9a081c38d0fd9011631a83568077061c081803b008a05ac36e86db0db2044c2ff936d1b4a0b5c09882e10a4a149c2a4854d025a387c712813d08721ac209ecd81021a0a1436b828b046a389c2b182210c8e1afc32483e118062c2c2e085068263061c01d85ff26da36946c0810302d60a1436b828b1b924da409e82351c4e06d411086470a921534098877d1c3e389485b86bf26ba300c3338ba2827b1b6c36c86b10d66104c10e813c8bff00ec0c38509036a15d42b785919b92388c1cc8dec8887039470241b58076061c6c08103050a1b6414582351c4e08840da81d71c5618ec35c8ded1c46110c602860516b5110e36d86d70d7e1b147128e050cfa11a41fd912b0682369210fc0df1a6d06d636b86d90e3e38aa0a8d12b17da091c608413d8886451a081c03b030e3352029c6dd0db60b8493c403b808a04f401d8cbf1986014c0268cae80a7014c664855b02d61b6c36c8103103a186430d869f19ca08749b7410380a6332402c852d0ab605ac70e8cd10866040c67286c30e9216441938d591f3a3372081c6db0db215d435840538a5a156c0b58055065a1d2467280531c3a3e7c8618cd11ab23384674843521aa3372029c52d065a01543a48ce50ab61b6440e8619224e053c34f831303660874209917b043d00ee09e816b020600ec024833b00a600b40a6d1a10409014e19d80490ab235dc0298db102a205342cb4151867601242ac86d9103a1864893814f0d3e0c4c0d9821d082645ec6d583a51a11014e323913902a100ee081813d008a05ac089803b1aee011c02986470c3220740a8834d1b3105462ad877f029b45f430e83571b51014e6c986db0db236c45ba84390aea2c0c29386bb064e08740a8403b820601140b5852d068e05342ff803b216e207c2ca936726d60c946c5403b82d60114081814d0bfe0d1c01d8ba100a636240da8d2c80a70d1c29686db0db2011c0a8821d01be20fc6988435265900ee296802d068e44a41b8842f07b605ac0228103029a17fc36e86d7022600ec0438817008e03940a8821d014e04c409585f3178a37340298cf0978b1b7424a828f0916120c17092870caa10cc70a4817810e00ec36e8495051e122c24181131af2362c17086550262029a2ffc3470a5a0a1414586890aae08d42ca881f103a42dc30c86471af2362402c8dcb036a35f4696843321c105361a3852d02d61b6c36b854d029a155c2ca881f103a42dc30c842f0c8e0f6c342820f102d05362a683470a5a1b7424a86db051e122c24186d70226053417085250caa154c2ca881f216e10bc5d083db041e1a120a6c3470a5a1b6c36b8d7926ce207c85b842f07b619f2081c13d008a05ac36d86d70db2044c36686c30d9205342a6867d25960f6c10792750bfe040c5ba8347085e1eb430c8ba1086a1ad4358821d0aa615d49378d789743037c6a04b758dba1254147848b090636c46c9882385c219522ffc52d0a5236dc6d4864106ad040e022813d0d9a1b0c364814d0db61b5c965820f0a9a19f440b833b009249d436186cd02d6040c202c4f70d71040e2ac80ad0d9e1b649b98db71a8a10d408186b4829b1b6c36c8e111c86391c21a82f10d6238f42ba8dd7073237e209ec5ff027a10140a6823b8d9a1b24708414d829a17fc09e840502d635245d0823b0a560394708423b86764d9c41180e5047647246894405907e10145ba4ba18bfe04f424a848b090612440728cbc96eb153c36d86d70d0a083c41fc0e501be34d209ec14d027a35ec1cd8d06902f037c696413d829a4db409e856f102b1e0c6fb83a51a211e0e1cd83991a3904f60a685ff06760124185936d0aa615f40b586d90af604f43c08e432186) (ReplayFast.packedGroup 6 0x14942b4856d1bf635ec679810d0a660b6436c837d00a21eb4893872b228e1a3434b8c7c87c30bb46f9830b1bee16b409e85330bc204c401d86d9002245fc0cf8cf306fa01444d787b10bf24942185c2ed061618dc700430b8dba159c36c861085db1b7436c878305da159c31c861085db04f4176837706f217841028cfc85db0bb41cd8d1685db0f842f0830b02620bb43c183e11072178417580450c4a36140bb8cd887c31e0c31d839b1a490e4e2f0820485db0d8462742eb8dba1b5c96942058dba1b5c102413d9b320e6c6844045808a178436e86d7027a36a4102c54905d904f60228d990bc204c401d813d072e2ad209ec6cf008a1784098803b0dba1b6c36b81130a8608141c9813d1b6215a429288c7116a170c45f42059b321b7436d88b10a4a159c175413d8a8601146cc803b0dba1b6c0898393027a08143108dab0ace1a6c292413d822600ec02285431b321784185813d072f0dec67743939b3236dc31b82eb873236aa102cae70b36230c292413d8d121b7436d848b0dae1b6424888b507c2149421d8467072e36da022c5e105b204c401d86dd0db61b5c36c8113027a00dc0228533040a150c1758377156a2b3445a88b3159e44a429287ad0aa6159c2b4859b15962b2431085bd1c7e1a2c39542eb827a037c6664205808a04f401b808f0bc204c401d84830dae1244102854d081e0bac2ac83931bf20f9c5698ac30b863e821c9d10b21522e82175cded1c4a0ddc1f38ac2840b0114299813d006e178416c813100761b7436d86d70db2044c1c982051bda0ddc56688b511662b3c8948ac90b7a14943d686210aa61864711872b228215bc6c08e270d323e3a102c393008a178401d820506ee189456442058ab20114299813d006e178416c813100761b7436d86d70db2044c1758cf30c3e0df40288df7159a22d44598acf0f5a42dc2de8525103e1cac2b782050d1637ea1c9c045027a00dc098861d05d601142f0830b026200ec5e28dec85d714cc2ac8593103e42dc885814d80a233ca022c13d0bc204c436e86db0dae01146f985490bd618741c98ded0ab23e841ed83e70cfa37e2022c045102e04f4047804524ea17841858131007610bc68083e706be2ada022c13d0bc204c401d814d05d601142178d0107ce2adc45b8abb1536387a55dc6dd0db61b5c089854919f214942cd85ea885f00ec1bc8097158501162f0814d05d604f401d8559085e0de47188ac30c460f9c71e80451c6510be09e814d05d615f41858131007634041f38361156d0bae36d86d70a9a19f20a6c13d011e1784098803b09061244207854d029a10bc1758acb007604c421782eb076a20fe55e846915c110be2328463156a0ed455d42eb826200ec36c82eb07c210bc55c8469076a2b52217c6d90d1e2b0423483b515c90f86567868f15890bae2a686dd0dae0bac176c1ad0be50bae36c8e1f0ef602120a6c3db0dba1b5c36c85591f4218742f5871f1c7504f62f081310076120c36c8491107e41040a683db080e0bac09e803306f22ad445a8acf05da119423487ad216e2b2c5628ac70c32207c347842f17a20f842ac83bd1c612f4636e86db0dae044c2a185250ad2166c2f58084885f04c45d0842f07c31b6471383e10d6a4d4c6c0413d85d600ec41f90410922120c0a684070bc204f25e2c37706c22ad25d0c5590c4a3e7a09ec03b208234045d083db026232ac09e8cf897432a6c217c543026200ec36e86db0dae1b640898377156a22d4567846508d214945658ac50ad2166c347871d1c910bae01d883f20821244241814d080e1784098811305d637b42a18ba11be610bc1be8cf2885f1b7436d86d70db22ad445a84690a4a38041cbc59b0e390bae41f814d07b600ec8208df90262333409ec13d085d053601d883f2082178418581310dae0bac6fc8ccd009200b467983971bda0d8455b8abf0cc205321cbc03b208237e436b8ba11be60df41cb4ba18a862dd636e86d7072617aa1cbcacd072e2b0a028c03300a10e4e31e8e0085d720fc2f0839306ee0de41758a9b8a861b7436b8cfd0bd618c41cc8cfe85d70de401d904102621b3c55b82eb1a0233e465586c900920532367c30b06c10e4e2f0803b1586178401d86d7159a0e4c1cbc66115950e4e41f803b0bc21b5c56684a70262410436e86cf153638942ac83931c6615242f58d010c3a38c21c9c52d0ab218942c9881f103a42dc893910b00020e5c1c98313079246047c14a9b807622d436e86db050a0a2c08985430a4a15b42b482351b12390c1108a9a907f20fc6998bc50bc204c401d84830922103c93a854d17422dd469b4bc586f233aa5d0c6d9156a2b2c5678465158a1dec3478d4096eb1b7436b855919d638c430e86250bd634ea41fc5e11a662dd436d86d70cfa34cc185813100761b7436d827d0dae0a2c0898d3f042a20fc09d80110a4a0d841cc85671a792dd601d827d09061b5c14584910a9215349448d3b1a7e103c1bb8ac3159a199c54848178a9a205a41fcabf156e199c547483d9b021a24142828b046a05cc1108a9e90731b7436c81cb24c120ae0bb8d8c8c8f05cc323481780761b6c36b904124ea19f23bfc5fd0c0a317a2e6c71d19d104c619385cd0fda04c43bf8335065e36623bfcccd0652330a098c3270b9a1fb40988cc91b260d046de45e1892a120c1c445cd8b9a)) (q (ReplayFast.packedGroup 6 0x13bc27a90828b2f0b7c170835e8b27113422a89b28b1f117422689d28b0b115422e89c08b070a943ad88510abb48dc3dc455788ba14a22aac3b5077a268a294c3b5134d10663ad885120e641da206c5291306155420684e908ba2632206c419054a0b7c403875b10a241dc73d808f0cb610341f045558a52260c2578555100e13041da84e512f20e4c22a897c8aab0a9416f875b10a21ee491892370b760e2c4bc454386f20ddc8e6452ba13248c21f3c75b10a241dc1f38e7a8a531064217897d0a5219844c64529883210bc4be82a5252239ea217c2df05ca12c4217840909fb196c047878a885f0b7c1729356883313f4222841912f210bc15286df0a3a143c29489890bd6170c3d48f8b0192260c42788590e7a37bc46b852b132614ce279852c8a57417491d81d111f514a627e841308da14a427e84b10a561d9c0838943264e21fa296c6d909aa420a295c2df05ca1d6c42890771cf6023c32d840e8a53111420c8979085e12bc4c184e50a52201a27ec445083225e421782a5095e260427e898309ca1ea440389890a531d6c6f781df11ad10be2638981085e13f6231897d24f6263220cc419072e12cc217c4c11305106625782df072e12cc4c1934f09c90f86935897c872f0b8c16f838887270b8c16f84b707110bce17082df06960ce47e542ed87ce0bca175c56f0c6a1802016c34d0a5a00b4894913b051f010c1a6806084ef0124102c02b04ed059e08a85251b0600440b341b58546171425086e480a314cc028414d829a284c2c38a14829b162c2c68a62826f42e425a810880a700e43a3403b80a600ec6f380e5199904c64039056808b1b34715403b80a6011401d8df8808b1e04022403b808a00ec01f827d0516196c10a83fd036904b63668e0880b71b0c3668e1480a704b402d80450a9e0b7c01d86dd092a0a3c2458483022616146ae8dcd19b2014c2ff865506aa387c3dd8cb6825b016c022936d0076357409683991c5d04b666c82850516159c2b9856f1c3e361411a808502fe4be202dc05b008a4db409680530ace33241cc8cdc825b01142c183090b0a016c0968137026211a41b141318dae1b642e6412d808a160c01d858500b6153c08985ff06aa32fc6688cab19aa0dec36681751595016e022803b1b72077c02d41039d0e3d7202dc05b008a4db42c281030c4204c41b18571025904c62b3814c8207016c022803b0b0a04c49b6854f05be122c24186d70db2044c17580530ace081408142eb8dba1254147848b09060d8c2ff8655107a389a098c05b0916120c36b86d90262081638f84f88263120c24a857d0c4a16ec01d86d70db20e3438e924d0409016e022936d00761b5c36c805b06b604c42b981370b060c24234871d05d608144158e2a85d71894715420595920dec68141b58b060c2209bc0450076077c6dc4131808a016c1aa835b0b761b5c36c8583061211a408187210c8904b631286211c45040e36c86d70e3a39041cc8de080b716ec02284950906040a022c1310076044c09682ed008a014c09b81b50af2104402d85ff043a153442190d321920d942098431040a0bac6d5839f1a110bae35c87ad216e210440f82eb1c7a0e7c68f42eb85d60e7c71f85570f090bae68e8d210d7a18fa0dac04500a604b408981b5040a0b8436e86db0db215c4292909b0c7638aa102cd17073e388a0dac13705da04b41028d7702ee0e5c02280530bc204c401d8ab506ca11140da8aca840b0bb40bf813105da04dc09686250d7242dc40f8e3706ee178401d8ac91f3e155427e4137825a04dc1c98da906f233f209bc5e1026e08146d44137808a014c2f08137040a387a09bc2ed005a0114029812d05d60d942f0803b0db2447c3d690b70c32207c1f08acf072614b41f0804505da04c409b8d850ab6011c9b3869f043a1a4435d8084826f0f8402282ed0262044c2ff854d1c6604dc042852b08310f860bf82ec85d7011402982ed0bc204c401d8ab5040a387c0bb90d31b0901162f0804505d608146e642eb808a364c1758dc9025a0bb41b085e1026200ec1bb817f15690bae17680451b2600b409685e1026200ec089854305d63734299837722521ec4416842f033e14a46e983e10c3a44b2294c621229510be0228d93025a0bac6e6837705da00b4098853322521eb430c854300761b7436d811322fe004429285690ada376c3238d7885db0114176805319910f8636e86db0ace14944d186371bc10bae02280530bc20bac31e8de085db01141768cc886170e7c68642ed8bc20bb41028cd885db0bb4170812d026200ec36e86db0226335466e8cc30ae214942a68ce10d9232ac312852910be42dc40f858f0ab632fc02d884285db04b41cf8cae829b0394706413d81ca386a096c5e1025a08146f9412d9b3201146de80531bda14b4098813d1bf21b2417680451b7a014c6f6813d1bf21b246cc852d02621b7436c85710616053430e8613039633cc6bd812d00a105360228dbd00a637b4185813d1bf21b246cc852d026205342cb42ed9bee18fc0a6c81f216e053209ec0451b7a014c6f682e11b321b7424a86db051e122c24181130a9a17fc32a85250aa615c46fb861f1bf635ec29681750ffe3332022c04505da04f46f6830b82fe333209ec2ed0bc2150c5ba854305da04f42f081310dba1b6c0898df3061637dc2ae85ad07c2) (ReplayFast.packedGroup 6 0x12d485183e711de228c15a908523ca26ba2cdc48d09f10f9e25a86d705c60b941f344d789ae0e941cc8f1c89af3eec1cd8f2086ff0a6482d432d896a135438b84f885ab02d44a180b505c2008400c832d131216942cd82d5131e1c6c27c84d309ae260443f80cb01663da41bf8f728b4b02d438c84d50b3613e2196c0b5065a264c26a859b09f21c5c16a898e8b3712d42a1c2f3131d0cb630e851d0a2e1bdc2fc92b70c2221a439f85430b4a166c196901d096616f61db89788b4b1b5c0a4898e865b150c17090830b36135c80e832d200d150e17080e91bea0cb46e743e781d20f9a295c52b1346172c473452b8b86171446c452189a610f2277c2f312e110be26984f887cf135c24c439389b2126205ac0b505c20b7c1c98e911d360ca4751439385c20b7c1c9833506823f321c9c2e105be3f541978fee86ff135c196c99310fe0e6c1cc9060865712cc8ff42f3806e0074176c2ed05c20b8c17282f302ce13dc27684f3065237746f0849885e70b8416f832b1b1e0bca195c2e105be4dda179c2e105be166c9ad42ed85c20b8c16f82e503ba4d6c27a84ef26ee363c24c41dd85be13dc27684f31b6e36cc841401d806e007405ac2f305c20b7c195401d806e0c9c28b850f05c210bc00e834106520cfc750852b1d390076217832d016a00720e4c34724b1007601b80210032004416f801d03920ba44ce838b0b7604a20e4c32d054a147428b850f0a420e4c0e4876310b620347c588e103ba27620e4c393065a147428b850f0a4237bc0ed88e0816b05ac16f84e9100e1d6c42883e7016a41dc3dc8e7b246200bc29b85bb07160bb43da81c9024a034c9608917025623640f0837e885f0b7c2178fdf05c23f2c01b83270a2e143c747833b0a563f5a217c03705c20b7c21785431f9e15961a68e8c8a8710bc16f82e1006e3f4c28783270a2e14ae321859e885f00dc16f83351d2e00dc199833505be3a4c01b8335064e143c16f909d07323a52196c0370a560cb2195c32b1d1a0cc4747432b867a0cac74c432d864e145c28782e105be150c7478e99065a10ba2a1c3270a2e143c170854306520cfc2d28e9c8a870c9c28b850f05c20b7c74683330b4a3a4a295c037064e145c28782e105be150c295880705e613a41a08335069a16947e742f3868a0bca295c03705be214429592310b760e2c02f88b48a8700dc02f88ba8a5700dc19385170a1e0b8416f8583016a3f2c19d842f8b4a47a220cc52b20ed10369948dee86ff39ec32d9077011e1b7c28e850f05be067c2f68def036a268c1c789ba85e3201c2744055895e0dfc918403780aa00dc16a89b5012e00dc16a8055136a3aec4ef42d58a8616f40b3c4f709da13cc6fe8e01210504a6920923080ab103402a8469085d015601b865480a307b467a40378a8612bc82a8051006e0b7c9a7405180aa014440380b58eb621443dc837d246101462a184af20a900de2a1863710d6015420684af05aa0b7c40288070fd21d6c42883e720ee1ee473d9231132e023c01b80510cb614dc2dd84190f5a269c22284650f5619744cd8917012212fc05a812911b10206995880680ab150c25782f100aa1ee43ad880720a901562a182f100aa020417082df1f96103415284af05aa130427388070eb6214483b8e7b24623c043d5808f005e196c298865d0b760e2c4358997122e1064232899b01220c3c188816711b201a42e091b082cf0b7c1c58129a236098c45a4081895e0b7c4d3838b098216ec27390af246101562a182f100e2184c02a89e703be23a202ac54305e24d0c2a185e100d601c403782df1fbe0a942578805100e214473d92311e021eac32e83750b7e19f442892311cf614c43ad90770a860bc420684af0da2167417082df1f9636546cc851d0a2e143c16a852109821f74040812901a6059c7d8810d00aa15948d841298102042c09487710e520c443cc459d85c20b7c2ce467d8dbe1c9a323c5fd211118de9a189a68c270a9425787a91f16170c23c837e8bd719849a845e185be3f7c6cc8d950b350bc617885bd8b2e1032178c40d0c26150c2de89cb13be1b7c170852105be3f7c7e58f23074a3f641788fdd0d1e278c16f85e11b2a36644e589df05c61a2434a893105921c4c23583f31fb61af47eb86370e4d178617082df1f96272c4ef8021003217847ee868f083e278c7b184dd0195178628b85210e061ac22dec2df09ee3f7a2a1c40d0a8619f42f085bd0bd517862f0867d0c8e0e4a33ec5830bc2165c30986470cfa26d44d9894f0ece4c9c08388868cfb165c2f084690cab49cc4ae46478b2e17843098445054a12bc93d89d3079249ac04b863f8eba1f941f5461388ce11944ef927b136917861da8597095e178440386128bc30b7c42892310b760e2c4d382611291150e2068597095e0b7c2a185e10bd60e4c309880710a248c42dd838b0aaa10342cb84450a8617842f58393095e184c402880710a248c473d853705be1d6c3dc85bb071601444cb89a708ca13044cd865d20ee024443587ad006e1fa416a863f016b01a42e087290e5602d41888693085118fe16f8851246216ec1c581df11b1184e22285cc8bd7165c23485ad132d0e4e4da8393133d17862a1840d0b2e111415284af05be0f9c40385bd0b9a267c935876310b64b1a2e6c4c109c916f62d6927b134d16b625983968b37))) (q (q (ReplayFast.packedGroup 6 0xcae1618cb4863b48cc0b7817d1f890c2e0bf817b1d050b7e160879c83bb0a84935413980920c7208fc3330ac902d640a801905c2374c1858dbc803b006417091851a1636846fa4019816a006400e86550c6a0caa00cc019023e12bc09c89aa823f12b400cc019003a195405a811f0c1623dc083887b1ea21d9c3ad81df10bd047e00c811f10f625dc00e8655016a25241f081dd10be428c27741dd85861344369801d0caa0b542fb87590ec6419482e80fd0dfe0ecc1b4894308f6119c20e89548033007432a82d50032059a08fc01d020e195200cc019023d04e600e865505aa13b427984f7016a1b5c841827b0c6a42e208fc01d0caa041c05a82d50bee0bb40ee811f08d2119c1f382b7027221843ad930706f21a4c8284139a3a61bf4264888a823f264c4bc887f06f20a648e98e8701e500661f080b5003a195438c850f0032004416f86350c7207840ef88430e8e04e428b84f1023e0dec1bb8ee71dc205c476b411f802202d40ef850f03c204e400c88430c720b8416f88d9023e214c1b08978823f007405a861d05c20b7c08f81a10a6605c4770852b1dc514ce00e80b50c3a0b8416f8ee71dda14ae19485988a2f007432a82d5019214ca278c8b5118e172c45343e1803a19540b382d4803b14ac1f085f709464c3c00e84a30a560f8426185f71c72139c161851709e21d7c43d452b803a155c1f085f70e7a128c98a451da6ea08421f0c0b50c7602d401b801d135e0ed405a8037003a26bc16f863507c1145e15b82bd125113c636985f7100a201c82e87cf0dfa1be415b894912aa0da420dc41b074d0d7615e8e3885c71a5c14e401d816a169400e80b5006e17dc17182df05ca130c2518e3909ce0994403875b01e20e2425b868c803b0b7c00e838a85e71d840a4401d816a18c42d284df003a02d401b85f71406128c17082df0772263c1ae844521c60adc4b840b585c60b7c28b80b509760e2205ac0b50caa13c4179868a8a2f02d432a855509e102d62d6851d24ca13c405a80210032145c295846908ce498c06584f30a5a0edc4418693133602cc693452b816a4994278851d0a2e0eec05a926509e214742de8517934614ac4c487ab0a2e143c17082df0962167c68c852c8f570b7c4dd9263012e0ba469785328a57224c010801908d2119c93189bb0196273c04b80b31a4e14ca28ed265107202d2278c4f10a3a210493280b50a56216c3a3c4b5107a09ec85c452b8a56147442080b5088a19543a388d30f5621ba3a3c4e910221cfc40382f30e8e1d6c17182df10d242ac415486985c60b7c855885e8e8f13bc3a388ed0f6b0ad494547078e0e1b2435f903e8e0f412c361903c8a5713c44209265016a1114083865509d2201c3ad813b0a5612dc25d82f30f6a25c2295c13b05e212e443444f18a3a210493280b5088a1c1c29584f10caa1c9c25c84bb10d313a4403875b10be21a46f7869320a521a646e809720a520ae27488070eb637bc415485f91a637bc4a4452b8db204ec84180c923fe14ac38b865510be258c46985c71291217e41587ab1126171c437482b8f56220a28ec8411056147428783970bdd20ae28e850f105617ba42dc6d909aa13cc28e850f0bda0b8c16f908301920e1c295c52b13da23b42e389aa9083147428b81d10c2920f625a852c907313cc09d482da68a13a234ccfe91f4d1926324936887a30a841e842e585e6280a05ac2e105be0d7c05a8943016a262416a8655131a20b4403875b05c90f8634c901a85cb0b5432a80b505e60a64829898f011e0b941f0482d877a4d0a415c4bb0bd9205e06f8f4c8fff0a6c7c547bb900e1d6c3dac68d20a51ec625187848f5b0ef43d5c4a305324d823ccc2f312191e0e19d8e8e8e57113405991ec8bd721643e585cc8b3b4b9c4034529876a139a09dc0e90e5500de01b813b04c2138617989f884b342cc935413b89be0424074872b0b4a126c09d875b100e096422e85cc84b314a482a413b806e0a6425c849b20a603cc3498071027649ac4e0413b806e12e438a84df05be11741da900f0d3211ac80d88630bbe09244654037827621ec4b5803704b2253c2cb84450982137c2f589710e2a32b414fd19f0d81096607487990e5504ee27782590276137c38a88030b2e11143c184d908d50966250849f12e216944a4413b922a25ac09d80b51286167412c88ae827700dc270829f122a143c00884450f0611f426c8fa30b3a22bc09d80d3023a1c0c4694783898200dc8ef88f70f063d42270c03712e2245426087ad09c2201c42887ab12d50a7e48a84c1006e1c544b589710cc6128414f86e310b21f2c27087ad888a165a3ccc4b909dd1e1627190b305391e0e86684e28f030afc9a540378e7a0ee42d2803712e11d1e179889c8e7b0ed44a4472b8db249c2394c2ab0bbe1bba381c2ab1fd9169625d85a487db4afc85683ec8d9f063435dc07b227d1ae634491b487030edc1c0469b85520852172c2df05ca12e420446999fbe0df477b45f38536238a178c2f31356147428782df0be623b40388def1dd23c0c3ad837705e11a5e85984e88d27025c4cb468d85e6025c4e2468b877a27b233ec75b100e17322a1c2ed08d2150a31bc2f31389184e15b8cb08c23172c71a45938b2613922f0d0f709c1165e05a859712850b562cb82d48b4b0b8c16f91e487cf0b8c16f82f31406) (ReplayFast.packedGroup 6 0x3324670853b22ca07e440f90b700a60f6c2fa4231903e486c4178dda844700ec24a848b090612446b08d63197605fc3354201a1a604b20c4c0a7025a0624869857d26f6370a0c4c34f066e434c664412d814e08c409641758e7e238a096c0a70afa00ec0c48175008a080411f8641157a04b424a848304761b348de8de71b3e0e1c111423f8db21b5c38f80448403029c0ba857d0076062436b828b04fa08445478201050a124424182f1046a2a6411f8aa282eb00ec0bd81751abd0bc62fa915d08110b960ff8e10853f07fc6eb40a7814e0114321829e84470ddc55a42018076088c6b882011a55088e0ff9134843f14f431e85ec829700ec6b981fd1a81029e01d8d6d19aa05e401580a71b02011c10f822305ca389c30d877d0ef246247128ded06960d04702814b1b490b965819382843f029c6c0803b031235b466a8179050a0a2c1728e27043e2c0c6a8823320f5087e02280a71b0200ec6b68cd502f206241728e270dba1b642c8863b2141029e66a938319aa029c41b84330885029e66a82f1007609f41458323043e46f4109803d014e03941fe8e048647021c10f42f199aa37240248da50c9233e401d8d6d02f237b436a913b238507ee02381fa85db41747ae414b8db61b5c2a5814a84630d5c1a6834f1bcd088e2818748827b1dfc350404599d208c4022813d1c56088c1768de116061382176c03b1aea14bc0bc802b06760ffa111ce49027a38ac118804519d200ec6ba82ed05e237841918115044617fc20888251c3615140e581d7069e38ec720861f18b90c8e022803b1aea33a40bc8d8d03121602178c52f02f200ac19d916517da09048b64223822a0bb409e8e2b0462011467485790bfe0c8c2a58d5b1b6e088c1a38bec85db04f47158231008a00ec6ba8ce902f209f41458e47042607fc5dc8ba315260cec1a782230312378470d82ed1ab504f6674813d04620bc41be8e4885e300441f18231008a00ec36e86db04fa0a2c1cb821317722e8c4908221044636346ad856d064614946f0854126f10116022837d1c921afc3628e47072e386a022c03b0db609f436b86d9051638ac02286c926e6386c72386b30b5214241bc423185e208c46f0857919d203640728d5b0646386a118c01105e2045436e86db046238ac2b68525030a13b2118cce909c200ec6ba852f19d20cec1788179005608c49b983ffa2ca039406f881f1c3635143bc9189024e391c0fc83ff01490bc610e803b1aea33a40bc802b050a1b641458d8d046a08cc5818de11f1e1df43bc918901ca391c70d82f1086a049c3bd852f1c5513b601d8d7519d205e413e828b0a7e15049818e4726f207fc54744e181b2356a1cbc03b0db609f436b828b072d0f8e01d8d750db61b5c0fc81ff2576391a1cbc53f0a3a4aea1bec6db0db249221bcd15f07fe0842178c03b1aea1b5c0fc81ff03fa391c1f18d4485db15e419142e5850a0a2c344823522450b861e78463080d03be04b80ee85ab0a1c13c8210853f1b5c36c871e827704ec114c25b04a62aba09dca8d04c22a4a01bd2fd006d028e051813b1de60ddc772413b86f60df47ea40a3a0163be41bc8fe2806f309c2248c3080433d7482f8f50803b200c9848724803343cc40340118042007408386550022006426080e9006e1b5c84184db0b1e330440280a320ba04ec4bb826113fd04ee7ae88f704c2241a051c01d006e0044083801903b21c94401852a806f007408386550042004400c84c109461c84270845d09ca201482e822903a20e5c1784021803a041c32a80110032130424d84b9096e0084270845d09ca0bc4402905d03a208a2010c0110972007408387210033195400c8037108e04ec25c8726803b0074008810905aa00842a1401d8146004400e84630211028e00e80a30022444c32a846905da21fa051c01101460074084846905da2602051c01d0022444c32a846905da26349008992803b0b540844011803a19540518011006e1614260930509ca201482e81d90451028e00e86550022161401b85a5014625dc39e84e9100a201c82e875b1eba23dc0e8885e8147028c00840b5874a4072051c5a5003a195401b80b5100a417405181d90ac902d600e86550982155a051c29904b1007616a84f309da007484180190169004600c801101460b5427b84f309da14b414187108147004400c80a30e4e059e4238108814719540088019021243e4299801921f20a7c2cb4021803235bc41e401180320b84010801105ca0b5408384f709e613b405184ef0b5a025c44389bb0bf2059c831839b200d13be6a28d4321050b9632a82e5129e25dc4b1849d08aa130c2728805100e41743ad8dc511ee0744469809726310b96084865509460b944f989bb053211542cc42e58caa128c07482e50dae13bc26182b70aaa12ec84184db0b26201482e904689df128c4e485ad08aa19f482942e589de1954982863705ca115426187bb09c916b604b89c88b3f135438545558aaa4c3c27388070eb617e493689ba8b330964665456593923d7447f422984520b922abc4a309ce155c272453384c2091c49c84a305321ab42c785cd13a6201440390650eb64c9c9358897138212e409d452b8a5625ac12989228a57098412d89148a2f0b24388450f8b1240da114cf5d0f31079e0f3822889e3130c6e243e788ba0b8a1f0c2c126c5)) (q (ReplayFast.packedGroup 6 0x4b3c390908d0a0e21dc08391eb0e5e2562283c9730bf2259c96785190a22148c010850711e61acc49281d50d2222ac2d0850e8e43045408b80e90506346c43b81cd00f623ca37fc283091a1c4237ec0630b311a667d38699202e0d1c75546dda10a239236dc16b0a32144408a81130a551b5608a811306391b260898115247d1ac615982b510e11a8608a81130c8639da34bc4ab07c50c7618e92331f0e05dc7d546938db20b24846468d896211a427c468b854e3e022c8c2cd0b211a162e290428cff0f3c231843e8cd7134c95e466788224c72331c4bb0de9058e8a881630e15080609982008cab1d3c039465389124442324c4b90c7b14fc29e86ec819f003400480ce8c6f2a545728add09c3138414e46318532440a2cdc4c92619121e38d848681df12a4077448581d248e219fc4850b35072619f81c88b0b0aac2c242798e2a09e230fc63125b108fe231823e85c312c4170460b89764cf20a3c5d7218d0436086814684e31b5c909426b84d609c20f7c28903dd0c0e0d683028bff0aac93445f589b243d40cd83fe8b9f13641ff870e8b7b1c5490845b1856a4bda2d6d18710090c8e38b83228b531b5c96a45a592b20fdc4a840cb8226032a2ccc03110ba4482283c2c9058a141a2c2c117022616122cbc29926b1164626a87108b0b17a40d8456d822a044c7318f2102de3c5a295c5a11ced149625083e28a073a140b88e9c89db0a6425680f089c31d6c40383f6803f1174292401784c22482007c0170b22003c00f80a184c215b200fc1150232044c2c2827524ae08d435684e10195003e2c880170a22003c00f85230141138615882b709c2031449e43878e3232b2119c65b0a55028633f80a120da13b2065c4af05320b4c1c39074802f041c00b801f019609841238233126913b627685030f15164e25884f88b2309844fa43878cb61e8c1c382168b1f4adc7ae89048b0b04640898581842613f4108457984c227ea2b6c2471269150e26a85428acb13548f045598f4e155e3e590568aab0a9c0d845438e32333a29dc4a124591476074851c8a6712ec9a0449188c61242296c4a109c914ae047906c8a4b1304881427d88aa09f228ec6d9059e4232283c973004223ca281c097012a246227dc7a1251513be37e862109cd13b627689190cc22482276c6630cce26f2270c2b5056e227a248c4b1085d12062678480890f12d466785dd232112061b487de84734b3c0e642338a3204542918119046608e416486b085031c9485c42798b9e0a04388847d091242e413c85b8850309d414090b9090216e2241c1e708010de6354837888c30edc801415582aa43a2221c6d1094e1e6a20bc2b3210910563b3875b24d910268c387588337066c8db4405889a13921ffc6a90d46014a1fbc44d19890fb65ff826117c90f8e14d916b05a50bb67c182ed19690e5e2dd92ac870f023c9aa437da0ca413a1bcc4d90e150dde3ad885120ee41f437143578e2e0aa4378432389aa12d4387805b0e210c4e7d68f50813712a404d83ec85e302cc92e42ed8fca1da2172c02b02de011c27d869e853f135430b405b8ade42e42d8805a8517194c1fa8684850b0e2c6d380d284fb12742724221a06208847df423f89a6121a11dc6b71f021ac2008c01121fd08c600891188447004497d4201802245220ffc01125a107f6008929283e7004487241e7802243620c4c0112409055e00891fa829700448f9412d80224832093c01123f1049600890f0815700448a640a78022442202dc0110155014e0088524804700440114045808a3cf41cd8ffa808b0e641cf8f288003011420280008073129c8df40018002029c01d817b02fe32ea000c12d21a600440298189025a0454053803b0dba125436d848b0906124402d80011ac6156401c81250aee14942939165103a449c189804f1a09049624884950076122c2418d63007210ec62a40398076104c20a84171ae6141c6a340018022029c096805b0072062408a803b0dba1b6c13e848b0db20a2c248852f024a152c8de85250422154c2bb85950876207c3bc8001151e2eec5db812702b600d45cf869d1a81000600880a70a5e04b402d81890db61b7408a8039024a152c29285530b2a20843fa881d224e207c3bc86d700760a2c13e91bd04221a141ed8491091615dc21d865b00a61b640a581e7231610540008ab918b2315c230880f02ae12849988b7305da213a0f3c1fd1a61049600880a70a5e04b402d80530072062408a813f00761b7436d827d09161b641458491042604942a385250aa615dc2ca843b103a315455e8c631772449c264815b053e0fdc5f68415057a079a092c03b051609f410980a7025a016c0c481251c6607fc5dc4125814e14bc096805b031207cc14f9165103e1de409281ff1a0107ce01d828b04fa084c053812d00b606245dc40538072062409680a7007635a4297817b0402370c02d9165103e1de47898d35237a38448c4802b19a100e60c4812d014e07cc6cf90d3007635a401c817b0a5e1b6c36b8dc300b614ec8b281f905ca207c85b805307b61a142a28e092216379a0f9c189025a029c100822303e60394661405b8db6122c36c8491105e016a0f9c52f0db6122c36c84910d9a05ec0f9823b0cd6375c11880390a5e1b6c36b90b70ef2014c09383db03f21a142a28dcd221636f211dc52f0dae) (ReplayFast.packedGroup 6 0x5942b686d505ca110c25884f90912135424684ab222226b2246c6d505ca05942b68415088612c427c84d513ae02cc25e86d10d2e1b22221c6d105ba0b6c22189b1094e338c3ac84cf0fb9110e3688443095e1a4c4df444389960b7416d844908861a42172c6d5082a1b4416e82db09a21b7405982e51362129c36d42e58daa1b7405880b3125e13440b2856d082a12c427c82e51202123424586d105ba0b6c25787dd0eb23884329891b13320f946f788de8dbb134416184150da212bc36446d582ca15b426984f90966126c2488415099e1b4416e82db0fba11ec3ac884f0ede443436a88630dba271c4ca82a520ee1ee495780d7246e403a36ec6d105ba0b6c36dc7dd0eb2338a36acce312591b2616e82db08f61dbc07e441582ca15b416e841513aa134c27c84910966270c4d4809712de13b43ac876320ca133c654910d0da624ec4318a00882b1b2450084d502ca15b427c896f09624c9c20a89c28d930b0c0598cb523fa1db443385f91eba27ac0ec890a82cb05944b786b384c227da358c4cb264e114c3b487390761059626781648d3709844fe416582ca1a6a350d1a312c119ae4d689990cd646b234dc6d105ba0b6c25787dd0f361d643b3907701aa4abc07e8697856a25d20b2c6d105ba0b6c2578165056a133c3ee879b0eb21d9c83b80d501f9059625786d112d249ec4a681650d270b7416d84cb08a61e6c348c7eb07610596258871912c20a9425786d105ba0b6c4a984cf0fba1d6442790771f16023c0b289468a030ad4282850110c21d9c67b918301f91a1643091a28b4b170c91840558b8601522bcc2d705ba19842539133107502e634a82bb017232e2210c4210f3e4cea2abc4a70aad15b622282d705ba16942018579095215b22fac2af1969173e3f9876f065515e623384690b4a100c2bc844509960ec43f9876f264e25322bcc9b1095215e22d2c46908ce11143f585a508e60ec425489b08b4b11a423384cf0fd611141d889b10af21f9c3b1858fa4da254a2c2c2c904e115e622282d705ba15b604b83ea8aaf0b5c16e82db0da2198473687f687630b7416c80b308450b9616d82e5099e0b74368879b0956126c221807b05b213e424484d51ea21dac39d83b10c0a26b488889c685cb1d9c7a84227844e0b920b9ceb902e63f12128c251027515560f6869a8a8b0b6c16e879a884311d4239868f084114ae25b878b011e423a292c5d300a500e622a8de90072216423b87cb04f9148e316909523a5147e12082471761147625a86f48a33466407944ef8f4e1f2c3d0905d056e130c25084ef0a4914462e18696890715142d98052801f003c2e743ff801e17d2191c00f09050bce00783fe80b7003c02d4271801e0c8a008c00f0021088e00782228473003c9884231801e208a0ffc00f03fd07f600781fc83e7003c0f941e7801e079a0e0c00f04e10626007818882af003c0ab414b801e052a096c00f0259049e0078126824b003c092411d801e2062053c00f014d014e00780528047003c01141198c0a1b3a08bc52f0df90456160906e81971174881400f801e078406581191155044e73f81131f8205bc759411382fa05c474440cb801e1a84364400f8196144400785230a32147c08989d912be045408b82990382075445e85a10daa1c5c08e82388383144400785230a32147c08989d912be241415982d30f4241947a88107111d044e065800f12be130414c84a302262414159910503820ed42c289a08227003c28c8511022a044c0ea852b11790706251829909824d6436e82d3220a440c3d1808f13420ee4222875b130a4b0c93689b6823b0b1412389328197032c00788bd04ba257a065c00f13d2257c0ea80cb13de0bcc2c740cb823a003c4af81d5120a0acc0ed89e90a3a032c156411d801e075448289e912be223c00bd18f21cd003e007811d002e21dc28e810712b2128c82b88070eb6214414e89110552070200bc00f002e075436d88aa814317142aa4017801e147c28c861511e601ec94285fd119e076c2b688aa801f028400b800f0aae0ad42d289e104620a6c48182d320ce15e22d2c7ad0aaf2264446829b094216942ac40a1802e0474084851f0a32144438b80a10c2a07542d086d50233098446040a19ade3d7c34980a0802f047400b8557020e04622abc51d05520a4c26083bd0aae128c8828253056623c22abc1d504a609744544119823a147400b82a904a6247200bc017020e0464118c1d504ba22e208cc11d0a3e146430a8847020e1c9a00bc11d0a3a0a4c00b84c1077a0464251910482330acc48481d504ba231200bc11d0a3a0a4c250801702320acc11881b50aae2162118c8c903aa097445241198942156200bc2cf01d21b6428c85110a4604641188253002d169615a86b11132074426083bd26be21b22acc55905a515e67a8888c8aab0ef4250906a8a1f440c07193588a0f0a5c82d41c192da045c0899231100216ec2aa88ce823b07042bc811c8383047414c905b023b4b3c28c851112e6259c2fc811d0e3e07040ed88ab0b42475a0e0c96d0a3e144446785ed0d0904764b984cd0bf2259c967850705260aa41558911119e04740ea88f31eba06344328867239e1e3c3e58925038221dc3af81070b4904764b385190a22044c45585a10b1204747d445078dae141a0e0c07b031a0702283c9730bf2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12940838879090e23d42b2805512c1121e15f848680ab035c1a98975065a25bc25e8947094a015225ec0d706a625d425e894d0a8625840b28941065a25bc4b4823308be1f041c344bd81ae05944a082d705ba025c22b84a907d61f9c3b18ce3065a25ba252c0d706a625d40b28941094a251c2a183bb12c1129606b8165076625021a9c0d702ca250416e82db0da612944a38353077e25840838879095a13443ee8759109e37bc46890a312de0a942ae435381ae12944a386d302ca250416b82dd05b20b6c0838879095a13443cd87dd0f821d646f788d103b622b402f835308be25a2252c6d301ae05944a084d305ba0b6c2528961199e1c6c4b4896f099a041c43c84af0042117c3cd88610ece12f4280d1d3073e48d225ec0d711ea05944b08ccf12d2250432190090b1a075c45644a581ae05944a0810710f2134416c82db077612f2239c36b00a5110e90783a6846721443ad9077046639ea1c3c2d705b2161c1dd835085c3134c33f40d784c2035c4fe82e1020e0cb444a873d13ed035e06b82e1888a05944c5810709ee22541c384910cc9035e06b81651316041c44a838708e6134c22182e113c9123633c87bc870f27441c3866a88e7134436982dd05b612bc3ee85010eb249b2170c3bb05c1110e4d289f70e36333a172c0e326a90b8626682d905b6123206bc4730b1e041c06b41d3a1ae10f206bc0d709aa1c648ef86d503a60b94196849108861b6c17084570af21992170c8fd05c22212221c16512f621f447c840924d9074e0b281d3020e110c252897b089225fa221c2e501ae0cb434b84430db9129622b845113610b861d9848683a7035c26a871905ca164a06bc47301ae074c17089f10e36041c24888a113fa1ac44eb42e183a6035c239837102ca0adc2a289870a0a279425289cd05c24ab412a891e85c31ba4170868320d91416282854581ae0b940e9871b1006041c34286a08a0b11cc06b81d31006094c48f450185360b6c16e86d30fb6216437182b710ce1bec3cd87670a0a13fc65a8253269214048a9866c894b113c2b641d3820e11cc0b282d705ba0b6416d81d3130e27c444889eb0da60adc26684ab07661b243ee87bf01ba03641a941d3820e05940e9899111420ad41d9848703b2243a0e9c4cd094a1e843ac84ad0da60b7416d879b0ece074c0a4889a83a748d40a48def00f623ac0e9890a894b1b4c25682dd05b619bc36982dd05b6226c25584cd0fb90e1e228845f13a1035e08383870da60adc2a284a5110a134416e82db095a1f74364875901ae13b2252c1650d66134425246b388ae21f2252c299094a1b4c16e82db0fba18fe3ac926a8a8b11cc35983870c7e221426886d305ba0b6c25687dd0eb237bc0ef88da870f271c31f816508ae2642172c54505ca0e1c4eb84450cd6041c45046d585660ad4439438782ca151423684d509ee1c848ef84450e8e19ac258872109ee135436c837102ca0b5c16c86d501d2211c1c386071fa60fc47fb849906de002c778884d06f640121c3c307070d1d1e480841703be237a390c473088a15144e681070cd6224236ec9d50cd6226a2a2c4630a8919be26887dc85cb111417286dd08c6041c44a866f11111b761728445020e1a5a359c63f13710b961728545888a098433242e588c60b92239c6dd01ee0dc42398545088a059431f866b12f6118c4bf45458dba03dc1b88473077e13dc26785448cd7132c1d890fb264d151636e8299095a0ad416e82db1bfe1c8202ac2d705b60152243c07b0a8911ce24384730c3a0594359832d0e8e19ac369899113fa0efc2c382d705b236ec6cb83211bd51d1e268869a84f70a0c13d82708db7270c22b86da8d230a6497a466b895a0a6415a82dd05b61f74364875901aa03c2239c48705ba0b6c4d48473099e0cb44d686d30fb6219c8d1447385320ad423984a9132a0b4c3d0906520ba0ad407e80ad0d224c9c88684d322ee19ac356892a890f0594243873d895e1b4414d82b505ba0b6c26787218fb61e9c169448785ae0b6c43e8881077e01520b2c48702ca1b7608386d48db718fc4e146d584c22252350c25310e91a5e31f88848d27031435692d68cdf0adc2b646658c7e26fa04dc665013518fe16b82dd0952025c31f926c8adb0b7416c84c90d1e4a34822452b85ea14ac32d8c652221121e0b28415820e21e20b2c487082a05942b6832d12e9121e0b2856d065a121a2a2c2d905b6133c1d480fe890f1a6c20ac165090e1c6c34989612346219c3b684d10da621842a285f923fa02b44b48415128e12d42b6910d2402249c4a984d30952253417a929722ee19d433786e90d5e4134029469386fe0594243871b0b1f09844f244878b1e12a42b68165096a13e42698415090e26644a386b11349121e2b681650586105425a84f909a61a4c3b688670ca615b40b2894d256e121c4dc46938d261a422c7c56d02ca12d427c84d3082a134416186d305ba0b6c23d876f0d22163c349ccb50ca626c22c7c6d305ba0b6c268847b0ede1f743ac82c3096a13e42698cb50b1d1a4665a8998882b15b40b284150d0b12d427c84d305c910560b2871b09a21b4c16e82db095a10543cd868513c9123624692b6897b468c246c5f90fa5105626886d305ba0b6c256879b10c2098435042e585ca254c13089d085cb134416186d3016612b43644165882a) (ReplayFast.packedGroup 6 0x1b44372914f0dc616fc2e4865d0eaa1574003860300f21e721f3c4c1072e4bb41f38529100a41747ae8c4b03b61cd61318ab287cf0e5c97681df0982137c3938529100e21443e1845d1892169462143978fa62d8c1cb84c10946307c22e84e30f0a20144038ba720ba1d6c1f38f5d18450f9e30e8735217e2c3c40181dd182d0e5e3e98b63183a17f460f845d26860f9c4038ba70eb61f1458781dd105a0e5c60b47c58fa630742518b6307c2308c60f83e7174e1b5c3e282cf09b603a4062922b0d5a07b40c985730d651f163e28c1e8feb1d7c5a947ef83b62aca3f3c2a90cee1bba3e1ccad0f861b023e9c49f098214a4403875b0ebe1f4c9788be70496076c55747d38ebe1f4c3f347eb8b8e18aa3f3c49f098214a4403875b0fbf37bc3edc24f160d1f4e3af87c5849e098c0ed8a968f8710d480747c18bc23d723dfcc79036a31fa332caf316c61304332446588ca45da3ddcdbf20411eb626c886302c51eae2978276844f158c113479f86163ae23cec4c120051e6622a8c668dd7185c66b91e68d8f1bac2ea86c687271b641c9478388ba1154568477f89b248aa3bec36306be1504896477b85c62a4a0b6c0d302f605b47dc476d8942127c5be4343869e0d0c747476188ba312a040c08104f916b62d690568d270a9c83f4683879e1c9c3928679255a12e426c85d50bca101c20582f30d0610ec1ea86928e9f3a1c989474b8aea15a41b1409d813a4a7a34bc67b0d2d1d261e7843b00b245da3a3c22f05a11ae65bf874726260b1c06286b88e8f2dec1248b548e7b025c635473589b60b3c38a870f108e497c30382f28e6712ec111472d83e60ffa27ed29709fa4a82121cba704862f72390c4a30dff0a641ac46dd898a4ba228fc6dd0a3e1b245f346dd8a3e1b7237dc0c7017e008a36ec26104a62e8a36dcb5b0be62e5a36ac24716b51b2612d8b9c8d7b2abc1278a968a3f093c28f46b383da08f2358c5e70bae014a055c0ab0045190e35786a71b0505ce32181728d43081c2d4469b8076490a04cd1e903921e0c7e54039813200e20a3d209028d1a5e17d92b2815702ac0334693862a014a18bc31706bd1a1622a8c828cff32146408c908a330a6428c466f98721e545f0450d8a1a3e6a336c23b050e064a335c5570ad9199625084e7215e2032321c17f1d1518ee0d381ab0521164e2e185c51645163e1308253178d160695b8a60821b079c6564005800a0432003c005000d15e600287348adb00143fd455d800a1fe22abc0050e651516002872c8a0b297c7a88b8889ff025c9a640a185460282277cb35081a31ba227c46f263508ee897823a886316243174415899e17f403d8f5120e211821f4c2a7025607b42c043c3856e41646e243b1856e0a5c82c8f5c86b30acc8824355876a18149874353877a17e49874351877a4d7a16dc75b10a20b6a16ec2b526023d4216dc005054a12bc83b80f31f1601fc017874a85b307b466f42d789de0522137c59d1aa5035e17c91f480ab12dc17e908e800b0014227845d01ae25a400284450786015422783b10d26091c49b40d7889e1054002c00512d2113c260826e800b001422784a305ba0b6c1a9914f0da209844b7400584c2113c26083c300aa113c25182dd05b20b6c8a783e9000a258438a8cad094a377a002c44f09460b7416d914f04d21394403875b01e620143f482d906a2250400280d71c320d546ef400586a225041e182d7000a13fc16c83591b8236441ad8dc7198e36ec35e85891e8e37643808dd086b30d444a0861d07860b5c1ac8d9d0642379470186230d7a382c3808e1286b3113c16b82dd05b20d541ac8da30d7a4b7c6d7843112a50fa61f483c305ae0b647078e451baa36b438a835512c20d444a043e9889e128c16b82dd0cb60d4c272880708060fa4130894d0cf233ec489447b818a1b021e1c47b0d3625d2137c299089e128c16e82db229e09bc88143538982113a1a8c44f05ae0b642c383c306a60d4223dc44f0986128c16e82db0da6453c23d845d12d111ee22784c309460b7416d86d3229e11ec3b184e981c6414a25ec4b9014e1bb223dc44f09460b7416d86d3098611ea252c3250d81015602a8108890f0b24352871287ab0f548ad41c18db21c4437f8275038212642d990b884f3181c13c444f80aa256c130844e88a332b431d90f8889f01544ee418989b6062202dc70100b5108617a8c650711105622689d08763115422e89be86f318241bc438789b20b3c0c4c18902090d4e27487c310110596656843508723ff206bc2d705ba0b6c6da914e80ab035c20a805501ae254c265835312ea05944a0845107621fbc3f987c50ede32d415f88f50aca25a41c3896086a70d4c06b896886a7035c2438353082a0b6406b81651282113c210448780aa035c4a9435380aa035c0b2894112a6113c36982dd05b20b6c264868f2355015606b805512d2118c4a6835312de129c22282dd05ae19841f487e70ec6338a1a9c35300aa035c231894d02ca250422282d705ba121c254809707d61f9c3b181dd11a2428c3d78961077e251a243c4f700a90d4e06b841501ae133c02a8463129a25a4222855712de05944a084d3090e23d41a989610aca428c4ba88d10da60b7416d84a921de07721a9c4cf05b20b6c1c387bf20ca1f3c88683a7124e17dc2fc922b12e9015606b835312ea)) (q (ReplayFast.packedGroup 6 0x469a1b9c4030eb6113424f83c9012e03bc901837307d516fe33c8554883737bc57b426f8b7e001c13791f71872311c1fb844d0782201c3d88851176a169462680071872113426f8725100611ac807426f8b7e001c137849f0986113427288070eb620143e7905d1bde1f0420d81d1162d1f0624f84c3089a139440388050f9e41743e0841b8782106a3e0c4c30f822daa137c4c3093e30cc1e083e104de2d9c0e88b1288371b4c1b485f9083642423fdcc95081a2cca3cac7950d1e2f9a3e0c49f076a1f02395c45d192d16fe0ec85be8bbf0b0c39545bf8ff6127c00391f725ba1394402880720ba1d6c2018e21101220342df8bb51872177c9568c2f0792025c93580ef07d609a41b9914e901b37bc24f8e21101a49148228af3168e09942ef92ad24d62d92406cf5d16cd202624f800723ee4b74272880520ba2db47ae8c4a8ff7001c0ef849f0ff620244069339100e1d6c2df480d9936103459c480988ba127c26184e5100a201c82e875b1bde2c4c9228af28ff713bc1fb88070eb64bc2277c4ef192d1fe615f872a8fef17e48fe437d848e2fd200cc4a3098a0ad41be84e5003247b23f5d0b320ad1f6e7108ba6800f001c889875f02721d7c60f824f17b91f4e7108a2c8f3338845df44e98b8e1e620bac5c71889001e003911309d216743af826116161304294829902e9001e003859d898216742944007a226001c3af87d309d21f6a3e9c1d116311f161e387dc82eb05d440847c3900e191a3cec4c3056e032a3ccc297210a09b40d24785856e4a2a3b6c2c522891d5e0ea8a0a89d30744003437d89d21d6406e837c8eab37bc58e926d16611a0609d825784ae1a02390ce211bde2c0237cce211bde2c12377c40d054a1ea459e40a18bfa02822f0c4c30bc21be20d2cdef00e2069236dd0b303b900162e080048d9300140de46c788ba115459646b9972e203457c469b853a2d2a33dc52f067609da02bc57300ad04d633d809f02691a462e185c7143d1a0e6f78af08ccb0b8c5a785a51695191e26085288033035400c4397876e0e5a308c24f0d910d5624f8354884312dc2104529893e14a22ffc4330d81082e105869a86a313041a84155858a0552145c54b051504e613081388bb30acc15a8a2687db0acc15b82b514510ac615883ec89d73d44207d0650f421a42172c07b23dd003e38a8279001d001e00391128487128c065400f855217cc093847f0dde17640ab82f322b5001e0038243001e103c14c84a30c2213040658b7b18f631f43028f5d21c60b94430440f8486003c27582b30562103a275c4a309820a64065847b0273091c5f940078486003c00384eb0bfe04e4308c2b3056e2dfa09cc2530b9204e41308b7b177e0ec49848b248273128c308860502711846301879921c517261308c7c89d70984275400f801e001c2e492ed076a2d8c51e8c1f057e01ec22e91ee8b93001c2e4800f25da0ed45b18c21183e1304152845d09ca2014403905d0f1a1d6c4288f5d01e21ee473d86e51846024c048865f0cba11ec0ef8bdd161e0ae40c680690b8200140ddc1bd073e06ea007c00f0486308c5b182c10c0a128c60f860388ba438a2f9c2a9024e1bc2121c3b5000d003e8898007059e17cc13c8715001e218c2ec87e7076a090c60f45ff8e2a218c1678279001e17643f3851e8be7001c2e4c3bd076a30722dfcdef163916a62e1927e80d71ee4918806f00d616fc2e4866a8ac34404873455d832a065c1b74007800e444a20bcc7b082e2d02271c2190b763e22124c0970b2d039e1d38247161502266f78e2115fd001e044800701ce092409c84c109c6157427384a1164e0ec463f455d900a204482e873f1eba0e9c59444e38982128c273880520ba3d7412e81db159d09260738089000e09245be876d0982139c408873f0be6103e23d8b548493103c00340e7800e022412480e7093e1304294880710221d6c39f875f1bde2bec2f98af08493127c26085290ebe204439f880710a2039c36d824916ba16940ef8b58874f0acc94540898112001c1d3840f0982128c2738253100a2d2482e86b8881f0a64251835989820d621d3c089000e0e9c24f840f098214a4403875b1bde098457c440f893e0d5420b83e784c22d0a1d3c089000e077c24f84c10a52201c3ad84df0e4a039c9368e2104c22e0c4018b4c8727130437f4089811213040038721027309845bd4089893e1304294875f100e1d6c0038089027237bc57c824915e102263af80070272147c0ef849f098214a440287cf0ebe20243ab88070f8e1d6c26f808904c249b45c14139800e039e260849f0dfd02261e780e909720e4c2ff819f10360da416786d709b64ab433c86830b7616cc2f286c7088a45a4179819505ce43e436083d50b52103c2fb8561015a022404783a701ce034c0b6832f02710e5e2fe87ea80f3076c5584007872e4bb4260800716c625146108c1f0386139c22e8ba7100a201c405935120ba1e343ad8851106a196c32f865d1eba1ee483b92311846023c04980910b7611ec5ee82b907ce2c3c0c680690b8200140dd81bd00f2180c33543e783be446c60e86471549001e2608397000e2dbc15286650f52077c5b54007872e104c1f3800708ba31243088b18800f0da426092ed09c6201440387cf0eb6214497892071bde49ac07980f116362334037806b0122) (ReplayFast.packedGroup 6 0xa543ce40e78946001c00e80ef01cd057e2df8c6681df03bc40685c881df098463740e78946039a065c0cb0eb1039e00e80e70112201482e8c23183e49140ec8b6281cf001c00e8c1881971fa4840401b908e181c8e88cad059e03a436c86510cae1ca4148801b0339022625f840480d709740ea8a14803b01ac00e8089000e03bc25f83f7100e1d6c408873f019613b4047829911c649b424f8e211bde039c12e82611bde075453940e78d062bbc2df8af4819713b4047926d1bde0a6424f82b30196039c39085bf165903be2ce826116690226035801d000e0224077849f089a12fc27288070eb637bc0af826104dd0d56056842884df2d040ec86ee82bf127c22684bf09ca201c42882610d7103be14c849f097e0acc0658355082d02262608529100e1d6c04483731bde0a6459b87a903b21fea044c299093e0acc06584ee803b001c00e806b0112057c137825d222603bc1ba414985560522077c49f089a12fc272880708061d6c40280ef03a2127c27288070eb613b404788110e7e0a64471839304c22d6a1c9c2cf01d20aac0f68133235e08641f5867915010dd6003806b02be113425f837504ba09bc1c9825d04c20f040e7877a8727127c27288070eb638840ed8a7686eb001c00e806b0112077c0af826f093e113425f84e510221cfc40384030eb620148898375053203bc27688e3011e07441558b8116b219e40f6813304310dd624f844d097e1394403875b03a21a6a137c3b5093e12fc37f415f876a127c1c98818829307b48d783ea811307440ef806b09be1c9c00e80070112113424f84bf09ca201c4289113195a211c2b780e90eb60ed485a8cd70d6e065c34586ff029104ae15390268113077c0e884c10a52201c40888510e7e076c137825d21ce2b6a00dc01b0d8101ae0af801d000e0224889812b093e12fc22684e5100e1d6c6f7806b093e12fc22684e5100e100c3ad880501de2c4497887df10061c54956867905521b640f690270b6a17bc2a4821280d7127c25f844d09ca201c3ad8def093e12fc22684e5100e21443ad88050fd21f3c4668b1b0da248c483b87b90b060dd4048914f07964a3c0358443085101ae188830f00d504ae2ce8b128113057c24f8007025612fc22684e5100e1d6c044415f82be0f8216ac1a705a90f860ed83e10496093c55743e197ce098c54b4269a546335a0ffcbb104c6076c546415f803a1b6426f826903da057c242810882bf09a400e800707c2127c22684bf09ca201c201875b100a07b4153801d05921b6420d815f01d2409c09991af032a07fc1f580ef1856098c55343eb83da0b241f541ff83da19e42b0821882bf007420d849f089a12fc272880708061d6c40282a70592001c07785a90cf24ab42f285d503fe07d4029919321d246d40af91588b5328fc3fc8b648837077c24f844d097e13944038851100a07b415386d90836409c09981950b52100c3ad80ef0b4a30b22d4c1ed0ac208422d2c8510eb644f220dc49f083616945b587f91489158604f856082671b641539027032a04cc2b0c1fd0d81106e5b787f914910f860f682a70592077c61983e1186e30d488980e9235e098c55483eb9c0e049c355815b21d10f861e085a510b21f2c9a18c3484df2e1c2d28b8a84d3095c0ed813a82931a6c1e0866481df0f2493580ef012e09a2095c647093e201c3ad8e21175500760a4826f000e0074095849f097e113427288070eb6137c37c875507c24ab440186410e490f86137849f097e113427288070eb605246f78851168a16a459f835503b22bf21aac4bf089a1584272412b967213046f7875b100e127c272845d1931007624f801d025612fc2268299220607445af412b848e2fea00ec49f06aa0f8425f844d09ca201440390650eb64c9c09583eb0dae07b426f829924d6106c242801d1709106e0e88a2887d7127c25f844d09ca04ac40382a703a207b467a8b9a82570acc12e84e5100e1d6c0f682a70532414c065808f042204ac57643e184c232621aac3e106aa127c25f844d09ca201c3ad83eb09be073c12e863687d70a745a843e1893e2f24710875b0f850d5624f82b306aa12fc226863086ab094c5e4414984de0fac0a4826f000e0d541f087a70f96130c29443e1856e4a2c1238b0886ab1f04137800706aa106c22e8b8908ba097407183e109da1a243a7441b893e184c6658689100e1d6c20d81551bde097453743e182aa2b621b9caf7081a2e2a0a4c7c104de001c0a4868507c2127c22686130d3a0dcc12e81d103b629e21b9c49f089a184c347869d1996201c1b9880520ba097427881db153d0dce984837317ed0f860ef849f102a0f041f081d1048e2d5a40ac24717f11a160a487c104de001c0ef849f0d0a11346658807100a4174309868f102a13c422686d709be1c94401846b1c2e0f941b98b82902b127c2268ccb100e184c34784df0e4a200c1b98c888d0b077c24f882108ba1a1412e881d039e2e22342c1ed0986097440a88670f96354c3428ad70cf2381a410cccb100a417440a881984ba206440ec1d1150520660e782611711205627882611925052613781df000e0fac0a4480d889a202666588110e7e0adc96641499012052424f835319292026261849f0f4e1f2c6658d53222d1f0613780070b1e0fae14c84c3093e113497f426987d609a491447b18d3a))) (q (q (ReplayFast.packedGroup 6 0x23c122911b1511106e2518630882f1aac352812d066d101615f903287ff180428490a487d705dc787433d85ea0cf48884395856a0d0e2579346867b0dac1c5929d08410b6e2dd90ea81ff133c07e80ff00ea012c16d4337871643ac17d847283d70b540f542df8396496a16ac2d506860c8a16ac33d06920d2c74942259d4a4b8c19b8e9883d74cdc75141e99cae0e6c73c41a5834a038c0728e68834b3d6406f8eae81a3488c16a86a080b7021c8a1401ba44a076c02d400f8e2a03441548847001e182400d41a385861a3c178418f8042310208ec5dd0e2a09e42de84bd04ea182438685690c8903be25c80ee82370a840d24115a3660e2c08e870e81df17741d6405ba44a078402d40c58582477202dc0ef187603bc58a811500b6075454e405b821203bc112805b18821d7c61885f9187a1c94062868f08a6200c4259252822b03bc084822500b60a846208b69031a0b042fd83d1183612ec14085bb0c2e13340c78be302361e1c41891c5034601b403482df022a37147e3862903d607a443283950a5e1e3c3fe86c8831f1d7c062cc31187a1c94229880308d640b202dc225018a063c02d92a882c305848b081cc87b348847bf81f280b7016c91240c581de04241128b6907a2306c95484bb059e137415480e90dae03121bcd2ad0c16174c1bc805321f215cc874422581de4b245d641558eb2077202dc4bb02aa0de402d9316831f03bc1aa8c1a8237133430286d320ba1e34112879681df063c08d80ee858f1c944014157a1ba0db40c484bb0cf2027c17e908a82372ff4084815707d6046c14c82c704c2416c65142c7858e03a426e8bcb055207b47c0919b037e178c133c1c7002106fe25d93170e6619dc3078010823704240ab83eb09760f6416380e905321b5c0df82b325161e8c3ad90b104ce49b415481ed050216ec1ff867902350ffe82d8c8684cf0f64129826687b3042426e815707d612ec16380e90dae2f2c15480c583da3e04898849907861b0406280bb07b24ab430585d306f2014c87c85730469029e1b581b5014d0fae1308c7485030aa4140405b85520b3433b805a87ab13742e985e306f2004465681f30dd207d21e1d0b5090d0eb61c5838d05fa0db40114397872e174c2f1872d05e619c41ea439789764c5c81787330cee183c1ff41e7811e43020cdc5e30445016e338805b03e643a40cd815d024d016e25d805b0336079a1bcc5d30bc6079a133c29720b62f320dfc29720b62e4a0c8c9db072d055e0ab818f84c232720abc4e901df098459d400f8e2a0de400740d184f21c5407780d10d56055a0a2c29b0785050e2c48431073e18a2080c6e922a903d6256851881071d8c07a40338bfa0edc1b485c309561b4426782bf08c20eb43e887d504ce063c0c887c710a21e6c3b78793070245a43738101037e00cc29b864b0106050c0a2866a84d709ac3cb4057859243a48da80570e250aae92a82ab0b4104461e484470135043e08781110f2d0f8626391e2868b41143f0834487831c4438790b50ade335c35b842b241109c61548270876b134436987c51ac90dde15283768727079c669437d8da60f24737904486e707846dc4355895a171c0388def0f920e021a2c4471a710aae15585e50a7e1bd2191cfd720120d1475242d781a63aa40be9012836b0d942b5835e827302b4170401b995a006c35b4093812600740da8139049e307a0dac01d01262f741308bf282bf128493f41498f960222077c71504f217cc073c5090369024e028801d000e024c88980ef01ce0fdc403875b0292414c936808f04c2057a0a4c8070eb6128c16b86d90552409c0f68149161e0a840ee80f1182e023c95686790b6a48742f74149983e03a416481490623098c55242d78e2a09e44238cad0c12055e35281e702ae1f9a15ec4c119f506d630483228127128c003801d00a2039c044911301de024c1b9880710a204cc0da8261100e2144592880118ed06d660e81b5161d024e00e837301de014488984a3000e0074073808910221cfc40388050fd204cc0498261164a0e9c0ec8b7a8127014409988511cf648c4298875b0f7241dc0488093089a12fc00e8945183e19745878069039f17040e784510d821a241aa41cf861e0c44335413383da04cc15385a481df128c003801d01ce0224403875b1c422e9c130879881cf31bc1308c1880a300740288c2306fa00740738051000e31cc0778c2309460fdc14c88070eb603c4710808f0e7a16fc5e040ef9846113425f8c7f0a5a201c40888510e7e1efc873825d16522dfc0e78ace816f113426182bd0d3a02dc23a8cb080a30b5c02880e7003a001c26f872506ea03bc40184a301122014403905d0eb60e4c34790908727307c9368c6681df128c04480ef21661f6a1bacc1d04c231da16bc0e7003a001c6368c1909460d4a14ac4b90cf24ac20ced19d03b901462518007003a039c028819d0112201482e8cdb100e11341b9829517ba0b5c5f843739842098463d429590a21d6c074829509e206d416b87db16c62c3c0f683e5054e00ec2d24295901230720cecc6d033a31c2137c0b30fed067616b8c1880a3128c073801d033a177c0448a5714b62014403905d0eb6214466d87d3100228dc50d82a700a1067600e800714aa006460c40b799b602dc3d840ef81de1134309868f04a62efa077cbbd18de) (ReplayFast.packedGroup 6 0x4cc5b886170e5d00765b6845d0946137c00e8b71058e07d42618af316ca1b6c272401d89762db422e8b6b09be0b3c26e801d15e601b424681db16ca11ac53d82ab0292025c2c48f56803b2dac5b684a3054200745b39339100e1d6c0ee80f116ca023c33c824f0aaa2d4a00ec4a302ae0fbc5b2400f803a2d8a006c089003e001426f8b47001e2dbc26084a116da1174049808109ca2d9440380550ebe206c0064089803e00145a3805101422d9c2518b710986137c0448807080603445b782a90bba198c0fa865b24ce2d92068c4a316ce022440384df010201545b240a189462dc45b6845d0fe21fd200fc01f000a02840ff8baf01a22bfc5d8845d077a128c9a18359100e16ec3ad932f03420a12050c005003e03440ef80a081a300745d340a1803e001457f818d01a2130426e82cf0db203a408a8bb30d0e1b442508bb108ba0ab40408ba90142139423d90dd100a2e748d282488143137c5d580a107ed034600f8005176a2ec416086050946180a05bc0df01b23d3a034ce7501aa39aa00fc01f000a01a2036c4df000e077c03640a180aa201a034c09309be01a415381df00da065c39387bd0cf201a40ef84df054e024c03681970e4e052426f82cf054e065c39380d1012501b60f38727048501a604984dd059e137c12c8069078601b40dd80a105520de2050d2b5096e1c9c42383ff075901b626e83c30ebe07b416786d901d2028415484bb0492057c3604069812602dc007920709461d7c96e84c109ca201440387e90eb621441b9926b01e603c44a58b11184a30b40368069012239ec918865d0cbe073a12cc09309be09f412c82690e4e4ab40ab85bb25ba10c41ac8be488634b741ac824f18850d661de85fd105909a626e82cf0db203a44238cad06b209a212cd2e50946130427288070eb6096458381dd17bd096612c824f1631096626084e5100e1d6c0ee824f18550286251920701423114616825920ad028621884c101420204588427d9036024c00784df04fa003496e8195100e01541c3cc4901df093c5f44055896e1d6c42890771cf603bc918400d896e137416786d901d2437402a836d06d617fc1c3800d0012027c17e83ad26ca176c339848305e64954304857a84fb110c61692070982096413e4443898202040f08bdf04962a9a065c0cb24d510c62238c2887df1fac0ee4197859e03a44238cad19ae15bc0cb823a86e730ac6718c4884f31e54337401f800a007c04984c10946137c0fa92e509ca2014403905d0eb6100c7ae8c4b185e077458e87bd0bd2196c1c582e707dd007e002801e84931254941401f8126128c00f82c10c0a180c8718c49088a116c972852b1821007e04984c1094631346258761054a02042728c2f100e202c3ad8851106a1ee483b86e50dc6023c2dd865b071e0bd460a83b9003e311c0ef8b1d03420dcc069401f8bfa0d4484487ef16390016002801f04c22d3208ac71502290916225868f0bc1007e14c84a3003e091208ac847195a15bc16782790a66177408a4245800a091415984c108c22f1a122c245000a11ec28f4245800a10c45eb400584c200120fac2a90489057e05d92468267211c656856f216a180419b40b7882e32b487c86090c660cdc33981f4800b024c0028249016e057c5c48b9507ee201c3ad905324da091c0478b8316b604cc2df8b9682670d440998af882bf02dc26f800f171213045cb844d0a5a201c040875b10a22e0c829853b02be12dc077c08f0cb616ec1c69195089d02de251844309462e645c483f7089a02dc403861316b609743ad88510d1207b4544926d1ef246345c180bb096e03bc1d68b970b76057a221cb9906a62e52124c0050ebe1b520cac4a30b9900160ca800482af137416786d901d2055a121ccad108e15bc26e82cf0db203a41ac86a30d621bac0ed850b032e1b043498439086a1df48cb838a832b0a640ca401f8566007a0cac4c10566090a002c0050329079e3de867902920b3c06841498bd21b0402d838a81a317a43de80e901a1001604980050532003c0a482b309461564251911725c2324a0a4c0050532003c26e86d901d2092425182b30ab212ec6448679255a0f3c2cb838503cd00160498005054e052416786d901d2137c3938847195a15bc336884709ba0b3c36c80e90ebe0d641598597012e091c5fb4359a1ba0dac3754249856609220a4c1df000b024c159800509820524642841a829305241ac41bb817643420a4c4a3088a4cd41fc83a70a561e9c0a48c96800b110c3af84c10532128c15983590d8e06341d38597220a1e843c681bb08aa0e9c3d1875b260e01a403687a1031a0a641598c8d17ee1b4483a83e301221e5c298864d0009110e02a844509820d66159841a80ab137436c80e921ba0db41c3809f00a906560ca8358858f12ec2f48280832b10c422182b309be0b1c0ca444381260acc2ee92ad0492323a1acc0930862110c1598ca703be11441ac8c9909821186226841a86b30a6425184fd18c60ee41ac445185660652223c4c10101065614c84a305a6165c3d380970f96415c6454067832a019a218c2990861110e14c809308862d0c218c2b30861110e1d387a70f960acc2cb84a3012e0fdc1d88c99194e323c26084fd263e440a218c4a30986143a122c67910064a04392413390a214ec32d815f0b761d6c099905316b6)) (q (ReplayFast.packedGroup 6 0xe45198253149506560068cfb16d900e601c81d9032902ee37d843e8073001c01c40af84c22f3a01cc195007207541284039832a00e45d781a1007202bc5158baf032a00e404981d115fe0ef45d89343100e1d6c0ee8ba9017618420d0cbb306a2074457f40af81ee444a03bc0af00ee03ea0cac039001904762519057034100e6129809304b600e4251829d0eb6201c0ca92e5023a415c62141c183aa2ac201cc1bf0382094c01c80931856138461a84fd1822116c1dc82e2838306fc250845d0bd647620dfc253057a3122050c2a50da202cc1e4809724d64d343ac90650fd20f840508e2c82bb0574625869517d506ee7a88b5a8373129465640bb8d820f5495a80bb02bd012e270804a83671c9c42341a19852421c5d740c381862eba0cdcb710b5a311a0cbc07b16e10626380843e82eb0aec15a8be682cb0e8c03b80750fba15e420e864f0799058637b827882bf12dc1d6415d88261e520abc4cf0625022615c808882a712a49334149888a0b52099c03b0c75040615a810081cf144c073411583f20032085c1c10e1504162e5817482030b0c15f8b7081af1d643ad80d7264903e65b880cf1829035e832905d0a01035606a825505ba2c1206ac2dd1685033e15f807b07721b72061cd9b176903060388ef6817b17e431540b78bf2148a05acb330b262cda050c0f90742108a04ec79f02f20c2c7d5407f841a082203ec15d0d65001e003911280d3419c3da404f87a60272025c1d90019010619a8ff8804b11fc39b4023859606640c44011816e01a2003c1f9001a07640498011000e104c0fc800d059603a426f8023108e32b436081c70c1e129411d82a9054e009402783f908de02d2012c4df08d6321405a402383f200340ea83710022001c20981f9001a0b2c07b80e90366137c05e810508fa1224245802507ca06641c683891aba012c40190d122220bf48ab83f908de169c011902d1dfa3ac48078fa5204a0104687404b8826137c2358c85198a3ddc79f8efd1d623e94403804b004e018c085875b00fa1d443a6854500e601fc15084a301e1009620981f9001a06cc35a81d1071a0e242a380a1100644442f680250a26086a050c4130d6a137c2358c85014102f60088007082607e400684df017a200c06081d1033207f404f82fd009e11bc84940c1817a0044003841303f2003435a81d1100603dc0d984df009e0fe423780cf082202d2027c0c3009d02f60088007082607e400684df08d6321479f80bd018206640fe900f01ae0c7c1cd8ffc817b00440038413190a137c23580f703f200340d986b50143033c2098c8509be11ac86280b4804b104c26f83f908de3ddc7fe841f2061004604984df000e104c0fc800d03aa1c9c392801109760aa416586c105be009433c92ad0c1612341ec81cd050e4ac2012c6c105be137415482cb004a12140808148804b12ec14381f103de07341b5860f033607ca008c6d90dae1c72003c1f9001a07640498011004a001c0fc800d03a2028426f8727017a3cfc80780b501aa016408a90c881ab403c79f82cb020a46cc1cf81b9205902f626f867f067a0fe2050c1f9001a0744008800709be11ac23782f5096e07e400680a1017a030e02c82f522220e2c864836b0a1217b205ec2cb25720412050c011000e137c235846f009f0bd4888838b06d614342f685090a7a08e2003c4df0e4e07e400682cb01ee03a40d984db000e49f43af80c3017a06640c481d1014203540ea804f0872104406792ef0f060c5417c8173221e0e2a067cf3f1dfa40c47df822100c601342b1875302a5013e26f8727009e4bbc05a40a183f2003400381d109be10cc0ea804f000211c486e84b7075a027c17e836b253a4302027c2f907164a541b04025812600440fc800d09be1c9c01286c1195a0c9402780a1016b3cfc7fe839b201d013e0fc800d09be0044393802508d611bc17a81d10d8232b4192884707161834307850d0c3e08e2012c6c1195a0c94423860d059606cc0038435086e0bcc1b885270d2e06640c4802505fe013c1af92ee809f32b4360843501ee059479f8efd1fce013c031807d0ea242dc9ad91288023024c05a82a909be12ec008872503ea0a04378867f08d6174c79f8133024d004605a82a903f2003416586f30d8207440088679255a182c1ec83d521f2033c0ea87e302c1004605a81f9001a00440a4c1d10d82137425d82a905964c5c81786770ce2049c0df81f3019e43e488a8577039a0a1c0ea929a80231b0415486f309ba0b2c37485e30ba6055c30790f9002215dc06781cd050e05220abc2a90de61ba42f185d30d82137416580e900a607c4897814904ce033a0a4d115042902d615486d703f2003416584df000e0e5c25d872503ea0a0437885d3024e06640c480b5088a4bbc17c81b4816b137c39280b51e7e04ce8078115873e0e6c81685711ff902d6165800724fa137c392875f09b603a4216843308e20e141b081d50ace02d408a872f098604cc158841a8267128c62187f117c904561de8ae9194a097c62340b59fee02d479c40d5879e432a068c8171ce1028626f84450cfe0fe4295872a811306348e340818042312a036c49d00ab1154172403380f600ca00fc3bd0772293200ec0e301ba4d32007c57f0ad900368898005800a007c0068b47001e2dac26f8b6d003a1c9c5b7927b16ca) (ReplayFast.packedGroup 6 0x3d4a028c759000a30fc2698d65189a3124077803d8d5a02ea00ac005187e124400584b1079e134c01b8c13002a0e241c5836b241602e421f823f2372015200ac005187e124400580371826308400a8c4908be19040514015800a31146108c3f020e020c524400b806e304c005801388be3122005c005002a30b41e78c3f020e2924269803718261244000800b007a004c18280b100a202e421f823f010e435c0af8d67070902e60028c3f020e29241798c4d02921c7a028c005187e134c02887488163001461f84d30a36144c1b5833721ba378c1dd85d1188901461798643189a31244098be88027001461f84b1006e304c284850b05f6150461083b31bc64b8c24c801321ad002e0028015185a30fc83680b1012a2ecc624854b006e124400081071492134c60980b91bc63bcc1fa805118421fb4182807100162c6c1b7855d054e16cc0d84051800a00dc6098c3f020e292400a8c2d092241b405880951766312405c8de30ce600041e784d3070a0cdc0288c450e3e161c35490090ad608fa028c00500a230fa05cc005187e0eec6228719189a00840c78b6e8163001400a8c2d187e00dc24881071492304c7a983bb188a014638c8194802b001401b8c13187e134c1ed8457012e041c52480b1002a016c8a1803d07ae01448cb40b1806e304c7a98f07077601ec0988c44809f001461f85f70bf21644626404b8d52487a01bc005009602b461f81071492052c62280370fee313201bc005187e013c23380370096052c0588be9017e031c356877f047e0c5405c8c2102be18040e8833c8173001461f81071492052c0418c448163001461f804f08ce00dc0838a490096052c622821d01623084041c355082a020c58d40b185ea4a8418b90ce8097001461f804f006e134c248814b08ca1c7c3568386806f30b401b819b000a30fc02784670966134c27c814b0e3e001461f804f08ce12cc0838a49017202c45f484d309f2052c36c877f0d5a0b24624804b088247c422c83c709260c5404d8bb3071a0e240f6819322ad02e60028c3f020e02e4524419b800a30fc0838a49185a02b405ccc49099e068407e876704c61d6c55881dd038100de0028c3f1842041c5248c2d0952013c233814b188a00dc20a808383a22dba027c005187e066c61b811d1492132c059804f08d230b41e48c49088a020c05c8be90952025c66981650d1209948e092ab24d5066e08e8a491892066c61b4083800a13dc61f404f800a30fc0878c37029631140df8c2d1892114c027808f01be3a8c96183b71841013e0df8c2d186e020c62481c708ea12b4610845301722fa416481a1186e114c05c8be9016603dc65c825b0d122ecc8da90e9009e35aa0e3cc49034232d43b382630eb62ac498c81c183b62c6a0dfcc370952025c624816503430afc5b782630381020e626811d149202cc0a587f7188900de6108c45076e2c6c90380370be201c46f88381201612043e683df0105052e0028c3f0296043a0cdd2011899052e0a58195829231320c7c81317d2096c131818997660b64558414b800a052c61f84d50e32159462484f90d1a2dbc2338c2d057e30dc254809702cb0bc435f82ec8297001408e8a49187e052c626856516de3d443b3875b000a30fc2588c2d24d6077c903414b823a29240a4c021026307645b7411d800a041c61f41158166166a087c1071491040e20a8a1681f30b340db40d7876e18ba06ad1b30e1d030e2658f5106d20c341d9807b075102be04987bb1b7e1b1481d40938cb61afc6df86cb204501b62e38a3c80ab07ac0a4805506460d047f04055869a4c2a028c50903a5012e26c8188807300145b4818f148500de6228b1b0b8e308200fcb2b0b8a170c590400d8b8a170c58740078c0a01b2002c007001a007c0028019815e2eba002c0370032128c00f80050ebe0ef42fc835306ba2e72002c0370946007c002844d06a62eaa002c037098600140e880390946007c27288110e7e1e145d583bd0bf209145d840398946007c1a98afe806f007c01c8bb5003e00e4002825d03aa2a5200cc01f006e128c00c8a2f06a628aa00cc4a3003e00e400c80c2806f00e45da80191465008e32d8152803f00140ec80370946024c0288445000a113422d829d012a1d6c3c588070cb6012c25b852b00aa0f3c2058407007a008c26084e7003e035c01c905718bd01561298c0a809700dc14e875b100e094c08e4037837e147c1298051006e128c14e845d00961d6c0988c42806f137c02a8036819f417483286d3058648d495791d319ee043c0b240558ebe0422028c4a30cfa0a72025c03900a2117422d92dd02963042006c1d9000b003400282530096130c02a819480db17e45b540558096003403680048097003400282530072003400284c119f6312a006c04b00aa00341298a2280ab012c08a805514560984518405580aa01b6081829c80ab0684025c04b001a131425180d70539012e025803900322dc2025c02100da128408a809300720354025805501f22f2427e80ce80ab03e402a40cf819e2eea02ac2bf007201545e140d580da128408a80f9007216b45e9406d8042045401c819b00da03545ec80f988120a7206ac04b094604540498039038e077c0a580d501f101b600c806c8337128c01c80190335071e01c8bc904a630e2036c2bf007201b461741a1822a)))) (q (q (q (ReplayFast.packedGroup 6 0x169c05d82d10132135417e8383070a43741e980cd00ba02aa061c46905ea058421040bb8bd206bc0d48005020e077c0ed81d10312169c000829105a202ec1c1805508c613dc0da40bb800a074408381af0352077c2f4800105220b4426a82af03b6169c2eb85e7096642f49998231051612641f880af02f62abc8d48aea80b3175c2f381af05120a0c0758497224a444417e80ab00b24ccc28f405980b208f43218f608173170c09440058036077c3938004810f0894971834f06723fc2002c00503ea0a9c0ef81d1010e02e46fe80bb018607b4164868b235e06a466b80d48187076c0f540bb817237f40e881df000a07d415381db01de32b416786c121fa030c8d740b9818e39947678d2303a2077c8b7800503ea076c0cf80bb01723c640d3868b03d502e679783350172009c0fc8109223a470a084c17d220e3d12063c39b000a02ec0848ddd000a1b640fa81df03b632b416786c10ade064c061c22b03d502ee0dc8108810f059c002c1090036077c0e88617000a1c8c7a58157010e02ec1cd80c7200d021e0e881df0036055c30b80050e463d2c1cd9007018e075c06192a5010d031e0e881db03be006c0ab8617000a1c8c7a580c71d82390478281f521b63f240a0816f02ee3ebc0d981ad034e09cc821812b07160dec0e640c7823a04e408a80c7021e0e740a240ef8036062c12e81310272031c20a80ee831704740c781b1034202ec0c581be806700cc523423f955a17f453d423b950e18145744239a2de441a0c4caa314fa2afc00b8a0c800f06240038c468383072413081c08393282c53d80211565070654484eb142905fe10486bc82f70254549411f823e39e40bf8f90823f05ec0bc8e9c8133070404c81c9023d08861308abc84372a9c557927b0025083612e826304962f9a01bc0370fd90826130825d048e2a82100c2b5140d07f615a91a88267080409941ef83fe30d20f3cb65057e28fa0e9c26115cd071e72a83351dd9070604c81c106820ca474e41c19d260cd47e7403392ca2abc6218b6d0066307a0dac3071f2e167a0d9c0050c2e40e20cdd0432072189480e418b8066066a0c4c0070bfa2dc20b0c1b521da0d920aeca0f04be29620abc723000a185c80e414b9e02198442a81498fca054a09ac4b506ad04be0b0815d18710436083803881d312d427c40e39d0e468a06fd0692461034606880e501c6399a05cc04300923cba058c6911436171452d40a386c63e64853409f8316046a01cc0b104c2027c05181ef04b6055c0f681e70036004c01c875f038207840c780b9109e417491d81d5017502e673d88010cb6381c0a54039816209840df809f0146096c0ab81e703de0b6401c409f816209840f380b9031e027c0df81db0296075494280ba813f1b040f780b104c2096c0ab81e70172006c009872724f6071c0d9809f195a1aac0fe818f0036004c0ed814b029217140cd84190332037c3008ebc813f137407486d9026a027c097810d1eb616dc1f94149881a052a05cc1e103cd02c60f381e10312079c0ed81490162074c0ea80b883a7006c0e982b3068501f616286af00f907fe26580b309fd00160028c9e83eb0014962401b800a006a0f8c005107d07be00292a883d7001454e41e7800a48920ebc0051721074e0028ca0839f00141e241cd800a2fba0e3c005184d07060028c30837f001452141b1800a255a0d0c005187d066e0028c1a832b0014606418f800a30ea0c4c0051879055e0028bac8297001458a4149800a2cea09cc005150904c60028a10823b00145554115800a2b8a087c00515c903be0028ac6818f001456f40c3800a2e3205dc00516d102e60028b8e8163001464e40a3800a3102043c005172501e60028c5a80a30b0c268823310c21d9c67b80fd0d1204e201bc4690611005638c88628027004c624826300f1004e0028c3f0016004c61b8c49006e311400a8c4d08c630b458d81071492134440981dd17d21d6482e8dc504c6096c0c48b6e806f001461f810f000a30fc0058013186e118c616805103ba00da028cc490eb241947a8826316de075c558403783be2c6a00ac005187e002c27b8013186e312443180ee8027001461f810f006e304c18680050166004c62284cb001630fc0288c4d0e32159400a8b6f0fe61dbc20240519892002c22285cf0229013e7b3933f1ed900560028445187e10a43448c490d1e1a546268cd317d1004e00580b3082600dc609830d0776004c177821b0ae200547b84013800a00dc60983bb0016013c61f400b806e304c0058c37061a04745248051188a0eec00980b301073fbc1778f6a80a3001408e8a49187e01446108543189a0b0c0058c37006e304c1868cb5002602cc3b487390b363122028c11d1492002c61b80371826030c0984013806e004c609404f89ee3fda00ac005187e17f45b784f7009d002e01b8c1300160054616845700a230841748ee500e22c6c01b8c13185a308417484571d22017c03c4051800a30fc00a8c2d0952002c0838a4909a600dc259838906ce123c26780510012020c3ac9065076a3d448868c4d16de2fa402586ad21ae10ea041cc2d006e304c0ee8b1b03be07446228b6f077617f40ab4051800a30fc00584b307120dac1b6848f09a613e41c58015185a025c01b8c1308ae041c524805103ba2c6c0ef85e7188a02e41dd843f222a) (ReplayFast.packedGroup 6 0x5bc04e81fa805700a400281d103b6077c083800100920024045832706e2067c015802d0b42441c2a98569008e01740b784d71e35011e026804700bb21147884047804e0c9c1b8819f0f66011c7928f2d1e920d6c3db8f3c808f0e6478d804703f61d0405d86192375013676383991d9900ae08f804d00ba3b1476181fb00561dca02ec02700ba3c3c02391c30e861d043a2874d0c321f640398391039e01942fe86bb1416018e1308a1480bb009c297880f0b321ddc00191ca809b3c7c7658f1503f6009c3a18779024202540fc80a51e1100a600281d103b6077c083800100920024045832706e2067c014804d00ba0264063836309ee0c74031839b1dd9031e883839b01d600ac06380631dc6157c77740eb873e3e4a063c16f073e3eda04cc04301a63b6c04c9107018e05bc7d983a51f75031e030809d8e861de4114812080bb013402181d103b6077c0028107000201240048029064e0dc40cf802d00ba02660b680ee80bb12cc01a819f064e0dc402e839f1f8501761cf8eff1f5205bc031404d83a2076c0ef8005020e0004024800900520dc40cf804d013a01740168ea51caa1bf41cf85351d6a080c759405d8116031c04c805c818f031c752409d800a07440ed81df020e00040248009011602740b6802d018f441c74c83a51d5102760248e7703a2076c0ef8005020e00040248009011600b404cd107018d022e2f38116805b077c0ed802c809b076c0ef80d31cfa07a4016c56b04e616842f3838a80530c9c259819f0afa00a473b8371005a034c0f4839f1d0200d68b790b5040615c4239838c805b14bc37e8e4f005a4484091803503f20294726402d8ab601343b887790c32207c0a7859500f609845054029864e0dc40cf8043013200a4297820480530c9c1b8819f01a600b40318ed71daa0bdc17c802907363b62014c19f06e2018c67684b3013a00a41cf8ed11dbe022c14f90b50ae2051c029409d851e157c3a28edf0fb2080c0e786251db9018e0218063004e19548e140998afa05b40be81771daa018c01380730e9a1f5c1cd81cf013a0e7c31281131f0900262d3809901d6002473b810e8227080c089411f823e398478f816f1e29047e08f8e5902e2395a08fc17d07d5002600485a7023e04a60948e5f069a3cea094c34b0692398208fc0090b4e39dc05540098b4e0dc40cf80d302da043c02a811d001214bc37e8e53069e3bca08ac14d022a0f72004c371033e3bd437e85270a6a14e48cb9011202a00242f4851521ad047672e8f33069e3cc2075c0990b4e067c27b830726e20c7408780bb0776034c08e80eb1cb904761dd9017022b05342c3807b151103ae78e8f331e1a3cdc29782268177074c55640ab877602a61ee8a128133169c1b8819f015213dc18e810f01320454095811c8133026419d8335202d02a62d380ab0152043c04c8041010d02a60b680bb015203ac0b7839b1e3d03ae1cd8f14815305f40bb80a8817707a402e817107363962055c5a7017605b404e850303d1027604e8fb502de3e4204ec17d02ee3df2024c00509660dc408381df03b607440cf90db0212012404e84d5026213dc05585a7023e02ee2d380ea815704a41b1409d8966042486d809d02520d8c27b8f9520023fdc80380bb0c4608ea04ed0db06e2067c2d380ab09ee027408a811d021e04ae1a690008157169c86d8371033e02ac075c115023a010408740bb9d4205f4800404983a2077c00284b30212041c0ed80490176169c075924f073605e406940eb825603ac16b412b87360e6473140ab8b4e436c055812a827301641998eac8257185c16b8087027902762d384f7013902ee86d812906c613dc09580bb0736034c0be901681773d140be8f188093436c0cf80bb02520d8c02484f7025504c628b816282573aac1cd8e64825335fc2d5811785ee459a024c32709660dc402481090f56212406941099a2a15cc30a85b70719012602480ef07360e6478a8f4304ee345429a8f4081df3b6c77a8f3300c2018c32a40bba1b60dc40cf85a7021e026419a833b010e13dc80b40998256045c1cd8ea480030dc4002810703be076c0e8819f0186169c00090db017603bc087809902120474094812b9cba0ccc7304129822e3a9472a8e7d06621bf4756853907f63ada08bc33301a6045c729411d9d3a394472d81171cf1042604c8109022a01041a681c707f63e4479586fd0a723ffa08ac0d31fe23c9c08b8eea8213042419a833b1e65043e5068aa309d629f2084c39b01a619ec1d2901281df02ec86d85a701560b5c06980ef02fa3fc41d28f3281df436c74c80eb874a397206ace630732396a063c39b073e3a7a05dd0b51a2a15cc19b40ab8b4e436c927839b023d00060ef81db000a030c2d38e77000102a61cd8f0e80bb39841cd8e9c80b3021c020834906623a72000c1df03b60014061800100b20e2a020c34d0696010202cc13b054e3e24999400183be076c00280c3020e07442dd81af0bd206240008289224a02a402c921507f60ff410c813a8003077c2f481db000a030c00081d1020e06242d3805d015602ec10481c8817709fc25984d50176015427b83c081770e0c0b4838507ea085c0fb40ab83da04ea02ec1df03b600140618001035e06a408381d10522017416481c080bb06bc0ef85e903b60014061800103520a440e881070312)) (q (ReplayFast.packedGroup 6 0x5c631805d1821012602c8a4f002e318c01081d116ed005e03c80171822012438b832d08da200c1298bb8809331840008b1f00923174031840d18a1018e03c80170a863044031846c8093043452780491821005e608807900c601646298a4f00022c7c02e8c63002e318438b806590c6054200bc05d18c60ad403c84a7268e31742b2801716ed017615a829705a61e8482e91d30c0a17e402e8b7680c701e40318107149d018e03c806318c6019424887190e2e31746308001009101960318c63056a01e462a8253196a05445dc906504ba0b241388abd18c213ec1f48b1e80c70164527802116ee074458f850700bb076462e4059820e01e2029d0a72665013634484f70e1d012615a829b05a60e5446a82b50f421e8c83280fe80832f6c6088813147500fe6088c0924f6304a01bc70125e607ca014c08700b2010409c8e9a802345d467b400b896a006a004c5e30a4900161ff815e8003001400480110002041c0ed81d1001600a40158263082a307a015c263148d0026002810703b60744004825d04c200ac104812515d900ae37b81c0801300440048001000a041c0ed81d104ba00aa01ac62906f618b2019cc9709223232015c03300562b340818a8a805712bc1298511152200ac8d4403385660802008c1df002100ae04782a720ea0f8c32d84e28023076c01d400983b6077c01d8001000a041c0ed81d1001200440158aa504c6307a015c4eb02b900465b1825d14fd00260028009035a041c0ed81d1002200ac0198717006a09845134035856a144401a403387da1444019803584ba2a2a019c3ed053212b407a825305a601bc3d087a30eb649b42768091006a00cc5a892ad170900d651092ad144900ce26880ce805700440e881db14f600a61318b6c8023001400484f70356069c0d68001020e077c0ed81d1002200ac00985c301921c7c340868b041a2a5c1278028805714741969041082a292c2fd86170349004620a825d00c5002e5528a0b082a29ea004c005020e06ac0d681370002076c0e88009002200ac552800b0b8600c68148ebd01c21062015c26100532b2c5578aeb0b8612ac2ec83e28023098c0048005020e074400884b109f2135412e8a4701022db2008c009000a041c0d581ad026e000412e800b185602e460f4009800a041c0d581ad026e00040ef81db03a200440048467005200ac12e8033002500ae1318029843609845758ad9142a2b442ec81fe801300440028001006e041c0d581ad026e077c0ed81d10b4e002410d86990441002623685a70d3205cc92587ad001100460028001006e077c0ed84690b4e004434c8aa304c207c2008c69904ba098c6084001806200142598001035a076c1c591b3020e077c0e88029006a1ebc0d6838d06d6125c01f81a70056185c0848cd70d1605cc066801100924104383402b805600ee05d802d84ba098c621402b833600ac345800704ba0702015c209041a08fa014c1d103b6077c0028107000206b41c584b3071a13dc01f80290056125c0d3871f0d160822014c03f0f7a0cb41078617005100ae00284f703b600040d6838b007e077c0e8802b0f7a0cb410780648057019c00081ad07160014259838d03b600fc01884f7007600ac1b381070016013401686d114760bd495384af054a28fc52083e10c7d00ee1b58497091e153c0d581a7007604cc89782910416014c103931b00e6028a026c00509ee002c018802b096600040d6838d091e076c1c591b300ce09fc157804d00ba00b2039c319060500b600284b3000206b41c6836b091e0e2c2a781db007e077c0298073005a456a039c7050e3d017602e808f208201cc21e8575087d01ce03982f50e9602bc0f78c2a80e7302c26580b32699017604680d121be02cc02e8363087a302a02ec3190636302a026c00509ee00c401584b3000206b41c6836b092e123c1c5854f03b600fc0d3810703be0744026820f005a0174032c617000e069202ec68b0e1203340d292a7181e17f45b0404d808e09fc32c80530e3e1a2c06692a7015e3042023c7050e8d00b600081ad0716153c00284b3071a0dac02981df092e076c01f81a70ce61c7c016821a806b12cc27c849108ce0c0a018c005000206b41c581db007e041c0ef81d10472169c1ad80310f7a0cb41078029838200a40d24031800a12cc00081ad23660e2c0ef81db03a2041c1c685a706b613e40618497007e069c38f868b041a0124130821a805700040d6838b03b6001408381df03a20c9c01585a7007e0c9c853848d035a00c402381150092117c0559008806312cc27b80310152045475c9035202e0cd43109001006a40e2024caeb142a2abc00b8a8880633d1479c834d1cc900ae0ed8001035a0e2c01f8327214e123400284b3071a069c0ef81d1006200ac02384f71e8a16342c5825d1885011e094811c80630c9c2d3402b892e00fc015802d8d160832015c6170e3e017c755839f1d8100a612e80068013002403d8a5114764a94529400996c20dfc5bc40038b46489c2a0838a80030dc4002810703be076c0e8819f000201240048327011600a40158e5d1cb2395c7258031005a047c730852f101e156c2cc87710eea000c03286190fb21a7c0a781cf043a49dc504402d9cba076c016910701a900ae01481d103b6077c0028107000201240048327033e00ac0698edb1e3a) (ReplayFast.packedGroup 6 0x1a401f80a1185501a60768055014a01a40008b1901de0304055c1d5015503be000803908d20cf2060caaf0153169c007c02f001e026475240a580d200040768b1906aa307a02ac0ed00d2000458c8413021a00e415080a5015230ac401871700a902a693587590eba41943f2832b02a6312c32d801a814b2ec40528c2b09521a043c081d516d90296209810d00aa000458c8039096a1c5c054832d014a11a460f804d018102962f182fb014a19d43248550817302e43ff8b4081db103c99340698002310c59e8069264d03ae2fc90970c5a1a3c4188a4120ba1602074c29909d6416c5cc81d515d9039e58c8b07049a29b206bcf971ec21c4a06ac4d30822199c290406d943201b452240d3988a310c614814b186502e61308b24816f2c941a18c7a80b32c44589814b163100ce0008013001a2c5c2e2810506e9007605b8eb28017034c01c84f510c613cc08384b10016104c00e900f1fce0244758401d812a016405c8077191e007401940d3807212cc2588300803b0adc00e40d19fee3e347f740cf801e3ae205ec57d00f211a40764067808a019a05bcea506f6395204fc18d080a1e44062407d94e62a2408c8aec80ef28fc1308a5c80bb11a42104035821a07540ec8001006a027c03b8013155a29141628075188e13441618c4305521b5c0f68def0eb2419482e80fd19ee4cec8e980ad0d1230cc2fb805c80ef00040ec81d5021a0b1401a809f00ee02dc03a807d14cd02de532807d856a421203bc00103b2075401a809f056e421202ec07d00ba0a3424b81830b7616e403b409f94e22c5c12f8b3c806b0b1408681d5000200d40098075013e29b450c8b19163a16241db80b6813f0aa416280750dae027c9738832813f171c0ea80bd013e2aca05ec5c7016b0edc05e409f8306027c3b64035806a13a40f682c5021a075400080b5019e281412f8a1c819f0a6411b87a125e902d600082c500ea0f9a01ac37103da0b1408681d503b2000414c84e914ea287c15a82d301ea1e843d29065106a08dc5a28b410b12035c01a85f70efe4c9c05a40c9856a0f8a063c4a725221b92061c0e70a2e10048d986a5025902ee31a91568173025402c8c2a815f4a1420a8b248153000458c871709aa02bc19680a90a2e0e4c30680aa815f1c5c07c80aba50a2db2054c27b0e2e135425a8689015230d421586a905e6482408540a997ce05d417882411856200c5d840a58bc6153437640a38c7a427a030c32700c1003e2c5800e813b0d1c00740998776003a04ac45f001d02461a0800e811b0cd4007408b865e003a043c34d001d02062c6800e80f3161c007403d89b200f203bc00b0445006e09a801a80971364025407584e2006a039c4c906f901be38c859e803b134400e4067875e11e41d540658f221012031c6190c35017e00081e280b3115c0074055986a291c1378c4a80a301541b2800e809b0efc0074049812e30ba022c30d001d010650c8b19163a068c588403f88a611246154037841a05fa017c05f001d00a61b18029001d00862148477084d005e25b84af10a20ddc918848f05b5003e02c8021182a003c605806500b200bc0ca8021182a003c6058463002e019c51d83cf0092304c26a81c304662e943b3803f0d2e3d445b08151006e1ab487a403f80b201246098c07081a00fa007c059032a010402c800f009a2d840228f50809b01640108c15032a003c2b28078808b1d9c3ad8def007f0004586400f80b2301c0078767002e01640248c13054a12bc3ad80f1011e49ac6048851032a12cc0108c15246239ec2dd865b071e0bec01f8719071a0dac1c9912a807f01640248c13054a1d6c25780f1011e214491885bb1cf6196c9608ba5181e2004586911b04c62a8a007c059032a003c0598040805f0164024803e801f0164024803f00b2301c0228059032a008460a800f0aca041c5b08f511475003e02c801708a6131c0248c13032a008460a84d5127e303c0868a3b25b632d4716807716c209b4157807503a22c3440085c5109e215c8e68419106a00bc0488557009a1fa42638429084a0e94187839b07420f2c31385af001d011602c801708a6131c0ca84b3082601246098021182a13542a18c0f03862e940868a3b09f24b6c65a8e2d16c20abc0e88b0d1002171442784190fd2023c84982fb006e1c4c3448f61085201141d28826809301640ca8021182a1c5c0248803174a096c00b404980b206540108c150e2e30240288ba50092005a028c059032a008460a827105920542024c0590042305408880651815008602c8195004201060838a3a804303dc02c804100b206540338a3b0042304c0248c0b00a200fa024c05900ce28ec90080168043005c02c80671476012402c819500e61c6c607802100de301a010c059032a01cc38d8c0f00ce28ec16185f9208e00848fe886116c202b43ad81d1161a0774604806305c101ce02c819509a6019c51d807308c6302404087af161a07743ac905d010e468c607408780ce01640438a3a810301640ca80671476134c0398463181212d40408703161a07743ac8087a0ca48d40ec807b16c1020602c8c0700f3303c037c05900ce28ec20a835500de2d82039c05901d20652037c1d11619019e02c81070329018e35786a70013002419b405d838a41e202cc261002d01269008c0a802f012458f8059149e))) (q (q (ReplayFast.packedGroup 6 0x25430b80071d5e40340438091011a407c7f283211ff500160f68039000a004492b90e9086a10e400e871f1eb6134c24884f900b60d7c005401d855210e421a8029030e4c0c1098211213e19e402d835e802300140f681d504c2056c0c08185003a004c1548213024e185c1308039003a004c0f682a9042619e410880210022008c07284f7000e407a011c0071d6900460f68211011e0984086800100721b0c36680230056119c03c8a45162e311c61482a109520042015c0071d5d008e108803901b213dc028800700b63dd2010c6d72176174c2da866900fe0cfc7148ce71b66119c04e401d84c21b7c38f8617000e40e476086c30d9a0364824902d086a3dea002c1ed03aa098408680010d5a218c3bf8075046a46d4009813f02b2061405680bf003a286457982a5000a213c8328404800b000458b80131e023e2c5888005161d00760568261002617dc0868001007200745228b6b057e063403281bc803b0a8c2e2801d1066214437084f7012500762fb86290d860ffc042401b84c2005c004805f006e1a0455482c503da006c356922f0efd006e340803703da005c02f82c504c20004536810d141600ec559801b00264c84400401b83da0b140008a6d021a282c14a8aa7046e055200bc0090072078401b80171552005455981e1000229b40ec8a7b021a0464505401783c200dc0ec8039001204340008261142a2b6400a807c801304340008039001207840ec8017003609841048a1500fa29cc54482c909aa1c6491e86ce8037097400bc01d002e00240ec81e1000200e400d8023163a2c440108af28047008c26a871900562d9455392db00f61b3c3b585f70f1e145c0448bde80571c6405984cb0542032c0ee86890eb206dc83285f4804702cc0808c2f033a4062010c07b0e324b6c3b5878f057e0bc4344806f19a617dc8b180e68037005c05992af0ed61e3c004801b002e02cc37b801d0012076408680010346010404f8b64803b005c0109201004200240f08039003a1c6439a401d804200e400b84cb001207640f0802308d21cd426a802b196a4b6c88682af0b622d4c97581b70e2200bc17584170c7200745b1402b801200e42348021002e02cc0ec81e10826043400087670eb6098c5368a7b1bde2a940da86cf00f601142fb8f0b01860332011c02108a600e42588017001207640f0800109f2135458e8ab3032e3b2472f8071005e194c61140218012005c0598021007207640f08001155e2db462592db09aa1d9c3ad92f104ae083420b805680434abc3b5878f003707640008b6d163206340624017821a00240f0802b1415002601f801704c2480401f8017001204340008013148a2864400884f20ba491402a4017801200fc0868001002e02840098a4514320a940a58077081a28f4077810d000228642e2804c802f00fc1308009007e114c000803900260a9400d81c300462c5c6238019081a0dd400b81d5059a2ab401084690a55008626a84130b4e035c0408045200213dc7fc4017881a0dd426a86d10166132c5b582bf031a4b6c9a687670ed2023c42880170e621ce473d846903ca196c3678045042a17dc01082752431008e00d8009002600040118049006648c4427906525b62bcc2068b628093002400980010072012457992db0ece1dac00b873b08d201ec2fe809900cd012601c803f017a002400985c501be03bc04c40238036002405984cb007e012400480b3004600fa026c0790132037a024c1d5002600040199231109e215c832883501f601240a18aa4809310341318a6c8047114c077804c803700040048013054a02cc265803f082604340a580d300b21714400884f10ae419441a8cb501f6079c0ea81430435002601f810d0002028400480230036292c58e8c2f099602cc15081dd01961d7435f8148803700e400d8023021a00fc050804f00ee01a4254809714460b041a2807305ce0d9c85e401b8046043401f80a1001201ac00080490036013e900803e8093292c58e8c2f0092308c25485c7023609b40b24023821a00fc05080090826000401180b3009e01749008c23025e1ad40668b1d00e23b4a034c10d03aa098c505405d821a00fc050800900d61b7c000802324022c740278c2307a2096c5b880351769013e01c810d007e0284004806b08a6013423482f52222029c02e404d882601e4022809901a2020c9b8804e8047043401f80a1001201ac01c84130036096c515867900ba01e4525809901d5006e050810d000228641508009149600fc035806d147a01c40344009804602cc26580a1007e00e4004804d0552006c03a85850cb60abc65a87670806054c1278bde809b1c5c28f858519a60a4c344825b01962ea2004c32d0e2e12d440184690a3e334c35286ab04b6002400c80790146096c80b804d174d008e050810d00721c5c01f8023148a114c20980a4804704340008a1908a601dc1e484a9012e026c98c8a2b0eba008c00d40a5865a11a40228099036a0342050c261007d008e3f2802280d31324086800100d22862035ca452402311a034c78900ab098c3ab8a22807f043401f8a47007201540008a1d14c601a40ea85d9144e4a2c3d087a320ba1d6c91d926d14d601dc38b880304a628c2034c10d148e097450a4055821a00fc5318a69021a291c0008a1d068601ac2ec403f899603b402a8013095e) (ReplayFast.packedGroup 5 0x2c6452380211895006601c801d0032009c00d800502d602a2013d29705ea1ba48b3402384c6001200cc01f021a006400d8001183e2c3c51e928516c607541884019803e00e400e87170036000400c83551639006600d8355095a006400f83cf0072006c00384d3021a000450c8d650eb220c47108aff255a16ec05a40198dbe007c011800504ae05ac00c820c804700e400e8717003604340008c17161e28f4611802181c6077200fc25d0009007600d80070072134c00e8ccf004e126c25a810d000217c400f801300423af4072902880430a6405892f50f461d6c93680f3165e01c4634401f800217c40868023003e00c401080b0803f04340008077003e0322013c007085e00e2011c5f1001a00c2010c09703f900762488038800f001c00a801b805a001200ac1d903c204340008039000a00dc12e8263002a2c645238b6d0232312a00cc03500bd005e85e85b3043d001e30e800700be00460b58004800f187401c846703aa169c002803908ce13dc01780ce800b00240868001000a001c00881d5006e1a0450a8a7315b20b140f687b50f4208dc57686ad0efe072c8744011800e094c00280170012043400080390bb200442c780190a3e2c045188b4d031a0a5c3da87a120ba1e348ea8bd710c61c5c16486ad0efe2f542fb86d104d5004600d8005000e091c004810d0002004452f8a27143a28e443183b114d5004600d8017000a001c123800900020084008801c80432ffc6498b3d172a218c08c8ca4803b02bc5c48af916b6218c2838b988037005c0028007021a176400080390022006c00e8b3d05ba2e5200ec0af15f22dec283851117321c5c5cb401b94c6289c50e8a5903220e9a008c001000e0a6400b8005021a1764123800905a61e8483285050036298c50e8a390a0e0044535401b821a00240028017000e176414c82d30f4241942828247037600447a880e91729004601c84b305921ab43bf810921d1002e14c82d30f4621440059085016e0dd2005c0b91679001e0028017021a00045578c43148e02ac58c4005802e0434000826104b6006c0ea80051456006457f9285168d001600d81d504c2005c004810d000200145208b1318664a145b340058036075400b8005049e09845a98001160e2f9408692851469001600b801b0016001416481d50c2e09840ea80050592001c01c846704ea07b4231805309ee3b0406c801126e200747e88f2507363f6200ec08b01223fd2008cf7101223d92005c0170036001416481d504c204340058617000e004436280dd01ca3afc76080471ce500467578f3d1df6036402180271eea0184116822f0e823ef4031902a8017)) (q (ReplayFast.packedGroup 3 0x30d412e8ad88003005400c801d000e000401c8003079e001400780250b7602ec00c801d0e3e1dfc00f810d00260a94063807717be133c9188765221900160028019021a00040054003803204340008003000a002e0118a59183e0ad40054005800200642f8801d0e3e006c003810d003e0edc009800d054a20a48058ea71e6a17dc07080db074a1dfc7aa8f6f1fd63fca001c0030009003e02880170715000e00c801d0e3e006c0038001007205ac02f804b0332000c0079167221e0142007c16b1b720082001c16b0006003a010c16b05f20bdc01e85a101aa39da00cc023003200e400e871700360434000801f1856) (ReplayFast.packedGroup 0 0x400480110046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28612 : (runProg 6 (evenMask 217) (s28612,get4 s28612 0) p28612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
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
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h80 h88 h96 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R Z7786 u64 64),(R u1 Z3 1)⟩,⟨(R u28 Z1323 28),Z4731,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2179,Z5704,Z2179,Z2179⟩,⟨(R u39 Z2803 39),(R (R Z6628 u64 64) u104 104),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u1 Z415 1),Z4219,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1490 93),Z5333,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z5838,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2995 u124 124),(R Z6802 u68 68),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z750 u13 13),Z4399,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1759,(R Z5440 u124 124),Z1759,Z1759⟩,⟨(R u49 Z2497 49),(R Z6092 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3242,(R Z7029 u70 70),Z3242,Z3242⟩⟩,⟨⟨(R u88 Z1016 88),Z4568,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1948,Z5568,Z1948,Z1948⟩,⟨Z2640,Z6428,Z2640,Z2640⟩,⟨Z3503,Z7495,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,Z7820,(R u65 Z32 65)⟩,⟨(R u28 Z1369 28),Z5222,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2210,(R Z5723 u96 96),Z2210,Z2210⟩,⟨Z2843,Z6658,Z2843,Z2843⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4251,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5360 u124 124),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2332 45),(R Z5866 u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3023,(R (R Z6855 u64 64) u68 68),Z3023,Z3023⟩⟩,⟨⟨Z904,(R Z4458 u124 124),Z904,Z904⟩,⟨(R Z1814 u103 103),Z5474,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),(R Z6164 u71 71),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7103 u71 71),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z1114,Z4606,Z1114,Z1114⟩,⟨(R u39 Z1990 39),Z5594,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2676 u124 124),Z6546,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3614,(R Z7544 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3850,Z7844,Z88⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5262 u96 96),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨Z2239,(R Z5746 u96 96),Z2239,Z2239⟩,⟨(R u88 Z2881 88),(R Z6700 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z555,(R Z4302 u124 124),Z555,Z555⟩,⟨(R u29 Z1568 29),Z5381,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5990 u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3060,(R (R Z6880 u64 64) u68 68),Z3060,Z3060⟩⟩,⟨⟨Z941,(R Z4515 u96 96),Z941,Z941⟩,⟨Z1831,(R Z5506 u124 124),Z1831,Z1831⟩,⟨(R u113 Z2551 113),Z6228,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,(R Z7158 u71 71),Z3351,Z3351⟩⟩,⟨⟨(R Z1172 u24 24),(R Z4664 u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,Z5624,Z2044,Z2044⟩,⟨Z2743,Z6575,Z2743,Z2743⟩,⟨Z3653,Z7618,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3882,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u28 (R u12 Z1432 12) 28),Z5302,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨Z2263,(R Z5786 u124 124),Z2263,Z2263⟩,⟨Z2958,(R (R Z6742 u68 68) u71 71),Z2958,Z2958⟩⟩,⟨⟨(R u12 Z580 12),Z4350,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5409 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2456 u64 64),(R Z6020 u68 68),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3180 u64 64),(R Z6961 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z983,(R Z4539 u96 96),Z983,Z983⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5532 u96 96),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2589 49),Z6364,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3456,Z7323,Z3456,Z3456⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4702,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2145,(R Z5657 u96 96),Z2145,Z2145⟩,⟨Z2776,(R Z6600 u64 64),Z2776,Z2776⟩,⟨Z3707,Z7748,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R Z7797 u104 104),(R u65 Z19 65)⟩,⟨Z1343,Z5196,Z1343,Z1343⟩,⟨Z2184,(R Z5710 u96 96),Z2184,Z2184⟩,⟨Z2818,Z6636,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z440 65),Z4231,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1494 93),(R Z5337 u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R Z5847 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,(R Z6813 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96),Z4414,(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96)⟩,⟨Z1763,Z5448,Z1763,Z1763⟩,⟨(R u113 Z2506 113),(R Z6132 u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3246,(R Z7047 u71 71),Z3246,Z3246⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4576,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5574 u124 124),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2646,Z6440,Z2646,Z2646⟩,⟨Z3528,Z7522,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R Z7826 u64 64),(R u1 Z37 1)⟩,⟨Z1386,Z5234,Z1386,Z1386⟩,⟨Z2214,(R Z5734 u96 96),Z2214,Z2214⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6670 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4262,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1533 93),(R Z5367 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5954 u68 68) u70 70),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3042,(R (R Z6859 u68 68) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z908,(R Z4472 u96 96),Z908,Z908⟩,⟨Z1819,Z5480,Z1819,Z1819⟩,⟨(R u49 Z2523 49),Z6172,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,(R Z7138 u71 71),Z3317,Z3317⟩⟩,⟨⟨(R u88 Z1125 88),Z4615,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u39 Z1999 39),(R Z5601 u96 96),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2680 u124 124),Z6552,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3619,Z7553,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R Z7851 u64 64),(R u1 Z92 1)⟩,⟨(R u28 Z1420 28),(R Z5266 u96 96),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u12 Z2246 12),(R (R Z5750 u96 96) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u49 Z2895 49),(R Z6712 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z559 u76 76),Z4314,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1592 93),Z5386,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),(R Z5996 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u28 Z3067 28),(R (R Z6894 u70 70) u71 71),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z954,(R Z4520 u96 96),Z954,Z954⟩,⟨Z1835,Z5512,Z1835,Z1835⟩,⟨(R u113 Z2555 113),Z6244,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,(R Z7168 u71 71),Z3359,Z3359⟩⟩,⟨⟨(R u88 Z1179 88),Z4672,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 Z2084 45),Z5642,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2751,Z6580,Z2751,Z2751⟩,⟨Z3675,(R Z7629 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3886,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1472 29),(R Z5310 u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2279,Z5800,Z2279,Z2279⟩,⟨Z2967,(R Z6760 u68 68),Z2967,Z2967⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4360 u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1723,Z5414,Z1723,Z1723⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6028 u64 64) u68 68),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3195,(R (R Z7000 u64 64) u70 70),Z3195,Z3195⟩⟩,⟨⟨Z988,(R (R Z4543 u96 96) u124 124),Z988,Z988⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5537 u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2603 113),Z6376,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,(R Z7369 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u29 Z1266 29),Z4714,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2157,(R Z5661 u96 96),Z2157,Z2157⟩,⟨Z2780,(R Z6606 u104 104),Z2780,Z2780⟩,⟨Z3716,(R Z7758 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R Z7803 u104 104),(R u65 Z23 65)⟩,⟨(R Z1354 u92 92),Z5203,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2188,(R (R Z5714 u96 96) u124 124),Z2188,Z2188⟩,⟨(R Z2834 u103 103),Z6644,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4239,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1499 93),Z5343,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R Z5854 u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3006,(R Z6841 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4426 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u39 Z1783 39),(R Z5457 u96 96),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2510 113),(R (R Z6140 u71 71) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3261,(R Z7086 u71 71),Z3261,Z3261⟩⟩,⟨⟨(R u29 Z1057 29),Z4587,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5579,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2650,Z6535,Z2650,Z2650⟩,⟨Z3542,Z7533,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R Z7832 u64 64),(R u1 Z41 1)⟩,⟨Z1406,(R Z5244 u124 124),Z1406,Z1406⟩,⟨Z2223,(R Z5738 u96 96),Z2223,Z2223⟩,⟨Z2867,Z6678,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z518 12),Z4276,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1554 29),(R Z5371 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),(R Z5962 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3046 u124 124),(R (R Z6868 u64 64) u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z924,Z4496,Z924,Z924⟩,⟨Z1823,Z5493,Z1823,Z1823⟩,⟨(R u49 Z2527 49),Z6200,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3323,(R (R Z7145 u71 71) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z1146 u70 70),Z4651,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u39 Z2003 39),(R (R Z5605 u96 96) u124 124),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3635,(R Z7589 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u28 Z1424 28),Z5275,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u12 Z2251 12),(R Z5758 u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2921 113),(R (R Z6722 u68 68) u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4327 u96 96),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1604 u96 96),(R Z5400 u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2398 45),(R Z6004 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6903 u70 70),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z960,(R Z4530 u96 96),Z960,Z960⟩,⟨Z1839,Z5520,Z1839,Z1839⟩,⟨Z2574,Z6272,Z2574,Z2574⟩,⟨Z3384,(R Z7207 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z4683 u124 124),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u109 Z2115 109),Z5648,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2763,Z6587,Z2763,Z2763⟩,⟨Z3682,Z7737,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4198,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1477 29),Z5323,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5805,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2979,(R Z6772 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4370,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1736,Z5419,Z1736,Z1736⟩,⟨Z2473,(R Z6068 u70 70),Z2473,Z2473⟩,⟨Z3207,(R (R Z7008 u64 64) u70 70),Z3207,Z3207⟩⟩,⟨⟨Z993,(R Z4548 u96 96),Z993,Z993⟩,⟨Z1924,(R Z5541 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3488,(R Z7373 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1287 93),Z4719,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2164,Z5676,Z2164,Z2164⟩,⟨Z2784,(R Z6611 u104 104),Z2784,Z2784⟩,⟨Z3722,(R Z7770 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R Z7810 u104 104),(R u65 Z27 65)⟩,⟨Z1358,(R Z5211 u96 96),Z1358,Z1358⟩,⟨Z2199,(R Z5719 u96 96),Z2199,Z2199⟩,⟨(R Z2838 u103 103),(R Z6651 u64 64),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z475 12),Z4246,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5353,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2328 109),(R Z5861 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3012,(R (R Z6848 u68 68) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4442,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1801,(R (R Z5461 u96 96) u124 124),Z1801,Z1801⟩,⟨(R u113 Z2514 113),(R Z6150 u71 71),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3298,(R (R Z7094 u64 64) u71 71),Z3298,Z3298⟩⟩,⟨⟨(R u93 Z1082 93),Z4599,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1983 39),(R Z5585 u124 124),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2654,(R Z6540 u104 104),Z2654,Z2654⟩,⟨Z3591,(R Z7540 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3842,(R Z7839 u64 64),(R u1 Z45 1)⟩,⟨(R Z1410 u92 92),(R Z5255 u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2235,(R Z5742 u96 96),Z2235,Z2235⟩,⟨(R u88 Z2873 88),Z6684,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z531,Z4294,Z531,Z531⟩,⟨(R u29 Z1564 29),Z5376,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),(R Z5974 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3050 u124 124),(R (R Z6873 u64 64) u68 68),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z932,(R Z4504 u124 124),Z932,Z932⟩,⟨Z1827,Z5498,Z1827,Z1827⟩,⟨(R u49 Z2531 49),Z6214,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3333,(R (R (R Z7151 u64 64) u71 71) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z1167,Z4659,Z1167,Z1167⟩,⟨(R u39 Z2035 39),(R Z5614 u124 124),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2731,(R Z6570 u104 104),Z2731,Z2731⟩,⟨Z3644,(R Z7606 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z1428 28),(R Z5282 u124 124),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u12 Z2258 12),Z5778,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2942,(R (R Z6735 u68 68) u71 71),Z2942,Z2942⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4336,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5405 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),(R Z6012 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6950 u70 70),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z970,(R Z4534 u96 96),Z970,Z970⟩,⟨Z1852,Z5528,Z1852,Z1852⟩,⟨(R u49 Z2578 49),Z6288,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3451,Z7274,Z3451,Z3451⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4694,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2133,Z5652,Z2133,Z2133⟩,⟨Z2771,Z6595,Z2771,Z2771⟩,⟨Z3691,(R Z7744 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u39 Z319 39),(R Z4211 u96 96),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u93 Z1486 93),Z5328,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z5813,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2991,(R Z6797 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z741,Z4383,Z741,Z741⟩,⟨Z1751,(R Z5428 u124 124),Z1751,Z1751⟩,⟨(R Z2482 u104 104),(R Z6080 u70 70),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R Z3232 u64 64),(R Z7017 u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u28 Z1003 28),Z4556,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1937,Z5550,Z1937,Z1937⟩,⟨(R u113 Z2617 113),Z6416,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,Z7390,Z3496,Z3496⟩⟩,⟨⟨Z1307,(R Z4724 u124 124),Z1307,Z1307⟩,⟨Z2174,Z5694,Z2174,Z2174⟩,⟨(R u39 Z2795 39),(R Z6620 u104 104),(R u39 Z2795 39),(R u39 Z2795 39)⟩,⟨Z3735,Z7776,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,Z7789,(R u1 Z8 1)⟩,⟨Z1327,Z4732,Z1327,Z1327⟩,⟨Z2180,(R Z5705 u124 124),Z2180,Z2180⟩,⟨(R u39 Z2806 39),Z6631,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u1 Z421 1),Z4220,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1491 93),Z5334,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z5839,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2996 u124 124),(R (R Z6805 u64 64) u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4402,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1760,Z5441,Z1760,Z1760⟩,⟨(R u49 Z2500 49),(R (R Z6100 u64 64) u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3243,(R (R Z7030 u64 64) u70 70),Z3243,Z3243⟩⟩,⟨⟨Z1019,Z4572,Z1019,Z1019⟩,⟨Z1956,(R Z5569 u124 124),Z1956,Z1956⟩,⟨Z2642,Z6430,Z2642,Z2642⟩,⟨Z3505,Z7496,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z7821,(R u65 Z34 65)⟩,⟨(R u28 Z1370 28),(R Z5224 u96 96),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2211,(R Z5724 u96 96),Z2211,Z2211⟩,⟨Z2846,Z6660,Z2846,Z2846⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4252,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1509 29),(R Z5363 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5867 u124 124),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3037,(R (R Z6856 u68 68) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z905,(R Z4460 u124 124),Z905,Z905⟩,⟨Z1815,Z5475,Z1815,Z1815⟩,⟨(R u113 Z2519 113),(R (R Z6166 u64 64) u71 71),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3314 u96 96),(R (R Z7129 u71 71) u104 104),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R Z1117 u24 24),Z4608,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1993 39),(R Z5595 u124 124),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2677,Z6547,Z2677,Z2677⟩,⟨Z3615,(R (R Z7545 u64 64) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R Z7845 u64 64),(R u1 Z89 1)⟩,⟨(R u28 Z1417 28),(R Z5263 u96 96),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2240,(R (R Z5747 u96 96) u124 124),Z2240,Z2240⟩,⟨(R u88 Z2884 88),Z6704,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z556,(R Z4304 u124 124),Z556,Z556⟩,⟨(R u29 Z1569 29),Z5383,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),(R Z5992 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u28 Z3061 28),(R (R Z6887 u70 70) u71 71),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z942,(R Z4516 u96 96),Z942,Z942⟩,⟨Z1832,(R Z5507 u124 124),Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R Z6230 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R Z7159 u71 71),Z3352,Z3352⟩⟩,⟨⟨(R Z1173 u24 24),Z4667,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2047,Z5637,Z2047,Z2047⟩,⟨Z2748,Z6576,Z2748,Z2748⟩,⟨Z3654,Z7619,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 (R u12 Z1433 12) 28),(R Z5307 u124 124),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨Z2269,(R Z5787 u124 124),Z2269,Z2269⟩,⟨Z2959,(R (R Z6744 u68 68) u71 71),Z2959,Z2959⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4352,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5410,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2457 u16 16),(R Z6022 u68 68),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3181 u64 64),(R Z6962 u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z984,(R Z4540 u96 96),Z984,Z984⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5533 u96 96),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2590 49),Z6366,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3458,(R Z7354 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R u88 Z1249 88) u96 96),Z4708,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨Z2150,(R Z5658 u96 96),Z2150,Z2150⟩,⟨Z2777,(R Z6602 u104 104),Z2777,Z2777⟩,⟨Z3708,Z7749,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R Z7798 u104 104),(R u65 Z20 65)⟩,⟨Z1350,(R Z5197 u96 96),Z1350,Z1350⟩,⟨Z2185,(R Z5711 u96 96),Z2185,Z2185⟩,⟨Z2822,Z6639,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z441 65),Z4232,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1495 93),Z5338,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z5849,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3000,(R (R Z6817 u64 64) u68 68),Z3000,Z3000⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4415,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,(R Z5451 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2507 113),(R Z6134 u71 71),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3258,(R Z7059 u71 71),Z3258,Z3258⟩⟩,⟨⟨Z1042,(R Z4579 u124 124),Z1042,Z1042⟩,⟨(R (R Z1973 u70 70) u104 104),Z5575,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2647,Z6444,Z2647,Z2647⟩,⟨Z3531,(R Z7523 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,Z7828,(R u1 Z38 1)⟩,⟨Z1402,(R Z5236 u96 96),Z1402,Z1402⟩,⟨Z2218,(R (R Z5735 u96 96) u124 124),Z2218,Z2218⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6672 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4270 u96 96),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1535 93),(R Z5368 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),(R (R Z5956 u68 68) u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3043,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3043,Z3043⟩⟩,⟨⟨Z920,Z4479,Z920,Z920⟩,⟨Z1820,Z5490,Z1820,Z1820⟩,⟨(R u49 Z2524 49),Z6180,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z7139 u71 71),Z3318,Z3318⟩⟩,⟨⟨(R u88 Z1132 88),Z4616,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u39 Z2000 39),(R Z5602 u96 96),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2681,Z6556,Z2681,Z2681⟩,⟨Z3620,(R Z7556 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R Z7852 u64 64),(R u1 Z99 1)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z5267 u96 96),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2248,(R (R Z5751 u96 96) u124 124),Z2248,Z2248⟩,⟨(R u49 Z2901 49),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z560 u76 76),Z4324,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1593 93),(R Z5387 u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),(R (R Z5998 u68 68) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u28 Z3068 28),(R (R Z6895 u70 70) u71 71),(R u28 Z3068 28),(R u28 Z3068 28)⟩⟩,⟨⟨Z957,(R Z4525 u96 96),Z957,Z957⟩,⟨Z1836,Z5517,Z1836,Z1836⟩,⟨(R u113 Z2556 113),Z6260,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,(R (R Z7169 u64 64) u71 71),Z3372,Z3372⟩⟩,⟨⟨(R u88 Z1181 88),Z4676,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u45 Z2095 45),(R Z5644 u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2754,Z6582,Z2754,Z2754⟩,⟨Z3677,(R Z7733 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3938,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1473 29),(R Z5311 u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5801,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2968,(R (R Z6763 u64 64) u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4363,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1730,(R Z5415 u124 124),Z1730,Z1730⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6036 u70 70),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3198,(R (R Z7001 u70 70) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z989,(R (R Z4544 u96 96) u124 124),Z989,Z989⟩,⟨(R u109 Z1905 109),(R Z5538 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z6378,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,(R Z7370 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u29 Z1267 29),Z4715,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2158,(R Z5662 u96 96),Z2158,Z2158⟩,⟨Z2781,(R Z6607 u104 104),Z2781,Z2781⟩,⟨Z3718,Z7760,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R Z7804 u104 104),(R u65 Z24 65)⟩,⟨(R Z1355 u92 92),Z5204,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2189,(R Z5715 u96 96),Z2189,Z2189⟩,⟨Z2835,Z6647,Z2835,Z2835⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4240,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1500,(R Z5349 u124 124),Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R Z5857 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3007,(R Z6842 u68 68),Z3007,Z3007⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4427 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,(R Z5458 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2511 113),(R Z6144 u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,(R (R Z7087 u71 71) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1070 93),Z4588,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1978 39),Z5580,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2651,Z6536,Z2651,Z2651⟩,⟨Z3543,Z7535,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,Z7835,(R u1 Z42 1)⟩,⟨(R Z1407 u92 92),Z5246,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2224,(R Z5739 u96 96),Z2224,Z2224⟩,⟨Z2868,Z6680,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z519 12),Z4277,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1555 29),(R Z5372 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R Z5964 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3047 u124 124),(R Z6869 u68 68),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z926,Z4498,Z926,Z926⟩,⟨Z1824,Z5495,Z1824,Z1824⟩,⟨(R u49 Z2528 49),(R Z6204 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3325,(R (R Z7146 u71 71) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z1148,Z4652,Z1148,Z1148⟩,⟨(R u39 Z2031 39),(R Z5606 u96 96),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2713 113),(R Z6566 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3639,(R Z7597 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5276,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u12 Z2252 12),(R Z5771 u124 124),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2927 113),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4328 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5401,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2409 109),(R Z6006 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6930 u70 70),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z962,(R Z4531 u96 96),Z962,Z962⟩,⟨Z1840,(R Z5521 u96 96),Z1840,Z1840⟩,⟨Z2575,Z6274,Z2575,Z2575⟩,⟨Z3385,(R Z7265 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u88 Z1231 88),(R Z4684 u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z2116 109),Z5649,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2768,Z6588,Z2768,Z2768⟩,⟨Z3684,(R Z7740 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4199,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5324 u124 124),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2297 45),Z5806,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2982,(R Z6775 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4378 u96 96),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1737,(R Z5420 u96 96),Z1737,Z1737⟩,⟨(R u80 Z2474 80),(R (R Z6072 u70 70) u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3208,(R (R Z7009 u70 70) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u28 Z997 28),(R Z4550 u96 96),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1931,Z5545,Z1931,Z1931⟩,⟨(R u113 Z2614 113),Z6396,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3489,(R (R Z7376 u64 64) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1292 93),Z4720,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2165,(R Z5677 u124 124),Z2165,Z2165⟩,⟨Z2785,(R Z6612 u104 104),Z2785,Z2785⟩,⟨Z3724,(R Z7771 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R (R Z7811 u64 64) u104 104),(R u65 Z28 65)⟩,⟨(R Z1359 u92 92),Z5213,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2203,(R Z5720 u96 96),Z2203,Z2203⟩,⟨(R Z2839 u103 103),(R Z6652 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 Z478 14),Z4247,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1504 29),Z5354,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z5862,Z2329,Z2329⟩,⟨Z3015,(R Z6849 u68 68),Z3015,Z3015⟩⟩,⟨⟨Z883,Z4447,Z883,Z883⟩,⟨Z1811,(R Z5462 u96 96),Z1811,Z1811⟩,⟨(R u113 Z2515 113),(R Z6154 u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3304,(R Z7098 u71 71),Z3304,Z3304⟩⟩,⟨⟨(R u93 Z1083 93),Z4600,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1984 39),Z5586,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2660,Z6542,Z2660,Z2660⟩,⟨Z3593,(R Z7541 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,Z7840,(R u65 Z69 65)⟩,⟨(R Z1411 u92 92),(R Z5258 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2236,(R Z5743 u96 96),Z2236,Z2236⟩,⟨(R u88 Z2875 88),(R Z6688 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z550,Z4296,Z550,Z550⟩,⟨(R u29 Z1565 29),Z5377,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),(R Z5976 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3051,(R Z6876 u68 68),Z3051,Z3051⟩⟩,⟨⟨Z933,Z4507,Z933,Z933⟩,⟨Z1828,(R Z5500 u124 124),Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6216,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3335,(R Z7152 u71 71),Z3335,Z3335⟩⟩,⟨⟨(R Z1169 u24 24),Z4660,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2036 39),Z5616,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2734,(R Z6571 u104 104),Z2734,Z2734⟩,⟨Z3649,(R Z7608 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z5283,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u12 Z2260 12),(R Z5780 u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2946,(R (R Z6739 u68 68) u71 71),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z574 12),Z4343,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5406,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),(R Z6014 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6951 u70 70) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z971,(R Z4535 u96 96),Z971,Z971⟩,⟨Z1858,(R Z5529 u124 124),Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z6292 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3452,(R Z7277 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4696,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2136,(R Z5653 u96 96),Z2136,Z2136⟩,⟨Z2772,Z6596,Z2772,Z2772⟩,⟨Z3697,(R Z7745 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u39 Z320 39),(R Z4212 u96 96),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1487 93),(R Z5329 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5814 u124 124),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2992,(R (R Z6798 u68 68) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4384,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1755,Z5429,Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z6082 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),(R Z7018 u70 70),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 Z1004 28),Z4563,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1940,(R Z5556 u124 124),Z1940,Z1940⟩,⟨Z2626,(R Z6420 u104 104),Z2626,Z2626⟩,⟨Z3498,(R Z7394 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u28 Z1318 28),(R Z4726 u124 124),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z2176,Z5697,Z2176,Z2176⟩,⟨Z2796,(R Z6624 u104 104),Z2796,Z2796⟩,⟨Z3737,Z7778,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R Z7790 u64 64),(R u1 Z11 1)⟩,⟨Z1341,Z5193,Z1341,Z1341⟩,⟨Z2182,(R Z5706 u124 124),Z2182,Z2182⟩,⟨(R u39 Z2807 39),Z6632,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z429 u13 13),Z4227,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1492 93),Z5335,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),(R Z5840 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2997,(R Z6809 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R Z776 u71 71),Z4406,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1761,Z5442,Z1761,Z1761⟩,⟨(R u49 Z2502 49),(R Z6116 u71 71),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3244,(R (R Z7033 u64 64) u70 70),Z3244,Z3244⟩⟩,⟨⟨(R u88 Z1022 88),Z4574,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1967,Z5571,Z1967,Z1967⟩,⟨Z2644,Z6432,Z2644,Z2644⟩,⟨Z3506,Z7497,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R Z7822 u64 64),Z35⟩,⟨Z1375,Z5228,Z1375,Z1375⟩,⟨Z2212,(R Z5732 u96 96),Z2212,Z2212⟩,⟨Z2852,Z6664,Z2852,Z2852⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4254,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5364 u96 96),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2334 45),(R Z5870 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3038,(R (R Z6857 u68 68) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z906,(R Z4470 u96 96),Z906,Z906⟩,⟨(R Z1817 u103 103),(R Z5478 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),(R (R Z6168 u64 64) u71 71),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7133 u71 71),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4611 u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1996 39),(R Z5598 u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2678 u124 124),Z6548,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3617,(R Z7551 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3855,Z7846,(R u1 Z90 1)⟩,⟨(R u28 Z1418 28),(R Z5264 u96 96),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2242,(R Z5748 u96 96),Z2242,Z2242⟩,⟨(R Z2887 u104 104),(R Z6707 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z557,Z4306,Z557,Z557⟩,⟨(R u93 Z1590 93),Z5384,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),(R Z5994 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u28 Z3062 28),(R (R Z6888 u70 70) u71 71),(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨Z943,(R Z4517 u96 96),Z943,Z943⟩,⟨Z1833,Z5508,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R Z6232 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,(R (R Z7162 u64 64) u71 71),Z3353,Z3353⟩⟩,⟨⟨(R u88 Z1175 88),Z4668,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2056 u8 8),Z5639,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2749,Z6578,Z2749,Z2749⟩,⟨Z3656,(R Z7622 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1468 29),Z5308,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2270,Z5798,Z2270,Z2270⟩,⟨Z2962,(R (R (R Z6747 u64 64) u68 68) u71 71),Z2962,Z2962⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4354,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5411,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6024 u68 68),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),(R Z6994 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z985,(R (R Z4541 u96 96) u124 124),Z985,Z985⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5535 u96 96),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2591 49),Z6368,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3460,Z7358,Z3460,Z3460⟩⟩,⟨⟨Z1254,(R Z4711 u124 124),Z1254,Z1254⟩,⟨Z2154,(R Z5659 u96 96),Z2154,Z2154⟩,⟨Z2778,(R Z6603 u104 104),Z2778,Z2778⟩,⟨Z3710,Z7750,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7799 u104 104),(R u65 Z21 65)⟩,⟨Z1352,Z5198,Z1352,Z1352⟩,⟨Z2186,(R Z5712 u96 96),Z2186,Z2186⟩,⟨Z2828,Z6640,Z2828,Z2828⟩⟩,⟨⟨Z455,Z4234,Z455,Z455⟩,⟨(R u93 Z1496 93),(R Z5341 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R Z5850 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3002,(R Z6839 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4416,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u39 Z1770 39),(R Z5454 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2508 113),(R Z6136 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3259,(R (R Z7060 u71 71) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4580 u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5577,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2648,(R Z6448 u64 64),Z2648,Z2648⟩,⟨Z3536,Z7525,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R Z7829 u64 64),(R u1 Z39 1)⟩,⟨Z1403,Z5238,Z1403,Z1403⟩,⟨Z2219,(R Z5736 u96 96),Z2219,Z2219⟩,⟨(R (R Z2865 u24 24) u64 64),Z6674,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z512,(R Z4271 u96 96),Z512,Z512⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5369 u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5958 u68 68) u71 71),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3044,(R Z6863 u68 68),Z3044,Z3044⟩⟩,⟨⟨Z922,Z4487,Z922,Z922⟩,⟨Z1821,(R Z5491 u124 124),Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z6184,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3319,(R Z7141 u71 71),Z3319,Z3319⟩⟩,⟨⟨(R u88 Z1134 88),Z4619,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u39 Z2001 39),(R Z5603 u96 96),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2682 49),Z6559,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3632,Z7559,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 Z1422 28),Z5273,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u12 Z2249 12),(R Z5752 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u49 Z2902 49),(R (R Z6714 u68 68) u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4325 u96 96),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1594 93),Z5388,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6000 u68 68) u104 104),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u28 Z3072 28),(R (R Z6897 u70 70) u71 71),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨Z958,(R Z4527 u96 96),Z958,Z958⟩,⟨Z1837,(R Z5518 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R Z6264 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,Z7181,Z3373,Z3373⟩⟩,⟨⟨(R Z1200 u71 71),Z4679,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2107,Z5646,Z2107,Z2107⟩,⟨Z2757,Z6584,Z2757,Z2757⟩,⟨Z3679,Z7734,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4194,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 Z1474 29),(R Z5316 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5803,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2970,(R Z6766 u68 68),Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4364,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1734,(R Z5416 u124 124),Z1734,Z1734⟩,⟨(R u80 Z2468 80),(R Z6046 u70 70),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3205,(R Z7003 u70 70),Z3205,Z3205⟩⟩,⟨⟨(R u28 Z991 28),(R Z4546 u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u109 Z1906 109),(R (R Z5539 u96 96) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),Z6380,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,(R Z7371 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1281 93),Z4716,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,(R Z5669 u124 124),Z2159,Z2159⟩,⟨Z2782,(R Z6608 u104 104),Z2782,Z2782⟩,⟨Z3719,Z7761,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R Z7805 u104 104),(R u65 Z25 65)⟩,⟨(R Z1356 u92 92),(R Z5205 u124 124),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2197,(R Z5716 u96 96),Z2197,Z2197⟩,⟨(R Z2836 u103 103),Z6648,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4243 u124 124),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1501 29),Z5351,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z5858,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3009,(R Z6844 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4428 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1799,(R Z5459 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2512 113),(R Z6146 u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3292,(R Z7089 u71 71),Z3292,Z3292⟩⟩,⟨⟨(R u93 Z1076 93),Z4595,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1981 39),(R Z5581 u124 124),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2652,(R Z6538 u104 104),Z2652,Z2652⟩,⟨Z3575,(R Z7538 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R Z7836 u64 64),(R u1 Z43 1)⟩,⟨(R Z1408 u92 92),(R Z5247 u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2225,(R (R Z5740 u96 96) u124 124),Z2225,Z2225⟩,⟨(R u88 Z2870 88),Z6682,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u12 Z521 12),Z4280,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1556 29),Z5373,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),(R Z5966 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3048 u124 124),(R Z6870 u68 68),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z929,(R Z4502 u124 124),Z929,Z929⟩,⟨Z1825,(R Z5496 u124 124),Z1825,Z1825⟩,⟨(R u49 Z2529 49),Z6208,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3327,(R (R Z7147 u71 71) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z1160,Z4656,Z1160,Z1160⟩,⟨(R u39 Z2032 39),(R Z5607 u96 96),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2714 113),(R Z6567 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3641,Z7599,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z1426 28),Z5279,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u12 Z2255 12),(R Z5776 u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u113 Z2933 113),(R (R Z6725 u68 68) u70 70),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4329,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1659,Z5403,Z1659,Z1659⟩,⟨(R u109 Z2411 109),(R Z6008 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6946 u70 70),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z967,(R Z4532 u96 96),Z967,Z967⟩,⟨Z1846,Z5523,Z1846,Z1846⟩,⟨(R u49 Z2576 49),Z6276,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3405,(R Z7267 u104 104),Z3405,Z3405⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4687,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u109 Z2121 109),(R Z5650 u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2769,Z6591,Z2769,Z2769⟩,⟨Z3688,(R Z7741 u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4203,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1484 93),Z5325,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),(R Z5808 u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2989,(R (R Z6778 u64 64) u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4379 u96 96),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1749,Z5424,Z1749,Z1749⟩,⟨(R u80 Z2477 80),(R Z6074 u70 70),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3209,(R (R Z7010 u70 70) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u28 Z998 28),(R Z4551 u96 96),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1934,Z5547,Z1934,Z1934⟩,⟨(R u113 Z2615 113),(R Z6400 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3491,Z7379,Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1293 93),(R Z4722 u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,Z5679,Z2170,Z2170⟩,⟨Z2786,(R Z6614 u104 104),Z2786,Z2786⟩,⟨Z3729,(R Z7772 u104 104),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,(R (R Z7814 u64 64) u104 104),(R u65 Z30 65)⟩,⟨Z1360,(R Z5219 u124 124),Z1360,Z1360⟩,⟨Z2205,(R Z5721 u96 96),Z2205,Z2205⟩,⟨Z2840,Z6654,Z2840,Z2840⟩⟩,⟨⟨Z495,Z4248,Z495,Z495⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5358,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2330 45),(R Z5863 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3018,(R Z6850 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨(R Z1812 u103 103),(R Z5463 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),(R Z6156 u71 71),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3311 u124 124),(R (R Z7099 u71 71) u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z1091,Z4602,Z1091,Z1091⟩,⟨(R u39 Z1986 39),(R Z5587 u96 96),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2673,Z6543,Z2673,Z2673⟩,⟨Z3596,(R Z7542 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3845,(R Z7841 u64 64),(R u65 Z70 65)⟩,⟨Z1412,(R Z5259 u96 96),Z1412,Z1412⟩,⟨Z2237,(R (R Z5744 u96 96) u124 124),Z2237,Z2237⟩,⟨Z2877,Z6692,Z2877,Z2877⟩⟩,⟨⟨Z551,Z4298,Z551,Z551⟩,⟨(R u29 Z1566 29),(R Z5379 u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,(R Z5978 u68 68),Z2382,Z2382⟩,⟨Z3054,(R (R Z6877 u64 64) u68 68),Z3054,Z3054⟩⟩,⟨⟨Z934,Z4510,Z934,Z934⟩,⟨Z1829,(R Z5503 u124 124),Z1829,Z1829⟩,⟨(R u113 Z2549 113),Z6220,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,(R Z7154 u71 71),Z3337,Z3337⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4662 u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z2038 39),Z5619,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2736,(R Z6572 u104 104),Z2736,Z2736⟩,⟨Z3651,Z7614,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3880,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5295 u124 124),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u12 Z2261 12),(R Z5783 u124 124),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2947,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2947,Z2947⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4344,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5407,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2424 109),(R Z6016 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6954 u70 70),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z980,(R Z4536 u96 96),Z980,Z980⟩,⟨(R Z1865 u104 104),Z5530,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2587 49),Z6350,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3454,Z7285,Z3454,Z3454⟩⟩,⟨⟨(R u88 Z1240 88),(R Z4699 u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2138,(R Z5654 u96 96),Z2138,Z2138⟩,⟨Z2774,(R Z6598 u64 64),Z2774,Z2774⟩,⟨Z3703,(R Z7746 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4215,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1488 93),Z5330,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R Z5815 u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2993 u124 124),(R Z6800 u68 68),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4395,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1756,Z5430,Z1756,Z1756⟩,⟨(R u49 Z2492 49),(R Z6084 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3235 u64 64),(R (R Z7021 u64 64) u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1005,Z4564,Z1005,Z1005⟩,⟨Z1943,Z5557,Z1943,Z1943⟩,⟨Z2628,Z6424,Z2628,Z2628⟩,⟨Z3500,Z7492,Z3500,Z3500⟩⟩,⟨⟨(R u28 Z1321 28),(R Z4727 u124 124),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2177,(R Z5699 u124 124),Z2177,Z2177⟩,⟨(R u39 Z2797 39),(R (R Z6626 u64 64) u104 104),(R u39 Z2797 39),(R u39 Z2797 39)⟩,⟨Z3738,(R Z7781 u64 64),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R Z7793 u64 64),(R u1 Z18 1)⟩,⟨Z1342,Z5194,Z1342,Z1342⟩,⟨Z2183,(R Z5708 u96 96),Z2183,Z2183⟩,⟨Z2815,Z6634,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z434 65),Z4228,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),Z5336,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z5846,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2998 u124 124),(R Z6812 u68 68),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4412 u124 124),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1762,(R Z5443 u96 96),Z1762,Z1762⟩,⟨(R u49 Z2505 49),(R Z6120 u71 71),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3245,(R Z7046 u71 71),Z3245,Z3245⟩⟩,⟨⟨(R u88 Z1028 88),Z4575,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1971 u104 104),Z5573,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2645,Z6436,Z2645,Z2645⟩,⟨Z3527,(R Z7500 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,Z7825,(R u1 Z36 1)⟩,⟨Z1380,(R Z5232 u124 124),Z1380,Z1380⟩,⟨Z2213,(R Z5733 u96 96),Z2213,Z2213⟩,⟨(R Z2861 u64 64),Z6668,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z509 u76 76),Z4256,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5366 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),(R Z5872 u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3041,(R (R Z6858 u68 68) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z907,(R Z4471 u96 96),Z907,Z907⟩,⟨Z1818,Z5479,Z1818,Z1818⟩,⟨Z2522,Z6170,Z2522,Z2522⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7137 u71 71) u104 104),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u88 Z1122 88),(R Z4612 u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u39 Z1998 39),(R Z5599 u96 96),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2679 u124 124),Z6550,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3618,Z7552,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3857,(R Z7848 u64 64),(R u1 Z91 1)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5265 u96 96) u124 124),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2245,(R Z5749 u96 96),Z2245,Z2245⟩,⟨Z2893,(R Z6708 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z558,Z4308,Z558,Z558⟩,⟨(R u93 Z1591 93),Z5385,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5995 u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3066,(R (R Z6892 u70 70) u71 71),Z3066,Z3066⟩⟩,⟨⟨Z953,(R Z4519 u96 96),Z953,Z953⟩,⟨Z1834,(R Z5510 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2554 113),Z6240,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,(R Z7165 u71 71),Z3357,Z3357⟩⟩,⟨⟨(R u88 Z1178 88),Z4671,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2083,(R Z5640 u124 124),Z2083,Z2083⟩,⟨Z2750,Z6579,Z2750,Z2750⟩,⟨Z3672,Z7625,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3885,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 Z1470 29),Z5309,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2273,(R Z5799 u124 124),Z2273,Z2273⟩,⟨Z2965,(R Z6748 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4356,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1712,(R Z5412 u124 124),Z1712,Z1712⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6026 u64 64) u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3183,(R Z6995 u70 70),Z3183,Z3183⟩⟩,⟨⟨Z986,(R (R Z4542 u96 96) u124 124),Z986,Z986⟩,⟨Z1871,(R Z5536 u96 96),Z1871,Z1871⟩,⟨(R u113 Z2602 113),(R Z6372 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,(R Z7362 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u29 Z1255 29),(R Z4712 u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R (R Z5660 u96 96) u124 124),Z2156,Z2156⟩,⟨Z2779,(R Z6604 u104 104),Z2779,Z2779⟩,⟨Z3715,(R Z7753 u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R (R Z7802 u64 64) u104 104),(R u65 Z22 65)⟩,⟨Z1353,Z5199,Z1353,Z1353⟩,⟨Z2187,(R Z5713 u96 96),Z2187,Z2187⟩,⟨Z2831,Z6643,Z2831,Z2831⟩⟩,⟨⟨Z459,Z4238,Z459,Z459⟩,⟨(R u93 Z1498 93),Z5342,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),(R Z5851 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3005,(R (R Z6840 u68 68) u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4419,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u39 Z1782 39),(R Z5455 u96 96),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2509 113),(R (R Z6138 u71 71) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3260,(R Z7082 u71 71),Z3260,Z3260⟩⟩,⟨⟨(R u29 Z1056 29),Z4584,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1975 u70 70),(R Z5578 u124 124),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2649,Z6534,Z2649,Z2649⟩,⟨Z3540,(R Z7531 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7830,(R u1 Z40 1)⟩,⟨Z1405,Z5243,Z1405,Z1405⟩,⟨Z2221,(R Z5737 u96 96),Z2221,Z2221⟩,⟨(R (R Z2866 u24 24) u64 64),Z6676,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4272 u96 96),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1553,(R (R Z5370 u96 96) u124 124),Z1553,Z1553⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5960 u68 68) u71 71),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3045,(R Z6865 u68 68),Z3045,Z3045⟩⟩,⟨⟨Z923,Z4491,Z923,Z923⟩,⟨Z1822,Z5492,Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z6194,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3320,(R (R Z7144 u64 64) u71 71),Z3320,Z3320⟩⟩,⟨⟨(R u88 Z1136 88),Z4620,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u39 Z2002 39),(R Z5604 u96 96),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2705,Z6563,Z2705,Z2705⟩,⟨Z3633,(R Z7563 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u28 (R u12 Z1423 12) 28),(R Z5274 u124 124),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2250,Z5757,Z2250,Z2250⟩,⟨(R u49 Z2907 49),(R (R Z6718 u68 68) u70 70),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4326 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1595 93),Z5389,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6002 u68 68),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3105,(R (R (R Z6900 u64 64) u70 70) u71 71),Z3105,Z3105⟩⟩,⟨⟨Z959,(R Z4528 u96 96),Z959,Z959⟩,⟨Z1838,Z5519,Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6268,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,(R Z7187 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u88 Z1228 88),Z4680,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z2110 109),(R Z5647 u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2762,Z6586,Z2762,Z2762⟩,⟨Z3680,Z7735,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z4196,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u29 Z1476 29),Z5321,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5804 u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2978,(R Z6770 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4368,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1735,Z5418,Z1735,Z1735⟩,⟨(R u80 Z2471 80),(R Z6064 u70 70),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3206,(R Z7005 u70 70),Z3206,Z3206⟩⟩,⟨⟨Z992,(R Z4547 u96 96),Z992,Z992⟩,⟨(R Z1920 u103 103),(R Z5540 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2612 113),Z6382,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,(R Z7372 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1286 93),Z4718,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2162,Z5675,Z2162,Z2162⟩,⟨Z2783,(R Z6610 u104 104),Z2783,Z2783⟩,⟨Z3721,(R Z7769 u104 104),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,(R (R Z7807 u64 64) u104 104),(R u65 Z26 65)⟩,⟨(R Z1357 u92 92),Z5206,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2198,(R Z5718 u96 96),Z2198,Z2198⟩,⟨(R Z2837 u103 103),(R Z6650 u64 64),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4244 u124 124),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 Z1502 29),(R Z5352 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R Z5860 u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3011,(R (R Z6847 u64 64) u68 68),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4436,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1800,(R Z5460 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2513 113),(R Z6148 u71 71),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3293,(R Z7091 u71 71),Z3293,Z3293⟩⟩,⟨⟨(R u93 Z1077 93),Z4596,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1982 39),(R Z5584 u124 124),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2653,(R Z6539 u104 104),Z2653,Z2653⟩,⟨Z3589,(R Z7539 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7838,(R u1 Z44 1)⟩,⟨(R Z1409 u92 92),Z5249,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2231,(R Z5741 u96 96),Z2231,Z2231⟩,⟨Z2871,Z6683,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z522 12),Z4288,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1557 29),Z5375,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),(R Z5968 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3049 u124 124),(R Z6871 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z931,(R Z4503 u124 124),Z931,Z931⟩,⟨Z1826,Z5497,Z1826,Z1826⟩,⟨(R u49 Z2530 49),Z6212,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,(R (R Z7150 u71 71) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z1165,Z4658,Z1165,Z1165⟩,⟨(R u39 Z2033 39),Z5611,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u113 Z2719 113),(R Z6568 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3642,Z7601,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5281,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u12 Z2257 12),Z5777,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u113 Z2934 113),(R (R Z6734 u68 68) u71 71),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4332,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5404,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),(R Z6010 u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6949 u70 70),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z969,(R Z4533 u96 96),Z969,Z969⟩,⟨Z1847,Z5526,Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z6280,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3434,Z7272,Z3434,Z3434⟩⟩,⟨⟨(R u88 Z1234 88),Z4691,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z2122 109),(R Z5651 u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2770,Z6592,Z2770,Z2770⟩,⟨Z3690,(R Z7742 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u39 Z318 39),(R Z4210 u96 96),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1485 93),Z5327,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),(R Z5811 u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2990,(R Z6793 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z724,(R Z4380 u96 96),Z724,Z724⟩,⟨Z1750,Z5425,Z1750,Z1750⟩,⟨(R u80 Z2480 80),(R Z6076 u70 70),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3211,(R (R (R Z7015 u64 64) u70 70) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z999,(R Z4552 u96 96),Z999,Z999⟩,⟨Z1936,(R Z5548 u124 124),Z1936,Z1936⟩,⟨(R u113 Z2616 113),Z6412,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R Z7382 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1304,(R Z4723 u124 124),Z1304,Z1304⟩,⟨Z2171,(R Z5690 u124 124),Z2171,Z2171⟩,⟨Z2787,(R Z6616 u104 104),Z2787,Z2787⟩,⟨Z3733,(R (R Z7775 u64 64) u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,Z7819,(R u65 Z31 65)⟩,⟨(R u28 Z1368 28),Z5220,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2209,(R (R Z5722 u96 96) u124 124),Z2209,Z2209⟩,⟨Z2841,Z6656,Z2841,Z2841⟩⟩,⟨⟨Z505,Z4250,Z505,Z505⟩,⟨(R u29 Z1507 29),Z5359,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z5865,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3021,(R Z6852 u68 68),Z3021,Z3021⟩⟩,⟨⟨Z895,Z4455,Z895,Z895⟩,⟨(R Z1813 u103 103),(R Z5470 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),(R Z6160 u71 71),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7101 u71 71),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z1095,Z4604,Z1095,Z1095⟩,⟨(R u39 Z1987 39),Z5588,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2675 u124 124),Z6544,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3613,(R Z7543 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3849,(R Z7842 u64 64),(R u65 Z71 65)⟩,⟨(R u28 Z1414 28),(R Z5261 u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2238,(R Z5745 u96 96),Z2238,Z2238⟩,⟨(R u88 Z2879 88),Z6696,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z554,Z4300,Z554,Z554⟩,⟨(R u29 Z1567 29),Z5380,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R Z5980 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u28 Z3056 28),(R Z6879 u68 68),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨Z936,(R Z4513 u96 96),Z936,Z936⟩,⟨Z1830,Z5505,Z1830,Z1830⟩,⟨(R u113 Z2550 113),Z6224,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,(R (R Z7157 u64 64) u71 71),Z3339,Z3339⟩⟩,⟨⟨(R Z1171 u24 24),(R Z4663 u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2042,(R Z5622 u124 124),Z2042,Z2042⟩,⟨Z2742,Z6574,Z2742,Z2742⟩,⟨Z3652,(R Z7617 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3881,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u28 Z1431 28),(R Z5300 u124 124),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u12 Z2262 12),Z5785,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2957,(R (R Z6741 u68 68) u71 71),Z2957,Z2957⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4347,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5408,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,(R Z6018 u68 68),Z2435,Z2435⟩,⟨Z3158,(R Z6955 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z982,(R Z4538 u96 96),Z982,Z982⟩,⟨(R (R Z1866 u68 68) u104 104),Z5531,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2588 49),Z6352,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3455,(R Z7312 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z4700 u124 124),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2140,(R Z5656 u96 96),Z2140,Z2140⟩,⟨Z2775,(R Z6599 u64 64),Z2775,Z2775⟩,⟨Z3706,(R (R Z7747 u64 64) u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4216,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1489 93),Z5331,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z5816,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2994 u124 124),(R Z6801 u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4396,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1757,(R Z5432 u96 96),Z1757,Z1757⟩,⟨(R u49 Z2493 49),(R Z6088 u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3237,(R Z7023 u70 70),Z3237,Z3237⟩⟩,⟨⟨(R u28 Z1009 28),Z4567,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1945,Z5558,Z1945,Z1945⟩,⟨Z2639,Z6426,Z2639,Z2639⟩,⟨Z3501,(R Z7493 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u28 Z1322 28),(R Z4728 u124 124),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2178,(R Z5702 u124 124),Z2178,Z2178⟩,⟨Z2802,(R (R Z6627 u64 64) u104 104),Z2802,Z2802⟩,⟨Z3739,Z7784,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28612 ok28612)

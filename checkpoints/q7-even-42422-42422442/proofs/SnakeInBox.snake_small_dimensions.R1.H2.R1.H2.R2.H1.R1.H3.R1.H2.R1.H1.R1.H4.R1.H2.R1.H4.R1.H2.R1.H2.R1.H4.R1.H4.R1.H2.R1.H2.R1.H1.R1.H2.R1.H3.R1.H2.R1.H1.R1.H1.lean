import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s26918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 9003056061838852423768) (lf 57349)) (node (lf 1351843) (lf 954875276826345539) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9298077842039919706156) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8781289767206029213708) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055082509) (lf 10470015004) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1135019264740130892) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 9076680867865308987406) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 86321931657349) (lf 16107044899) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 116561118134336) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834291348) (lf 16845553686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880275) (lf 135249997512726) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252200188107210760) (lf 963857187447791646) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548467) (lf 819738703521300504) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 14496784472) (lf 1827019) (lf 1827019)) (node (lf 1139548161054572732) (lf 9076680886557006659632) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1135023665269669972) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 963865986225324078) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 7231862344203410636812) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 98967589650476) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322848423588720623630) (lf 16845438984) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 9298226494919463764140) (lf 792714901499150356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47830836387863) (lf 900803493190197272) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 117661435084876) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108004270019068054) (lf 747687708499165220) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1135041812513849524) (lf 972878680487821344) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972878684850651272) (lf 963864884029186092) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575917) (lf 7896161310237346398232) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 5460866824533992112136) (lf 8389369885) (lf 8389369885)) (node (lf 925793) (lf 129754720993336) (lf 925793) (lf 925793)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 138546921832515) (lf 15637733541) (lf 15637733541)) (node (lf 119310502109321) (lf 7896107283534492270646) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 127552744914956) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863667727) (lf 10469531676) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 112161863598126) (lf 1450033) (lf 1450033)) (node (lf 7718215763) (lf 1071941932861472780) (lf 7718215763) (lf 7718215763)) (node (lf 131407344877742) (lf 9002893894868871446548) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 774704902311346204) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 131955757547606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1130538757541249062) (lf 5973385289) (lf 5973385289)) (node (lf 974965) (lf 1062963868517138464) (lf 974965) (lf 974965))) (node (node (lf 121506572181645) (lf 1080962874132160564) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 7527046288075924013086) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 6789077433839769534472) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 127556503011396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 15637880969) (lf 138548666662936) (lf 15637880969) (lf 15637880969)) (node (lf 1679437) (lf 9298239982621621616704) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 828740400520101902) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 12885450816) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 131953475846196) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400518164) (lf 85222083526676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7583965233) (lf 6789140491931134230550) (lf 7583965233) (lf 7583965233))) (node (node (lf 31338296188951) (lf 1134992876326379548) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953526455) (lf 7526983234382605828120) (lf 12953526455) (lf 12953526455)) (node (lf 1008925627905540248) (lf 1130534360702631992) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 860249) (lf 130852890460196) (lf 860249) (lf 860249))) (node (node (lf 18144022470681) (lf 963877535526600768) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 107761266884616) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490077) (lf 129756868477016) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 9076897090125446414440) (lf 1106053)) (node (lf 1351717) (lf 112158642372675) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 7896026214343152943150) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 81373255860236) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3309929) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 100066161770526) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 1135023662786642004) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 8781623034677966864398) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626117) (lf 16912769148) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 138551351017536) (lf 134702322573461) (lf 134702322573461)) (node (lf 12617996333166656897046) (lf 1107970730551590934) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7852679253) (lf 828752495148040224) (lf 7852679253) (lf 7852679253))) (node (node (lf 119307280507029) (lf 1134993975838007326) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564851) (lf 864774699795087384) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 15838961772) (lf 2056403) (lf 2056403)) (node (lf 1040509) (lf 129754184122416) (lf 1040509) (lf 1040509)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 116556688949315) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745221) (lf 9298023803242437673012) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 91268860657676) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 112161729380396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 1130537656016338952) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574767) (lf 1062930883167911956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84022336846697872777953286) (lf 963853888912908312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 13691240524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 16845668388) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 936856480001851424) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302683) (lf 918841538044854318) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 711654511487467548) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 7969624018563054534664) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 8707800052675719594040) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 94568200896536) (lf 12416508041) (lf 12416508041)) (node (lf 128107668906121) (lf 1135007170112225334) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 8707836057283482812428) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 13087522846) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446957) (lf 123156980039726) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309215443) (lf 738675560569667598) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 127553281785876) (lf 7584211049) (lf 7584211049))) (node (node (lf 6715326495144419672198) (lf 810733699330375708) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 138553498501216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 11812429872) (lf 53332287234073) (lf 53332287234073)) (node (lf 974953) (lf 96768029491236) (lf 974953) (lf 974953))) (node (node (lf 990895282651873420) (lf 963870381587324982) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 864777995108745246) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 828737101985218568) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 135253084520516) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279761125512) (lf 95667980976156) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388872717) (lf 9298077857433082495048) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 1098956382188863502) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496403) (lf 13690830915) (lf 15944596496403) (lf 15944596496403)) (node (lf 1080969475564880044) (lf 109963377180726) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134705007239381) (lf 828747553519894548) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507191877809) (lf 9002803823975835500566) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48932092846103) (lf 107212853723164) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288703129) (lf 774702707247513624) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 13154607172) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 9002803832771928522790) (lf 1024123) (lf 1024123))) (node (node (lf 53328528793625) (lf 105561572532288) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362477601) (lf 9297969755648862617644) (lf 4362477601) (lf 4362477601)) (node (lf 827427) (lf 114358336749576) (lf 827427) (lf 827427)) (node (lf 3440927) (lf 129757942218856) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3506479) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 131948912164931) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 7527136368864564609070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 738667307118886924) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 10603839518) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 698134917183275016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 9003083042754686468110) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6641530511650192507012) (lf 1032259) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 116561655005256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415315) (lf 101165472088096) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 1071947978161569824) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094446217) (lf 783720904101576748) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 900803496814116888) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 16375832692) (lf 1810525) (lf 1810525)) (node (lf 1040497) (lf 9076897059339120836656) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1409392645) (lf 1409392645)) (node (lf 12282290311) (lf 1135024766928781398) (lf 12282290311) (lf 12282290311)) (node (lf 48933703852041) (lf 9298059832039456702516) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 7231952416195958210572) (lf 15369543845) (lf 15369543845))) (node (node (lf 918820095354028164) (lf 3473791) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015105872015) (lf 123156845821996) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434569) (lf 738675560435449868) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438094895) (lf 9002803822876323872788) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118207768879251) (lf 1134996726496591896) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957911) (lf 16107044942) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 1098968479434702884) (lf 6510288983) (lf 6510288983)) (node (lf 135805995245751) (lf 1071964470836232224) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 18143888187405) (lf 1135002771931029550) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 9298023790048298139676) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 9002650693891923230728) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 8781695115361749106744) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 105563317338136) (lf 11879620745) (lf 11879620745)) (node (lf 1044953874766045320) (lf 8265060184905422045248) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7584161865) (lf 6051198666989325418510) (lf 7584161865) (lf 7584161865))) (node (node (lf 95667109314694) (lf 11678277678) (lf 95667109314694) (lf 95667109314694)) (node (lf 1369155863667154990) (lf 100067638165556) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1744981) (lf 882783600545136654) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 9002983966861419020308) (lf 7584194665) (lf 7584194665))) (node (node (lf 7896026205551489900678) (lf 918820090991370268) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 16912466044) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764553) (lf 1130531061630828592) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986815033) (lf 9002839860469435924516) (lf 7986815033) (lf 7986815033))) (node (node (lf 86441664234464075638292494) (lf 1135007172595253302) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341871) (lf 9298059819944828796958) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1044909887320227848) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 8707836088069808390212) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188989884648439812) (lf 3391835) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11745468587) (lf 109961632350236) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 954873080621727816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 7231862345302922264590) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801155093) (lf 1597518) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 117659958689846) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771093) (lf 936833944576983060) (lf 134704738771093) (lf 134704738771093)) (node (lf 132506789224625) (lf 9076626829067826954262) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31337759285257) (lf 810737553727979550) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 783709903281045528) (lf 516157) (lf 516157)) (node (lf 680011) (lf 1071964473856475204) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 9076680881059448520742) (lf 2056435) (lf 2056435))) (node (node (lf 53330676293661) (lf 954873077803057219) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624304824) (lf 7527136367765052981292) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 134149546344456) (lf 1925349) (lf 1925349)) (node (lf 3244321) (lf 134156257230956) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1597575) (lf 3260721) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 13087260750) (lf 12148056197) (lf 12148056197)) (node (lf 7822338331541218279556) (lf 9298059828740921819182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 936825693675978764) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 3252619) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709976289488486540) (lf 131951999451166) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028331806795) (lf 85221278220296) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298240007368016167116) (lf 6789077440436839301140) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957683957892) (lf 734173610880778264) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 138551887888456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 2056224) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 1071953475719790624) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972861642219094152) (lf 918828892922937388) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056363) (lf 963853888912998424) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 1130538760896692312) (lf 8389369941) (lf 8389369941)) (node (lf 1024113) (lf 9076680890955053170744) (lf 1024113) (lf 1024113)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1135039055815114819) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013061) (lf 1080962875072053300) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 9076626823570268815372) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707908) (lf 10939990040) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8781442908838841073806) (lf 98967723868206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131955422757064) (lf 936833944040112140) (lf 131955422757064) (lf 131955422757064)) (node (lf 1080995317913796782) (lf 9002839851673342902292) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615582834823) (lf 107212585287704) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 131955623329876) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 936839992360697894) (lf 5973401625) (lf 5973401625)) (node (lf 135805928128694) (lf 15838576672) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 85837127663781805736280084) (lf 918841538447507508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058205) (lf 8265042150715703230492) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 81372987424776) (lf 6510338135) (lf 6510338135)) (node (lf 3383707) (lf 9076870042139403075640) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3375445) (lf 1543626759) (lf 1543626759)) (node (lf 15637717129) (lf 116558433779736) (lf 15637717129) (lf 15637717129)) (node (lf 99740291179273090748661770) (lf 954868682575216704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145189) (lf 9076473702282449567758) (lf 16175145189) (lf 16175145189))) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 12080234548) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632900) (lf 1044920335231418382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 828744798566613014) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13745439023113) (lf 954848888547205148) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 702645109988229144) (lf 3825639449) (lf 3825639449)) (node (lf 123709622493337) (lf 882806692436803640) (lf 123709622493337) (lf 123709622493337)) (node (lf 958521) (lf 114360215797796) (lf 958521) (lf 958521))) (node (node (lf 855771350710796430) (lf 900827140743299136) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 9298239963929923944478) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961617) (lf 101164197019656) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375389) (lf 129756331606096) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10268778631) (lf 3539291) (lf 10268778631) (lf 10268778631)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 9298239987019668127816) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 7969822180245194080270) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308920467) (lf 12214845494) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 1130537656821645332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111830139851395719213236274) (lf 114359276273686) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 48930482233353) (lf 878307491057238046) (lf 48930482233353) (lf 48930482233353)) (node (lf 516147) (lf 7379508360984463310872) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1130538759554515012) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 101166881374256) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10625756967207516225560) (lf 1135017070347386952) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 565315) (lf 7896107278036934131756) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 8560262102494514708488) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 8560262142076933308496) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 9076843038133824847960) (lf 155653)) (node (lf 1368227) (lf 963882476215304259) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 1080958476085739564) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 9076437672385918910476) (lf 1925315) (lf 1925315))) (node (node (lf 13490004101) (lf 3309923) (lf 13490004101) (lf 13490004101)) (node (lf 59926672416805) (lf 94568603549726) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 1080981565829988430) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 135249460641806) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339658901) (lf 16107462768) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864341) (lf 117660629778496) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 972862741730230294) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 9076770944255903072278) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107194376) (lf 1080950779504255006) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548459) (lf 7379562404179991855128) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 16846094424) (lf 2056415) (lf 2056415)) (node (lf 1139548160517701820) (lf 114361021104176) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1135023662652096579) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 1080959576537169966) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 90169349013516) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121271134789636) (lf 3473789) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 61026184060943) (lf 100067101294636) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 936833943771676680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007367613317292) (lf 828743699054985236) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 47832447000599) (lf 918817891968114712) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508503) (lf 123158993305676) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568621101206) (lf 792723704772952100) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1103514964915290292) (lf 1062950674377408544) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 237595) (lf 107213927465004) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 954846692342661144) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 5534653800828964536328) (lf 15101305045) (lf 15101305045)) (node (lf 925761) (lf 130854232637496) (lf 925761) (lf 925761)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 138551552360572) (lf 12416589991) (lf 12416589991)) (node (lf 128107668971721) (lf 900819989488533558) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 129751768203276) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448981879698046982) (lf 13087506460) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 11677581358) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 698139315632504846) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 9076680871163843870740) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488007) (lf 783715955829489692) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 138552827412566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 1130504673351368752) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986913385) (lf 1044953867785797664) (lf 7986913385) (lf 7986913385))) (node (node (lf 846763051944411276) (lf 1135006073083625524) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 7084369466302363254814) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 82472499068936) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 129755526299716) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 828759099600830600) (lf 10201579544) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 1135012667670364224) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 9529720846) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 138550545711156) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530437) (lf 738675560972320788) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107241) (lf 90170020102166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48930482233367) (lf 1135014318951071772) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719513) (lf 711652309242986520) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627771322520) (lf 1130537659237564472) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 860217) (lf 134151425392676) (lf 860217) (lf 860217))) (node (node (lf 35736342749213) (lf 1008913531800387648) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737953509409) (lf 7527082324569524437036) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709958062288) (lf 7674728314962298044424) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522845) (lf 130856380121176) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 112163273293900) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412128261) (lf 9297978763947629002798) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 7969660049559096819724) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577771) (lf 105563719991326) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629901) (lf 1080981566769725526) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 9076770939857856561166) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108525670533) (lf 16912449603) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 12885934144) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1107967979960582166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 11006148640) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094462601) (lf 89620801896478) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564843) (lf 7822320290746845429784) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 16846258284) (lf 1728667) (lf 1728667)) (node (lf 8523849841) (lf 135251742343216) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 116561319805012) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 864790092957876276) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 96766418878476) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943849737030778894) (lf 11543363628) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 1130538755527983112) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856700463) (lf 1098959680723746836) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84023517546404981246148614) (lf 1008913529116033048) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 14227767374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 972867689868099620) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800631) (lf 972885277557686304) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269907) (lf 107214061289518) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 7527046286976412385308) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 78074452492296) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 8560262128882793775160) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 15637880999) (lf 95667712540696) (lf 15637880999) (lf 15637880999)) (node (lf 972891882211803272) (lf 8855337980866691924032) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16577781927) (lf 8781695091172493295628) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 11544059948) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369129474381430828) (lf 131953073193006) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134419) (lf 747682759824424974) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 129752305074196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7895918115861830975622) (lf 819740898585133084) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 15033417824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 16845766704) (lf 6510288921) (lf 6510288921)) (node (lf 974937) (lf 7969786163542802956324) (lf 974937) (lf 974937))) (node (node (lf 8117414155484147122316) (lf 963877534855512118) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 8855301933377975222302) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 882780298318970888) (lf 15101321431) (lf 15101321431)) (node (lf 3260685) (lf 7969930296323065118788) (lf 3260685) (lf 3260685)))) (node (node (node (lf 747680011046158471) (lf 3490135) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1044936280432230536) (lf 98966515908636) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 59928820162573) (lf 1135017065582280776) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 6125057700878335901710) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509587) (lf 13691805772) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 112162400469046) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 882790749048438804) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057856721) (lf 9076590800270807924758) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18143619751945) (lf 774708756708950046) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 7084333434206809341976) (lf 12416622745) (lf 12416622745)) (node (lf 778323) (lf 16845930564) (lf 778323) (lf 778323)) (node (lf 1040507) (lf 9076590809066900946982) (lf 1040507) (lf 1040507))) (node (node (lf 53330676293663) (lf 107215269642304) (lf 53330676293663) (lf 53330676293663)) (node (lf 96716463925156082222497824) (lf 810742499382820908) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 876647) (lf 118756383326216) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 134155988795496) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 12148121765) (lf 138546787237955) (lf 12148121765) (lf 12148121765)) (node (lf 117111747322053) (lf 7822284274044454305838) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 792710503452639244) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 116558836432926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 698136016694919176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 9076870019049658892302) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822122132367603810436) (lf 1597566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 117661166649416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 107756703186971) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576213) (lf 882802288551657504) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119307280490633) (lf 878297596391964716) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466523) (lf 918817892102406168) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 16846323828) (lf 6510321749) (lf 6510321749)) (node (lf 1040481) (lf 107764488110136) (lf 1040481) (lf 1040481)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 117656200593475) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 900818889976905780) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 101164465455116) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891447050372) (lf 3506559) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 131952938975276) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 747682759690207244) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090799) (lf 101165002326036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87421443301511) (lf 1134990677303123992) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091735) (lf 16912449614) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348761) (lf 882796796832153638) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805189939383) (lf 13959299104) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 51129505521685) (lf 1135014320159031342) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953559197) (lf 864776898818342940) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 5534689829625983565832) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 9003056044246666379320) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 1006706695) (lf 1006706695)) (node (lf 15637815461) (lf 109961363914776) (lf 15637815461) (lf 15637815461)) (node (lf 8560262142083443753096) (lf 9298077853035035983936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960349040712) (lf 6051207674188580175886) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95668115988618) (lf 11677491246) (lf 95668115988618) (lf 95668115988618)) (node (lf 1369155863667154988) (lf 105565196386356) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 64327403610181) (lf 1130511268139532302) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695761) (lf 8707908119275567382548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551422750854) (lf 918841536836894748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 5829873772398985314328) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509769) (lf 1130537658700693552) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986683961) (lf 9076626836764408348708) (lf 7986683961) (lf 7986683961))) (node (node (lf 86441664369572614550798358) (lf 100066497904694) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341855) (lf 900806795349000222) (lf 8523341855) (lf 8523341855)) (node (lf 53332287299617) (lf 1062924286098145288) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375385) (lf 9002983993249698086980) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205143286557491204) (lf 3440987) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611234443) (lf 112160655638556) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 9298122893429356281928) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 90169483231246) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46731190509573) (lf 14227767363) (lf 46731190509573) (lf 46731190509573)) (node (lf 16308936883) (lf 123157516910646) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206549) (lf 1044920335634071572) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919587504) (lf 107762206408726) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 48929945329673) (lf 810734798842003486) (lf 48929945329673) (lf 48929945329673)) (node (lf 499763) (lf 783709906502271000) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 1098986071620747332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 118758396592166) (lf 2056427) (lf 2056427))) (node (node (lf 53330676293657) (lf 963880277192015939) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115624304816) (lf 7822284272944942678060) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990885) (lf 135249057988616) (lf 1990885) (lf 1990885)) (node (lf 3277089) (lf 135255768875116) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 963886874261880899) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 963865983540903982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 972854491231813644) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 138549069316126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028331806735) (lf 738675560167014408) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167084) (lf 7969669061156398088212) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230220957885309060) (lf 878288798956634136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424645268) (lf 13422805064) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568621101266) (lf 138004279394336) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139104664330421) (lf 1107982273275625504) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878684850667668) (lf 918841537910636588) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224227824150015983770) (lf 1080947480969461784) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 1130538762373087342) (lf 6241820701) (lf 6241820701)) (node (lf 1024097) (lf 114361557975096) (lf 1024097) (lf 1024097)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 131949851967555) (lf 11879637157) (lf 11879637157)) (node (lf 128107132035269) (lf 1135006070600597556) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986864231) (lf 107761535320076) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 10201096216) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 100067235512366) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131956429430988) (lf 972854491231772684) (lf 131956429430988) (lf 131956429430988)) (node (lf 1080995317913796782) (lf 107762072190996) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118207768879239) (lf 734173611149213724) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 138552693194836) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 1044926383417786406) (lf 53332287332425) (lf 53332287332425)) (node (lf 1112522164304265398) (lf 15972810784) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663781805736280076) (lf 954862087988478004) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 7822338307344378200092) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 7969660047360073564168) (lf 8523620447) (lf 8523620447)) (node (lf 3178761) (lf 9076897063737167347768) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 2617368583) (lf 2617368583)) (node (lf 12416589961) (lf 117657945423896) (lf 12416589961) (lf 12416589961)) (node (lf 13758980235) (lf 963875881829974080) (lf 13758980235) (lf 13758980235)) (node (lf 16175145161) (lf 738668406630514702) (lf 16175145161) (lf 16175145161))) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 116560312827956) (lf 12953460911) (lf 12953460911)) (node (lf 102762089264516544363790356) (lf 1071941932995690510) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161873) (lf 972859988789952534) (lf 7584161873) (lf 7584161873))) (node (node (lf 31337759301653) (lf 963856087936163868) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543129) (lf 702645113209454616) (lf 4362543129) (lf 4362543129)) (node (lf 123709622395033) (lf 12349300792) (lf 123709622395033) (lf 123709622395033)) (node (lf 7852597337) (lf 118758262374436) (lf 7852597337) (lf 7852597337))) (node (node (lf 999886538786652302) (lf 918841539252813888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 1080950780444147742) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764496) (lf 7969822176946659196936) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391773) (lf 134154378182736) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 15771984011) (lf 123155772080156) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323595) (lf 1135017065716875336) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824881924623227781164) (lf 8560117990604973473806) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 117108257235091) (lf 15033720928) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 109964048269376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 85222217744406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 118757322850326) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092911641) (lf 900806791725080606) (lf 48932092911641) (lf 48932092911641)) (node (lf 417835) (lf 810731501045317656) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 13959299099) (lf 2056413) (lf 2056413)) (node (lf 139104664527037) (lf 7674674293757002055728) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10625756967207516209176) (lf 109959619084355) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 614467) (lf 9298059827641410191404) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 6051171644292049518604) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 9076843033735778336848) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 9076897081329353392216) (lf 90119)) (node (lf 1400995) (lf 1080976068271767619) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 954857687458938924) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 5534689831825006821388) (lf 1925283) (lf 1925283))) (node (node (lf 13490135177) (lf 3178857) (lf 13490135177) (lf 13490135177)) (node (lf 59926672416781) (lf 95668115193886) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 117656200593486) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 8781587005880947834894) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525703317) (lf 16107044931) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987297813) (lf 123158187999296) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 1130531059885998102) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 9076897045045469675542) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122774184073) (lf 1080971123556745246) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548443) (lf 864774696573861912) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 15570526312) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 118759067680816) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 1135023667417153620) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874309) (lf 7084369478396991160372) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 7969732107153134878732) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 105564659515436) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339945998) (lf 1130531058946473992) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 972858889278324756) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327047) (lf 918841536568459288) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424633258023) (lf 131955086458956) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 882795697320525860) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135041811574325428) (lf 1098979471933243424) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 253979) (lf 918829992434565166) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 1134990677437808664) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 7231754255613330292744) (lf 15101305037) (lf 15101305037)) (node (lf 794689) (lf 134152767569976) (lf 794689) (lf 794689)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 85772107743256) (lf 11879637129) (lf 11879637129)) (node (lf 119311039013001) (lf 8855401025763917086774) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 134149814779916) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593097067773902854) (lf 10940039198) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62125695688749) (lf 116559910174766) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309199059) (lf 698140415144149006) (lf 16309199059) (lf 16309199059)) (node (lf 7584211053) (lf 114359142055956) (lf 7584211053) (lf 7584211053))) (node (node (lf 118208171532423) (lf 878297595318222876) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 14362329174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 882802294390292528) (lf 5973385241) (lf 5973385241)) (node (lf 7986913369) (lf 1098997064119549984) (lf 7986913369) (lf 7986913369))) (node (node (lf 990878240020267148) (lf 98966986276916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 9297978755151535980574) (lf 4362592303) (lf 4362592303)) (node (lf 8523604047) (lf 7969669054559328321544) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 130855037943876) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 10134610055) (lf 10134610055)) (node (lf 1044936280432230564) (lf 86871887822876) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 59928551710733) (lf 7822338331533634011208) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 972855590743441422) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 13422362691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 12080627764) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704738771155) (lf 747682760227078164) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192107217) (lf 91269531746326) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759301641) (lf 89620667678748) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 711652312464211992) (lf 12416639129) (lf 12416639129)) (node (lf 778333) (lf 1130538758749208632) (lf 778333) (lf 778333)) (node (lf 729145) (lf 135250937036836) (lf 729145) (lf 729145))) (node (node (lf 53328528793629) (lf 1080971125838446656) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362543153) (lf 7822230229749414133804) (lf 4362543153) (lf 4362543153)) (node (lf 123709823844560) (lf 7969876220142187741192) (lf 123709823844560) (lf 123709823844560)) (node (lf 3359007) (lf 134154915053656) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370608674) (lf 116553870327875) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 819750798149206062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 9002677717688710758412) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3195245) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 109961766567966) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 1135030259856408672) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 8781695092272004923406) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136348821) (lf 16913031292) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 112163608428616) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856315822102) (lf 1130538756467507222) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 8389566517) (lf 1062939679260966944) (lf 8389566517) (lf 8389566517))) (node (node (lf 119307280507017) (lf 86869874860062) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564827) (lf 8855337958876459368472) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 15973179502) (lf 1663131) (lf 1663131)) (node (lf 8523849825) (lf 8707836077074692112432) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 1080981565829988419) (lf 11745419399) (lf 11745419399)) (node (lf 57729259970569) (lf 7527172400960118521908) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 7969786150348663422988) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524510351) (lf 116559775957036) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 698136016963354636) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438324271) (lf 90169885884436) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 87421443301523) (lf 1080947480969371672) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 14362001486) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401685) (lf 1044925283906158628) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 1044942872669356064) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 963865983540813870) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 7379508363183486566428) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 8559928836122088685576) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 9002983986652628320312) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 98966247473176) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249731208) (lf 9298059838636526469184) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1108016365787996326) (lf 9076842996352382992396) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 783713206178758790) (lf 11543273516) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11216124835161333678124) (lf 138550143057966) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16309182611) (lf 792718756098211854) (lf 16309182611) (lf 16309182611)) (node (lf 7584211025) (lf 134150351650836) (lf 7584211025) (lf 7584211025))) (node (node (lf 7896026205551489900690) (lf 878307490923020316) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 936845489918836784) (lf 5973286937) (lf 5973286937)) (node (lf 974905) (lf 9002803831672416895012) (lf 974905) (lf 974905))) (node (node (lf 1302559) (lf 1008906383028650038) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 9298023791147809767454) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 9127067656) (lf 15101321375) (lf 15101321375)) (node (lf 3162383) (lf 8560226106682844512324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 1044936280432214152) (lf 100066027552796) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 59928551661581) (lf 8855392028460266979400) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 6493992582353198022670) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 1335374) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 12214452278) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771141) (lf 10403086356) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856689) (lf 101165136543766) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31338296188949) (lf 878296495940796446) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953526425) (lf 7379481339386699038744) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 936856485035114564) (lf 778315) (lf 778315)) (node (lf 1007731) (lf 101166210285606) (lf 1007731) (lf 1007731))) (node (node (lf 35736342732825) (lf 918844280247222339) (lf 35736342732825) (lf 35736342732825)) (node (lf 869299194305118384) (lf 7527091331768779194412) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 127552476479496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 135255500439656) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 138551552344142) (lf 11611185285) (lf 11611185285)) (node (lf 112713432342661) (lf 8855301942174068244526) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 882782497342226444) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 117658348077086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 698139315229851656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 9076897040647423164430) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230220957885309074) (lf 734172511369134104) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 123158724870216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 107762541953056) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 11811553312) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119309428007061) (lf 878307491996762156) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056371) (lf 918817895323631640) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 16510050422) (lf 6510321741) (lf 6510321741)) (node (lf 1040449) (lf 7674728341350577111096) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 117660831432790) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 7822338320538517733428) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 7674674273965792755724) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707914) (lf 3539327) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7010555477762724118670) (lf 138550008840236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353741) (lf 882790748511567884) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058031) (lf 7969822183543728963604) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985504407) (lf 1135014318682636312) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 1032270) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 11141341222) (lf 5973401673) (lf 5973401673)) (node (lf 135805928259798) (lf 14496235552) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 51129505521677) (lf 819754099167117364) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980123837) (lf 7527172387765978988572) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 666607513789169672) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 9076843020541638803512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3408207) (lf 1543577607) (lf 1543577607)) (node (lf 12416491657) (lf 112160387203096) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 954868679756595264) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 7969669057857863204878) (lf 16175145191) (lf 16175145191))) (node (node (lf 95668115988614) (lf 13087653934) (lf 95668115988614) (lf 95668115988614)) (node (lf 11879702701) (lf 109963242962996) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 10403037198) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129722695729) (lf 9003074038853966594068) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 85767142006812) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 7084252369413516525592) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509721) (lf 1107982273275625499) (lf 123709622509721) (lf 123709622509721)) (node (lf 958569) (lf 107763145932836) (lf 958569) (lf 958569))) (node (node (lf 86441664369572614550798350) (lf 107214598553654) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575607) (lf 9298122870339612098590) (lf 12953575607) (lf 12953575607)) (node (lf 106389051217826615441096736) (lf 91268592222216) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3408153) (lf 118761215164496) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1188989885655097350) (lf 3473755) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 15772000427) (lf 10469621788) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 963880279876485192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 8781442890692871716878) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 131953610063926) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 1071941933398343700) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367650955440) (lf 8560172038198548529174) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 48932092846101) (lf 819744752982736926) (lf 48932092846101) (lf 48932092846101)) (node (lf 499755) (lf 6715425574329711493144) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 1130537660042870852) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 135251071254566) (lf 2072701) (lf 2072701))) (node (node (lf 10625612834976808796184) (lf 1008916280780783688) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115624272048) (lf 900814488709169196) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876163) (lf 7969930263337716285448) (lf 1876163) (lf 1876163)) (node (lf 3326241) (lf 135255903092846) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1335435) (lf 3375413) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 1008922875703066708) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 954858786970566702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1062926485121400844) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652997285959254020) (lf 3187075) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 10604232734) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 882790748243132424) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855504637150434525356) (lf 8707538824106122330132) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237015) (lf 810737553325326360) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 13690847308) (lf 1499191) (lf 1499191)) (node (lf 999917878962176150) (lf 130852286480416) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1135041812513980628) (lf 882806686598234144) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7969822186296669536392) (lf 94568939372588) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548349) (lf 1134990677303214104) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1108019656671526939) (lf 8389369933) (lf 8389369933)) (node (lf 1024065) (lf 118759604551736) (lf 1024065) (lf 1024065)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 131954482593904) (lf 12416508069) (lf 12416508069)) (node (lf 114912455598217) (lf 7822284278442500816950) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 9076680866765797359628) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750411) (lf 13087473688) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715618958) (lf 105564793733166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 972854493581082636) (lf 1728595) (lf 1728595)) (node (lf 131957436268718) (lf 7969876226739257507860) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118209782161559) (lf 711654507528044572) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 14228111444) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 1071947981182058534) (lf 6510288981) (lf 6510288981)) (node (lf 135805122822326) (lf 16375513120) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 85837127663780156267462668) (lf 963869282075697204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 1080949679992717340) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 8707529810309797806088) (lf 6510338079) (lf 6510338079)) (node (lf 3211529) (lf 114362363281476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 2617434119) (lf 2617434119)) (node (lf 15637881009) (lf 123155503644696) (lf 15637881009) (lf 15637881009)) (node (lf 15772246155) (lf 9298167925027583557696) (lf 15772246155) (lf 15772246155)) (node (lf 1080992019110461640) (lf 747675606019473422) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 117659824472116) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 1130534357884059662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161841) (lf 1062931982679539734) (lf 7584161841) (lf 7584161841))) (node (node (lf 48929945346069) (lf 1080949679992627228) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719541) (lf 7084261376612771282968) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638552) (lf 16845832248) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 7852597305) (lf 127554355527716) (lf 7852597305) (lf 7852597305))) (node (node (lf 999903581552459926) (lf 954870336271843392) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 1134993975972691998) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 8707691939896383438856) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440925) (lf 135253889826896) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13490004103) (lf 3375457) (lf 13490004103) (lf 13490004103)) (node (lf 8633859947400709554314) (lf 131951865233436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 1080976068271784012) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091627) (lf 9076626824669780443150) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 747682760361295894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 127553416003606) (lf 16443662547) (lf 16443662547))) (node (node (lf 48932092846089) (lf 918821190502998046) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558540946620442) (lf 7084369463003828371480) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 13959913552) (lf 1810587) (lf 1810587)) (node (lf 1139548161054703836) (lf 9002839867066505691184) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 303139) (lf 109964250038344) (lf 303139) (lf 303139)) (node (lf 680003) (lf 7822338316140471222316) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 6493893502061884063756) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 9076870055333542608976) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 9076870068527682142312) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1135019264605519939) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 1135001672554086444) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 666609712812425228) (lf 1990851) (lf 1990851))) (node (node (lf 900803497552822404) (lf 3211625) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 98966650126366) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 1135039055815114830) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 8560262105793049591822) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136316053) (lf 16107724912) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 131954281152576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856315822162) (lf 1130537656955863062) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2007157) (lf 792723697592205344) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462613) (lf 1134996726899245086) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056381) (lf 9298023787849274884120) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 16846225512) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 127555160834096) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 116559172321364) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 7822284277342989189172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 9002749775282748817420) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093899) (lf 3539325) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957943850287122169894) (lf 109962706092076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1071941932593037320) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 1044916484389994516) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447049751) (lf 954852741401444376) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 138552156323916) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 11007123492) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 13153894432) (lf 7986896951) (lf 7986896951))) (node (node (lf 1286299) (lf 918829986596020270) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 7084261378811794538524) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 76974940848136) (lf 16980386013) (lf 16980386013)) (node (lf 14167666970339222224960) (lf 135252279214136) (lf 14167666970339222224960) (lf 14167666970339222224960)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 13221601413) (lf 13221601413)) (node (lf 15637815463) (lf 86871619387416) (lf 15637815463) (lf 15637815463)) (node (lf 128107132035209) (lf 1080963974583681078) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 135249326424076) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961593105864873598982) (lf 10603749406) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 62126769446959) (lf 117659421818926) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 85221680873486) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 118757188632596) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118209782210711) (lf 810737553593761820) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 131956428636256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1130511270421233712) (lf 6510288969) (lf 6510288969)) (node (lf 7986913337) (lf 91270471270436) (lf 7986913337) (lf 7986913337))) (node (node (lf 990895282651873428) (lf 900819985864613942) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 819742002056183838) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 8707538817509052563464) (lf 6375989279) (lf 6375989279)) (node (lf 3195149) (lf 134153572876356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 1044931881714614408) (lf 94568469331996) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 59928820162629) (lf 8265060189303468556360) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1071934784021987342) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 105565330604086) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530389) (lf 1130500273425743892) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192074449) (lf 9002758787979561713686) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48929945346057) (lf 85770363232284) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 7527046284777389129752) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 13153894427) (lf 761939) (lf 761939)) (node (lf 7047159865) (lf 8707836070477622345764) (lf 7047159865) (lf 7047159865))) (node (node (lf 35736342749209) (lf 1135012667535679552) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362543137) (lf 8855247897879028072492) (lf 4362543137) (lf 4362543137)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 135254426697816) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 117653516173379) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 7379562416274619760686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 9076464693983683182604) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 112160789856286) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 1135039055949430896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 9076842997451894620174) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283269) (lf 1335422) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322458773) (lf 13422411848) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 90170355646496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 792724797103849504) (lf 7852433461) (lf 7852433461))) (node (node (lf 119309428007063) (lf 107212987940894) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056383) (lf 9298059816646293913624) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 16846274670) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849793) (lf 9076870037741356564528) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 1135024762163740739) (lf 15503581351) (lf 15503581351)) (node (lf 57730333810761) (lf 7822320306140008218676) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 9002803818478277361676) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 3441023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 96218744414351) (lf 117659287601196) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 85221546655756) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291503) (lf 9002749779680795328532) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615582834835) (lf 1080971123154092056) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 15033172046) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 1062939682415673380) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975031351) (lf 1062957271447273504) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 1080971124630487086) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 7527082315773431414812) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 8781289765007005958152) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 9076770962947600744504) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3440973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589989) (lf 100065759117336) (lf 12416589989) (lf 12416589989)) (node (lf 1044953874296242312) (lf 900825487046672448) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1908841) (lf 9076870017950147264524) (lf 1908841) (lf 1908841))) (node (node (lf 86871016292486) (lf 13087637548) (lf 86871016292486) (lf 86871016292486)) (node (lf 1369155862660497452) (lf 11677974574) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8929188018558074372242) (lf 882790748645785614) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856716849) (lf 135249863294996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026202252887867526) (lf 900805692213452828) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 16107159664) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509781) (lf 1130522265537675312) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986815065) (lf 101166076067876) (lf 7986815065) (lf 7986815065))) (node (node (lf 18144022421519) (lf 1080963973643788342) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 864777998329970718) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 972852292208558088) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 8560262135479863541828) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188963496369373188) (lf 3359067) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3154485291) (lf 105563585773596) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 9298113886230101524552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 6789140487533087719438) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46731190542357) (lf 639043) (lf 46731190542357) (lf 46731190542357)) (node (lf 7717969971) (lf 116560447045686) (lf 7717969971) (lf 7717969971)) (node (lf 119311307415701) (lf 16845537300) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057660081) (lf 7969822184643240591382) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 48930482233365) (lf 783715955963707422) (lf 48930482233365) (lf 48930482233365)) (node (lf 864792845495992472) (lf 7527055291976643887128) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778267) (lf 1044942876092203076) (lf 778267) (lf 778267)) (node (lf 2072827) (lf 107763280150566) (lf 2072827) (lf 2072827))) (node (node (lf 53328528777241) (lf 918844288233209928) (lf 53328528777241) (lf 53328528777241)) (node (lf 869299194305118384) (lf 7379562415175108132908) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 129751499767816) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 130857722298476) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 8456355907) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167502018) (lf 864786794422992942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 9395503116) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3506547) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 123155906297886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 698140414741495816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 675621310113693716) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230218758660702340) (lf 878287699444989976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 131954818023496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 1269792) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706483601589) (lf 1062946276330831904) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119309428007049) (lf 900814488306475052) (lf 119309428007049) (lf 119309428007049)) (node (lf 1400987) (lf 954846689524039704) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 16846340214) (lf 6241820749) (lf 6241820749)) (node (lf 8523751521) (lf 8707746009480191049784) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 123158389571680) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593321028) (lf 9298239976024551850036) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7449944167) (lf 8707691942095406694412) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980775231620) (lf 3342721) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 11543756844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353737) (lf 10403020812) (lf 132506252353737) (lf 132506252353737)) (node (lf 131957436268774) (lf 8707691946493453205524) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118208171548823) (lf 89620399243288) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 123159530176596) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106505241) (lf 16845684774) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805928259766) (lf 15570108448) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 85837127537679366701088780) (lf 900818886352986164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685058221) (lf 7822320292945868685340) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 6789068426640514777096) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 9003083065844430651448) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 15637880997) (lf 10201186328) (lf 15637880997) (lf 15637880997)) (node (lf 5302231115) (lf 9298113881832055013440) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 9002686725987477143566) (lf 15638257865) (lf 15638257865))) (node (node (lf 783713206178758790) (lf 12080930868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 112162266251316) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610133) (lf 936833944174329870) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194641) (lf 9076897043945958047764) (lf 7584194641) (lf 7584194641))) (node (node (lf 18143619768341) (lf 954852741669879836) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543157) (lf 7379400274593406222360) (lf 4362543157) (lf 4362543157)) (node (lf 123709622493385) (lf 1130538758212337712) (lf 123709622493385) (lf 123709622493385)) (node (lf 958553) (lf 9076680879959936892964) (lf 958553) (lf 958553))) (node (node (lf 86441664369572064459407374) (lf 900825483422752832) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 963857190132301854) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 96766150443016) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424537) (lf 127557308317776) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1188989885655097348) (lf 3490139) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11745452171) (lf 116558702215196) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 9298167929425630068808) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623630630956) (lf 9076590795872761413646) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308953267) (lf 138550679928886) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 1098963531162615828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085497268139327664) (lf 9076680872263355498518) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 31338296188937) (lf 819741998096760862) (lf 31338296188937) (lf 31338296188937)) (node (lf 1007677) (lf 7084360455804573614104) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 1107993270875504708) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 7231952435987167510576) (lf 8389566573) (lf 8389566573))) (node (node (lf 10625756950164884652056) (lf 1135017065582231619) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115490054320) (lf 7822320301741961707564) (lf 106115490054320) (lf 106115490054320)) (node (lf 1876131) (lf 8560226073697495678984) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 135256305746036) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597579) (lf 3391797) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1080980466318344259) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 8855401021365870575662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1098955282677235724) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797112474035109892) (lf 3219847) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 26941189316623) (lf 95669054717996) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879407095882) (lf 10402988040) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 9298240007368015970476) (lf 738671705165398036) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 30238650343447) (lf 878307490654584856) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 116561923440716) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 138005084799008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 12348489760) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972878684850667656) (lf 107213927071788) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575925) (lf 83571340066840) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 1130538762775740532) (lf 6241755165) (lf 6241755165)) (node (lf 8389533793) (lf 127555697705016) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 138549404876924) (lf 11208532105) (lf 11208532105)) (node (lf 128107668906181) (lf 864791192469504054) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 118756651761676) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750407) (lf 10940022812) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781505959233624260750) (lf 109962840309806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 1062934733606715404) (lf 5839167571) (lf 5839167571)) (node (lf 131957436235950) (lf 8707745989688981749780) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615985488019) (lf 878288799225069596) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 123159664394326) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 1130537658029604902) (lf 53332287332377) (lf 53332287332377)) (node (lf 1112522164304265398) (lf 16509747232) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 103914386137229) (lf 1008905283517022260) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 1134992876461064220) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 675614713043927048) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 118760409858116) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 9597689991) (lf 9597689991)) (node (lf 15637815433) (lf 131951596797976) (lf 15637815433) (lf 15637815433)) (node (lf 1053954476615417994) (lf 1008911878103760960) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 792711602964267022) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 12886237248) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 123157382692916) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974708232082422267924) (lf 698140415546802196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129454063665) (lf 1098960780235374614) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143619768329) (lf 1080971123422527516) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639157) (lf 7379409281792660979736) (lf 12416639157) (lf 12416639157)) (node (lf 977398781112287384) (lf 1130522266074546232) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 7852466233) (lf 129753378816036) (lf 7852466233) (lf 7852466233))) (node (node (lf 999903581552459918) (lf 963875879145463872) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 7527055302971760164908) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095064) (lf 9076626821371245559816) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473693) (lf 127557845188696) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10268778629) (lf 3408225) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 138548935098396) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 1008918475173527628) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 8781532962685419290638) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108525670547) (lf 15033983072) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638464533) (lf 12885540928) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 10403102742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 134150485868566) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252200188107210772) (lf 918841536971112478) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564861) (lf 7379517368183718068248) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 16846028880) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703804) (lf 107763951239216) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 319523) (lf 112155421147203) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 8265060173910305767468) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 78074720927756) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 9076897076931306881104) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p26918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13f627e85770a01450e1d88292a28317342f0441d87fe107289fc5af038944f611382d1217742ec400513b87c60fd457d513987060ad289bc3d506820e041f65135863e08a2156c3ff008e0ab2899c30d09e21c8a31fc1ff0c7d44c632f8678a25f17f42ff8024855b122420d428b855a0a2c048827ca25b16042f050d183fe015c31fc63f21a101de330869c80eb01d40008076a2571b8c32086baa25309fc34e512787fe449a291c5230d3142fe3ed87e6907f42fc41f5127809610fc20e5125853e089a891c29d01ad448602180b8a23f002400a911d89e20c3408b511b83fe058418f81290fa208a288cc58109191ae630086b8a22f180436045158a2a144c2c751158542089a291c6010e39134e1fc861909a6103a290c5210afe148a886c4d5081d409e31684ed216d04ae1ff902680070154095800300e51f06193910c869321ec3e04347868e0e241a4510d83fe4432889c1ff053e089c06187cf900a22643e75111801a00240a4510f8012052a886c63900ba08a2885c1ff01b2056c18f822902561f46403831b91261f4218bc31b07020c5a884c5a3220f172c2ee5105820a16bc27d51038876188c32e472582a23a8c0b98f2082a305c40be8ea4829b054400a814c8e43036c08846a38e4a17cc390469f8d4617c434f480d912a2032880c70d0e1e315a87fc1c501b640c287ec26f055143ee318821ea1f3198435c50f78df61c7a0efc38506fe17340ef423987ba0f7c11c50f587b60d02879c609004943c606d814aa1df1ac4251884d11422152876c3d907e1222e41a888a841f07f40198287041d43ae06d8116a1d3022c068473d811602ca39cc7390bf61cf2873c3d907e5410e0d490430b1d43961018b878c9608e223bc3d708ed22d65c38789171117961c1838b05c20fca2f1c5e50aea178a419c8b506fa20ec41950e3865643864578829913620a25c0c72d0e522e0286fc3ff0c5a107c2d784f5201507260d381c8a1bb17342ee50db811602c286cc1ad034e02c286bc4c50e09435604580ce84e708141398024a1a7404c1b68110a1a30c8411450cf87ae0fb27ddc0170c153ebe7dd875d0eb63eba7ddcfbb0ece40127d5c2f107351d1e3a387451f5543361c283970525432e0258112a193080c324860aa18f038c28984cea18b4314571870b15b54316386870f1675430e27190b6a18301c43fcc7f9217f227c3de48179132205a85ec653044e1af444250bb913a204a85cc0150036033a42ec89b10b942de1ff84410082107285acb0714fa078c54c50b3887e1972206c3f9081942c60fe820ea15f018404350ad82d6057c0bb8e98a157291c0f18a50a1530ad435d4cdf845a1aea64bccdf192e055c64a4cdf82d6057c66f50a78c821972851c771214542961fc8611084a1032851c6fd0b1d428638d87808173036c08940b5816a002c05c502b87ba40aa84fc1a50796047c0e94719834a0f3c06081d48e271c64389860a83bb06a40ee447784e20b5c15d447388e615a423b509d8a161e0e3d887e887ef16c43c1411b8ede1e043c186fb0c4e182a08ac115001a046a1fac3f706fe0fd284dc04b08314266333845ea0a3023c23e80b29d1f0b5c82847d791361f5a745c623082d3a1e309820e9cfb1ba406a4e7b85ee0e6a73cce791d1e3a2c3b38e7c9cf339ec74387511cf139ee3a9874f1cf533761ff8201009a009266dccdd19b6163a84bc631009a106a421c87b1085425644f87f88e771bec39d47ff81ba0e6a187c0db00920c3c08b47af8f5e1ffa849c025012b06b404a50918126033a847c215004942361c182baa0ff006c0a947e5a0fe1f92845c4a1204b1ecc3f54857a04a215a844c6610d6d421e1018238a10b036c0a45083896617723f0c5a90fc142061de81c6a0ff22ac43e40ff821603fc012507d84e20aea0e3c5af038d41e61b69078a0d7069c835507b8b4a12cc247507987620fc23e4c8990f9141de1da83f2a0d3069c83448539156214a447c899111d41d637d871c9047169424747b78f6e208a839c5a720e30eec837c76f0f0541b644f883e90c722ac43147b38f66215a435c88110d51ec63d88866905721ac440882aa0bb069c82e506b8b6641a61d981c8a0cf210c43d87fca0cb0ec4825500d8b664032831c82111361f72830c137033d41762da905ca0bf06a40d680cea0bb0f040e4504f85b6413a82dc271056d4166321865ca0af17bc39b50558bf6180435b48a58bde17c435b47b58f6a2292829c6470e6d41461d883eca09f0db41f6504d840a081c1cd504b84e20a62824c7470e8a3c82823c065019d20e641c87db91421f6a822c213076e0a4a821c0e303b9207e450881ea0831004201858ea07f0bb4183503d8a5a12fc26e503b897e142a81cc271076e0e6a81bc1a30b4206e281ac3b90206402a819cb0f01822a323dcc7b910c6142a818c1c9038a0ee408b502f85da0caa816c107034140ae0d4813503b940a6310865ca04f18b420e46bf8fee1af644e880081ab1af42fc86be81a7034c00980d4a04b225445850238272067a810c2a91162203e44a880ea03f036c012501d8352077a80dc4c309f520de41b901991561f9280bc8b30fdb22043f648a9915622a280ac3810685404e1b39011875e0fb2807c3b7052940360d380ad0fc30ef40e447b58f6a1f820e3c1a7020a071a805c1a7038d) (q (ReplayFast.packedGroup 6 0x3c2c2e9803508d202240e7809f0f8a1f2c3e687f3018a12bc0fb41f59eb200c444f85e30b5500c601880411eb222840fa80410186066c07d8f5b1e9e1d7c7b148a18326065c81383171c463c2c7a78ead1ec642cc4508303038a16cc61641f58322178c0fa48fb8b9a076a2e9ce231e1606c475641f59eb200c40208e2303ea174c85981c50b66319a2e9ce231e1607d475681b1177116ae58a81f59eb6174c78540fb89ea04aa018ce7300f200c40208623083a106c2d583ff01863d6407d8193032e409c861855903ea190432e86e30926199c22d88fb0c16009417c80e483eb3d6447d8f6103ea3b827b0c1d903b60e241c5858101ca424a47dc8ed095e23ea770ca91095e2a5a0fac31703ea3b8207dc0310082188c20d841d07fe030c13080fa83eb3ab47b08f63093607d207dcf591dc616ac785819b039e03ec7a981d903b643741c58581012a3d6c01285d311f53d4e7ac8a91095e178c54b4f519ea61d047a850ff88b60252694cd271a52163a850c391069507d61818ad8806301040618f59214239cc0aa8ee31132388c7a48193032e02248598ead1e163d3c01881b107c6073c04f90ff03e942867ac825b11323d747a790271e131d747b14ee19dc2073c78441f988d21032061c06103f20034850814f063a052c0e691310076097c1268e731c463d240618f46a14344ec0fc803d007642847ac513b80c207e4020800d1eb2227c0c6814b029e0f748ae901c8187022402d829f018542860c690a11e1544c67398f5900c207e4020803b001a01fc0a7911d007a009c7ae8e231eaa3ab40448469217a294c42087c9013e03b456a835f05e20c447a783af06b62bea88ecf5d084a3d520fcc06103f24474043489d9eba39cc7a38f49113a18e488d86bd110a194c3e7860d1eaa0ab47af511d83163d3a88dc05b22a1444e31c82268f9f184432940c780b60a7c11387cf018d07e60fc8f0aa21b187c32e40c381861f3c0ff50bd88d24292859c46108d211ac7aa8f5f211318a420d48a1869a0c5c7568e2311423d8a0fcc06103f2093485948a587c6229283fd0550e6922961fa8b829033229485341f983f242f41a6913b1e9107e685e81f91eb11b661ee85e78b9a4072168c641211107e61a6826500c2021c0aa818d030a227c311841b08c23d247a38e731eb63ab41f1829f00b6174c8868e23055a3d7c36c82d1227a205440988190bd6179c44686bd0fe619e40ff81fb03f209fc18e81af039a41fc057510d811206c4018809f03f643fe3f987caa17b097c03090b3810e06347ad87671eb942867ad8e231d5a174c0d88b1514e240c62d481c49d0f39cc7b0849b161d22ae2d285e0913322647ad48a183620c0c5d6489f9eb6108c7aa489d9e921b7c7ae489b8b4613fa44cc42f1eb9225e8209156912b18e488d489380b6444a441c1a721fd22060d3903090f718e485e4239835208e235cc6470d7121e61ff916690ef065488e48758d8e44c23a3c7430e8d21ce0fe8e8682a305dc0a8483b8ede42823bcc623216506e60d181b883ab06940ea44118ed21de2106c1fd0419082e0fe820a842307f410841bb834606ea0dec1a3037906de0d181b684470fe420841d7834a075a0e9c1a503a507460d281d083ff07fc111422783fe089a112c1ff04491e1e3b58786906b10a4886482d907620b23f7c83b0fdd1f8e41d87e29063220441847f5906a1fd23e1c8350f851eb643d87ac90a322544284847912a211a410c89b10411eae45087aa86fb22841be484d91422132424c8ab1091209645588248fe7224c3f94459913211623f8c8990fe11f1e44f87c68f5322743d446f9912e1be22f6c8830bd915ce43c857290e321cc2b9486f90ea15ca424c86f0ae520c643b85728f5721c42b94459909211621bec83106f9001e3d580068f531ea400347ad8f5a001a8b4c6010d3544fe0d3913ea23f065488f51098a9e442287dc20121f5435e3b890d6841f185c10750c78806431a84cc40121310fde3b783f68e33171c38c509b87fe426a747c3d71d1d3a2e1ff8e8a8fc3069c3f040e583560392382c7710e0909f6102827c88bf100422f41c3834e070a0e2c1a70389072e0d381ca843f080410f441987fe106220fc3ff083d19ae3b9866a8f031dbc3c0477f8ede1dfa3bec76f0ef90bee10382fa899f100c26741db8352076a0ecc1a903b11e163b7878488370ffc20d441787fe105a145c2050515425e1ff9096a2cf121420d516587220e2c1a1516395021cac53651618986146a14dc12d00490a5e14b83830535443601b910ca2bf198434c42ad8c520ab28aec5cd0ac1456e2bb851aa17b07fc15086cb217908e6101823903b1456643f885b9142216a886c3f90c22443241cc83907d5455e851858f01c6133a35cc6b90e69103e1fc840e845307fc114513583fe18e489a428b8cca0a2a5c3c06904060cfc5c3511583fe44528aac4ef032a157a8a9c50710cf15cc433889b10e5454631c9124a29f184431b86cb0ca5222e3e1888b0ca545363958b9089cf139c2c7510b80ba442a446c89f11191f3644e87cca2630a1430a846d2261452685d82cea27b07fc89e51278c46449a400c801113a1eec037512789de449a417c8ab105e0df25b6cb5f22922db2892c1ff2249452e37d8734a2930f7c0ec51478c3e1984371869ca28b064c280c03d010d) (ReplayFast.packedGroup 6 0xf541a551b18f122f428d7c36107d946b617083f4a3570da41fa5181877e46028d4c6450cb9469e2c08492a34b18a420e47b78f6e21828d1c5a70f0146862d487e12016010c05280f70049467e1e585c3024e1cb40eb832b233b20a43f4519b8aaa178a8ccc62d0835465e2d4900aa32b1e7458c51938f22313a8c8c7e310c1463e2e380c103ad459e1d882d722cd4636261851ca3171e2458c4c418e5631028c4c5cb0aaa177a8c3c4570945461625c85e2a3071c2c3868c2ea303169c8bfc68d20dd341e654815f1a0d445658d85c907a617841f98b0f094e0f5c1ea8457157e2ba481986b1023e44528bed025094545ee1ea83f2a2f3173481542a7901e0a9a419c76b0e5e0bb4419485790ae127a88ad115094545de07681b8a2eb42fc0dc51738bf219728b8c3ed07160a5242bc8570f0d45be086900aa2db1e2463c4831906222ca8b5c85d09b120ce4198786a2cf0f5c1f9515d87ae0aea8abc4e50b1d45562d48238a2a315fc2ef511d8b96447289dcb1308dd44de1d28597013644d607a81bca263168c2ef511d8a9e177a88ad02503ad430e23a88510fbd42f643588b297b32f643c48bdaa167117c2c748a39146214423a50af8fb61f52808c3d506ba4042834c4f10d4531f611582b4980716a48344bbd980631f404d8bbca12716a40e44ee587aa0d8c1f84dd59dca375402e8dc29dcb015402b8ee4a0ff187444a501f830a43c27b1ca57149603045234f6180a601ba3fcc17110821fe403a456181b6062402185608383010c08c81a70382163a7aec065203d3d4e86088949ea3019c2754f47805a43047364f09808602ca43cc631087221e2771c81d060d3b863008722977318c45dc4ead8dce440a743c5cf20391bfe210865c85f71bfc17d4e7390ca141a738c047083139be36e87ce9cdb184c44a4e6b8c62013420f4e5b96522c9c3c78afc9ca7205c167488b8c26222a728c6010be21c8a3f8c6130c6e1b2c3f888949bf700a4029807098cf00a40384bb9809a1072445c88b00e12e0e230840c96ff13bc84d4b6d8c4610ec43c40fb809603ea43cc04710f12c4e428886e914b18f488a41f98c3a07e2450c5a720dd227e404834900e122760c690ae913313a428a489580660a048584841806e0bfc10847f380ba0c7c11447f1a12a221c32947d18362299a3e6c05b053e18e489e47cb807e0a5a3e2cb1314a6048454645e9949629441618a488ba70e2c14c456189e2045a24bc827065512462488579092d13ae1598649210d139e27584e686970d8c1f6408d8cca023213ec2790c15027e27a841e80b30a8c5614031813e00c41a5856104920162046c08d04f916ae1d983af0e410d2e04f834b049a3d722b0cf5d08923d6a1a5c64f069512be323907e86971d847ae43318b4e1df20ffc331029d07d602e9134813f00c404f844904c23d6c3b28f4e813f027c7ae40c38b4613e204fce73013e3d1c01884211eb218e43b08f4922361b7c35e8f5b110a11043e78f54813f3d7412d80598ec63d3a018c0c30062016404f81f51ca609241228e6d1cde396c0b088a483eb030c0188059013e3b8c12482451e9207d47a741f7806a42f20facf0b039e05841f18b5f06462e0a04fc0590062030c04f81f703ea09847358e531cde0c7c7368e5b02c20f8c5bf9137170507de01880c300b2027c0fa82611e8e3d247a7829f1a4e3b8c78581cf02c22db20fac25f013f39cc02c80c3013e3d647718f5d1e8e3c2c44e8f490c72073c71180891125027e02c80c304b616aa02cce7300b2027c01880c3049209147a48f4f1dc63c2c0b081cf07c6158447d83f516b903661bf834a818f188c20d405980b200c40618f471dc6098412f8f4f1e163d2418f816107c6293c89b8a5080b33d647a3809f01863b8c01880d904b63d2488e8041010e004c7858059053e07d41138805102e1fc488e81cf018e224c25884af01120b3c711827f015e06bc8aa81f702ae3ab20fac6391eb903667a780c31dc600c418f8f4f1dc63c2c0b081cf149e07d4523409f9ce6036404f8f5881b33d6406180311e9e3b8c78581cf1dc63c2c0b08899148e097c0ec8f4907b20f8c52840319ce607fc01880c301b2065c12685ab9dc63c2c7a78f47039e0c7c54681f515d103667ac8193032e036211cc3b3201503667718f5d1d5a3c2c7a7805901b2073c44a8f4700c608e2191c3d903b108e654682390c923a1a0ffce730062030c7ac8ee31e16073c2d588fb151907d61ee81d88253023c058403181863d64018911d049a3b8c739889f1e16073c88e81970326055402c8ead1e9e3d1c12f80d9063e3d24094829f0fa207fa018c0311ce5066e321914a818b2bd40938b40806300c401d8f59018a064c0c888991e9e188c20e81071eb2030c7718f0b039e3d4c0ec88fb07ba0f6419140c5806200ec0618f59018a065c813819b0c4610742ac8f0b1dc6073c18b8ee103b20f741ec873903ea3d420cdc0c5204e065c0cd8f4e86471ce40fac1f5095e2bcc1918f6483eb2b641ab8afe83373c247ae40c581863d640cd809f84c22262018c15501863d6401881f50326031404f8dfb1ce2394472d846903622c3453885b30389027e7118f59018600c40fa819302aa03147aa83f91dc60164044803508d23ab42e980d9013e1f143e487a9108217a420640c59ce63b8c02c8f551c46))) (q (q (ReplayFast.packedGroup 6 0x3a467587d11a2903a62be858d008212541428890813332dc363896d070a0e5c14c8099004e0a146c286d501d21ef44018815059e0a74087804b19da267466a911b1ec234d40ac81710c92421c67f81fd866a356a087c58d0afa12544488d6881d318342c681ab0b0a15f42c581ad20da42541078d2919ba35a4236842d081902664b6810f044616342be84930c2e22543fe83490ff61f243fb81fd050a009c1c2839705320c140378027034e2aa453388cd08d6266404c804b0f5203a46784305800a02842358d7c8447043c30b88950ffa0d24363896d004e06b40d482231ea637ec02b830399aa32fc69a42238dce0c0c320857d070a1e1430b88950ffa210c1428027072e0a646c883050b1a15f43bc84951ad211b4111870b18010c166c88209070a15f41c9858b1b0210ac6b4804b063233b427d830509ae2f92181c617112a1fec40b87c9111e0a140138303014200147a984210c421904142865d0d8619ec3ce82d297c735f42188d8086070c0c2358d7d107f1904756430388da35a2087c6c70c820a144b68027070a0e5c14c858d035615f42c581ad1986043c66e80490c4a086412b8495060620fc23689991ab234cc67586e702e2015c03787bb0d7a18fc6bb86fb0e46197422184f8907f0e142be906f034e2eac5f1857d0b16300441f80f501da2ff45b384f90ab21e6c5ff483f97c60e341c98ce90e3e0d4437d834317d90c0e2be858d092a0e140d3858b0f0a13fc1818be3175630045fe871101ea33da181c46d133235646b98ceb0dce0c0c5f3866f17d1043e1428027070a0e5c14c857d1a42015c41f87851a62332c320806d0b1a15f465986e7021e440c24a410f9802440c386870b009e2f8c0878bfc996716342be84930eee300241fc2850c42332c65986410dce440c32e8d2508421854206883f00e1332e320846d08d634947568f58998709046934cc1835a06a465fc2b301ad32ce1c28397053216342be84931eb211ac55449b3a12a2052448c46d15511b1e1cb838d0d8e417c15d4875866a4442363c8910d8e16342c2857d0b1634a2363ccb7112236344d986c7041e1fec4478817195a21d40d681a9196626cc4b6804b035a06a406b8385072e0a640d38cc314ce06c46634cb3819a333a656c2a3059d2f7e06b8cda912325b41c28397053216340d581a70afa06b466e8049092a22446b88cc119ea11b41428bab03623472448c57d0b1a06b40d58cdd092a25b41c283970532012401f8027043232dc44881ad035633746b44891850a069c236861510ea2f7c5d58be311220a84421840d044603d46728c95048210b467949b39366488c65f49b385020a14697499f933e0a8c14f8d3c933f16342c2857d0b16332c1508cda933b06b40d480d692db25b46a4499b9a660a7c667496d9b120e141cb8299244a06ac0d6896d05060a146588201004a0a140d681ab050632c466e857d0b1a12546598397071a417c15a8cad13360a7c33a89a8933732cc1cb8385071a15f415a8cad053e41bc4d9496d870a0e5c14c92251b1248a42be858d092a417c4b64999933211ac2338cb4933332e42368d6c92db0e5c0d5838d035a06a415a899312da00944ce896b245626624b6c1a9133e266c4b6922b8182333c2368caca4530e141cb8299035606b41ff922791960092912c1ab035a080c0128d89196e0a144674993835606b44c989910049488e1418cb083a304840e8483b8b5a0eec41d5221813606ea90fc22f0c99487682e804323e5486e0f881f3148905160a0814500494866343867d0c15051e1ee85cf028e077290bc5fb0bde1c8a90ac7290a0e12843d98868a427173c09b81dca4231a2c24a520d85ba4832907ca6f03ca2a2a03bc6e500ed483611582b8a417198c22f51c1897e14bc26e48a38b3a228c8e051f38b6a47ca902c3a105864812904c5b5237f0f043c044638b6a46fa081c5b502050af62b8846309b50ae615e838b0571481e082913ea40b09bc14452038d161232746ce8d240347e457d51ff897e21228fec22b068d47ee2d485e0a3f31e5458d51f78f3a31ea8b2c22b22ca0ada8ddc729237547d62d490348207040c8f9c3c1201547c61e0905d090e0fda8f7c1271e0946568ca91ee8bbb172c2aa85dca3df31343c48c4e9d1b3a348f3d1dd23cd47b6386870f18dd467e176919ea3d7209440e50218d6240843c351e987ae0ada8f3c36d07ea0b9c58b504f87ae413a8f2c3b51dc9478e1da906ea02f17241e9872f202d47861d7836907e144de1d491370e221f8c45391c09dc3189c770869ca3bf030473a4e8d9d1a47763c88b1aa3b71e6463d51d9866a01a484251d3875e0fc2746ca8d1d1a474a8ebc789171d43868708786a02f049c3c3901703ad3a365298a8d23ae2c5c74691b7963244563c48b1a9d1b0ecc8e48abf0b522c3c06080d320161e0483791b716361a2c37786eb0dca1ac45868e8d222a1d842eb8e88a3af2c540f48a52a3ab204415451d394a6078453848118fda20423dac3af1dc906f68e087b5037944762d1911ca3a308ac15b51cf87660fc28e6c2e707e9472e16d83f2a3930f5c16f83f2a38f14f426e51c584de0b1414451c3894e46e28e0c6750b3a10428dfc3c120dd46f61e081c6a37712fc296850aa373172c2f051b78bc2178c2e584f10abd46d611a90f4a3671a2433f860a8697) (ReplayFast.packedGroup 6 0x123c5608ac30952020c55f40d7961a29c404d8aa681430a04687409d806600142c681ab0afa06b41008cdd007e123c012806f800a0e140d3838d035232dc6b4846912a625fc68b81b103c2078c676892513b606441f6404985261a72019d05f1a7232e40028d49072e06ac1c2838d035a0ad466b829f11aa2344012803f0526110c7ac4005806635f403780051ad211a465b400580de327c16581f90952352423080491b0a02642c6839703560e142c2838d0afa162c0d681a907fe33741499147196e34a46c682810142126c40a881b19aa1f1c84a834901ae082c0388075056e0014101809d004a03b40258cec859706ac0d684eb19ba1bfa0fcccb700de11a46b48c9f1a9200cc03784610092361404c839703560e140d381ad19ba0a4c8a381f9177a1b3c6c641f988c2451c0d681ab19ba187c2c685850afa162c6948d8d050202840fc88150cb62f8c84a8417112a13b430d41f98cb62fd2037c06f193d028e30f80a280df02646a480490066361430f858d035616142be858b035a07e4210842717c632dc6b4912719ba33b4694828100de02846c680a38dc6429a050c1ad03521b3c65682cf22463352037c029102a206c3e3909506920284051820b000a03b403741f9996e352401482cb03f235a45da82cb070a0e5c104829315520ffc1c2839704120a4c0d581ad082a489a30dc61b1b2110561c2839704120a4c20a8aa6859716342c2857d0b1634a45da80291a9200cc04c80491b0a16340d5857d035a3374247824104ae34d46ad805700e21ef43dd87bf0f8e1af440b80e9114a090410081ab035a2f0433086e30c82451c35d821504260a7401289b906ae0b2a5e0c58d072e16141c6857d0b1606b40d482b717bd2ed65e087bb0d7a35241408033013201246c28bb5050209fc2c681ab0afa06b46938cdd091e451c6c688a517cb090469a4bb580922ed46c24bc19a920a040248d8518ce2ed602b8cc31a692eae3de807083f3109c0fc49ef98fe1e5462849999d1a3452400c78917f5193e02b8801114907e683f906703f1110e1408a9e806701240198d84856710e43274033870a0e5c1598293006635242218241133e0e3415d8201035606b410a889191aa009237fc029005e32d2221c385072e0acc1498033035a0e5c1c681a901ae090415b42b38066026422182b30dd6187c1cb838d0dfe46a415b46ff8dfe0e141c683f28dff026437582c91a910ace04c82b30dd635242c68397071a41ec82f82bb0dfe0b261648891154a0b14583489185860b1c55942c9953e0b2456546ff9a920e5c1c682bb01321bac1c286ff133e092c1f646ff959212ee3d08aca85930b2455e44438dfe110c2c280990dd615f42ef84ba8dff0264375861f22e61a72159c6eb0c3e120c34e85f9220500ce6a480990cc21b944cc87d113de187c03b8461112209041598c9119363274140907f00661fec3e480e91982324a159c0990cc21b9430f88910482190427586ff05651f0e6b4842b1b0113ae016802919610ace04c861f00ee118433086e50c821f446b48cb705662114206861d1a4e090427542b38f860acc6fd899d19a927be0248d84933301246c28099070a0e5c14982410dca1984448c64109d70e5c1c681ad03521aec06782b4809302641cb81ab070a06b402484eb112225b466e82930fa125b60fe8c9e9123327c448804889d701240d581ad09d625b466e8999085a10cc6b649999946109464e496d89d601246a481ad035222446488ca719361b2c1408e6d0ff6205c65682cf2246324a448c4331af913ae02484211a9202642758c9f086a10b465b8223805216342c2857d0b1634a46b48d8d1b020a0473686290cf6120c02584170d961fec3fe8ced09da205c1a48d91059e088c3a1829d054233fc6ca8b871a6913ae02484eb193d1ea604d8a9e89d706b40d58cdd03fb10b46b440499a92327c2758cb7009200a40d681ab19ba06a46c68d69229e1844443888920da0d24207807500e213440aa805700aa1ea469a8cff19da05240b881fc809313ac64f8d49196e02640248890856700a46fd807119aa015c1598d34912306b40d58cdd1ad2184433080290c561b7444886350c721aec69a829d056633546fd87bd0f7e41b440b840d059e118489447d18c521f42275cd49193e13ac65b47f18872120c327c4ed082d01266a48c9f12da32dc02484eb8c9e16342c2857d0b1634a47a387f100ae014c02a8d8d1a6a335467f84eb066a09b2024c64f0b1a06ac2be81ad19ba123c2268d691afa08040d581a7035a07dc234884513de2ed43e18025043201d40248c2d01da33b24b6cc9f01321b946a4858d0b0a15f42c5896d196e34a43f88d8c92db02643728cb71b1a06b40d58cdd0d8618dc6b48891805218443e78887111241b41a4840f00ea13440aa87a919da05ac68b47f780961c823e8c48300ed1ea60d581a70092044a3bcc62909ad1b1e0d581ad0c0e43ca33dc6290872135e241841a892706ac0d6912e880b187c37584430cb90c1630f86e30cb902666a480991b11088e02a815900dd043e37384b881d30224050409981320e141cb829912da03a465b82850b1a15f4087840508da12540d48bc1034e2eac1c2838d1932078c1f98bf0821f0e141cb829912da02640748cb7050a069c64e804b192a1f4464c40e9996e0a140d38041007a)) (q (ReplayFast.packedGroup 6 0x1bfc69284870445211603390d4908300647dd47fd8c8219843718397071a42a432086e30cc2337c00247799b12069c0d680b1015e118413f82911a461874365c40d20ce42c227ac43b0ef1107e6a48009000a011402180470056362427a86cb049635a46768d27083e356a3fcc1f103d62d4a3e8c1e516a91b2e3228009000a011c3e184050c6d13d669a8d89005613d436587af8dc60b42365c02700ae01c43dd86bd114a363227ac009000a011c21084f50c6f35a42138d7c89eb1bac24384b8883f18743fc41fd8c3a2102019c033149a03bc535403381ea03c4522402b9b1200cc0158421055a07f46c2402b80563612181c201008a009202ac61d005e069c0d680710ffa1ef413f906d170602da024c9451b1100ae019806d1b1206a40248055004e00bc016802b0606129c20f84890d95107e0d381ad016e0a446928ce30c520ab420f84ef08a10c0e6c481a7035a264405b82911eb234946718629083e19ec27a89531a5501566c481a7035a0c0c02a80b1128a02bc3d7827f0522211431b8f588f5f11843e8899080ab0c0c3d787bd00e201d402b805300aa335469a8cff1ea2345c19a81771ab51ebe6c4858d034e16142be858b035a41b484a887b10e6429423087ae90f736242c681a70b0a15f42c581ad09121ebe05b827f05221eba439c4a700da06a4365c44d13310c0e004804710e61b2c230830320da1f446b44873808a00242c685850afa162c13f8303212a1ebe4398d2886072eac0d681a900ae014c18146cb834e02d231bc7af10e5012601981ab034e06a402482031a9221ec6c686370d96222c8a78611110e22248368349081e01c403a84d100a201540aa8cff02920cd46ad8171224233b2445cd89035606b46b483ff008e009427580511115264624384891ad921ee6c48027005e00b4275c58d034e16142be858b035a34a42758d68809301246a444eb8912088e14880b6809334d40198d8d00ae36240d381ad0d96229443d80491012184413f834900e2009c05b84891ad100ce27580331b12266c11189911b09266e275899b1b121984002806500ce01446c28cb71a6a33fc01480710f761af488987c1053a1aec6ca499b9b12198400284eb00ca019c02886e5133a266c00284eb00ce005c00c806d1b12182c3158266933b362437286471b0a32dc69a8cff1afa36540148433113e1f024cdcd85196e34d467f8d7d005210cc03887bb0d7a1f046ca87550df63642275cd8909d636146a48cd5196e26446fd87bb0d7a446c69a823d0ec6356a4c8c4331afa108421689911ad11f46308840c89d700140288d8909d6088c03887bd212a36146a4806f10e6349a111d0cd1a9210846c28cb7086610b421a8d7d1ad21f4411149938c7a229411382a519992646241909692ff34e414f8cd692a71d6c6984945890e43624a1ca7503c22a42492c6ed0c3e1a72467d0ab14891aee32386ba918b29ac550809b15ad0ace31682b290870e5c1c281a7035a02c405a80450529206e01d80b08ffb187401c90c121611f263e48bc903c22e123e4c1ed03c62d8a0eac5c903a91f1e54b81e114f51b1e2f48b050c371e545a545e98f261e9458544d7824e1cbc6844033872e0e340028067056e00ca221c0c114e903a666a849b1b19027657f8b350f1e2cca04cc5370242340a024c2a122922292019c1a901a500160028033010a020c6a4839703560e140d381ad035201240128201118a22fc45c829303c202744654049800a00cc04281a7035222f446188c903c2345a019c099000a0e5c1c2838d009200cc1498217042a1a14100825509261b1c30583ed006a345a019c099000a06ac0d68033040218ac01f821f004a345c1c69013006b069c0d488c31192078c4714033800a00cc01a806f1a9100d60d581a7035a06a44658a8314ce233c01281e100fe2922019c099000a00cc0fb8d151a92012465b8461006a343c140907f0ff61f24074905f198d07e61f682c8809307e4024803301321b941c28397000a00fc149807f1a920e3482f82bb07e601bc68b81a7035217a454181e114cd07e625c8032814335a46c284291b0101260d581ad009217d42fb8024809302640028033072e06ac1c281ad03f2009430180a10dd6096402440a1996e06b40d581f9004a026400280331a920e141c6844300ee135c124823f07de01bc050899489af0e5c0d3838d056e26744cf89451326026c4d44443813200140198d49072e0e1413f8293047e36141cb838d08860adc4ce8d3519aa363488d86cb217632b2221c493072e0e34372905f056a43e20fcc099006635241cb8385034e0e341008203052601dc15b899d133e264c4a189a5013632da0fbc629008210f426b40339afa0014019820303f2352465b824d047e36142c685850afa162c6b481f7108a1ebc7368d28882b10946b441b19cda394c3fd40a187d20f94688409d814232ba019d05f006501be2c685850afa162c65b82811a5100ce1c28397013a0a4c01980051a9202641c682b5196e01bc4cf81b104160a041658e6d0ffa210c20a81f71335105646581f88597336414f8d3a8417348414f8cc883631984895406f9a9232dc1c68397056a0e1404e829300de26441408d2680df00cc1c68397056a00142c681ab0afa06b40fc848f00de06c401241f9835606b41ff8041004906c62c6857d0082) (ReplayFast.packedGroup 6 0x47523d7c22d01960ae23bcd00b1e12072213ed04d04fa0e6a3b6c65b0de51bfe0e4900b00861cf237cc65b0ded1b8610982668d9f19e4365c88f0ff51aee0ee901d00ca034234ac01b029d0b2e2d782ca8d0b08ac042826a815b0ef405682988c9f1e7462f441f8772107a31bc1270b86074a30cc2dd0ad21bca2edc271201d16361dc900a8b0b084c136421d876e0b6410e8271052915a635986b50c150af62b482bc8a47164c8e3413585b204d20e8c5c303a113d62d8921083ff0e9c8bb40e181c207fa02dc05b224913ae3b686f888b30fec22c44d787520c1204cc3ad0131124e0c391d8890f018480f441f8b5e45ba20ac3d90bcd0c267d787430ea21d3c7d641c78766071a03ec62b00f901be184806e80b318b402c440d876a22821c9c04d21f50c162cf92208607167c41c922085f717342ac85de85a3072490e80b28597402c0e4808b01fd088e118805f04cd082e2cc80ef075a06e2104c22b21e907e62d284b50bb506ee1de91a0835b04d4305877105e640e209ac22f0d6a416a06ed09d03a5028e2e1812103a502861ed8c7c813f04d41ee8340813316840dd40898d2e0fda03ec0450522087a037c0dd05f50166025809e80ab018406d8185029d014e0d581ad060501463138522806307840f48a7a805718a43f840298052327c20f8d89006200144a290d9091200ac1268050805700c400281a921aa00c4002841f1b121bfc015842121b2122418281ad072e06ac1c682b500a6082c468889080a700ac2108d89083e00c400290d909120162018c07d005735240158031000a0e34031839700be0ad402a80530b0a162c030851d1b1206a4165806f011201e43e2408999fa0a7c662406f814207dc0fc842f1b0101562c2858b00c214740d48abf158e2a1403c80991495014e0188d890146352412c800500be0e340318397056a267c03782d08063107c0158d890b0a162c4a286ff055a0154249806300be018428e803100b2028432080531a9101660d681a7015e09fc86c8461039e35a202acd89083e0ab44a2808900b2014686c8d89035a069c057868504fe118437f80550056028418280511a5a35bc0e7c61d0819016620f90d91b1206b40d380af0d0a1bfc02a89450056018c02f80a100b2014c18240899b12107c02a90d9035a069c05786950cb901c60d488c911f2237426b8912805700a464f802b00e236240d48089039e001415682091d1a345a104c4151af9073e044841f005601c46c48397070a0e341c981a900c6017c15a8d491a6a35f466a911b053e1b7c40281cf102e10541678629204e42dc156827f00de13bc10f82550629073e8198abe8113107c0158d89128a00140e78d4900c2018c69a8cb71a2e33fc31c8088839f017c66a402b80563612044c089039e224a038c02b00e208242208445083e088c6c2441f801200ec0024223883e36240d381ad090e088a20fc223084236241cb81a70b0a0e342c581ad015e02c413f84610d0a0c14028806300be018402982b50d7614940188613081a35a2028c1a7035a02c423080af04fe06ac2498051004a13ac308840d083e3d62275cd6d083f1b7c4834051a0be0142206c0390d950c166918d4500721de2028c20300b2014447640718052327c6c48071044701f400241f992fe3532038c03b00a900ae014802b0892327a015cd890c3e00ac8d4802b1b12187c853802b072e0e3415b8d4900e2082402f899f044607e4168c397070a2a7c12c829283f30e141c6827f04c207e2111cd8900e200246a48209128a017c029c99f072e0e3415b8052841300a464f40e9807218748584071805200140388d890056187c249865c80573624014802b000a0154038c03b193d01560d381ad015e012634780b080573624371838d0dd600a41cb8c9f00be018c15a8d49133e014a014cd89072e06ac1c681ad0056107c6a480290092080c32280551b1a01c4375863707fe009403382bb00a60a8c66a40719b1200a401580490c8a1084886405588420c12024cd89005600a421080a31b12107c014802b00aa34d46a48d8d0542012202ac7c309ea2f8a024c397071a0adc02480538352034c561805181d235f2024cd89083e36346a4802b0356069c27a82231ad234d402b88a50c9e200c0aa90951a2e05ac0bb8ced1ab621dc08882571b220bf46938619042100a66c4802b083e00a411186eb1a920124002805100e21eec35e805300ce34d445282d11b19014e2c2857d0b1a162c6c4802b083e00a427a8d69009232dc6a48223000a014403887bd212a41fc69487bb0d7a1ff46c6899317c900a66a4841f005606a40148d7d04120904693802d081a363436784eb1ad20154028805321aa3352275c2031b1206ac0d381ad07fe122401280b700a2019c13f807119aa1efc1518e52881b36243d7802a841335246be8029083e3624015861f070a069c1c681ad1a6a015c439820104120a442758257016e00bc6ad846100e21ef43dd906d0d7a1034452863f0c3236346ca8d910cc21b8c32086fb0dc20f9430583ef13c921ce69a80571a9236240158d27005a01c43dd86bd10e501661cb838d215100a66a480051afa01446c4802b196e00a403887bb0d7a01640338d3510e722943d78d8c80b30e5c1c68cd50ffa363407482bb00b11bfe0d381ad090f0a440574223805a00bc0d381ad09ea)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c1f84f95876a1dfa7b0c5930b7247048ac85d48f8b0f643e24f598b52072a7a9c5a30a9e406a4cec99d217e074a7a8c1ff217e028a7a5c3b510f51236276848c9e8f1e4c5404f19818245f25efc0c117bd3c461e981d68a1b1ca42864f0f9f0e10b47bf4bc98b862f22342c3650d0935b60f38d6c9ad30f2c6b44f09876643b2756c5a305f5337e17c8cde872f0e5c014866d070a0a626fcc5c5242920ce1e6883286070ea41814de59bca10946fc4e6d86fe0d125ebc5bb0b7a16e45eb4e5f8b7616f454e4d6d878e028a29dc53b1ad909ee13d866a9ca715246f5431387120dfc1894e2d803600340594e1988da38626fdc0df022536061008d809b2b16d43c24717875e433a018c5d100610bce17987169b2310b47e54d6d9ada294a3fdc7fb201518f6150863c8d971b2c33b4d8d852a011405845498a923f7a6c0c205052915262168fbe8a77152429d8a589afb16d482e808b05a118f631e913c8387070c20c4d778c4610725d3c72d1e0500c60188a4703de2992018c03103ca29125aeca9d03d2298a0e1c3b90212011c0e1448d8b6212323fcca8314ca135c547404f8432013a3e8c04108351c5e38b90d689d313a48ab47bf8f7e3ea20f9c1f30fa207cc5ae81ef174d07ce0f987f88fa307a43e846298c52105a18cc38906fe0c625d0c843000914c62a585308fcb2c043858b088a7b1f940e945318a6214f45d04d71a43629bc0f78a5083e335c454541eba41e07c40f58a649ae70a8c14f8f109ae32a0c1618a8497ff38b41438f4a8ffb0c5437d8bff0ff935be1a98a4e9adb14fc58848a386aa2b9a34ac0130d290eae33a83ab114535a62e1812703ad356e30385f50e450c1604d8673060935668f583069a9b0d341f84d498b5a1c4c3c0437382fe1f4c3ea88250fb60cac1b98a4c99e71c3c6794d458a720cbe0908c5101450ad61cd832f056934f61d991ae91230f2c4484d3b8c5e1c7a699c5af039133c66788d330c1534e6032814a8c5718ac10f48a1842a22825fec00b17f934d60058009019d34ce420801f019934c61328263010a197265bc3cb196d34be1d3859b226934b61b691ac9a5316cc0808d28997309bc65c4d2b86ce474a3e2c5cf0f89319e1e68c669a5302ac0e24d27993a264222dc58108b5349607891c09a43348444748918fd220a44484d2386da4732690c7e910521cac448437d84de0e941be4d1d8766439a347c68f01592246176834f1121345622291449a2317ec88b4d0f86da0fd2684c81f060d340e005801b022d02368f9921d022d01be231920907821dbc0d383d921da41748f983f306c201bc16d82e1011933fe1ea836107e133f61df839a813f08ac1b2809e99ef085c14b4cf585261984315869899e70e9c65881b899e3007400b80cc99db006c00a80d099d70d3c19547c38a721f0a674d06303fd339617b834299c70b5411583db20b5337e266870499bb0f34633872f0246438a196c3cd21c20cb266cd2130e71335e00d800d0161335600d80b081130efc0444c678b82319a658c0f51961333e17083d907620fca5dac52717693336345877c999704840bf44f587fe100464d84f499931bec39b4cc78b5a1e02662c3d7239520e607a870f060d0c168e288390609330e37d92170e6d330605083910411300660087dc997f0b9c1b083f499730f2435485c110650cee19d82b483730e9c2cd80f5037118de1e58636996f049c2e1832b233a074a65ac2df219d32ce310871e9963418c18344118b420eb42088098995f007400780b0995b0f5c16f9076994f0eec43d4ca38012044a64fc04b0621211615d8845056d327600980090165326e00f8011015d32562e483d303a507561e981d499270ebc1ae83f0992342148054c8d87ae478263fc277014e43fa034c069057131f611782b898cf1cbc3c342af855e43d20a1c5f90d3504fe0a1813f00492ff600480d08c9f2ff43c4864e98bf1bec82b871c8aa3130c27f84fb0aa20ab262ec4cb0b1d0c96192837c98a31fa4600c7d702fd2ffe188862f06292ff662e879519192fd61378bde97e3039c8f948a78b8614bc4534bed8b8a4082459c8b30f0d0236046839a97d320e41444be780ca05225f2c645210d2f8e2cd8be285530f4435482a897c703bc2a284e097bf1aac3dd4bc98e5a12fc29681270a152f06325873688231f8c2084bbd8aea13e25dac11d02fd2eae42d84dc970b024c35d40dd8e5a12fc2e180dc970709c416a829496c742bc0c14a4d8b3629325aad1f3061a48225a9c59b0746293607781b89373017c03182b4827304e48da49a986ce46b24d2c5fd0c061ada4cfc38907e126761d69036914f12fc06e4411914e1042024c0490525266e0ee8065203926667878e5f054a3c624c9c0610291264601d808692ff190c39b4953904a1f624a2c061029d23e642d87d491db0b8480948dd84da099403190e4843b1a2410e48a181520a4a449c52f2075224608f832a911f172484f488b84260b8c14b487b8d160fda439c18f03b91efe2368f94853715d48d342758ee609d41cd413382660a6a065c0cb0f7d20e640687de902f2e1c1344805a03a022c35d47fd8e3a0c523fdc0fd02120092342c65b05ba1a123f8c01f019d1f160a281dc88b7116c35d47c3824605fa13ec39107060e5c13e47bf819200923dec1dd2086053a3ddc719079e) (ReplayFast.packedGroup 6 0x93e2618bbd231908ee1d991c8845317342ef42279e1e375a10dd17919b101d627c919909f501ce2d386e880bb160c2bd85e080ab1aec746404d8c921b0201bca150f122862018c073194100be01887c714b9000e6b88a5d160a07b453d4001806e000c12080011942361c2198435085a35fc6c1802f1ad500de001823d048235746c380370436017201bc04d000609046c3823b1a9608f46ae805500ea363c01b914e80eb1dcc3b890c91a9635741c3838f07de0f94471405d8ee21dbc3ae8d3b1b2501366b58003047a09046b1864b1aba18bc6c3403791120d2403a81771a3100be001823d04760e1c1ca8439177213b42778315005d000e0018037009a089c3aa8d3e809b0004026803700ba1d54654405d844e000a026c037000601343b8876f00ba364c3ad8d82809b08a435e8885006e18e40018257049e089c185804d1ac60c6c1c9802f0cf60d9c6a58d8b081e191c18f440f8daa0e641c782b70de6363c1508c230f2a30521c9cd7f0866194c36f8d4a8617000c11382290d7a221401b8639049e0e4c21687cf0dba0c2a1c9c7551ae908a601b8003049e089c31c805704520c743b88d4b114a363c829831f9b261d0c6cb402f872601341cc8387005d0c6e3078d9286171d546a942278ee21dbc02ec30b1a7500de00182571b0d00be43c867b0531000e01b8d871aba000c321831e8007080431280551aba000c00087730ee2358c3058d6b005e0c6c02e8227063f1d346cb42278ee2089a18dc7710ede0c7c39a87370a2e04f418d8d82863f34dc02b8d97113e434218dc17d12721e2449a42278a2e1cd20fac0db0312053a01bc7631ab9000e6ae874d006e094c1ca838f068200041138d630006361c02a8073885a35aa02ac0011941000e6ea877100061cdc655400380e6000c02a40738ee21cdc6864003863e059400181f51b0d000e3b8880710120c6c1a4800300e6140c017873f1af101563b88054844f34dc11386471b2d089e0008dd5006e094c1ca838f06821934113831f1a01089e31a82530002160c2c48229100e202418d83490e72140c28e8d871a023284885816519de000c210842d1ad613bc5dc4037872a0e3c1a080010732160c3b7858904d600dc1138641056e14942078d651a82355c6868d9b063e0a8460587891819103e1c78395068235741cc838f056e352c69b8d8f06420a841f6cc090e523032113c201072a0e3c1a0800104d6189401b87730ee2089c305430f93aa1ca44e54227872a0e3c1a08d5d1a6e160c2c485251a020c7c4ea89cb0e52365a02ecd831ad610ac65040378ee225fa000c23f04aa00dc000805d044e0e541c783410b06162428e8738844f357c1ca838f06821dc43b78d5d1a6e340439c8503221633bc3ae87371b2617bc278871c83d707ac54b8b0503c629ea02ec2550ea200da000c255000200dc02e8d5d0ece360a02ec421007e227201bc2591b0d000612c8d87006e1af412a82510ee6352c0008c0f0c72340402e87f30f82089c4528d611aca0a746cc40558e6e3502000c23f1abe094401b8d4b0002303c02a86bd114a089c14e877307d9015612a8d5d006e1af431f8d96800320f4000823f04a2095401b8d4b0e9e221c83686bd0ee6303c187805505420fb66cc8d8e80ab35741c3838f044a0c741f68d1907c62dac0bd816d1b0633bc28b8054861f0e643b8838f053a0adc1128647063a358c39f8d6b0a2e18442078d8309a220d42698cef1b2606141874c0f847e34da5b5cc0f010a2daa41ec2550ea33574317c7511b2d00de12a825104b21dbc41e8e211aa2350c3ae8d530c5e1d446ab87671a9e409c6a390750c22134420784f1006e339a710c88504aa08fc12c874f1b0d369e2f787349b33191c3604d638ee61dc410083ff0c62182a3a7cda70e9e357c7378d6a9abf18e469b474f8ee61dc410083ff0c62182c3238d5f0ece1d3c6b24d5f9b32357c6b290270e86358a6ccc75d1c421d446cc4e21a04e1d446cf4da79aba363c8a7875d0ece35ac6c990271b0526ce35f80e88dd30ed43c04027896a1b9c05a8e4120c612d405a8da7096a02d483f86e70dca1ba425b86c3004e388472189b3016a419a4d9c0b500be389471d8e1707d226cc3b18e32a0f7227401f82649367017c0cb808704aa002c71180d105060a7407482cd93660b32714c2832161389684b80410836106483d80870c5a168c132819122a213ea710c027096a02d483f86c31bfe38a470b83e90f99009e25b84b5016a41fc37286e90d861d84013460d85063892013c23f1c8638fc711860d004e385c1f4828305a603a2013d087004e00fc0208e211c2a0a0c1f490b105a726cc169508780c6021c0cb8559047e0fd420c8e211c2a0a0c1f48aa4a0ff1ba4715507b8082021c2ac84189ea718b47a95063896a02d437386e50dd23904715906320cf1d8471f50639c8612d425b85d91c2e0fa4833842d1c76425c1598e2320c63912833caa7161a2bec33a840d1631418e3be877705062ad2459c8b3169a19d459248b38ce619c459347ed8b920f4438c86b10fda22ca19dc3910675410e0778c01149940ee1d882e507e52fd60608bf4a073173481bc3d903b940ce08f909f069e3142810c05f010d407e6ed81631b81406e7ce8f93085637627e5c5a309ed3eee2e5918c994700546514faf8b420eb48ba4fad875e)) (q (ReplayFast.packedGroup 6 0x1e245128a310b3612fc7ee8ff50a0e1264433430ba2821004185849b0d37192c461449b910a3ccc731849b1e750c2e8a0830a8d33221c4b4464b917a0784464403187fe0e3c1c3803107e609741f8451b9a32100e68b90408803180c2fa83b320161adc20084030a361a62201c403120e192c47189128c97192c2e585f5041a181c0399133239e0f542fe86070e7e22141878ff48807083430185f50c0e0f5c8b391cf0d3644cc03944018766331444f840d0d6e241c4898019003e034420a88e3114a100447588d48803083444284010806336c2eb86d71d0923ae06088c8914b1e2c50a489f881a1adc48988a5113e241a471c6a90d4e26aa44fc78b113e2852452c3b31989227e4428fef0d4e1ac44d746b78d6e18ba444c38707e52216442862e910f1e244b14885934a221430185fd076a47243604885910a238a1f3c3e707d23dea442c79512250af625f80ef057a212217fc2ff13b121e61d790e6907b1e943c989ea906b0d9c6ad480988d2119c70e480792be26140f0892e8c93482427891f28c3b1874324893e9007155477287388b0b0b842c247f39e5238647a0430f861e1cac3968a34806300c46c3430587520c123f8c1211ca9123e30185f508020ffc64d848f092216c434d47cf82e23a6a3e3ca4d01de2d8a3e0c68b08c51eee19c83f48ecf03b40bf41cb89e2072a35bc6b720b91d962cd875b8e1e40f239dc5b50782118c43d873a8ea30efc346877e8e9f0efc8bf44f5811213d2166c5b105991cee34682d08dd306e48c884dc8dbf09bc06087ba8dab16b4365c68d23c51ade008801f1e9602cc33cc68d08c519de1e081ca862b0ebc18a465385da0d443968cb68c971dbc0d385b520810c56178835d0629192630e897903da246a31fc79512d118e63ca879d14850b3620083ff2405083610682cd0c6b12dc2f1461d8c3a247c0f0894c8c3b079c0f189168603169c3b7840108060c0230ac2291d19151e16b90648a37403434d431f8b96146a180c1a906010c6e4868799120d0b364838791122508462e5851c841b00b4473419187b23a1a074cf891e920a1c715402d863e08440c886150bea00b42fe825f06360834210865d0d861bac3738259049a1d947a78f6d1ef23e847d1828301d20a84166431f8322185410683ff0eca3e4a0c8c20d07fe06443b08fc0832300b4210801900220644043430b80321fc20c8c20d085206441858f9e83230834214802d03223b2426a802d03220c6c106836d13ba0c7c2a389e286171d941064211841a0844185842908463f5a108c31b005a098412f82108c2b098401643e587ca0f9c78a460f8c1e0f9c1f48f768c1f3c741f28f1286370834016831b04b6098430784291f0e0fa479b460f87fe3dfc1f48f2689e71734207c5a90bbd0c7e1ff840301850c6e106802d06360c7c12f836b9ef20fa478f431f87fe3e7c2148f9286370f941f3831b063e10a479b431f87fe3c9a18dc25f1e290c2e1ff8fc1085e3ef2074c28301d10c062e6858e85ff276c20389dc849f15d4805420d805a108400c8011041a3e7404382611fbe0ffc2fe818b06d60d940c887550e923f947f38d5b049e1cea106c02d041a0b041a683e504230fd4471420d9f0a097c3b18fde80af0a04724402d841a0ffc30785490636103c37886e70c6a00b431c8257048218541f286c31ee63f8c02b863c805b0c6c1ff860f0a92103c37886350dd61b0c106802d0602092c30a83e505fe0c2c30e82111fc10c2e1ff860f0a920c04125861505fe0c6c20786f10c6a0f9401686eb0d8608347e8861704230a0c16982108603183c18d83ff0a92103c37886350dce1bac10683ff1f7e3dcc7f08fe300ae0a0c4d988a485ff0bf418d83ff0c1e152420786f10c6a1b9c37586c3041a0c7c210834d07ca0c0417f84f306163f847f187750cbe00e2279c5f50c0e0ffc7e98ebd1fa21c8c279871f0506478c83783bf1329103e1ff860f081e152231cc20d1eb518d61068f848c2b3e74106c3ff0c1e152421085fd0bea19741ff820d0eca406a106c60f08560ffc18d85490dce3f143788f7f0dd61b0c1ff842b1f86197c2fa86070496095c3ab8f6f1eaa3f1c02b8283041a200c45245498a9210d42158fc08c1f0c7c6f585470a9a1d944958dd906da278c3ca8a368073185401c82830d9638a218dc31b0c1d18be4868789122518962148dec863f18bc18f831b0c4a0ffc21a842b1e4e3f040bc86f11efe0fa44718d0f117918966e683ff063e0c6c3178de1085237b43788dd707d218d429a85410c4918d62fe860707ea0d8439b874b1be518be18f83ff084217f42fa862f1bc210a432e8dec8c5f0c7c1ff84210bfa17d421a842b0cba3f0218fc60f1e6a37ac1ff8fbf0a9217d400886070806007c31786eb0de212d47f08f8507d223ac471840708da103447a8e3f063e168c27c80b1021a1c7a317c6030bfa1adc7f1890711e21a9c489462593ba44744f0460f9bd60ffc7ea84271f7d17ae0778ea4881f10842fe85f50cb90c6e18d83ff081d134e2168de8881f37842118de8863710ac18d43ef87be07721c9c7dd10ba136a1a4c46b1e5d0c7e1ff84031f950c6e1ff84311f790c2e2fa86070e3e0c2c03683ff0856406c3ac8fe4861727e43cd89f480b7016c2f58678844b0c841508224841b185c44690950cee08343ba82fd0e3d) (ReplayFast.packedGroup 6 0xf0c2ff86090e6e1cac6aa8f1b1dd620bc0ab8ee2819b0db42ff85f70406080445c401d921e02bc1ea88d90c1202bc1ea85ff0e6e06942e488bf07ae005c00e83d9019a1dac1e183e10406235c465872b06a20bb41be88ad104e1e443c3832b06521a94092863d054922fe05783d711a122e68e68d3091131ac40609016907b1e4c4e643f78bd602bc383807306fe0fdc3c085ad0f2627143878a2687ef1c1c4df870f198e2872103c70d138a1cac4da40b78e562742057c889001e081400b8207003a02bc1da889f073600a4002866d07ee02da057c5f70c1222e446588bf075e0ecc38f800f040200740578777121102be057883c917f081410388ff073520f641e8287050a3d3241ece27050638ba41ac83d0e1a20d245cc029209a0ecc1d783f50bee003c01086090402007405788bf11ae232c1b690d311721c7c2f580ed1c1a3abc1408eb091ff003c00b801d034e02bc00245eb92121c3446b453f8a7e17aa478c8f1123923d637785e291e303d448a416f82da36ca0a8c15102de05e40bd8db682a305446ed816d1b7505460a8816b1d69058e0b188f102be05ac74d48f182c636ec0ab8dc482c705bc0bc81631b6523ae0bb815f1ddd01261d8800f040a080400e82e500923602473c0ed12ad238e397880691ab1c1c18348c981de03c44a348c39b723b142138eba917b169c0fc84b50d16469a459c5a70451229e1508786914b12cc2f1489f834e1dbc1e0904c910f05a46e7488590e63c341408f1690e70a1c1428f06907b270c3878a2086830dfc1a048358e1626ea403c2ed19d51fee25691868fef01fc10a82628f8b2d2c3958af2851722cc5548ab30cde2ad2058c013001202c201bc3d90b9a266c81c841503521dbc1da840d20ee0fc414580368d2f049c1a8872d079640ba06ec52d01b902b634b80ac8e271da42cc87aa8dd30f7c2f3401187be004236dc62120e91b5e1eb82db20251b261d985a921261b2480546cd928a003444e46c9a07218e420a45298a5212fc2ea915909b913ee27d87f709ed00462e685e70022077234dc5a70bbd1a6662881d28c970eec3c0463f9e321c6231dc59b01ea1ba2040c121114d01ee040807b004918e60458043002118be80e837f039118762d385cd0782402c849921d0bce077404580108c33191c83786610235182e138905b06fe0a522f5c1ef0bd516f62e591608a7b16f429e85d4844b18ec11246078cc6023c22f401180223d722fec0110f8915a600887fa89eb00446a4413f802204fa099c0110265032e00880ca84fb004413e42cb80220b2a0d6c011035906ee00881ba893700448d94403802215a21ffc0110c31051600881448603004490c40ff802203fa139c01104e50bfe00887128237004408d42d18022182a012c01100490b36020841885332a6453e81e114bd08361068299183e1a9c61042998d621aac645420d990a306c3548c82837b00f40308185010d06de8f69183186106c6261854f09ed038607781b680a7004414c82950116423a01ac3ad013606f2018c281036100b60168ed91b920564751402da15a36dc0ab8dc0804700440298004803f003488740198df63392008c0e10c5e006410685590062008c016801107fe007c1668a2b13fa100c3d1863f147a460427a80b7134600d450542cd8f2a00b201ac40701363852011c0e1041a100c0168023107a23fc31f863903c60c043ca898e80630b3400c402d80460b444ec802d003200c447f855513c2156424d85fd0c0e0ffc4f58735006a1ca417f8fc88937008c24d460390ba213a24dc02d0c06100e00c91f50b5215643178d5b237d0b4600c803111fe0b362ad820c806b008c31784f50f22279200cc0230c0618bc0118019006a08343b785a70602244c820861d0bae0b343c88906859b0f042d3801f23020b341684019841a006400f862f0602100c2eb80cf093623c2201c62f0b4e1dbc2014603907a23fa24cc0bb093117d643990ec8a370f5c16b905a854b39dc7b582a51f1d12666b98998891f0f6481d440187aa40ea187c2e722f5008e01180e1806223fa038c3a9149901561e980a2806f03841cd40318f26244a011c0230b4e18ba011c071041a00dc2e58885004600c40398301080217f42fa86070e6a123c187851b00aa0db441a88070aae197424c4055804600c4206840100aa0fd228dc07100620c0420091cd06da1a6a24cc4990db61b247fe44999ff61b34803448f80620c6e1da8cfe861710cc6f04071806e172c18583610bfa181c038430b806e172c01883b50bfa181c1f883d500e31cfc1878f3e80ab180c2fa91cd05c2123c34e40378bc2008e018840d0cda01cc1da83010ede100410685f50c0e175c820838d07e244cc68b820d0046006401b855b0aa611140a5864b192e245a01bc02904ba00640088e8d006e065c043403787fe25b46c24031841a0c6c01b85d70616015428d8555006101561068197239900c618d820d006e17f4303873506161adc2eb84b70046006401890410352054c0384031803e0e3c1c3803123920152185c31b041a00dc2eb8401002212dc00c80870a361a6432581a911ce00c48204037806e17842e585b706364504200820d0a4e17f42fa80230032181c18585590e6a1c7434c86b702a60c3c24c8a43131e28d451589d50e1647ba35bc363239912663b581a3110a))) (q (q (ReplayFast.packedGroup 6 0x281a49cc5cb126924de3ca8910923f0ff448f49358b4a177a498c4b1120924be517853713ed24ae023812a80230ef43f080a5201602a400849278bfa39ca48ec5c9109124262e28a0e8f7b0c7448e4677882e18a4316877c8c9f11bc30184d887270e4c48487a30ced0e4e2f186770a4e155c2ad83930c9d18ee387863a87270fe41fe88f31176166c07783930f79193e32788c7002e230248ec7390e5e3cfa33bc91111c224740c78676923f17f44328508923b193c463491990b21362487c5a70bc1063e1da85a707b240e42e683f10bbe063c2a980368c9f193c488450f87fa1ca4287464f8f22193c2f18909896e2412483c7911421234658984708e27170c0d283fd07f614bc38988d091e30ff4397850e83a706941fe83fb0ae61fbc0e948df896e23c2468c8650c3120d62d29082903b16442ef47858b4216744a8476987f6127c48286a7122119de3c4890a8c9f156c32788ba8c73166431c464f8aae154c293867710b6193c2e1861910da1fbc6b687690f0a20741fc89e900e61c1c26f8be301ce45544b3481d8b86186443687ef1ada048442d81a507fa0fec3b58c950f5607842cb88e10f2220261fc80730e0e137c073915512a23d2c4ae47858aae23ca3b4c5530aae19dc42d864f0b861da4511878914511da60d283fd07f61c4c485464f8a4e0fe41fe8a1b0c9e28bc364c70b0b321362327c64f0b2e166c501895b07821b244ef887b0f4628b233bc5570aa6149c43286770aca186450d85970b32280c51786c913be1e5451946c99e9628cc340c791145919de2ab85530cee171c2e18a0e8cef219429381a507fa0fec30c8a1b0c7228bc327885910921dac519464f8a4e0fe41fe84db01ce03bc8f9895a8c730fe41fe83fb0ed21c2c8b588708c330ff4090850889c30ebc7d544df89be159c27046098c9e1e94327879b0f26318a302c27107020bd414a88d9008a00922ffc1ff12a6201a2fec3fb07fa1eaa2fbc5670aca1ca428345eb8d0202da1a9c35306aa0d445bb45518b4e1e121a4c349101113d60218cd50225126e16a80a08917173409f81dc8843120c314441187b60b6c1b0916488070f046be43ff8a0a3bb21dcc0250222045c0528d3286430ef40e44307860e0c845ab80f517150c8607680f1176d0c1e5d68b7901de30ba007c00f0c7101ee007807a8603003c30c4011801e004217fc00f0d91014e007805285a7003c2fe42d1801e0ee2165c00f09e904fe007813e8267003c09940cb801e032a103c00f059506b600781ac840b003c24d4203801e100a100c00f07fd05160078144839f003c18040ff801e03fa0ddc00f0375046e00782fe819b003c08d40b7801e0b42012c00f004902be14082d280932bf453981e3151d008635886de802f17348fd400f801e005c484401d8b52177200bc81d0bee182400e8677123a0db41b083670e3e34748b38049002e00840a486090bee207430285ff19e21c7c10188d10bd602bc06680b712621e2449b40b7921e047c05b40cd9cae0a7c77340b78f12261a024c0cd13a5003e0078909103a00741d88d810cda246404b86770bfe18248bd83f506ce02dc39b8f3f0092081c20840498f122592007c81d120e003c33b801d11bd003e483881d0bee003c10280170042182410088df003a24641d8804904fe0a54657848b08c2122448f836d06c20d9c19081110e3e10840e784fd09fe15442ab857f029e40dc01741cf8bee182438f800f004204441008307106a3abc0e78ec0923f241c46f891d903a0fd248dc5a30abd246640e82050402450c00e491787761c8a154c26f055120264048e1486931fcc4048348922b1cac79f40b7947e17fc3048737016e3cfa489c4b50bc1243625a85e2903b2074173890991be241e3ca890e842f085c5c1490382d205946e745b18b621e1247fc6f50cc21bda478c553220d093e12781dc91cf327487446cd831a1b3223ec08f08fa426246cc2d92095235e1e08d949197188430f877c91930d8c39c48bf88361074240c48108f2138c2c748b9801a00240a748a79d6a05646ed450d8b82143206ec3cb01b903862cd80e0806b167c01a476581ea1d92269c42509a50cee1c4833a913f0b145fa45bd8a9e16f230ec89f0c391ef60f68b528363168c0d846078b923c4213ec38b04f911fe23f8606843b266c3de41ad843a06b215ac3db0569221629a8df890670e9465c45698b8220ca1dcc3b90ad121ce1e58d208f870d543e1483d87a22fb20e1c41f03850e661ea8d3c84fb0e6413e482f87aa41da347c2710d1d19de40e83bf0ced12663b78cfc854312644cc8e670542397240ec9030f22243a33bc68d1b0118f627190c68adf1b9437782b887ef12fc31d43eb910a38744398e110506384a1a7c2c307d5037609380dc8657047428443298b623332193c54520850c862ff85f70406003c00b8201010e19741334307860e23c449343079192239c4dd42a58b6a19da00ec01d024b0d9c1fa40cd8f1220f403989d0803b243c3c4801c815f17fc2fb86090e6e1c7c7c882031ed2005c010832706423ba47be836d029100761fb80af07ae0f541ec83c3002e008400e896b130e25c44c5897512de09bc17683a5019a052448c834f024a1cac152881d060e039c07691f312750a963b588a9104a20bc194856f114d04961ec83d512ea0d3c4c5876b05da) (ReplayFast.packedGroup 6 0xfec1bb885910a6128424f80bb0d4e10543b4898286ef06d421b81b30b32165c2e082fb103a0fec1bb88690f66127c3538809147110de0d985990b2e0e4c293852b0bc627dc4a791f113d90dde2fb81b58ed60bec40e81b306ee0fe421b895b036a16a417f82390766260407384770b2e16645018a2f23e221ec0398a0f0bc61da4383852710aa216c26f447786ee207417f8981034a16a411c80e71806025c17d81b307f20ff41fd85fd10e221bc42a885d10a2136c23885271406178c25a8769141d10de3b582fb103a06cc1bb83fb0346166c21b85fd10aa283c250849f01761a9435386b1145a26b41eb91c905be423221bc37712110bee0d982fb0b32242c17d81b30b36165c40e8393086e253c3018f4b12a110de40e80730e0e0ed425382fb0b22178c29389110366165c1bb839307f208e407384df10b2218c21b85f7140510de43d88e5126223ba17dc4a706ee0e4c2f1852705f627cc4fd84370bc2173423b897a886f0e4c2d3878913ed0bee25385e30a4e20740d982fb0bc216dc2e68437142e263425884a9034a28ec5048f4b0c72290221bc4a705f617842e685b70bc6149c0d984d106ee0e4c21b855f08e6143c0d188aa8a1f24f423bc1a5115511ce40e81b307f20ff411c83b301ce3b9426d885910c60ab428381a50e5e25da21bc76b103a06cc1bb83fd07f6283c4c084b1095206945168a0310e23d2c42e86c9145d0bee1bb85a708e610dc2d284a70bc6149c23985a905f622aa239c5a511de12a450442fb83462544254893a855b0ff41fd876b0b8221220d9c1b31221086e1fe892683a703b446141b383660ddc47b41b3903a086c601809703a606cc0da839307f20ff415689f10e5214d428388650f121e444268a23143e10343e0866d140228342548472855b1e240e3837707260ab44c48933125e1ca43c883d30c3228e43d8823b115e284c4d886b10f0d0ab660186490bc647c42f18393081a0ab41bb83f90e5212e4377907707aa1ce47e4421b83a606cc40e81b506ee0e4c1fe8959129e256c49e85350e52141c4368789105a25841da883b12921a5c67f894a83a706cc40e837705fe25643c48ead006e25820dac3770b8217244ad82ff130106ce40e81b303a61ca42e08477035e068c1fe82fb0a6a22ac28387b1115e06d43c2897d07a61e1c3c88a05195a269c35889fe836b06cc3c4821b03690bee1c9878908ee27b44fb821b8366074c39485c106ee0e4c1fe8f4b0436479439c8f3f1d1a14d4283886d105a1e4450f8983139e20ec34b89c08437086c29a85391241086e39485c107fa141c43687ef0f22260c49683d3014506d60e987290b820e4c1fe89f71446262429a83d30a0e21b43c887ef147212d42f185591266028e0f080a28367074c394847703460ddc81c811d0a1e168417d81b3006e242a0d9c5a107b240e41fc821b1e7e06d40d985590312288c5008e0f1d86122420642fb8b22105405d85cd07260ff41fd90dd0d36129c4fb88851425074e23b83771406286c2d281d313020bec1bb84771406286c1bb893713be074c2a3898083a70ddc0e98791121a28b20e9c377126e277c2ac892903a616845178f4b0d01074e0f083d30b92068c3b583fd07f615cc0e987e3023e07fc4e489bd0f7b0f5464944778346167c46988bb119a0ec43de847706ee068c2cf88d3117623341d887bd1436168c2e688470bbd11de1bb839313e6167c0d1876b07fa0fec4c085c90f56283c42a84a90942127c05d80c10d4a11dc4d647bd91a60ddc1c988ab0a1e14d429c811d124240e474687bd1dca271a466c37707262684466899691a70ddc49b839313ae277c466c535115522ee2cf81a306ee22ec46685cd20721a6c08e84370a1f1dac1fe83fb0b82219c28748cd8136167c0d1876b07260ff41fd88cd0b8222ac2b985350fc63a3426b48cd8b3e068c3b5837707260fe41fe83fb13e626042e4886f10a2283c25484709177167c0d1876b06ee0ff41fd8527108e22ac50d89810ab21724494857303c2234a455c76b07fa0fec2e0872922a5211e293859f034640e408e884710c31dac2e0891e908f0ddc50d85590a8f00dc21bc789145d0dde21b88ab0b3e068c2a385550a9e149c1fc83fd07f623cc45d884701de231c26d81e110b221843f18a4d06ee247448848ab886e151c2aa854f0a4e0fe41fe88e911e622ec2cd80ef09b621843f18847118e078410580711216022446648478a8e153c47984370aaa22ec07781af103a0fe481c81470a2e050446d89110e563f248658ece8c0725742588954886f180c21b84a70b9622ac4744603886e129c2e591fb086e0e4c4a784a912a910de21b88c1103a151c2a7852707f20ff41fd85a9180608e404b80e711e6165c238860309b510de49c885f108e230447485a90a8e149c2e5839307f2239421b86511226241249cc8c10a8e153c479881d0b5208e407385470a4e0fe41fe84db09be16643838073121523862e589128d930fe41fe86c88ed3171c3b4459d87f20ff41fd859d127d234e3f184d68a8f172c20785471221207649b88e08a8f172c49b85470d361e244f345478ed6172c49c881d07260fe41fe83fb11d2239446088ef09521a6c0d185c5121617f4437885510a2127c23784710d6219b433a809711a6151c466493f8cde44ea49dc1a312a91e163c289610b3e)) (q (ReplayFast.packedGroup 6 0x21a429045e58cb202da23bc2550bca0a4a11ad06f0efe16b490b4023846a11dc011839a908719b4421447785ee08dc23b48858d4e2dc243dc575223121c6049920a90df17cc82b486989921cda430c4c310d221840434869808200f427c486180c2463242fc5491b5521660d08059089d21560b28db490a72ff416945cf80ce017c13542d387b2173c0d481dd05a6024c28a47258e4a36d46e481751b9d21360c885e88fff06ac3ff484b8dea23fc3604849804a126404a476d85c61db2423c4350852378a1dfc38b0d750bd61df857709921e0417a906e8ac704dc2e7851c8a7717442b1853a9083010484448279e4e3cdc2168dcc903b06ac62e453b822a14ec7528033806629dc52c80ed15b5203655e871915fd20266b78a50900f0d6c45147fb877a402a3f1c66706af024c22f435386ae0d4c3f1435786a60d5a3f9c21305c6403a1abc35b06ae2dd23f1cb7d06b230923d6d10118521c2c6134275877a069c1cd827504e21b023b4c79d153505163998731108102a67eb84d31f79029605280a90289186613882d50c310a9601e82a48d27132438246798036132c8594619877a228224cc0a50c310bd6349872282830bd424c40cb8b9e0f7c80e81dd0282032a0f2c7690cf21e340f28f468f1b1e4c54e46798ed219e43f1878d0f421eb23c6c47316ba1e3453081e915351f8e69686788f6b1e8454c479b8f261e6c5a847ad953207a452f44ab965212ac59a46798f4a1e6c3d08b090cf22c1a3cfc4ab15fd1e163c28b510f3e2d3a3c2c78d0f2e2d323b4cccf0bd11c4e3c98bb28dd33d1c0f786df8f26298a364c22f04cd1a3e00a8009022d1a0e16e80a08d03482477084628cdf062447d444ba3e2178a209c4b30826155c225461d87be187231cc79318b5186605480248c2b1c0407184ce8c0b1a4c34180b68c070f6c8e845fd99161cac62245f785da0d44679424f825a03dc12745f58be645a22f6c0b121a916ee1bf880488e3101c2384591802e156c25c45858b0a16422d0cc210e560fb22cec3551de10e4e3b88e7a802316a400840a387261072003c0a3000d164605185ec8b0b028c3d64573988231d21a4c3490fe5151e21d84f687330b841cc452f9ce2426c818450f8b4207fa284c2d90d1d10de1e48806862b032c63f42fb86ce1612144cb450512142421b803705f50a26287846f05120b945a0879116890a265578509076a0a2454a846f05823b945788b450f221cac5a08cad158e2cb413780c110790a265a28315152a0a2452d81e716060b9c237c46f0a1f2c0c3ca8b4489b70f7c37481dd025a032a237c3f506da11bc26d8b430a1e0fd45aa8add20ee0f5457882ed07ae2b1c5a282ff152a0f4c0d2876b14b6047c39588070f22209c5a0837d08e62aba287c46f051229e4284803707ea2a540f0836d14b514265a184db8f122d12252d1f3001e417223bc2050c0911ce2da86ca8657171c239428988de2d143c48b430512460418ac79116810a265a28aaf05120bee3ca8b0285132d143c48b4308de0ed420680370cda2a541e985c90f222d047a58b2105f629e41d4809b09ae1f643ef9019115220340ea832b04de0a2416082a322f60c543c342fb968a1e445a08789168611bc01b8a95076a08ec17d8b2d158e0f5435883f305821b7a239c6ab01821c6481287fa88df2d1421bc793167d0ff62dd84ab07f7115c38c80c10d6245f21fcc891213d0e4e00684ce85f72bc417d8b44806f17341ec83b5006e17d434d43778b4a12d48a0432b995a2b1a18ac72b15e102b613882d501590bee39c8914855b18b420b421b8b5a046c3be41d981da0d6481f40ab814e02ac01241b5808e437a0d9c5cf03220f6482e91f3001e07720d1c3df0196076207ac0ff227d028e07a80a311f903d63c989108147244440e81b307f20ff43b581b50b820bec0d1859b055a2164051832b0a56218410d84db09b2047439780e701ea1c1c81c8977062a25ca195c5c10ed617f4432881d03660e4c4bd9039023a2184478852f138e45e449040a3836a17043b581b305f6166c0d185fd0fce0ab43ec881d072607341e980a306563a3449086370372271c3da89b686570bec0da81b30b36068c29588aa85f7230440e82ff118e207417d85a50472039c1bb81b503660e4c1fc83fd034a0ab442c84db0a56239217dc377036a170417d881d03660e4c21b8477065627b44a8852b0b520bfc239897d0e26248a195c377036a170440e81b307260fe41fe84a5034a0fec425884f10c6217419585a905fe08e44bd80e70a56136a195c81d03660e4c1fe894f127a14ac195903887f70bec40e83f907f611bc238866f0cea025c601895d1282123c49e44a586ee06d42e0876b05f620741fc83fb055a1674425846f08e219b433a8097180625744a083b105ca174c81d4477903a0fe41fd8a0712c2300c17f8097131211c40d282ad109510de0da85c10ed60bec40e81b309a20e4c1fc83fd07f6169c206866d0c5210dc293852b0c2a27b4689913a886f20740398707081a19b42e081b307f20ff41fd84d910b2217c43182ad10a214240d2846f023a40e44be4377836a10dc0d985990b2e170440e83fb06ee1b0c23b850f12a2281c17f823b101225f44d3885901821ac442984a48a1f20740d9859906ee3d2c485447794263d2c4ff4377920e06d42e082fb103a) (ReplayFast.packedGroup 6 0x300c04b85a9034e15b45cf8ba306961ea40d285c708ae0a8c2cb8cd119a6234442784bd10ba163c26f847f0e1610345d246e98b96243c329869a8dab1784329c553097106d652a8a630f1206d401b8a60836b06d434e86530b46298465683b52302298c06980b508de0a2452b8f6314961ca43588e03060238020daca630f120bfc34e823b0ca629847b1823b05fe034c1d98c03230210340398649193a06d42f184b70dd6264442f8e8c8ca72954329878914c5194e34e8a6314c232b401b865314b20a245238a57149606941e9866588ae1ac4332469d94c61e4452f46658b2e19863b58729097e20c43c346538b8217145cc44718b7e47fa151c59708ae12a423842438486297415191810c7316b453142a38956297412182a314c632b42d645b98f122e72151ca5514c616e415145d590a61a6a151c2a30b5a0b9c52383d920ed0a8e52485ad0baa10343368a4b04de0f4c2e48a45149e135c1d4872b0fb21ed480c88a9054607522eac5ad0ba30ed418745b985fe291c6018e2d14c616e45258a57149e1cac3f645b99806455402183b307aa473c1f9835d022e16542d6c78914c11656231864911e915b617f8b648acf19b4861455d870609dc3bc44ab895629422a5c4b70df114fe69a9020869f1e541a7453d8e2a073a255c79514c512860e7906e869f1e745d2430588ae030425042a385461e1a121ca5d07ee12ac52f824322ce169c3b783050b9a105401b88530bbd0c161a7853e8487297c29f853d0b4e0ed420680730c4e1a74330866504861e445b98b5b060a2da229fc791172914f61da8cc484870bfc121834f16de2d845c9889f16cd0d3e1a7879116c90d3e3c8834e84870f5c1f983f10dfe090c15f44ab8956297a299cfcd1ff210ac6fb414184e20f6c0a045318a923782255c7a30f222e22163ca4b058e2942237ca45013629221fbca5f0f3229821d0c6a911090d3e4218b7283df07bc0ff42bd857a07fa162c5670f7108d67168c9d029503c611a8baf01e22eea11ac0ed01de30d2037c06f04690af60768359180101be3d2806e83e720dc1d083c5069d01be03784ba83df03b460041e9824604845e141e582461cbc44941d19056224a05cc6b119b901be3cd80b903a201bc2f441d183a207a43c641d183ca2f5c05c879303de1c5c0f286390a961e6c05c81d1185620ec3cf8c5924121c1c5f882c483a316541ac81d118b203c446388f91175074690484630cfa165408d879f0242175429e887d079e406460b81d1017621420f7c1e50f3607cc41d828907821e3459e80dd03dd07ce0f2879b07820a243c68ae50ca607be1878af8817302e40f78f468173079405c8793051214cc0f2879b0ba214a405a81f31076157465e8cbb150214cc2dc859510921f643ee87db10ba21fc2ea82bd167907ce54085330b7216542b687db10fe12ac2ea40b981721e6c346846303e607bc247871283e707940f9879b0e9e16b43a887070d1a118c1fb879317663164077879f0da90fde0f2879b0e9e16b429887510e0e1a34231879313522b9459e83f7150107ce31c82e508dd02e63cd874f0b5a1a3423181e50ba214c42ae876d0dd207cc38b81211db6007c05c8793176614fc62c46e98e9e16b40f285d10aba14c43c9878d0d1a118c37481e5024210040a68eda91b7048c5e24437824610da469c12302422a22466c35915a5231e3878d2491832a9426b8a6e9093135c42480e110763012285c1230e5a142a45dc53303d2332a455d21d21d647ca450c72d178d21a609181210e522f1a3efc7e30fbe117a428c2dd0d6a31f20f2c5e90976079416f83d720ee1e6a426c22b04d11ffe532809b15050ee63ff83b88fbf09e415b47858456428405040238002008a38bc7930f4a2f3a374c1ef03d22ea22b6c1ff09ae2faa291c35d0e2d11d622a83ab8e1a0eaa0f2c1e50bd21e6c23a81b30dd111d60f2879316b907960f28595046b1e4c59441e58f262ca43c984ab0bd21e4c3cd81e508ea2a042f481b31cbe08d42ea887d20321e1223ac09b09ae1f7c3ee87db10a2217443f8a63046a17542b6856b08ea19b48f18f950b5a1c1c59e80ef0a4507960f28ab69093026426b8c068d33047c1aa869890870cac5cf47b589ae026c5f447a99722101c5d1476786b21d9a3d0ca7509ae2aaa392c7a914d114a6540809b156d09ce139884885eb130c17a42c58b7214a20a8c1510e4907661d381d885530b1415444e187aa1382245c3dd091516160b08902879b0f342c2476d83ca0a2224dc27109351c5e16b87168b270d9c35145298b2614a236ac5331ec106b616e81ac8b0b048c471440b83c23d42204c40b08121612360cb3115861aa459a46338d622b0213dc45d04f50a9601d82a48a770954319447384ca09ac01f808683cb17a48b381e4804709c401143fd8052210c1cb41e58bd20ff40f286d50f350d2e5678a9d01822cd211ac54b14c507962f483fd05ca08d48d585e9046a0ec41fe82e5069607943cd84730f262cf45728a810bee2be211ac5e913520ff42f483b103ca1e6c239868d0ea208d429d8e510d821db23c2c785159d1e5e184900089771e4c25d4785966a1c6454e43fd8bd20ec4170886903ca21341fe80890f0912ee3d08b4e87fb1ed425d88a10f2e2cc41fe8b2491471cc467248a1969e2cd454e832b165121a687380d28eff))))) (q (q (q (q (ReplayFast.packedGroup 6 0x626053848922f20bfc28182a90f1a1ce438785a90b9a1dd417e84d10e221a8c2dd87a71f22062416446ff91f607741bf86fe8f4f16a417f85cd05d20626279818911f607741bf8017096a1bfa2ddc5a90b9a40c42dd900a8e1f029c154848905fe45e43ba82fd21021a363ce85030e721a8c3d6878d1fed19be3ce82a889130aa43ba80a70c120db47844323a146073a154c06f014e0aa456482ff159e1e5455e42a9814e0aa42e685a90646122434083c123e61f048c0869b0dfe19ba244c3230552029c346801723e21222346c2a9014e16462c884f28647029c15482ff0b9a2c248f9905d16161e44279801708c62c1c0c491f10d1a239c0ed42a980de029c5a48b4b05521e5458242a980de2d2c1e885c1237a2cdc8f980e7165e1ac4394870f0f0e22b445788b110b61ec4407903d078e165c08e8b23064640347a580bb15620aa45a3475b8f2a2a72053c0a70f3a1d6c0e387f51526029c3ad81c70fea140c1d98ee50e720bf43ba86a301a61c443d388311d291fd63ad83b31dca071c05385030e720bf43ba86a30b421fd459e8ac51656222457747f581a61c443d38e948b431ca42d047a78f120d2a3adc0a70f122c2a354c06f0f122d2a30dc789159d0fb63c48799169d0a9e3cc8b06814f0a9c1f680a6854f0a9c34080a6854f186c15380a70f8246048de905d23e6118c04b80e70cda1e545948ab7167a48142cb875a8c3701bc30d80a68d031e545a844898f462d321f6c795159d0a9e11c80a6849f1e8c5ed42398f2a1e8c5a742218f462d1a053c24f1a46029a0fdc06f169106560378ac8824f049c3978e58814f093c0fd82fd0f4e1a040538acd05fa07ec12787a70d02029c1d98ee515361aa4260901715ed029e69485b3047203dc83580a7004a071c281840d00e647948f8844b0d221224069855b031206540c992170cba0fd403582c104421fd415383ed1d1a02a456184b115951fd63c88a98854f04cc153879115e91aa635486b1190d1e9e0fd824f0f4e0ecc54d8b4d159a06947728af7106634b455a47a79a5a090a340c24f03f60ecc0378ac9152e3b945798889165d093e0fd824f0d021f045844681a01a0b2417480d31516035455e8aff0266477a127c1fb161246f454583d3034a17045808abd15fa199457f42378f222f2a0fdc1fb16162d442d9823901ee34a480683b31e961e6c03991e50896093c43b83c307ea0b0459a8ab7153a2b3c5a7868115f107ee5a8806f16160ecc77281c7035e482440586c30f4e22dc3fa82fd198601bc0aa81fb046d202e2319209038e0bf46968ee08fa301bc582479b80de2d2a3adc80b10ba1d6a14ac1490efd08de2d08f3e804709c41ed839304060b6413883db07261f4411b8023040a0a5236fcb3d0f2a2c022f4c6051705173e06f811683d307a4144456994ea030453444bb967215a457a406f897617a4691879b0dbe3d2c03744739982173c23944c189822b323e8c2d920b51e4e1c08e6c858b0d64162478d8e521cb461f449f8ae2127a285c5390a1518fe0b1878c879f171c31f43c78b8246ea169c5270f2506ae1e383ce828306ac0a0406f82aa01ba0c8c2d3032119e60d58678887310e445f407b80f6408c01247a58706457202bc0570c1b2ffc142860c80af3d9c02b8f8c8e3f189c38f452986ca21321e7c3d3079e305a27ed0f70fa213f21d5c52916510c56540879514dd093e1b683f08347115c1d541338d821ac43538aca825b34a40d1812d062a04ca0d1c3df0346077407b824f0afe1e922b6c2ed06a215b2418c729114120ae13e866a90231bbc231406980ca01a23e9c22d04d119fe4608afc8c4b0ea48214549a17234e2298ce530a62152431241ad84e21fcc33f81ac8f9f056c42a427984f20aea3dcc35f19811dfe3bf851c8e4f2d548e64709824e2e9a275c7cf1b8913060608b3285df1c24260872705de13aa3dbd07b04d51ed65fe90208b431cb457c44978e5a31221f6c7391e7e0fb439685a087930784287437d85da0f241be84968f530f3c8c747858f261e1206cc38101b11e961c080e48f3f3774791816b1d6d1e4e3c988470a651e4e211842f0862379a3c6cea51d2e059c6da47859bca37d23c1c04b083507960f290bd18cd1db632380b68ea300240884459897e219c5e4400788b2001a0f2c5c103c91c5e1e9872901010c0e1ad8302865b0e94137832c8e2713b443d434184de1ca441e41d187020d02091c5c1079a1cbc09181d087f717241fd42c581da05fc16281ee8dd30f4c093872f21c6319a162c2c50fa50fe684f83f920661f9c3a286e88df3047c1aa83268dd3207c0ec456d8eca1edc2b6468181821aac6b4881121f917561ed87848ad32f243c18d6886f7485c8a5432d8d6215a20f9c1f30e310a9e2e483d1024e1cbc633832d11620dec15345ad842a04622b6c3a7107111be1d38d2f0e1e32c2151cd2f23221d92121c5b5206a46f434041b58486297425582a308de06d453185ad097b10542e5876f195a169c2ea446f836a1ba41fb42a394aa0a8c53181b50d3a172c2d68a57195a4604206890f01a63d8c52580b508de1b943588e00854706d434e911d0b9616a4601823b081e237c2f080970a4e3a3429784a7054612f226fc043230210340398e2d0dde21dc1fa42a3948e296452b8f631496171c22b90ef054512f6069915501ce) (ReplayFast.packedGroup 6 0x6d617883d506ba1ccc1198342830f165c327413f8b961b52037c06f036904e603787c4826b01bc579411180de2d1a082c06f164503260378b36815701bc54b409f80de2ac2041c06f165d014e0378a5c809301bc63b403180de2c52011c5270d31006622881050899000e0118ce305aa000c09c84da80070b54011839704e24114671849b04560f6c14e813500a6080c21e82f7072609d41d880190dca0a3c371826704ca0d9402480c90062000c0a385e309161734041809e806309941b2826704461b0c05580310b221632018c06f036a00c40c340ab84ce020c2458608806303b4043803d1c0e3a8474f80311d4d01261ed82d500460e5c1388ce300a6080c1c98019051e1b8c37283b1026a10f417b8275093608ac132836504ce088c0248d35010d0126037826506ca06d41a6826700da0e7430485e30a4e155c1cc83150f8e1b7a00cc3db05aa008c1cb827119c6014c1018393076204d421e82f704ea411424d8297027e004c00d80c90032012405586f6820b155c73540ab896e1822024c49b027e032467183db026a0b540118053087a080c17b8275072e09c41c983b100920d94822801b052e08540888255002600643f1822b212e46dc298882703d602ac37d87010e62226c2af40ab85ee0364055814b0d461a4a055c2f701b2435c44c814a8093126c67182d5004609c4822805304060f6c09a843d05ee09d41cb839307620a5c09f80130036032400c822b19ca228c87a826b090e052c342818d212e13f414480490f121e5408240498f4e02aa00cc2f704560f6c12b86e70cb6006445190f5212e052c02485e30c1101260378049218a15640f5834913dd01267228f3d1fe23f6c2358048827f0b540118297042a338c029820305ee126c11581bb04ae04fa0ddc2d500460a5c10a8ce300a6080c17b849b045606ec09fc13f21e906ee16a8023052e08541ed839704e2338c029820307260ec409a843d05ee09d4822849b045601bc1b281b504aa18242a586f7212e04fc06c86fb0e021cc424590b902220edc27f855f03750ede2ec85a3037714c4183863e827f04fc82340538d1233da011c2d50936022c02981a7077a06ec2998217004506ee0dd805287330a340f38768851b2c2c0e9c789161106ee1cc8078813f246c2f04053813e014c09cc3b100f301e409c409f80de338c029828d076e0ec41c0849b01160b5411590db103617b4023804304ce027c373865b036a06ec2c685d30f1230ac0e98c4e8ba730a40e98c4c8b1b16345d841bb8b2201bc0da8795037603b446191f68b231e543ce8bbe8b1b1e245d940538936022c16a827100a63634299c66d0d1200a4011405385aa338c24d822b04e2022c0588cd721b6206c029821522be187c13344db84e233d4825449f8e5212262df8787115e22c43d887b3093e141a15dc5530b9620d213ec20304fa0aea225c5450d3103860f080e0887b1dc43b980b6874b1e8458e439f86fe174a196c5a90b190c26345832910f624ac14d42d385a60c22191c5a9004a462414443098f2e0c247d9875320110b4e38387470612400c3af8fb48443009414482210d8d0b2604780b2854f1214738424f8f0a0b4c1278533084e3f3a127c4331b21040e6968102848701bc5648b4b152e1fb45974103804a0a2408182218aaa172c20741038c1201bc2da874f04421f42012c025014e3234081802523ea1822081c103004b029c19682430e1e08ec012824f0f121e6461c424f986e1e4461d4243848600945694243804a0b220c3c18703771e7424441878cde30a2082cc5318ae313408284071f7d054e35386e8825b173426d4105989a14ac62b4025814e0c8c01240f78eaa400a035c55b0c69009619685a90a06009403581050ab242049038ead0bc6177c2bf84f9220a12143168047193a38b420d8153087a0662035c06b00f902ae6318c8918f63204203860e80fb01f43c4868080fb2c2c3ce8b5080d70cb40358025014e1dd430e91f324124604073870700fa1e545458ae70e220e94552407d96160e7c2c8871115f101ae012832d014e04b403c806b027101e63ce82a680d741749048463242e01f48f980f7241241740358243089602ac2ad911f2052064c3e9406ba412118c31391f303760b5403c822d1a620d340c3806b0176093c3c8879515ea467c5e5424f8f5a467c1278bce8f5b2bd43d18c3e804b00943c487a78f3a2c2a012c0a7065a009413bc2770d031e5458442778d02318a09cc1390f221e54630413998c61e8c647402587b616a40d383c1237a47cc90e920908c603dc313872305ee0e4c13882770aba0094225911f02711c4617683511ab21a5a387d15501ee04041eb81c70476103403991cf22ce3b8443b844a8b232d4430e8a9c825b04b42c8468d8f2a2f6a196c0a70d8e0c8e1d9904e855316d40d3920908c6485c23f8322814f0aa48fa80a715720aa48fa80a7065a1e24572432d865a0aa417f91f5014e2b8c5438ae523ca2b444448ad88cdf1e2461544898f2a30ea196c2a923ea029c56982c98f2a2b92154c0a70d5201bc0c48103169106260378ade814f0aa40c48489014e0bfc2dd8105183a1e5460942a989a2122405382ff22f20aa43ba82fd0d1906263378503014e0aa4244917905fe1c3c3ba82fd0e721e340c485bb020a1a8c3d68c59187a2fcc62a8d9d0659)) (q (ReplayFast.packedGroup 6 0x20020e3c083151a136c1d9803107e60f5457485a91636071c269911d0485071e0e3878918d1071e0e3845711121ac41e791c30511136e26c83b323922afa26cd1dd162d134e90483c107e60fd41ea8b5515d2330c48a432b8f22476a07bc88f15d102f605e87570e8203da05ec0bd20121d2c80040bd8e921d84802404997c246045704007a31602f40188049039a3a34553916723022afc003832b161d071e3c48c6a817b00c402487950f2246545f7918118950126018878916321e5423081cd1d1a01243f380bd00de2bec8f280eb048502f60e68e8d00aa02f2024c03108c2073474687db09ae29c43c48049038e455403984f1223a46141218595105d071e3ca8afa809301241e981cd1d1a107c6188795189a45540e380e700de0d646a284d1a23a31ca0dccc2d03723192183c0e722aa0c1a25ec8d500e512ee3ff8a8e892f381c6d0815f1c09058e0b1806e805b00b40b781610f9d03ce2c085de806f17340d485a70ede40e401b88b3081a12f42f0830b08f603ca0f6c1e703da299213cc45f0cce09e213ec41b1ea61062121c7391e7e15cc394872d188507ee428827c805f1b1c3cd802f0f1207ec1da8791061e02fa017c7910f1200ba029c5a92062402c4c8805f03bd00be01780bf0d8e348c029413986d24732017c6c7005e07ea055cce903b100be05f802f076a02ac1ec80c985ce0fca017c155017e073436381fb027200bc39380c8827332b40e681390485122e04984e687231c640768fae855f0e44157417182e20fd2175c2d920f90b7e4348b80851f0a3c17582df1bd5121e394849688e31e443cc8bdc88d3057c6de443d822a139c89844378be6369a204c76f00f10ffe2a28c7087c32af40f68a68876f2c040f68a76874738fc7f0846d1f7d0e7604d8aac87330d9c188439794fe1e24540437d817e1e8c3c88b0a86bb26443e543278caa179218acecf02d637ca185c5d90a290bfe8ad85de85e31a8c08a8033218a3ae2177c6910bd50bae14782df085e37b216fc43308623f7a147cde91faa10d47eb42758f0201e20ddc3ff1f4d02a60dd80a909a60c2a0accedd1ba6056475442339f2e3ea42348e3682c7058c119426582fa3b6a119c63f046605640b98eda8467373c0ae8dbe845318b42a841eb8f222f3a095cbb9193e04aa051c5fb014506ee0548fc1084e37b20d9c0c122fa1ea2095d1a5083204ac2d8418f8af244b209fc4711231048e1ac8d44822303b40f0899c81e71734487818f097102fe05f8b4f0222001c54c8265169a140c01b8795160d02fe144811104ca2d342d3876f000e2a642e681a9017e2c1c81c818f23c6243c34d81bb09710316062811104ca2d342d3800704522a62062c111000e2a641328b4d0a9e00dc06240bda23a0a22003c1110046297c05e80f3000e0a2406283b5024633145654123818a2d3c0118a5f23ca06cc57a40078046297c08885cb0aaa177c00381110b4603140118a5f01d62d3459c85a5164a44dc6968ab2817b29f40128b4f051203ac05e4023804603ce1328b4c81bb130c26581168047008c062c0bf160d008e0118289000e031429c8359169e0f4c0aa81cd01ba351418d81e115ea1ce40a68a7d0c921c2206ec0e701da47cc53e40c5969e0ed459c812319fe2bd2011c1110b96008c0f080c4804704442e58023018b29f4207890f23e2194a011c00702222d3c4398af504660f541ac83a7022201cc2d383b505fa134467983271ca2485c175811d019a0d841a2400782222b845a785c907a6001c05f8b07018a2bd41328b4d00e61c6c0118b3914fa037414480eb14be03bc22540eb8b96155434d40238222001c0628af5017e2c1c0398ae10e362ce406e82890b96169c5a783d30b9240d48aa840f14be039c01140c5817e2c1c3de8ae0817f1e545a7400795c20734088800707c2079c0f54007969e0444583800700e602f2003cb070222001c2e58b4f0f122d342d3869b121e155452f81e114fa47c409f40bd8f122d32003cb4f05121ca438383d30b922b840e687bd15ea031439c8265169a1c6c59c84bb078e21943d8886b10b622bc1778787000e297c0a681e106aa29f45aa8ef0800f14b425f8ae10f7a2bd45a785c90ed60694088890123ea478453e83d70b362b2c81e845909b2222405e80bf0d5e1ab407980eb0812001a132c789169d08ce88e8b3883d742d48fa8a5e83cb169c32541b391122cc20cac7a3232505d61d181ed208505c616d81710f222b3a0a1c5ef028505c616d82e7159505be016817102de36fa0b8c171215a3a5a082c10509d605f40ba8db2820b370477781731d31027e145840d020a027c33981108313325c6708c9902b233ea000c39500020c4209ac3b30b6a1e048aa9093008638b40468877004a177c2e5828881930ecc0648cc5032903260c481b3013e020c055813505ce032209ac13506a206943cd81390ed60df408f83f506da014a0d9c6a903f616d436580c982221e443cd408385fe020c0d9823281070bfc144802500a609940f5828905fe09d409a819501061cbc3588c6703ca22bc0648829083e10dc0c4427585fe1e6a132c3d9076634741f882df03d60a2401282ff069a014c09a80830f36044435381e519ba0324176841f031108ce3cd878903f508563cf82151ba605b46de421582e205dc75441eb876633fa0ddc47b0a29) (ReplayFast.packedGroup 6 0x93e77e8fdf0a0a3fb2099c133017d016622780a70966016209ac5cb05fd008e0aa813504860ecc8e48791004504d6144872f0486020c18e814d024e04842d487390f221e2429c8355017e13047818ef10e9e1f045aa86490269049e041831d029a0a241218121024e093c1448083017e08ec06987390b423962127cd690fd21ec43f587b3063a170c13f824f0d860ecc662813284ff170c09084a70bc62cd425880070aae16844498b3c849f2cd425185710a15049e3c8828901060c740a68739024e02fc11d80d28487298c3c88a63048601bc04185a9148e02fc11d88e11496295c44482888487298c3c8824f04862e7a127c0bf149e01bc2d488e10512020c11d8f63201a0ecc1ea83f30582292453183411495090e0378b9b1e9616e20f6c35b119906660f68a8b03c229ba099c1330d821aac567416f80c2251436c814a82d306840a8806e820b04140b4816e82c706640b141818ca2001a0aec53906b60602082c105114e05740b38db68453093c229800682d3056c0b481651b75089e23587be84174224114841a83f3169c017402188c600820e5c227000d071e2d781ca82230f2c08f8110837314e43b341b58b420a220c1c1f9005d05fe2e6802e8247154c017411d8d6a195490f40e981d2047471182831c85047614082851ebd03861bb802e81af105401740cd87be03162f3802e8153201c40440a788a20a3c0034099846638c42338e3480e31134054800680ab14c40034049880e001a018c54d000f47e40038afa804341c408a40078062001c7468037236d001e0188007006e00841bb80a6804300c40038037163201240038055004229c404c80d7091e1e640624049809201540108a71023a00c400390390b9a479c03789350abe051c28b8ae9229a3cfa024c0490062001c01b83d900aa479c0108a71171e31bc03888ed17f501260188007006e479c01086a3060e04540c1400781c2001c7a584d8800f2a340038031038e03840918073081a033402a802114e23b840dc86c30b3e135c0ff804882470384018808904fe071c0668055004229c409181b90b3e07fc61987910091048e0708089151a001e58d8007161903de076812281c3071c02a802114e203842878b1881c32b54066c0cd151a479c07b8a5316360f4c2e4803100e61c542068055004229c40bf80ef00e2038438b844b15d2082c04482ef036a2fe2105d01100420b8406b417f806201540108a710416319426b8bf7230205fa105cf4b02ff1e4463640f7819a2a348f38a53004229c402a80f7023b082c58840f780aa479c0108a71171e31bc52680ef00e20dd41b88bfb01ee2ba422585c718d503de2918c1920220b041728c7917be31aa066c7bd019a090a02ac03101ee015401b8a8c80ab00c407b80730e0e1f7442e87d92032479c0108a7100aa20ec0bf8b9118e20ffc077859b09ba15ac84f811c82ff03dc02a87d92032479c3c887bd15d2223c0378f4b1719015607b83b500aa1f6480c91e716f230cc4478ae90f220c3c570411d8f7a2ba207bcb1b023a071c02a87d920321e246188bd10f7a03da08ec1c70fba1f5c01885cd02fe17842f185a3023905fe0188055038e1f743eb82fd023a447458d82430f7a1e24618411d8a4e00c481c811d23ce0084538855f028e145c5748f3f06aa1cac0bf80ef18e10bf601887d900aa40e408e85cd10c6177c2d182fd1636090c14483c70f7a30ba17ec0310b9a0bfc01881470b9a177c2d1893518be0bf424784b885fb008406b80b51c361d5c70f41c7a3ce294a02ac05509b106de3c880be819b44740184055a22a00c417e87dd0fae479c0108055060e045406686a3030706dc75540cd85fa479c010811500620c1c2068073076a46047a585a70d0e19f490b872300de033437e83590306157c06b80b51c1e1d2c705418380620ed420685a70cfa03348f38f4b00de460418f8527030501560e385d100a9060e0bf8183023a01b48f38f4b00de008406b80b5092d015601885a3004229c43ee87d70fb240648f38b8f01da0d6402a85cd20722ed42ef405598f62f448f38b8f0062015426841c7838e2ba4176802114e20e9c17e87dd104200c48f383510bee0cac18384bd18dd0cae0e38ae900620bf43ee88210fae1f6441291e7004229c42d1832b00de03b40ec87c30e0e01cc63985cb0a9e130c27d851c86573d2c25a837722122f4434b8c72838f2ba401887dd10421f6441291e7004229c42fb870d03b201bc5c584b506ee44245af86970511029e58d832b22d9008605383b3038e3b941e78b9123ae029c1e78b9100423d2c3c88b8c879f0f3c88a8b1b014e071c1ea803122aa039c0418e8d07660f4c26982891a9a3512269cb1b006200842d985cb11c206543c88c78879f029c0418a8c838f0084053803101063a3412185cb032a071c8d88bd2838f0084053803101063a3412185cb032a24d42a785550a4e2ba48aa80e70796071c63d8b9118e21c2c2cc8355023e1a640bf856b17561f520e3cae907960084053803101063a3412185cb032a24d42aa852722aa039c2e4869923ad06568f8890e814f47e4010819518961f048ca402180423a340419200804347e457d83b309b2472455f803109b20ecc8e481c7014e008458d40a78b5220442ca85e323720a24053855e8043020c26c81c705ca2a341608b0f0042))) (q (q (ReplayFast.packedGroup 6 0x1724691806f094e15440f0859f0136075455587e70fd6115c3ed87b303fe128c55086b10dae2a7a2a8c02f096a025c60183ab07a61724691806f05ce0fd465f836714da231408f872b1122075a217c02f096a025c60183ab1a4601bc04b8c030ab610bc65685508ab70b9c1fa8097180632fc1b388c50ab62a8c0558a668ab7026c221878914d232b42a645518f1215365938a7f01362ad2298c0610a6112862d384a0860b170c182454b901a42fc33f453b859a14ea1c8cb1d15ae2b041c88b26885f2c740608ac0827f12fc217813e8a7b0664037432f886a0cba1f1c11f03650dae1f1836a88ef0ec423b83f489bf0b5426f43af8b0a376a1bbd1f31a061cea109c09f0d3e3fca028c3af06ce23b4109831300a2148a092c02f0a7a47d40378b29166a04948aa810d167a165c22b8083153a16a43de8af9023e0ddc2e591b90bbe129c2a981b3097208ec56743778512053439c81b51a160dda29ec53d047606da29ec7bd024a152c041854d005e47d403785a90f122c9c54d8af70046047c8dc84a70a79153659a87891666152e5aa854587ea150e17381b6824b1b5c09982e70249150658e8633165114f622b81b30c362b3229bc1b51e7d03de07b8fd88a6b1a8c8628fa48a6716a42e686fe89e713cc0174017802e00ba096c07f025914c62d180871172153c430452d84be093415b452b8a3a197216bcfe105ae3f0a291c2e122e114760178659017e1e6430f86210662196405f851b8f222d4228ccdcd000e3c9a162c2c51fc9143e6d78e89000e39fa24ac5a50816024c045849486f306341acc01f11390b166f880071f8d06c60d8802e8373168c01740f79f86109c6f740ed83c204842e1853901ee03b41ac81b9058a0de43ea87411a1107ae3d181ea8a1b10dc05e4237846e2f3a26ccfe91bde108c7f044979be610b47e442339bde3f0c0038fe0845305a484d8228844f13642fe40998466089c04c4469892e05ac0ab8da282b30564234816b02ae371a234c4691d3913f66e884fd1b9d142e0248b008a0f3ccc79b84251e4d0f5e2d4802e85af10a47f4429380de1a747a58638847b0b5c1eb82710762146c422823d05250b1e16380be8a0b3e1c7bf84291f09140e1bf9138896f12dc017434f869e22d227fc3db04e226e227ec4291b9513ee7208e3f085238ea275d0491e4a1d4c7a24025804a0a22160c2c11a1d137e12582570c15135e26b8dcc89bb14f40f244db8aaa418226cc72d0e52311a26bcf37085a3c9a269c24b02d112b604590d501960342147c28f1521127625a802e891b156c017440b81a603440329038879b12b405f439f8bae13a2175c7631f7103de0f080f6837706ec7ce42a39b923c840b38ed883a71e24599408195361e2454e406b80d600bc585808103a612743c482a31611074e03e802f00d602040e98a510ab20a8e45e837c83a702041e68a6f005e172c1448b0b0e52173454585b7024214e40f082c510762b4a040c06b005e160404b837d096a0204580807d0d160ca424685e281030df4035802f0b960a24585808114a20094537878905462c246538ad280d701ac0e9837c85b30b641cf82ea80d70df457e83cd14de167c01785cb05122c2c3948aff08ae1734545876b034a16dc0358b01097e14b48a9406b80fa00bc1e68a6f0b3e102c52885590b960a248c08aa5013601ac2198e3e881700bc2e68a8b16160f4c2e5828908162b4c244c83b00f90f36585878920ba2c220e9cafd005e2bfc2e68a8b079a2c040e985d70ab2155c528844b1e660784537864900f90f3601785cb05120204528807d004a460405a41d3805e172c1448b0b0e52173454583d315fe15d40e9802514a2048429c8451094e107c569850d09121e2443686a50d622c244168abd0b2a0f341ff884507b62b9a0e9c02f161602d48c081d2893b2c0401785270b960a2425f8b0b0ed6173454581a515fe16dc394808114a20094537859b0f12141c584886510b61eac3b2845715a62bf4653837c810300bc2e5828916161ca425f85cd15160f4c3b581a515fe16dc090808103c21e444498a6f017e219443687b10fde22bc303878700fa12743e087ab0b2e2bf2268c6fb0ed912f61d88ee4896301ac01744a99e6e3cd42148f2688d74624233c577042111663c48a9a859f0b3c5494453808201d420c41e388a6078c3f24453859e1c2c53f40758b4601d2228c5e3005d03ce2bc80f28857060405f40078856001a216c42d000d10a62148006889b12c4003444b8952001a21fc541000d109e2138006884b109400344318862001a21ac537000d10ce29a8006885f14ac0034423886a001a20ac433000d0f1e217800687770f441e343778b860dda0fdc2dd03f5027e336809e82570eec09541b38b8e06ca203c1e10df10ffe138855c84ff10fc13f4399875e0e621fcc5190c2900061c3800083cb079401743cf9e96137a1e3c5bf0cc90dde0d2845886eb1704330437181261f7a1a0c0150ea10cae2608a9a860f18ac13342ff8846001a17ec5c702210ba680682e883df150c00340ab83c203b41e5811f015615941fc40ab86b202ac0f787450bfd0b9683789170ef90b3e53b81e316010a7e54081e316150a3e57f81e314e90a0e7fb8fe51dfe1484282828880b70a0c30b829f059e2054409888d0d7a016a140c4b3005d09fe03785591d15) (ReplayFast.packedGroup 6 0x45c7ac405f805e1f8401780030032017c008822b02060534284806f045a459c1de849901c602341b7817a811b08ac124808c81c700bc8c080e301cb08bc1028b830482085c10040e3899a0be4382906901c9017e1158738803300bc001822f045a08ac30c916702060ef41388011034e0d4c1b78019040e082c2c3858907360ac413984cb01c6133439f805e841700bc0089167040e000c115822f045a0ef42d4820b199209d2105c02f02060dbc1a983bd0b523244017805f0b961492103c1030d3900660818003045a18641de827107120e541dc801880bf017c144414181ba147a001d167000601f2056c36f06a6081a046c3530119006601783bd232d000e0178003020600440a080ad0032082c4c980db23e5006601782a50206153c2a98019010d082e01780ad05ea0842056c02f0206459c1b78353015a01bc0088289029a081e39c805e828300bc081800322ce0dbc1de85a905aa098c0e4829108c50236144814d0e7206ea02fc5a111a63bc200cc0150119000e00181410206126c252808d005e186424d8ce3015a0b541de9181034e09c41ed839306a212bc1a3820b040e00bc8c083bd0b52017c11180190392402c25c82910aae016446b420b84ae19042f44019805e01c400c820a80ab113c02a417b82f605960b282fa82f70594151817b04c90dae209802e86a300bc2e5854f23190a8e1518165203d0cbe6838d1e860b0c147bf43258a323cd2182cf85000e375a118c26d04ce0dbc115823121d10bf616e822b0f6e11ca17dc3af1b890bbe2388bd884cb36fc44382a280074034001416582ca05e4475416580da0a8c0b28264857b414428a40bb817600ba155c3370a4109be8cd802e83b3147482c4139827200ba0d7ccb30e3e1bda0a9d06f09420bbc25c41398aaa04f423540eb87da00d63c481af01ce0b9c69180eb02720f64247901301da00cc862803482731e2469180eb00de0eb454e8af9080e2cf2075c06f005e039c2cf80eb153a025c0f09109051205340908539057a0a240908af915ca06d439c835506ce3bc2075c02f0b460b9c2e683d9091e45041f99013223a03b42538387043a026c23a8ae481cf2ca40738ad704de2bf40928a7305f62a3c01787890f222c9c05f883b23020b9c58f8aa920220ea45758407027201ba073c0e704de2bf2073c0e700de054c17d8a8f165221cc075415385f62a3c01780e700de078453985a91652054c3c891b9012e02fa0a9c2fb151e00bc073806f03c229cc594802301d72bac3c483d503b22c9a073c2fb151e00bc0738b1f0ab22ca407582890f122c9c8f285e315d6025c1768351163a054c05f40eb805e2ca407582aa81cf0bf457591e506c6039c59342fd85fa2c9c3c48b2885fb00bc0758323051215b453942fb965209bc57e802f006e0aae3c48b2684df1e54594423d85ce1eec81c423b8e522cd20ffc3f506d607362858afc83470a5c076412781d600ba076c0ed024e2a92076c0ed0512068c55a8ab7039a07661da854307e5075e88e802e839b2adc1ec8a83005e172c3c48791156a02fc04b890e81db049c55280ed15422adc1b3854481db03b45248ab70f22348c05f40ed81da2ad40d1c789156d03b60178073006e2adc54180ed0f22299c05f87c11806455404b921d239a38b443b85e281db0e9c01780ed0f122a0c01b8ab4824f1e5455b40e7a39a0fb205dc55508d5025e01784b51a4601bc0e681a3024e025c601823b024a0d2c05d80230b96447415481fe81772bb40608aba812f068c09380bb005e12d4691806f01ce078404b82e7088629a48b391c9004e1e920d1c02f096a348c03780e703c2025c17384a707aa1ef481d83f320ee0ecc53f8a7314ea29ac0d18a66824f00bc25a8d2300de039c0f084a7024e2a045398a7514da17241e98457023e075c3f587b309461ac45348cad072d049e0ec80e7005e12d4691806f05ce073425b84a70766300c8aa823b024a0fcc02183cf01a60f0c093911d218a1a8c34790eb1cae26440af8db0824f01bc14485c30242075c09387eb15da2bac55d87b30609076601784b51a4601bc07381e1039a12dc08881d90476103c06985cb051205343f841d9805e12d4691806f01ce07842538a8114e629d453685c907a6115c08f908b03ad044621a81ef0512172c88e840f14ed039e04b8111005e039c25a80b51c2d039e088802f096a348c03782e7096e16a41d99155024a1de41fa83f301ce340c1a683c3223a0cbc1444111805e12d48c0840103b20ec417383f523920d9c08841d9839a08ec09280d303aa447486286a31cd207fc1a541d58e7214da04bc2e7012e076423b81d483b300bc04b8c03096a348c03782e7094e07541d881d9047a07841f98a8114e629d453483d508ae1ac41f18a6c847b07640178c030222222c37582fa83b30ec40e68cb511b21b9411e4111805e460425a8d2300de129c20081d902222cd45728a8116a20bf457c41d9872229ca088c5c903b209bc1fd8a7515b20444599426f94d22b340888ab883ff1e2426041d995da0fec55d41d5805e12d404b8c030756348c03782e7085e07fc5398aa903c20ea40ea87e70fb6207c13788c50792153403983b50e0e0c3c0ec8aea84df07543f5880f0fce2c741e9876b034a404436b8aeb1582150413787ed064a0aaa0ffc42f005e12d404b8c030756)) (q (ReplayFast.packedGroup 6 0x81c072800b0012117c002831e800f13f4003842d08463caa1d6c58b0b12139444b431f8b1e03c4008c38700210c5e345871306510bfe263855e8583002c9054287804a06d4138820c84b33f6c7e384251fd503d6117848b01e908962199002800f001c27e4221803e058a003cf43000e3cb210bcdcd08463cd20ccc44b01cd061610581b910c1054e17f8152828706644674137818604dc03c8137030a07e40a182a5042e0094144825d04be0684106832501f613aa106c729053d050e09b8221018604dc25c825f04ba06841068325028606dc14f420d8906102a0a1c18502fe40ac12f825d075a06d209bc2250186190412e825f05c20b6c0cf820d026e049c0a1823301a602fc07681330ce20cac287420d85b60b8412f8225030a030c320820d017e06d4076827123ca034c0a1850f087a08ca106c2db04ba0614061820d08661d347ce422584ba097c0d08643009635dc18f825d030a1914107c1b503fb33fc1ea9014830b061432181fc830b08940c286410c86001c7fa8fc916da391c1298f6504b211842418ff30cbe185c10782870d8a1b3a12cc185018612e2112c6431fcd06163218fe7030a190c21881fd84be37ca0c2c6431fb9030e378845080ff0504223845080eb050422684508073082c0a080c30072021403f814100ea106205dc3c71f3d00e605d8039010a01fc0a0812d00ea06140fe813707850616042814104160cbc69182e10d3e0a2c16b412d84160504061c0e301e102ee0a080bb0986030c0c283bc817704b412a80bb026e0892096c141025a062c1e1412d807205040428505025a148409b82c103f904b601c813911ba04b4112c3f503fb00e404281410952082c110840d059e3efc7ef81810092039c0c180be807309bc042820b0282147412f825904c207f43618d23065e1bac373822103ae04d405d9075030a04dc18b80390886112201ccf271e763c547858f391e7a197c3bb803883fb0984042814103b207f47e48f930ea63efa0fec0850a3a19740ec831f0c8205042078137030a0934130825904be07f4112840d089e1d4c1608f78889f0b047c5440d84421032112cf3f0ea63c7a0fecf851ee63e747ad8ec71fc63f9c0fe86bf044911361c980e309711126351840d218a3f4a221c2cf218a3b3426a8fe4816f02dc101882a878f3e4c2148f9c85ff0bfc1e3844285ff3f5c17f8fc0888b3aec2148ec88887054c2148fbc887f15a4532443d8ce20caa217c44d017d104e26180c2881f0764290429f853e2a72206c43f059d102e07d833082a73efc7ea84251fbd01d61de84c3030a01d2017c153005d08f611e802e822304440174409894200ba203c495005d1006299802e825b04b401743e3a0e600ba198c331005d0f3e298802e873f0e7c01743c988ce00ba191c323005d0f0e235802e877b3eec0174211842200ba03ac075005d0ee6229802e8187030c01743af881600ba1d6c4db005d06560ca802e80b30164017427f84fe00ba15dc2bb005d008e011802e8487090c017416f82de00ba1d4c823005d0e9e8d1802e81e703cc0174135826a00ba185c30b005d09f613e802e803b0074017439b887a00ba029c053005d00de01b802e872b46e4017418f831e00ba1c9d189005d0cb6196802e872316ec017438f8a5e00ba1a8c90f005d0d26207802e865f1a6c017431f8b7a00ba17dc8a5005d009e013802e85f3455401742f5a07200ba039c073005d0b56756802e8563450401742a58bba00ba151c40d005d0a468c0802e84eb300c0174273a30a00ba138d179005d099647d802e845f40c40174223a21200ba0efc1df005d085e86e802e8417172c01742078bae00ba100c54f005d07262ac802e82f7155c01741418aaa00ba08bc5e1005d03c62ef802e81cb176401740e38b4a00ba04cc31f005d022e04d8a6e8003038c017840b0116024406980831b1210340aa87b506c211142ab84410892124400086a30132039476a875d1da5000600084e081cb124404c80f102da0d22071c3610429026675b809901e10236017857b0b0600442ef405f9966151a008c02f01c615ec3b7801123121564351805f0812200c77290c5036a367a008c02f0022153c046838f07e6032416d8cff01aa04cc39c81b51b35004600880e30ede04543518033218a33e2071c38f0ede038c064807c81c70e3c695840880bf1dbc02f82e700f9017e1c7876f07e601f2008c02f002247d402f876f00fa004407280e3071e0fc41f9825b05ce09742158d1b1a0a057c65240e5805e1dbc25b84b3024a01e2071c02f002247d42bd900b03920e3c3b7800f0bce038c2a984b7029a1ef403c40e38ede01f41c780e2802300bc1c780110aae0234071c3f107e60b9c12e842b1b0d02363b7807c80bf00bc3b7805e802300bc2bd81c92016010c19190eb0d1e3454017876f0022017e121834e80231dbc351801080bb163c27385ce803301740174011a18a0cba001c02f0006040c2d48619045608b400c850900be172c0468bc10c021dc407180110a9e19e408b4011805e000c116822b0022040c00c805f011a2f04071908509920842071c02f0ee218042e58509077a16a47ac867909310236017805f000608b4115861902060ef400885a9011a402c01785cb210a0502046c02f00be00648c08003045a186408183bd0a9e03943518cdf0932) (ReplayFast.packedGroup 6 0xc261bd86010bf617cc1c6837f04e605040e881c9093a03941038197239a0a240c68025080a0c24350878121460d5c1328375075612ec39481a51e7e0e9e07382cf051e0eec392437b832e473412683df0bf60e341bf8273028207440e4849d01ca081c0cb91cd05120094246807d0f0241bc38390a3080a11541ba83ab09761dac39481a51e7e039c167828f0b2e012409f4375868e1ca471c87631c990d1e14f8e16804f07440728197239a1b94013834586fe0826837807c804f074424e8141004a0c2401383ab0dca1a941038197239a0a240c681c903ba0bdc0d283d3068a1ce432387350e06082468843458e523cfc7f980e7059e11942cb83748613065c8e6824c85ef127425d802684e705040e8849d032e473401280b5049b0a4403e424586561e7454541d183a208360cb81e5a39a01f20e8c141032e47341448025091a07240fc811702fe0c2433b820d03a20c2c0f28707048a039c14f828f059e1dac22b8597009235ec09f42458caa141a106c273033203220e8c1f9091a072408b83090cee05fc0a08197239a0a240c68025049a074439c825f0a0e08347ee41d183a209141a341d183a20dec1f5424d83f212340e48117061219dc0a08197239a06341f382f703a21bdc37a83eb0ef60c020e8c19b049a07441d342f783f20d1c3c9906f0f021a1c90b872305ee0d141ed824d10950f9e0a0806b07ce07521f5c0df0eb209621e6cd2300f90e960a081d50d6e01f2199c309022d0326064879506650e7e0dc82b086672a4457f803703a50c2e26e83e2819303241858a7503fe0b9c18781e107ea0db4037430f83a607e436583b5074a1f6480c8c95061e2bb408f863700de049c14440c9894e0f5c1ca80c8862b0f5c1ca40c9894e0074037830b03fe020c011c3b301920f54548802315d90c2e05f830b0f222cd2185c3cd01cd007600e802482af05dc0ab80ae8593373420a8f3681671fec059822e85373bf46e1842d1de50a2e24e814323e201e2119c25f049a14fc15c41779df208cc779416d89ae05dc0b5816d1bb109ce0cc8b34808f011c025822e8467109477e41779d66135c0bb8db8842b0b7c24387771dbd02be0578ec4841f3d2c36580b483ff1e5457f41fd9502078454e41f78372069c89f87fb0b1e011c16441a385ce1bd20c8c69f051600020acc3eb01d9037e06f8f9a8147028c7c140f79e4e109c6e640df9f2610947cf40d981b20e9a051cf7f084e375a000c0a3000203dc0ac8e8b01c635dc02380de82b337bc051800101ee3f642188fe1224e07247658f3902d60a4c25540df8536045a051c0011bde3f6420a8fe8800336246f7800109b207dc06f8159014601ba0acc49d08563fa206fcf3901ca081c6c4815502d63b2c5bf84ef090a11e406f831e81d31274051c0e5040e05040e48417083217cc2f8800b001a117c267831e8003028c1198f39000205040e4828901d212743788f8907d2056419882a303360a1c7f9415981ce0c8c7e181ff00922c0459d8a7706c600d2074c0a3046600040a082891e7214ac0ec86451fe60a1c1b6820e8003028c11980e5000203a429581d9081617ec2f78ff305461c743a08ff081d3080429581d90c8a3fcc0da837d06c207f2000c0a304663ce46f7849d00de05ac000849d01ce01bc0728d8901d201f42318021076e012475f40e98de2127400880e50546473404b855f0102064417a83d901ae2ff428a824b06e1000624e806f0de21b9c10080e90546473404b808105ea0f6406b806504960fcc1c191e917fa03442d580010d2903a624e80e90a7a118c03e40e984021bc4373801101ca081c6c4807d0caa41bc198821b06fe0e0c1cf914b08ba1aec30181b51fe5028e051849d01d1028e0ec883f01463fbc0998ff3026a0df420881b481d3028c5b6909704e61bc407481a28147188c6c4820701ca05640aa8141039209fc24e84790a56028c18f41598022449c10386231b1210e40068009061609fc7458159042a0c14100814f04ba092c00f8333018a0dc45fe430ba24e039410386231b12127423c84810a56157c2fd830b05ca05641fb42a781ca081c2c783050c7a17cc20b40df8096037c4408dfa8533025c03e41f79f863fa42168dee82c3110416640af9d92109475d405b80b60c547f681551e7e07dc30881611f4e096c12482551f163dd47b286dd07d21f347419021007602bc723416182c205b422141f782aa07dc7cc816102da10f20fbc25b049209547c08f711eae1b741f486130f9a3a04810803b1c7a02be057889480b700c47f383151fda055481381f705323fdc02d875d1f4d016e02091a5059a2ee4124825b1eca3dd47c58ff31fba1b4c230805b20423a0a14ccf3f09de3b3c18a804102ae227478041f7862a409c0208fed01ca22742238155008240841328087002a07dc7f98f3f054e0b34440849d0da20a62223cf3f09de1d5476b81571e090c567f680311fce111c18a8496888f37cc20a8fdc862b3cfc22384ef06290b06160867a888f3cfc2108ff31be605ac36880bf1d9e12745bf44239be6108c7f644439e0206f4767443d9dee06f4761440f9fba37cc2138fc8809b33046cc8cc1009a0d1a206c4c31bf50c160dc820709c60c7a0bec30507d20c920b9c4d707d2072a0b3c17d02e6059c2118f9f1d92124c77e440b8bde17ec1728078878f)))) (q (q (q (ReplayFast.packedGroup 6 0x2e8402b82b316fe0dbc18c804080af085c7a181671ba1010605c8027093a0dbc0d6830b02f900fe02b804101ca018c37280b9004e12dc16e853f007e08b42818208807f018c37280570082039405c8027096e0b740438501132200fc1ae81c502860562031c0570082039405c8027096e14fc16e849d00de0ae4906824900c614044c881c50286201c78f4057804e12dc05c849d021e08ca020c027096e127403780570082067420d8087051218b421b80610506016c3a1824e80af02e401384b70a7e0b7424e806f01820a2421a80dd010e08b4030856f027e13fc6608d2704aa015a09fc739032e0b7c77d40dd896e009c24e806f01820a2421a80b905ba14fc01d803f003e015c372856f241a092439c80a90375030605c8027096e0b7429f850510a203040438991001a13ec09f822b093603b42b7828505ad030625b8027030a082c16e8851093a08b4030856f0572140c1e4877f0a421acc02687b906020514351853a8173061c0698027093a01bc25b84a701ce037405c80970356079c55e8aff1616171c22b80c10d62128c0d987b302be22c403e87870522118c82e87491a4e1bac6d640b9830e2a1454e849d01721d6c54540b99522009c03782e7024a09d41d983f507e62a1c1a683d515120bb405c82890416075c154845881bb1274073818707ae069c013806f096e06945428a91039a2a2c173812504ea0ecc17c83f507e62a1c54e8043069a0f543588a8905da02e4144820b03ae037418f838f152611f40248f30839b1d6c0d2c49d01ce009c0378097039a06940e88ab7166a2b3c1ad81f283a3127407380970f2a07360f18b0a834b0a4414c4187893a061c07381a5039a025c1a581d109821e3c0f1c4a7157a0fec57f41d185221e542a541cd834a1274073802700de2a1453281cd15160f140e8829101da07c418141d1839a09140c341cd834a020424e80e714ca167c5488457094e0a4415184bb0ace1fe20d2c49d01ce061c01384a70a7a025c5428a9108ae0d2c04083d10d6217140fc82910546083c25d82f70dd6392c3a48856833b0b340c2c2010309061e0ce80d3093a009c731853d05ce025c04081f9041e061c6fe419d81a6009c0ce81431cc5067624e8097034a12ea0c3c0d3030e06740d2c291093a009c731853d012e02020cec49d004e129c25d80e7012e022c392814307560b0c1fd8aaa830f034c6ff413f84160a5209cc7c100f9046e0f682f08177180408d90d707020b2a013c4b1004e04e4144813f01761bc4375849d030e425c5b6843300ad061e09f849d01ce348c219813901761bac012807d052202d41d14057852e015a05dc1390512061c09c84a91a460a1c21981971fbe1ce41b287630175061e09f849d0272061c020841b0c5a14320cbcfe71f9210a47f641878272061c138828903271ce42d0818a830f04fc24e8055212e061c0c5813905121ca42d0852906ca034c1a58e788317108c7f34187827204fc02a849d212e10dc39c87830a520d9440b819c8307039c045c08b154904fe01384508187080c05b864501860ae209cc20b0282060c258813f03ae105c1568e8b0272050443780bc82fb039c076867504ed015e02b80ec827f00e409f814100a9058602184ac827f050409f83c3031647341058155865e01f209fc141096209bc375800106461bc409f820b065e0e4c0be8325026a15dc36d8563058a1ddc69181e3179904fe0a081b9098613dc09c820b027e458437d897e827f05042588413077a06f402a402f8522232c185877d043e1bb41314027804e12740b04027805e009c09f8d2300fa12340e481f90cee01c424681c903f219dc148814105120554377833107c6485c143914b092e3fb20aac48d0282009405a81c902e62c0453780e701da012404d8e3a827f348c0a08289091a055413f802f004e00940e4828700fa07e409f840f022e1ce40bf8186827f07e44658141051212340aa827f004a072410386eb05ca41bc198860106fe0e1438390a3027e0d5c062418786ca061a09fc28f01ce0b3c14f84570092165c3b58d67027d03a61648f32805f00bc24681931a2e03a20c9c48d0392058431482ad06620e920b0c48d0392038c19983cc805f050401786b703a900be246802701ee1274017814106ca075207bc0f71e6500be246802709ae1bc424681c91e3e3c9c1f281cc804f05040e881c9093a05841038197239a0a240c68025091a009c0ee802f030f0a7c07382cf051e1dac22b859700923e4c6b38759027d00be0c681d1040e009c0ee82730282072424e8197239a0a24012820d052200bc19883e3242e452c79f872907560d1a017c6eb1e3e1d8c79b402784e605040e881c9093a05840728197239a064c012848d07120dfc0178739086e09c4013906f0ffa41d40c38e5b1e4e385c2368f38830f039c16790c500923f1a013c197239a01f40e886ef0cda0504017873907b609c419e837f004e09cc0e4849d01ca129c0cb91cd051200943c082910e0e06940738e17030e115c14741a581a60eac0d282a10f2a1c9460841a5897606941d3418782820a24012848d0392149c0738e17059e12fc0248186805f0dfc1c4802703a203940cb91cd032612340e4830903ca1bac03e8781005e1a1c391864d047e0c420f2c1d101ca065c1bf81e486130dfc0e880e5032e0c240f2d06f03c9) (ReplayFast.packedGroup 6 0xf8c010867706de05b2016c4b7004e12740378031000a0b9c24e802d008e060c3ca83aa808f0b8c002402d800a12746d482e3016900560bf9021010e076c00a816e80170e1c0464005800a002c014c00102fe0552005c00102fe06a424e84b700220394005831f0052076c062851507ba00b4020c739004e127403784b7036a016a014c0e5000205fc25b81a900160c7c0088005004e1274037803f00821b9400d87b517fa436c33d80290a2a375c20684d708d20fa403e8291030500a60208005001600fc25b86e500362ff433d849d004e1ed4293806f094e0a2426b81cb07d20f8457f8b0b0d620f4424f401b8002009c25b80e502fe06a418f801b005200443d783ef0a2a053c115860305fa0ce41c1864d081201f2020c4b7000a002c01380e5000205fc0d4831f00360104272833100f901060bf90c7068a077201fc4b701ca00040bf81a9063e004424e802d821e1bac013801b02fe195428e802d064e19ac13d83be8037132400d402d82fe06a401383ef016e145400dc4c50abd002e07280050002127400481df00161b94104400b896e1274000800501ca002400d80c507ba05fc0ed80e7004e01bc379847f0582482c00580130d2a021c10084d7076e01f40b980490522022c6d2401b800a00040ef800d81ca1bac104400982fe009c04987e324161bcc00483450d7500261ab86690bf217c4300809324161f8c1ef83710c0614b412580a90e6e377c03e81b504020b92002c00102fe127425b83f501ae0f641f98383070e001400180930fc61aec9058007a3d2092c379400581ce0f641f983872026123c05a803707ea05fc0d4802700de03c4079857703720e6c0198005077209842c990c5088a3f92002cdbb1b4207bc1ce8110800700041ec82f502fe06a401380e50a2a32fc10e40018172000404b8cad01010006000800d007e009c24e84b700aa01f419286eb08c614f2000c0050022081c004801b0006139c82f80008007006c013800301ca081c0088005017212dc2af8115103a044c69a80068037009c001814300120014006803f0172127425b9091000213d426b849d096e043c37586f1009d001e428830b00f90006013800302860024002800d007e02e424e84b703ae13c414490f109ae043c375920d00020cc439c80068007002407282070022001405c8027093a01bc0d383ff0006075c08680ff09ce0a2487882dd0126028405640038012039400280b90036010c0169051011e0b44001402d800a006c0218027096e157c0d380e5040e004405c831f00ba144403e811d0615006e82e807c8013004c004873b00f900260028027194612241a04007842a3cfa002c00d007e02e4013849d00de12dc003820701ca00240a18041000a00b40c4831f0036004c05890992416011c26b825709be056200dc007040e010425b80e5007e009c24e806f000a062418f9091005a006c0048143001a02e402384d7021e1bac027c2b90482013a002c041004e00240a1800701ca081c002800d007e02e424e84b7008e135c08786eb00d22e8418f909105720904094804f85b20562020c0b90b0e001c01384b7007e00340048143009e157c28884c909ae1bac08e8040809f161c25b84c509ae1bac32a80418a3a02da014c4cb05fd006e01380090286003401f80b9093a12dc05a84d7021e1bac26f4009800e03941038011000a00fc05c8027093a01bc0d387fb016607141ff832d0026006c047873d0b1e0024016868306dd0026289814a800f003401f80070de20152003c0b9007e00340038009004e12740348029019e42e45f3809107b60adc19a8168805302e401f800d0012127415c84d300a9001e01f849d02c5001601f849d000a058c013801f0416001469a800d007e02e424e806f096e054443a80290de2001c07883d70a7900a615c80098dce0152002cd350012002c05c849d004e081c07280410052444428983db008e09e418f81a7000a0ff405a404785ba02e2014c0291a6a00fc05c8027093a01bc016804705ba1752023c00d007e02e424e84b7004e0dbc16e832d0432013c0a180b509ae1bac2ed4041805234d4006803f0172009c24e806f096e157c00f802d05ba21442ea836f083e0864179804f016a08142ed40299a6a002c01f80b9004e12740378029040e0394020801f086e1ce40c483db05ba07ec13c8701063d01060728207004e127403785110a2e00b40c4831f08be426430085f90cd21cdc1ed8337057d00a669a800d007e02e4013849d00de12dc0148041020a444419f8055021e1bc415c40419a6a003401f80b9004e010419c91108083127425b82110b0e132402a810f0dd61bc406182b9055621ba014c03f004e1274110400d801a00a4020820b0691010601f800d0512010425b8027093a01bc21a8029008e422400080b90386000c84b82dd0c1a03b2020c4b7004e127403784350172070c00180290082011c06383d707fe069c39e81bf193a0234878816505ba0ad40c94041808e09f4117823502c500a624e84b7071e00441038b7f09c607da006c03f093a12dc020866d0dde42242108029001600349058304801b012c004800d004e1274037816302a2007c0a48339026901060138143096e127484b80b905ba01045b6829702b1010605c82dd096e00fc00080270286127484b806f0d9209b4133822b045a)) (q (ReplayFast.packedGroup 6 0x92004c36d002e001c246800b004e47940da8009004200a2004c36d076a0fc41c691e50016001c39c800907ea0a8c03981f9091a0724013852b0bf617e490b82e104a6097c492812b0622103c07c84cf003500a600591e5004b0db400b80270e720354099801c80430084011c73901aa04cc17540218302089a00ecfb10e9a401a00dc20708f60c7a00bc29d06da05c2004c381133d001e0058007002e06d439c8289004e02fc687825f010a002200bd1e5004e02fc008c7990a3500260c08224800f343c0058007002223241b18009036a062a003c0090022067c02a81a10096001c07d82db04d22e1c16940078c622ee400382e1043d004600480a705020154008800706d24784735885906250046004800b002209c401b82d50d461ce405e401181e60024053828100aa002c012801106c612f477281a1033e02d41c1804b025e01ec04a82db01a5004600587390012029c140836d10b20b4a007c3d506860e04772400980120d8c1fa800f00120d8c1ea8ee50702091c1a140099a1e004417d80091a1d004601381370a550026013800b001e009428e82e105b602d40da80e701da027c144821308a23fcc01b80770266393c04d8008801f343c00891e508a2009c0ec828105b60b8434f8e7d013e003a008c7390017009c03a800b024e050400881b9000e088c261843b00be026437d81b080230db40a0800b004e01fc0cf8131027a04ec0d082bb024e004434f810300a23a3c170811917ca1fda008c1410016009c03f819f0262068415d81270022040c1d880510b5a148a008c0110aee0e4a008c00b0282026432b802700fe067c09e82bb0e6e415404f83f505b6003e0998fee801b0d2c195878b017d002e01c836d025a009c0a0800b000e00340d0805900aa39ac7d6400b83ae05040cf81a101b6002c093820b0d46003c13a801d0206040482881c107f20b4a007c0db0232012c02a400d897208a2005c57b00160a92004ca8114da299421f9016800f009c41d800706d201e2003c1c91076041c013902d00f247841fa838904a20e62002cb35000a001c0bf8001022e07e404e4005800200341118007000a0b9c070803705ea0f640a380c90a2e404c004872b15d90036003800103fe0b9c070803705620f6406482890372404c3948009047a1ce2004c6a3218a3ffa003c001004e001c03780e3072a009c003806f01c600140008293001202745cb8317022d001e548800712861e5457f830f1e96074a004c027000e2d6403780050a4e2e641498789097e1f245ce863b194e2dea003c007004e01bc3e08243069d001e000801703fe0c54011400580021142001c3610099000600080070dde000c00780e5001612dc013800500da01f416e8021008e157a003c003001e0394000800706fe0f740068041040201f4004906e801b001c007800306fe0032004c6eb0002001c1ee838b0006003c072800b0012127425b802700de0014073806d02fe157c21080110b0e11fc33183c70cf2044c0b684d706de05ac0b9904501163822008c00f004e12dc2af80e500160014036800103521274037851509ae057c14d4007801e0394005800102fe06a424e84b7004e03140ee801110e214542af800f0402000400886e5000e12dc0bf81dd018a000c072800b004e1274037800500da06a415384e7003608740b68bfd00fa0d7c19a8291060d004600384b7001e00040bf81dd018a000c072800b093a001403681a90de61f8c153831f0a2a0eb40b983310519001e25b800f000205fc4cd80c50006039424e810f0dd600fc1ab80930c0217c433480d1056e180c125800705ca01f2003c00f004e12740378003000a201c000817f03ba266c10081f503aa05ac7594003801e002c000849d05ce0fd406b83d900060fcc3f1835701260e0c3318007075d003e000800f00520b9c43c400f800205fc197800b0012009c24e806f000a06a407880f3073606e43518033218a3aac0bc8ed08013000427980090002003c04183d702fe0334132862f07221584904807c801f0004041849d001e100c03e400f81060932004c00107ae05fc24e84b7004e107c19680fd02122204016855f019600f4402826508020e2c0b0806700a50016000800509e6010c01384b700020014008808307ae05fc24e800907221fec0e291f3065a0fbc16e83ff0e7a0114118810f0c0622e41b78353040214d2004c043004e12dc00080050016020c1eb817f03521274007810b17fa157c1f782dd00121452007c043004e12dc00080050022002c04183d702fe06a424e800f07de07742008ced07160f74190849900ce013c029c00105c6009c25b80110fe61bac370400f87ae019400780f51105010e01384b700020014008808307ae05fc06682650c5e03141c883dd008600b401e855f021a013e1b783531bb100f600583d70352029415e402d89e60002008c053007a06f48108264800b12dc01380050dde0b9c008825b04a20b743da802d004e12dc24e800102fe01bc19780f103b603140ef81b9037a0e24188811a805b00040bf8027093a01bc25b80e503b603140ef81bd07120f748378311079e046a008c00505ce000437784b7005a0044072804f004201f2027c2e7004e157c16e807d008f05fc0d4906f06620dfc0ef8b8509d1008600081470402039417386ef0de2009c24e806f096e) (ReplayFast.packedGroup 5 0x1419481991e65003600e800d0026081c0bf807d02f619240a180e901ee092c27680d8803b12241b7401380161142006c20b02fe007c016814d0672003400e85750afe00ec00084b9087613dc27c830d21e21c84009865700f202ec23183c10c0a1de201dc20b02fe007c016800d08a20076103817b018e097407b80a307d201aa006c17f0416053419c802d06d60074103851d001a1974011c31700f9003632a8079040e0dac105817f051219240a1800c803b00b40bf820b029a0ce419a854906d6082c144817f08a2000440c825d0572008c14584351e7e0074732402d807600b40bf820702f603a41be8139028500ee105817f003e00b4103817b0006106c84485ef0be2086c03e402d8016029a011c0bf14c601bc0bf80d301aa0e847b182c71cce008c73a400f805a003c01040398f2207f2016c739000e0534780402981da458c3128aef0e562cf2012c1750f2a2cf2011c2e90285008600382928037038c53680eb15ed005e0038a6306aa2be200ac4ed0336000a007c8d30511002e000837c8007054c005855f00e20054037801b06f205dc00b82890006003c090802500463f5c014802103d100960058024805301c43b187490eaa037c02d825904b60d7c37d86f70dea06bc32381ce802f01c40a9801b06f205dc005801500de005c1448121046e07ac3464017802e005400d8153001601bc2af807106b20d840bb80df02b602bc27883ea802f005400d8153001601bc03886cd02ee005c144401b82a6002c1cf855e802b054c005855f03720ac400a401780161ce416f805a802b005c038801502a6002c2af818f0a0e0ea4144899100c205dc00d812109e20bbc03992090285005e00580710d3a0056013801700760054001800f0f82000c03e40178002005a007c001004e050c2834003804e00040a9855f03720a2414982e7001e0ac447f835902ee14fc00188d2804b0a4490483c11a4e071a011c199000900863ce88db17a90076394834a8037055c2834017831e0ea2007c0010345003679f823b085e3cca005c0070013009c1be4007804e001c0e4848d002e002c17a83d901ae05fc0d4800906da0fc483c8387001a038c22d858f17fa431c2f985f5083a101a006c02700160f6483c8009000e123417a818d0321002e005801b06da001c2468027001a14ac322800e801b001c005836d0036072400487bd218a1a8c00b802701aa04cc00e87631f6d002e00d8009002e001c0e4800b004e1ae421b907501a604cc3de90c5001a3a4200dc00b036a006c005836d002e009c011401b802e034c00580070e7206d40048017091a009c00d881902660034749401b8016))) (q (q (ReplayFast.packedGroup 4 0x1619188aa8003004c00a800b00021e7457340018006004c00580050002045c1eb801a801732fc0054015800a004c57b8cbf04ed004e00180050002009c18e800b239a0d9c1a681170032063c2be83d70372038c1cd859300de43140198eab0026078401a8a9b16762b8c24782ed0a9a11ba009c003000a000408b83d7072d00360778372801701f4002c00300020d42001c013017e0014001802102fe00e400183b3001633fc00640138016000c65f800d8006082c0bf85a1001d001600280bf0006082c65f81d48017082c144400986360042002c0110006082c18d81d480070024035879500d600741be800b14c6005410582890242000c0bf85751ada1fa43eb879d06b60574011800d00da007c2a482dd000a004c115885104d62d44359843709a200ba00ec00b14c6005410582890242000c0bf814d0e720074011c35b1db1007661f878d0b3900560f3806a802708ac16e83db041605fc8fe83430a920cea006c17f01a60d2c730400b801601aa002c20b02fe0b7490686030a920aba001c0130a4e0014001834d04160a24035800b0f2a298c54081210049002e0bf875a800b000c1be807d16aa0dda001c00b08a20014105820702f6096c130837d00061bdc0118840800b082c0bf8013040e05ec006801500fa19240a180e903b2) (ReplayFast.packedGroup 2 0x1bc09281fd06ce3c72006c00f161500260008239001a00540008009017d003600080bf00260064006803700210036001800714c62be41aa800b057600c454e811f0796075c59e801b16a202240ca8a8103fa00a4006401b80020fb200cc01316150056000837c802700040db400f800208e2005c1b5001d)) (q (ReplayFast.packedGroup 1 0x2a74004800700de2be408f800b017e005c03982a301ce0cbc1a881d70056048c59e81810092003c5729217015614ac54080051de9003e004800d000e) (ReplayFast.packedGroup 0 0x4c006801b16a20ed467f80030002003400d8b51006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26918 : (runProg 6 (evenMask 217) (s26918,get4 s26918 0) p26918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h35 h60 h64 h72 h80 h84 h99 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7820,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4595,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5479,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6897,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3763,Z182,Z182⟩,⟨Z1107,(R (R (R Z4767 u8 8) u72 72) u127 127),Z1107,Z1107⟩,⟨Z1961,(R Z5816 u127 127),Z1961,Z1961⟩,⟨Z2768,Z7135,Z2768,Z2768⟩⟩,⟨⟨Z496,(R (R Z4033 u8 8) u72 72),Z496,Z496⟩,⟨Z1322,(R (R Z4852 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2188,(R (R Z6260 u35 35) u99 99),Z2188,Z2188⟩,⟨(R u113 Z2933 113),(R (R Z7368 u35 35) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z590,Z4231,Z590,Z590⟩,⟨(R u93 Z1485 93),(R Z5001 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),(R (R Z6574 u35 35) u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3207 u128 128),Z7650,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z4666,Z936,Z936⟩,⟨Z1818,(R Z5576 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6949,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1155,(R (R Z4800 u8 8) u72 72),Z1155,Z1155⟩,⟨(R Z1999 u35 35),(R (R Z5996 u35 35) u99 99),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2785,(R Z7190 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z519,Z4083,Z519,Z519⟩,⟨Z1369,(R (R Z4870 u8 8) u72 72),Z1369,Z1369⟩,⟨(R Z2239 u99 99),Z6350,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2995 u124 124),(R Z7437 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4347,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1502 29),Z5036,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z6714,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R (R Z7700 u35 35) u99 99),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1019 84),(R Z4731 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1859,Z5666,Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R (R Z7003 u35 35) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z320,(R (R Z3979 u8 8) u72 72),Z320,Z320⟩,⟨Z1201,(R (R Z4817 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u45 Z2089 45),Z6086,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7254,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z551,Z4131,Z551,Z551⟩,⟨Z1407,(R (R Z4890 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u60 Z2256 60),Z6444,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7463 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z715,Z4455,Z715,Z715⟩,⟨(R u93 Z1536 93),Z5213,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z6768,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,(R (R Z7735 u35 35) u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1035 84),(R (R Z4749 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z7071 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4007 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1238 84),(R (R Z4834 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2162,(R Z6174 u80 80),Z2162,Z2162⟩,⟨(R u64 Z2860 64),Z7309,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z571,Z4183,Z571,Z571⟩,⟨(R u84 Z1444 84),Z4928,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2293 u124 124),Z6520,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z7535 u35 35) u99 99),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z778,Z4532,Z778,Z778⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6839 u35 35) u99 99),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3456,(R (R Z7777 u35 35) u99 99),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7840,(R u65 Z19 65)⟩,⟨Z883,(R Z4619 u127 127),Z883,Z883⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨(R u113 Z2519 113),(R (R Z6908 u35 35) u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1119,(R (R Z4772 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1969,(R Z5852 u127 127),Z1969,Z1969⟩,⟨Z2773,Z7154,Z2773,Z2773⟩⟩,⟨⟨Z502,(R (R Z4042 u8 8) u72 72),Z502,Z502⟩,⟨Z1343,(R (R Z4857 u8 8) u72 72),Z1343,Z1343⟩,⟨(R Z2211 u35 35),Z6286,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u60 Z2949 60),(R Z7400 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z595,Z4247,Z595,Z595⟩,⟨(R u93 Z1489 93),(R Z5011 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R (R Z6582 u35 35) u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z7655 u35 35) u99 99),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z960 u20 20),(R Z4671 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1832,Z5606,Z1832,Z1832⟩,⟨(R u113 Z2554 113),(R (R Z6962 u35 35) u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨Z1172,(R (R Z4804 u8 8) u72 72),Z1172,Z1172⟩,⟨Z2031,Z6020,Z2031,Z2031⟩,⟨Z2796,(R Z7197 u80 80),Z2796,Z2796⟩⟩,⟨⟨Z533,Z4099,Z533,Z533⟩,⟨Z1382,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1382,Z1382⟩,⟨Z2243,(R (R Z6368 u35 35) u99 99),Z2243,Z2243⟩,⟨(R u60 Z3005 60),(R Z7445 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4388,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5072 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6724,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,Z7707,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1023 84),(R (R Z4736 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1864,(R Z5707 u127 127),Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z7017,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,(R (R Z3984 u8 8) u72 72),Z340,Z340⟩,⟨Z1216,(R (R Z4821 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u109 Z2121 109),Z6114,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2845 64),(R (R Z7259 u35 35) u99 99),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z559,Z4139,Z559,Z559⟩,⟨Z1411,(R (R Z4896 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2260,(R (R Z6458 u35 35) u99 99),Z2260,Z2260⟩,⟨(R u64 (R u60 Z3057 60) 64),(R (R Z7503 u35 35) u99 99),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4491,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5260 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),(R Z6782 u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3375,(R (R Z7739 u35 35) u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1039 84),(R (R Z4754 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1937,Z5759,Z1937,Z1937⟩,⟨(R u113 Z2726 113),(R Z7079 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z460,(R (R Z4015 u8 8) u72 72),Z460,Z460⟩,⟨(R Z1251 u72 72),(R (R Z4839 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2174,Z6190,Z2174,Z2174⟩,⟨Z2876,Z7340,Z2876,Z2876⟩⟩,⟨⟨Z575,(R Z4188 u127 127),Z575,Z575⟩,⟨Z1451,(R Z4965 u127 127),Z1451,Z1451⟩,⟨(R u45 Z2299 45),(R (R Z6534 u35 35) u99 99),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7575,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z784,(R Z4551 u127 127),Z784,Z784⟩,⟨(R u64 Z1626 64),Z5441,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2494 49),(R (R Z6848 u35 35) u99 99),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3463,(R (R Z7782 u35 35) u99 99),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3542,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z907 u20 20),(R Z4635 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1737,Z5533,Z1737,Z1737⟩,⟨(R u49 Z2525 49),(R Z6932 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1140,Z1140⟩,⟨Z1973,Z5954,Z1973,Z1973⟩,⟨Z2777,Z7167,Z2777,Z2777⟩⟩,⟨⟨Z506,(R (R (R Z4047 u8 8) u72 72) u127 127),Z506,Z506⟩,⟨Z1354,(R (R Z4861 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2218,(R Z6306 u80 80),Z2218,Z2218⟩,⟨Z2965,(R Z7419 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z605,Z4314,Z605,Z605⟩,⟨(R u93 Z1493 93),(R Z5020 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,(R (R Z6590 u35 35) u99 99),Z2329,Z2329⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7685,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z970 84),Z4688,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1836,Z5615,Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z6982,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3884,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1191,(R (R Z4808 u8 8) u72 72),Z1191,Z1191⟩,⟨Z2036,Z6046,Z2036,Z2036⟩,⟨Z2807,Z7235,Z2807,Z2807⟩⟩,⟨⟨Z542,Z4114,Z542,Z542⟩,⟨Z1389,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1389,Z1389⟩,⟨(R u60 Z2248 60),Z6390,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3041,(R Z7449 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z682,Z4415,Z682,Z682⟩,⟨(R u93 Z1528 93),Z5146,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z6745,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3333,Z7719,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨(R u84 Z1027 84),(R (R Z4740 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1869 u99 99),Z5720,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u60 Z2645 60),Z7039,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3994 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4826 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2136,Z6131,Z2136,Z2136⟩,⟨(R u64 Z2851 64),Z7275,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z563,Z4155,Z563,Z563⟩,⟨(R u60 Z1417 60),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2270,Z6472,Z2270,Z2270⟩,⟨(R u60 Z3061 60),Z7519,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z746,Z4506,Z746,Z746⟩,⟨(R u29 Z1568 29),Z5275,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,(R Z6787 u80 80),Z2435,Z2435⟩,⟨Z3427,Z7749,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3735,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z4758 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,(R Z5773 u127 127),Z1946,Z1946⟩,⟨Z2749,Z7085,Z2749,Z2749⟩⟩,⟨⟨Z475,(R (R (R Z4020 u8 8) u72 72) u103 103),Z475,Z475⟩,⟨(R u93 Z1281 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2178,Z6202,Z2178,Z2178⟩,⟨Z2885,Z7351,Z2885,Z2885⟩⟩,⟨⟨Z579,Z4202,Z579,Z579⟩,⟨(R u29 Z1468 29),(R Z4971 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6554,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7595,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z793,Z4563,Z793,Z793⟩,⟨(R (R Z1655 u80 80) u128 128),Z5455,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),(R (R Z6853 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3471,(R (R Z7788 u35 35) u99 99),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z923 84),(R (R Z4648 u103 103) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1760,Z5549,Z1760,Z1760⟩,⟨(R u49 Z2530 49),(R Z6938 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z256,Z3854,Z256,Z256⟩,⟨Z1145,(R (R Z4780 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1980,(R Z5970 u80 80),Z1980,Z1980⟩,⟨Z2781,Z7177,Z2781,Z2781⟩⟩,⟨⟨Z510,Z4054,Z510,Z510⟩,⟨Z1358,(R (R Z4866 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2231,(R (R (R Z6316 u35 35) u80 80) u99 99),Z2231,Z2231⟩,⟨Z2989,(R Z7430 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z613 u80 80),Z4334,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5030 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z6648,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7695,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,Z4715,Z988,Z988⟩,⟨Z1855,(R Z5649 u127 127),Z1855,Z1855⟩,⟨(R u49 Z2579 49),Z6990,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3974 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1197,(R (R Z4813 u8 8) u72 72),Z1197,Z1197⟩,⟨(R (R Z2079 u72 72) u103 103),Z6070,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2835 u127 127),Z7245,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z546,(R Z4120 u127 127),Z546,Z546⟩,⟨Z1396,(R (R Z4885 u8 8) u72 72),Z1396,Z1396⟩,⟨(R u60 Z2252 60),Z6418,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7456 u35 35) u80 80) u99 99),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z694,Z4436,Z694,Z694⟩,⟨(R u93 Z1532 93),Z5152,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R (R Z6755 u35 35) u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3341,Z7728,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1031 84),(R (R Z4744 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1894,(R Z5737 u127 127),Z1894,Z1894⟩,⟨(R u84 Z2667 84),Z7066,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4002 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1231,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1231,Z1231⟩,⟨Z2157,Z6146,Z2157,Z2157⟩,⟨Z2856,(R Z7296 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z567,Z4163,Z567,Z567⟩,⟨(R u60 Z1429 60),(R Z4913 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2281,Z6494,Z2281,Z2281⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z7531 u35 35) u99 99),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4516,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),Z5308,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2472,(R (R Z6830 u35 35) u99 99),Z2472,Z2472⟩,⟨Z3451,(R (R Z7771 u35 35) u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3741,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1083 93),(R (R Z4762 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z5784,Z1951,Z1951⟩,⟨Z2757,Z7121,Z2757,Z2757⟩⟩,⟨⟨Z488,(R (R Z4028 u8 8) u72 72),Z488,Z488⟩,⟨(R u93 Z1299 93),(R (R (R Z4848 u8 8) u72 72) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2184,Z6224,Z2184,Z2184⟩,⟨Z2916,(R (R Z7362 u35 35) u99 99),Z2916,Z2916⟩⟩,⟨⟨Z583,Z4212,Z583,Z583⟩,⟨(R u29 Z1473 29),Z4981,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6564,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,(R (R Z7634 u35 35) u99 99),Z3183,Z3183⟩⟩,⟨⟨(R Z802 u8 8),Z4584,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5467,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6863,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,Z7797,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7821,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4599,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5484 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6899,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3773,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1108,(R (R Z4769 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1962,(R Z5824 u103 103),Z1962,Z1962⟩,⟨Z2769,(R (R Z7143 u35 35) u99 99),Z2769,Z2769⟩⟩,⟨⟨Z497,(R (R Z4034 u8 8) u72 72),Z497,Z497⟩,⟨Z1323,(R (R Z4853 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2189,Z6266,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z7381,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z591,Z4239,Z591,Z591⟩,⟨(R u93 Z1486 93),Z5002,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),(R (R Z6576 u35 35) u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3208 u128 128),(R (R Z7652 u35 35) u99 99),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z957 u20 20),Z4667,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1829,(R Z5583 u127 127),Z1829,Z1829⟩,⟨(R u113 Z2551 113),(R (R Z6950 u35 35) u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3877,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1158,(R (R Z4801 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2001,Z5998,Z2001,Z2001⟩,⟨Z2786,(R Z7191 u80 80),Z2786,Z2786⟩⟩,⟨⟨Z522,Z4087,Z522,Z522⟩,⟨Z1370,(R (R Z4871 u8 8) u72 72),Z1370,Z1370⟩,⟨(R Z2240 u99 99),Z6354,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z2996 u124 124),(R Z7439 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4368 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5041 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z6715,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R (R Z7701 u35 35) u99 99),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1020 84),(R Z4732 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1861,(R Z5671 u127 127),Z1861,Z1861⟩,⟨(R u113 Z2603 113),(R (R Z7004 u35 35) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3980 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1203,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1203,Z1203⟩,⟨(R u109 Z2110 109),Z6102,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z7255,Z2840,Z2840⟩⟩,⟨⟨Z555,Z4134,Z555,Z555⟩,⟨Z1408,(R (R Z4892 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2257,Z6452,Z2257,Z2257⟩,⟨(R u60 Z3054 60),(R Z7468 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4462,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨(R u45 Z2395 45),(R (R Z6770 u35 35) u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,(R (R Z7736 u35 35) u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1036 84),(R (R (R Z4750 u8 8) u72 72) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1925,(R Z5752 u127 127),Z1925,Z1925⟩,⟨(R u113 Z2713 113),(R (R (R Z7073 u35 35) u80 80) u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4008 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1240 84),(R (R Z4836 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2164,Z6178,Z2164,Z2164⟩,⟨Z2867,(R (R Z7311 u35 35) u99 99),Z2867,Z2867⟩⟩,⟨⟨Z572,Z4184,Z572,Z572⟩,⟨Z1445,(R Z4929 u103 103),Z1445,Z1445⟩,⟨(R Z2294 u124 124),Z6524,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z7536 u35 35) u99 99),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z780,Z4536,Z780,Z780⟩,⟨Z1623,Z5434,Z1623,Z1623⟩,⟨(R (R Z2486 u80 80) u128 128),Z6840,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3458,(R (R Z7778 u35 35) u99 99),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z904 u20 20),(R Z4620 u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1730,Z5530,Z1730,Z1730⟩,⟨(R u113 Z2521 113),Z6910,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1125,(R (R Z4773 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1970,(R Z5859 u127 127),Z1970,Z1970⟩,⟨Z2774,Z7156,Z2774,Z2774⟩⟩,⟨⟨Z503,(R (R Z4043 u8 8) u72 72),Z503,Z503⟩,⟨Z1348,(R (R (R Z4858 u8 8) u72 72) u127 127),Z1348,Z1348⟩,⟨Z2212,Z6287,Z2212,Z2212⟩,⟨(R u60 Z2958 60),(R (R (R Z7402 u35 35) u80 80) u99 99),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z599,(R Z4250 u127 127),Z599,Z599⟩,⟨(R u93 Z1490 93),Z5014,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R (R Z6584 u35 35) u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3266 64),(R (R Z7658 u35 35) u99 99),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z967 84),(R Z4672 u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1833,(R Z5607 u127 127),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R (R Z6973 u35 35) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨Z1174,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1174,Z1174⟩,⟨Z2032,Z6024,Z2032,Z2032⟩,⟨Z2797,(R Z7199 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z536,Z4104,Z536,Z536⟩,⟨Z1383,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1383,Z1383⟩,⟨Z2244,Z6374,Z2244,Z2244⟩,⟨(R u60 Z3006 60),(R Z7446 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4392 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5093,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),(R (R Z6739 u35 35) u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3321,Z7712,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1024 84),(R (R Z4737 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1866 u99 99),Z5713,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2616 113),Z7023,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,(R (R Z3990 u8 8) u72 72),Z343,Z343⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4822 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2122 109),Z6118,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,(R (R Z7260 u35 35) u99 99),Z2847,Z2847⟩⟩,⟨⟨Z560,Z4143,Z560,Z560⟩,⟨Z1412,(R (R (R Z4897 u8 8) u72 72) u127 127),Z1412,Z1412⟩,⟨(R u60 Z2261 60),(R (R Z6460 u35 35) u99 99),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7505,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z722,Z4492,Z722,Z722⟩,⟨(R u29 Z1565 29),Z5264,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R Z6783 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3376,Z7741,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3722,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z1040 84),(R (R Z4755 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1940,(R Z5766 u103 103),Z1940,Z1940⟩,⟨Z2731,Z7082,Z2731,Z2731⟩⟩,⟨⟨Z466,(R (R Z4016 u8 8) u72 72),Z466,Z466⟩,⟨Z1254,(R (R Z4840 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2175,Z6194,Z2175,Z2175⟩,⟨Z2878,Z7341,Z2878,Z2878⟩⟩,⟨⟨Z576,Z4194,Z576,Z576⟩,⟨(R u84 Z1453 84),Z4968,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2302 45),(R (R Z6536 u35 35) u99 99),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7576,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z787,(R Z4552 u127 127),Z787,Z787⟩,⟨Z1627,(R Z5442 u127 127),Z1627,Z1627⟩,⟨(R u49 Z2495 49),(R (R Z6849 u35 35) u99 99),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3464,(R (R Z7784 u35 35) u99 99),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z920 84),(R Z4643 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1749,Z5535,Z1749,Z1749⟩,⟨(R u49 Z2526 49),(R Z6934 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,(R (R Z4777 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1974,Z5958,Z1974,Z1974⟩,⟨Z2778,Z7168,Z2778,Z2778⟩⟩,⟨⟨Z507,(R (R (R Z4048 u8 8) u72 72) u127 127),Z507,Z507⟩,⟨Z1355,(R (R Z4862 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2219,(R Z6309 u80 80),Z2219,Z2219⟩,⟨Z2978,(R Z7424 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z606,Z4316,Z606,Z606⟩,⟨(R u93 Z1494 93),(R Z5021 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R (R Z6592 u35 35) u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R (R Z7688 u35 35) u99 99),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z971 84),(R Z4691 u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1837,(R Z5616 u127 127),Z1837,Z1837⟩,⟨Z2574,(R (R Z6983 u35 35) u99 99),Z2574,Z2574⟩⟩,⟨⟨(R Z296 u72 72),Z3885,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1193,(R (R Z4809 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2067,Z6050,Z2067,Z2067⟩,⟨Z2817,(R (R Z7239 u35 35) u99 99),Z2817,Z2817⟩⟩,⟨⟨Z543,Z4115,Z543,Z543⟩,⟨Z1392,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1392,Z1392⟩,⟨Z2249,Z6410,Z2249,Z2249⟩,⟨Z3045,(R (R (R Z7453 u35 35) u80 80) u99 99),Z3045,Z3045⟩⟩,⟨⟨Z684,Z4416,Z684,Z684⟩,⟨(R u93 Z1529 93),(R Z5147 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z6748,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3335,Z7720,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1028 84),(R (R Z4741 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1870,Z5723,Z1870,Z1870⟩,⟨(R Z2651 u20 20),Z7054,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3995 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4827 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2150,Z6132,Z2150,Z2150⟩,⟨Z2852,Z7278,Z2852,Z2852⟩⟩,⟨⟨Z564,Z4156,Z564,Z564⟩,⟨(R u60 Z1420 60),Z4904,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2273,Z6484,Z2273,Z2273⟩,⟨(R u60 Z3062 60),Z7520,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z747,(R Z4510 u127 127),Z747,Z747⟩,⟨(R u29 Z1569 29),(R Z5276 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2453,(R Z6788 u80 80),Z2453,Z2453⟩,⟨Z3432,Z7751,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3737,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z4759 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z5777,Z1947,Z1947⟩,⟨Z2750,(R (R Z7086 u35 35) u99 99),Z2750,Z2750⟩⟩,⟨⟨Z477,(R (R Z4023 u8 8) u72 72),Z477,Z477⟩,⟨(R u93 Z1287 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2181,Z6210,Z2181,Z2181⟩,⟨(R Z2888 u128 128),(R (R Z7353 u35 35) u99 99),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z580,Z4203,Z580,Z580⟩,⟨(R u29 Z1469 29),(R Z4978 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z6558,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7598 u35 35) u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z796,Z4567,Z796,Z796⟩,⟨(R (R Z1656 u80 80) u128 128),Z5457,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2508 113),(R (R Z6854 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3472,(R (R Z7789 u35 35) u99 99),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z924 84),Z4651,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1761,(R Z5560 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2531 49),(R Z6939 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨Z1147,(R (R Z4782 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1987,Z5974,Z1987,Z1987⟩,⟨Z2782,Z7181,Z2782,Z2782⟩⟩,⟨⟨Z511,Z4056,Z511,Z511⟩,⟨Z1359,(R (R (R Z4867 u8 8) u72 72) u127 127),Z1359,Z1359⟩,⟨(R Z2236 u99 99),(R Z6328 u80 80),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2991,(R Z7432 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R Z614 u80 80),Z4336,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5032 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),Z6696,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R (R Z7697 u35 35) u99 99),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1016 84),(R Z4719 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1856,(R Z5652 u127 127),Z1856,Z1856⟩,⟨(R u49 Z2586 49),(R (R Z6992 u35 35) u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,(R (R Z3975 u8 8) u72 72),Z300,Z300⟩,⟨Z1198,(R (R Z4814 u8 8) u72 72),Z1198,Z1198⟩,⟨(R (R Z2080 u72 72) u103 103),Z6073,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),(R (R Z7248 u35 35) u99 99),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,⟨Z1400,(R (R Z4887 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2253,Z6426,Z2253,Z2253⟩,⟨(R Z3049 u124 124),(R (R (R Z7457 u35 35) u80 80) u99 99),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z695,Z4442,Z695,Z695⟩,⟨(R u93 Z1533 93),Z5158,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),Z6757,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3351,Z7730,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1032 84),(R (R Z4745 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 Z1906 109),(R Z5742 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2673 84),(R Z7068 u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4003 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1232 84),(R (R Z4831 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2158,Z6154,Z2158,Z2158⟩,⟨(R u64 Z2857 64),(R Z7300 u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z568,Z4167,Z568,Z568⟩,⟨(R u60 Z1432 60),(R Z4920 u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2286,(R (R Z6498 u35 35) u99 99),Z2286,Z2286⟩,⟨(R u60 Z3066 60),(R (R Z7532 u35 35) u99 99),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4520,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5309 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u128 128),Z6832,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3452,(R (R Z7773 u35 35) u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z176,Z3756,Z176,Z176⟩,⟨(R u93 Z1088 93),(R (R Z4763 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1953,(R Z5788 u127 127),Z1953,Z1953⟩,⟨Z2760,Z7122,Z2760,Z2760⟩⟩,⟨⟨Z489,(R (R Z4030 u8 8) u72 72),Z489,Z489⟩,⟨Z1304,(R (R Z4849 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2185,(R Z6234 u80 80),Z2185,Z2185⟩,⟨(R u113 Z2921 113),(R (R Z7363 u35 35) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z584,Z4215,Z584,Z584⟩,⟨(R u29 Z1477 29),(R Z4983 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R (R Z6569 u35 35) u99 99),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3202,Z7635,Z3202,Z3202⟩⟩,⟨⟨(R Z803 u8 8),(R Z4587 u127 127),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5471,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6887,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,Z7806,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,Z7830,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4607,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z5493 u127 127),Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6901,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3793,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1111,(R (R Z4770 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1963,(R (R Z5827 u103 103) u127 127),Z1963,Z1963⟩,⟨Z2770,Z7148,Z2770,Z2770⟩⟩,⟨⟨Z498,(R (R Z4035 u8 8) u72 72),Z498,Z498⟩,⟨Z1327,(R (R Z4854 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2199,Z6272,Z2199,Z2199⟩,⟨Z2942,Z7395,Z2942,Z2942⟩⟩,⟨⟨Z593,Z4240,Z593,Z593⟩,⟨(R u93 Z1487 93),(R Z5004 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R (R Z6578 u35 35) u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,(R (R Z7653 u35 35) u99 99),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),Z4668,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1830,Z5587,Z1830,Z1830⟩,⟨(R u113 Z2552 113),Z6952,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1167,(R (R Z4802 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z2003 u35 35),Z6008,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z2787,(R Z7195 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z529,Z4088,Z529,Z529⟩,⟨Z1375,(R (R Z4872 u8 8) u72 72),Z1375,Z1375⟩,⟨(R Z2241 u99 99),Z6362,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z2998 u124 124),(R Z7441 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4386,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5056 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6721,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R (R Z7702 u35 35) u99 99),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1021 84),(R (R Z4733 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1862,Z5694,Z1862,Z1862⟩,⟨(R u113 Z2605 113),(R (R Z7006 u35 35) u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z3982 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1205,(R (R Z4819 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u109 Z2115 109),Z6106,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2842 64),(R (R Z7257 u35 35) u99 99),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z556,Z4136,Z556,Z556⟩,⟨Z1409,(R (R (R Z4893 u8 8) u72 72) u127 127),Z1409,Z1409⟩,⟨(R u60 Z2258 60),Z6454,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3055 60),(R Z7471 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4466 u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),Z5256,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2396 45),Z6772,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3372,(R (R Z7737 u35 35) u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1037 84),(R (R Z4751 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1934,Z5754,Z1934,Z1934⟩,⟨(R u113 Z2714 113),(R Z7075 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,(R (R Z4011 u8 8) u72 72),Z455,Z455⟩,⟨Z1242,(R (R (R Z4837 u8 8) u72 72) u127 127),Z1242,Z1242⟩,⟨Z2165,Z6182,Z2165,Z2165⟩,⟨Z2869,(R (R Z7323 u35 35) u99 99),Z2869,Z2869⟩⟩,⟨⟨Z573,(R Z4186 u127 127),Z573,Z573⟩,⟨(R u84 Z1447 84),(R Z4936 u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2297 45),Z6528,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R (R Z7537 u35 35) u99 99),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z781,Z4540,Z781,Z781⟩,⟨(R u64 Z1624 64),Z5436,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6841,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3460,(R (R Z7779 u35 35) u99 99),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z905 u20 20),(R Z4623 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1735,(R Z5531 u127 127),Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6914,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,(R (R Z4774 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1971,(R Z5868 u127 127),Z1971,Z1971⟩,⟨Z2775,Z7159,Z2775,Z2775⟩⟩,⟨⟨Z504,(R (R Z4044 u8 8) u72 72),Z504,Z504⟩,⟨Z1349,(R (R Z4859 u8 8) u72 72),Z1349,Z1349⟩,⟨(R Z2214 u35 35),Z6288,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u60 Z2959 60),(R Z7406 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z600,(R Z4251 u127 127),Z600,Z600⟩,⟨(R u93 Z1491 93),Z5017,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R (R Z6586 u35 35) u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3267 64),Z7668,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z968 84),Z4679,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1834,Z5608,Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6975,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨Z1177,(R (R Z4806 u8 8) u72 72),Z1177,Z1177⟩,⟨Z2033,Z6030,Z2033,Z2033⟩,⟨Z2802,(R (R Z7206 u35 35) u99 99),Z2802,Z2802⟩⟩,⟨⟨Z539,Z4107,Z539,Z539⟩,⟨Z1386,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1386,Z1386⟩,⟨(R u60 Z2245 60),Z6378,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3009 60),(R Z7447 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4399,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z5117,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z6742,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,Z7715,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1025 84),(R (R Z4738 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1867 u99 99),Z5715,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2626 u99 99),Z7025,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3991 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1223 u20 20),(R (R Z4824 u8 8) u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 Z2128 109),Z6122,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2848 64),(R (R Z7262 u35 35) u99 99),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z561,Z4148,Z561,Z561⟩,⟨Z1413,(R (R Z4899 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u60 Z2262 60),Z6462,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7509,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z724,Z4494,Z724,Z724⟩,⟨(R u29 Z1566 29),Z5266,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z6784 u35 35) u80 80) u99 99),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3382,Z7742,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨(R u84 Z1041 84),(R (R Z4756 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1943,Z5770,Z1943,Z1943⟩,⟨Z2734,Z7083,Z2734,Z2734⟩⟩,⟨⟨Z471,(R (R (R Z4018 u8 8) u72 72) u103 103),Z471,Z471⟩,⟨(R u29 Z1255 29),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2176,(R (R Z6198 u35 35) u99 99),Z2176,Z2176⟩,⟨Z2879,(R (R Z7344 u35 35) u99 99),Z2879,Z2879⟩⟩,⟨⟨Z577,Z4196,Z577,Z577⟩,⟨(R u84 Z1456 84),Z4969,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2303 45),Z6538,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7579 u35 35) u99 99),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z789,Z4555,Z789,Z789⟩,⟨(R Z1653 u80 80),Z5445,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2505 49),(R (R Z6850 u35 35) u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R (R Z7785 u35 35) u99 99),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z921 84),(R Z4644 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1751,Z5538,Z1751,Z1751⟩,⟨(R u49 Z2528 49),(R Z6936 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨Z1143,(R (R Z4778 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1975,Z5962,Z1975,Z1975⟩,⟨Z2779,Z7170,Z2779,Z2779⟩⟩,⟨⟨Z508,Z4050,Z508,Z508⟩,⟨Z1356,(R (R Z4863 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2222,(R Z6310 u80 80),Z2222,Z2222⟩,⟨Z2979,(R (R (R Z7425 u35 35) u80 80) u99 99),Z2979,Z2979⟩⟩,⟨⟨Z607,Z4328,Z607,Z607⟩,⟨(R u93 Z1495 93),(R Z5028 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R (R Z6594 u35 35) u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7689,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R Z4692 u127 127),Z979,Z979⟩,⟨Z1838,Z5618,Z1838,Z1838⟩,⟨Z2575,Z6984,Z2575,Z2575⟩⟩,⟨⟨(R Z297 u72 72),Z3886,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1195,(R (R Z4811 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2070,Z6062,Z2070,Z2070⟩,⟨Z2820,Z7241,Z2820,Z2820⟩⟩,⟨⟨Z544,Z4116,Z544,Z544⟩,⟨Z1394,(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),Z1394,Z1394⟩,⟨(R u60 Z2250 60),(R (R Z6414 u35 35) u99 99),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7454 u35 35) u80 80) u99 99),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z686,Z4422,Z686,Z686⟩,⟨(R u93 Z1530 93),Z5148,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),(R Z6749 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3337,Z7721,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3682,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1029 84),(R (R Z4742 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1871,(R Z5725 u103 103),Z1871,Z1871⟩,⟨(R u84 Z2661 84),Z7061,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z3996 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u84 Z1228 84),(R (R Z4828 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2151,(R (R Z6134 u35 35) u99 99),Z2151,Z2151⟩,⟨Z2853,Z7284,Z2853,Z2853⟩⟩,⟨⟨Z565,(R Z4159 u103 103),Z565,Z565⟩,⟨(R u60 Z1423 60),Z4910,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2275,Z6485,Z2275,Z2275⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7522 u35 35) u99 99),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z748,(R Z4512 u127 127),Z748,Z748⟩,⟨(R u93 Z1580 93),Z5301,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2457,(R (R Z6809 u35 35) u99 99),Z2457,Z2457⟩,⟨Z3433,(R (R Z7769 u35 35) u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3738,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1077 93),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,(R Z5778 u127 127),Z1948,Z1948⟩,⟨Z2754,Z7114,Z2754,Z2754⟩⟩,⟨⟨Z478,(R (R Z4024 u8 8) u72 72),Z478,Z478⟩,⟨(R u93 Z1292 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,Z6218,Z2182,Z2182⟩,⟨(R Z2891 u128 128),Z7356,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z581,Z4206,Z581,Z581⟩,⟨(R u29 Z1470 29),Z4979,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z6560,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R (R Z7603 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨(R Z798 u8 8),Z4572,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5465 u103 103),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2509 113),Z6856,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3475,(R (R Z7792 u35 35) u99 99),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3563,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z927,Z4654,Z927,Z927⟩,⟨Z1762,(R Z5571 u127 127),Z1762,Z1762⟩,⟨(R u49 Z2532 49),(R Z6941 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3866,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1148,(R (R (R Z4783 u8 8) u72 72) u127 127),Z1148,Z1148⟩,⟨Z1993,Z5990,Z1993,Z1993⟩,⟨Z2783,Z7183,Z2783,Z2783⟩⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,⟨Z1360,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1360,Z1360⟩,⟨(R Z2237 u99 99),(R Z6334 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z2993 u124 124),(R Z7434 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z615,(R Z4338 u103 103),Z615,Z615⟩,⟨Z1500,(R Z5034 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6701,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R (R Z7698 u35 35) u99 99),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),(R Z4720 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1857,Z5656,Z1857,Z1857⟩,⟨(R u49 Z2588 49),Z6999,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z314,(R (R Z3976 u8 8) u72 72),Z314,Z314⟩,⟨Z1199,(R (R Z4815 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2083,Z6075,Z2083,Z2083⟩,⟨(R (R Z2837 u103 103) u127 127),Z7250,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,⟨Z1404,(R (R (R Z4888 u8 8) u72 72) u127 127),Z1404,Z1404⟩,⟨(R u60 Z2254 60),Z6434,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7458 u35 35) u80 80) u99 99),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z696,Z4447,Z696,Z696⟩,⟨(R u93 Z1534 93),(R Z5168 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),Z6759,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3352,(R (R Z7733 u35 35) u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1033 84),(R (R Z4746 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 Z1917 109),Z5745,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2675 u124 124),(R Z7069 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4004 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1234 84),(R (R Z4832 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2159,Z6156,Z2159,Z2159⟩,⟨(R u64 Z2858 64),(R Z7302 u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z569,Z4175,Z569,Z569⟩,⟨Z1440,Z4926,Z1440,Z1440⟩,⟨(R Z2291 u124 124),(R (R Z6500 u35 35) u99 99),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u60 Z3067 60),(R (R Z7533 u35 35) u99 99),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4528,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5312 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2483 u80 80),Z6834,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3454,(R (R Z7774 u35 35) u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3758,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1091,(R (R Z4764 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1954,(R Z5792 u103 103),Z1954,Z1954⟩,⟨Z2762,Z7126,Z2762,Z2762⟩⟩,⟨⟨Z491,(R (R Z4031 u8 8) u72 72),Z491,Z491⟩,⟨Z1307,(R (R Z4850 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2186,Z6242,Z2186,Z2186⟩,⟨(R u113 Z2927 113),(R (R Z7364 u35 35) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z585,Z4219,Z585,Z585⟩,⟨(R u29 Z1483 29),Z4991,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),(R (R Z6570 u35 35) u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3205 u128 128),Z7640,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4588 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5474,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6889,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,Z7813,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z7838,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4615,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R Z5508 u127 127),Z1723,Z1723⟩,⟨(R u113 Z2518 113),(R Z6902 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3794,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1114,(R (R Z4771 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1966,(R Z5833 u103 103),Z1966,Z1966⟩,⟨Z2771,Z7152,Z2771,Z2771⟩⟩,⟨⟨Z501,(R (R Z4036 u8 8) u72 72),Z501,Z501⟩,⟨Z1330,(R (R Z4855 u8 8) u72 72),Z1330,Z1330⟩,⟨(R Z2210 u35 35),Z6284,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2946,(R Z7399 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z594,Z4246,Z594,Z594⟩,⟨(R u93 Z1488 93),Z5010,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R (R Z6580 u35 35) u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,(R (R Z7654 u35 35) u99 99),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨(R Z959 u20 20),(R Z4670 u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1831,Z5601,Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z6956,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z282,Z3879,Z282,Z282⟩,⟨Z1170,(R (R Z4803 u8 8) u72 72),Z1170,Z1170⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨Z2795,(R Z7196 u80 80),Z2795,Z2795⟩⟩,⟨⟨Z531,Z4094,Z531,Z531⟩,⟨Z1380,(R (R Z4874 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2242,(R (R Z6366 u35 35) u99 99),Z2242,Z2242⟩,⟨(R u60 Z3003 60),(R (R (R Z7444 u35 35) u80 80) u99 99),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4387,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z5062,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R (R Z6722 u35 35) u99 99),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3288 64),(R (R Z7703 u35 35) u99 99),(R u64 Z3288 64),(R u64 Z3288 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1022 84),(R (R Z4734 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1863,(R Z5704 u127 127),Z1863,Z1863⟩,⟨(R u113 Z2612 113),(R (R Z7007 u35 35) u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z3983 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1210,(R (R Z4820 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u109 Z2116 109),(R Z6110 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,(R (R Z7258 u35 35) u99 99),Z2844,Z2844⟩⟩,⟨⟨Z557,Z4138,Z557,Z557⟩,⟨Z1410,(R (R Z4894 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u60 Z2259 60),Z6456,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3056 60),(R (R Z7492 u35 35) u99 99),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4475,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5257 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z6774,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3373,(R (R Z7738 u35 35) u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1038 84),(R (R Z4753 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1936,Z5756,Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R Z7078 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,(R (R Z4012 u8 8) u72 72),Z459,Z459⟩,⟨(R u84 Z1245 84),(R (R Z4838 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2166,Z6188,Z2166,Z2166⟩,⟨Z2872,Z7329,Z2872,Z2872⟩⟩,⟨⟨Z574,(R Z4187 u127 127),Z574,Z574⟩,⟨(R u84 Z1450 84),Z4957,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2298 45),(R (R Z6533 u35 35) u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3072 60),Z7547,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z783,Z4547,Z783,Z783⟩,⟨(R u64 Z1625 64),Z5439,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,(R (R Z7780 u35 35) u99 99),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R Z4627 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1736,Z5532,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6915,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,(R (R Z4775 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1972,(R Z5871 u127 127),Z1972,Z1972⟩,⟨Z2776,Z7161,Z2776,Z2776⟩⟩,⟨⟨Z505,(R (R (R Z4046 u8 8) u72 72) u127 127),Z505,Z505⟩,⟨Z1353,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1353,Z1353⟩,⟨(R Z2215 u35 35),(R Z6294 u80 80),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u60 Z2962 60),(R Z7411 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z601,(R Z4252 u127 127),Z601,Z601⟩,⟨(R u93 Z1492 93),Z5019,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),(R (R Z6588 u35 35) u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3268 64),Z7683,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z969 84),Z4687,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1835,Z5610,Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6979,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3883,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1186,(R (R Z4807 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2035,(R Z6042 u80 80),Z2035,Z2035⟩,⟨Z2805,Z7212,Z2805,Z2805⟩⟩,⟨⟨Z541,Z4108,Z541,Z541⟩,⟨Z1388,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1388,Z1388⟩,⟨Z2246,Z6382,Z2246,Z2246⟩,⟨Z3018,(R Z7448 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z671,Z4408,Z671,Z671⟩,⟨(R u93 Z1527 93),Z5118,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z6744,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3328,Z7716,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3674,Z87,Z87⟩,⟨(R u84 Z1026 84),(R (R Z4739 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1868 u99 99),(R Z5716 u127 127),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2628,Z7032,Z2628,Z2628⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3992 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R (R Z4825 u8 8) u72 72) u127 127),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2133,Z6130,Z2133,Z2133⟩,⟨Z2850,(R (R Z7263 u35 35) u99 99),Z2850,Z2850⟩⟩,⟨⟨Z562,Z4151,Z562,Z562⟩,⟨Z1416,(R (R (R Z4900 u8 8) u72 72) u127 127),Z1416,Z1416⟩,⟨Z2269,Z6468,Z2269,Z2269⟩,⟨(R u60 Z3060 60),(R (R Z7513 u35 35) u99 99),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z729,Z4499,Z729,Z729⟩,⟨(R u29 Z1567 29),(R Z5267 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R Z6786 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,Z7748,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3733,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),(R (R Z4757 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,Z5772,Z1945,Z1945⟩,⟨Z2748,Z7084,Z2748,Z2748⟩⟩,⟨⟨Z472,(R (R (R Z4019 u8 8) u72 72) u103 103),Z472,Z472⟩,⟨(R u29 Z1267 29),(R (R Z4842 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2177,(R (R Z6200 u35 35) u99 99),Z2177,Z2177⟩,⟨Z2882,Z7346,Z2882,Z2882⟩⟩,⟨⟨Z578,Z4198,Z578,Z578⟩,⟨(R Z1462 u124 124),Z4970,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2305 45),Z6546,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7588 u35 35) u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z790,Z4556,Z790,Z790⟩,⟨(R Z1654 u128 128),Z5454,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z6851 u35 35) u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R (R Z7787 u35 35) u99 99),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z922 84),(R (R Z4647 u103 103) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1759,(R Z5541 u127 127),Z1759,Z1759⟩,⟨(R u49 Z2529 49),(R (R (R Z6937 u35 35) u80 80) u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3840,Z247,Z247⟩,⟨Z1144,(R (R Z4779 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1976,Z5966,Z1976,Z1976⟩,⟨Z2780,(R Z7173 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z509,Z4052,Z509,Z509⟩,⟨Z1357,(R (R Z4864 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2225,(R (R (R Z6314 u35 35) u80 80) u99 99),Z2225,Z2225⟩,⟨Z2982,(R Z7429 u80 80),Z2982,Z2982⟩⟩,⟨⟨Z611,Z4331,Z611,Z611⟩,⟨(R u93 Z1496 93),(R Z5029 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),(R (R Z6596 u35 35) u99 99),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3272 64),Z7692,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R Z4708 u127 127),Z980,Z980⟩,⟨(R Z1839 u35 35),Z5648,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u49 Z2576 49),Z6987,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z298,Z3892,Z298,Z298⟩,⟨Z1196,(R (R (R Z4812 u8 8) u72 72) u127 127),Z1196,Z1196⟩,⟨Z2073,(R (R Z6066 u35 35) u99 99),Z2073,Z2073⟩,⟨(R (R Z2834 u103 103) u127 127),Z7243,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z545,(R Z4118 u127 127),Z545,Z545⟩,⟨Z1395,(R (R Z4884 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2251,(R (R Z6416 u35 35) u99 99),Z2251,Z2251⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7455 u35 35) u80 80) u99 99),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z693,Z4431,Z693,Z693⟩,⟨(R u93 Z1531 93),Z5150,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6753,Z2382,Z2382⟩,⟨Z3339,Z7727,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1030 84),(R (R (R Z4743 u8 8) u72 72) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z1873 45),Z5736,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2664 84),Z7065,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3998 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1229,(R (R Z4829 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2152,Z6138,Z2152,Z2152⟩,⟨(R u64 Z2854 64),Z7290,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z566,Z4162,Z566,Z566⟩,⟨(R u60 Z1426 60),Z4911,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2279,Z6488,Z2279,Z2279⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7529,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z750,Z4515,Z750,Z750⟩,⟨(R u93 Z1581 93),(R Z5302 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2466,(R (R Z6820 u35 35) u99 99),Z2466,Z2466⟩,⟨Z3434,(R (R Z7770 u35 35) u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3739,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1082 93),(R (R Z4761 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,Z5781,Z1950,Z1950⟩,⟨Z2756,Z7116,Z2756,Z2756⟩⟩,⟨⟨Z486,(R (R Z4027 u8 8) u72 72),Z486,Z486⟩,⟨(R u93 Z1293 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2183,Z6222,Z2183,Z2183⟩,⟨(R Z2892 u128 128),Z7360,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z582,Z4207,Z582,Z582⟩,⟨(R u29 Z1472 29),Z4980,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z6562,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3169 64),Z7633,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z799 u8 8),Z4583,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5466,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2510 113),Z6857,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R (R Z7794 u35 35) u99 99),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,Z4659,Z934,Z934⟩,⟨Z1763,Z5573,Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R Z6943 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3868,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1154,(R (R Z4799 u8 8) u72 72),Z1154,Z1154⟩,⟨(R Z1998 u35 35),(R (R Z5994 u35 35) u99 99),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2784,(R Z7188 u80 80),Z2784,Z2784⟩⟩,⟨⟨Z518,Z4080,Z518,Z518⟩,⟨Z1368,(R (R Z4869 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2238,(R Z6340 u80 80),Z2238,Z2238⟩,⟨(R Z2994 u124 124),(R (R (R Z7435 u35 35) u80 80) u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4340 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5035 u103 103) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6704,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3278 64),(R (R Z7699 u35 35) u99 99),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1018 84),(R Z4730 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1858,(R Z5662 u127 127),Z1858,Z1858⟩,⟨(R u49 Z2590 49),(R (R Z7002 u35 35) u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z317,(R (R Z3978 u8 8) u72 72),Z317,Z317⟩,⟨Z1200,(R (R Z4816 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z6082,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7252,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z550,Z4124,Z550,Z550⟩,⟨Z1406,(R (R Z4889 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2255,Z6440,Z2255,Z2255⟩,⟨(R Z3051 u127 127),(R (R (R Z7459 u35 35) u80 80) u99 99),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z714,Z4450,Z714,Z714⟩,⟨(R u93 Z1535 93),(R Z5192 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2393 45),(R Z6764 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3353,(R (R Z7734 u35 35) u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1034 84),(R (R Z4747 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1920 u103 103),(R Z5746 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R Z7070 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4006 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1236,(R (R Z4833 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2160,Z6170,Z2160,Z2160⟩,⟨Z2859,(R Z7304 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z570,Z4176,Z570,Z570⟩,⟨(R u84 Z1441 84),Z4927,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2292 u124 124),Z6508,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u60 Z3068 60),(R (R Z7534 u35 35) u99 99),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4531,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z5422,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6837,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3455,(R (R Z7776 u35 35) u99 99),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3759,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1095,(R (R Z4766 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1960,(R Z5810 u127 127),Z1960,Z1960⟩,⟨Z2764,Z7133,Z2764,Z2764⟩⟩,⟨⟨Z492,(R (R Z4032 u8 8) u72 72),Z492,Z492⟩,⟨Z1321,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1321,Z1321⟩,⟨Z2187,(R (R Z6258 u35 35) u99 99),Z2187,Z2187⟩,⟨(R u113 Z2928 113),(R (R Z7367 u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z588,Z4220,Z588,Z588⟩,⟨(R u93 Z1484 93),Z4992,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R (R Z6572 u35 35) u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3206 u128 128),(R (R Z7643 u35 35) u99 99),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4591 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5476,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6892 u35 35) u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,Z7815,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26918 ok26918)

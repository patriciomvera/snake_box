import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s38364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443547829) (lf 8560262102494514708488) (lf 57349)) (node (lf 48932092846089) (lf 963856087935901724) (lf 48932092846089) (lf 48932092846089)) (node (lf 1098977826827436180) (lf 8855247886883911794712) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164759) (lf 8265105211006091182126) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 7305658333200028598407) (lf 3457297) (lf 1044931880103510030) (lf 7305658333200028598407)) (node (lf 29140078370853) (lf 1080959579020197934) (lf 29140078370853) (lf 29140078370853)) (node (lf 104465551409306) (lf 95667980976156) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843421) (lf 1032268) (lf 1843421) (lf 1843421))) (node (node (lf 774698310208405636) (lf 3350935) (lf 15839133804) (lf 774698310208405636)) (node (lf 128105521160357) (lf 16107724912) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964805) (lf 810734802801426462) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 972862741596012564) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657363) (lf 3539313) (lf 8560118003799113007142) (lf 86321931657363)) (node (lf 131403384938639) (lf 810727106220032016) (lf 131403384938639) (lf 131403384938639)) (node (lf 1646737) (lf 963862687690440744) (lf 1646737) (lf 1646737)) (node (lf 16175177963) (lf 1107993270875504708) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 1335435) (lf 1112522164304265398) (lf 101164465455116) (lf 1335435)) (node (lf 828746454143238280) (lf 86866519416862) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669491) (lf 7896161310237346398232) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332377) (lf 12080218164) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 84122371432583) (lf 3490077) (lf 129752305074196) (lf 84122371432583)) (node (lf 8412490009117514285188) (lf 900827140072210486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 954848888547278876) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 131956428636256) (lf 14967038111) (lf 14967038111))) (node (node (lf 10671497359) (lf 3342667) (lf 129755526299716) (lf 10671497359)) (node (lf 11611234443) (lf 684626316653428752) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 86869874933790) (lf 14564270279) (lf 14564270279)) (node (lf 7449927719) (lf 12349300792) (lf 7449927719) (lf 7449927719))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 1071975470382039128) (lf 6641530511650192507012)) (node (lf 11879686313) (lf 954842294296150032) (lf 11879686313) (lf 11879686313)) (node (lf 48933972254741) (lf 810742499382820908) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 8707502788712033533960) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 9463472261) (lf 70927023743073) (lf 8707691942095406694412) (lf 9463472261)) (node (lf 10478164998020038606868) (lf 900812295390167080) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9076626847213796245654) (lf 6346391615862070296604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905638552) (lf 963870381587398710) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 7379454317793297612932) (lf 3227943) (lf 792724803948953622) (lf 7379454317793297612932)) (node (lf 6715398561535624495238) (lf 109964250038344) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663171) (lf 1008892086894460956) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 1071941932593037320) (lf 876645) (lf 876645))) (node (node (lf 79724190736521) (lf 3539287) (lf 130857453863016) (lf 79724190736521)) (node (lf 130304007577771) (lf 711647911062257680) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 7822194198753371848744) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 17181139072) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 84023517546404981246148614) (lf 10939924496) (lf 9445705852119044259910) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 85772107743256) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 8265105209906579554348) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192074417) (lf 129751499767816) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 101164599672846) (lf 1543626759)) (node (lf 86441664369572064459407374) (lf 954870334929666092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12416622761) (lf 92369446043676) (lf 12416622761) (lf 12416622761)) (node (lf 1810587) (lf 116561655005256) (lf 1810587) (lf 1810587))) (node (node (lf 24740152582149) (lf 3375413) (lf 140748495257636) (lf 24740152582149)) (node (lf 10920724715757726105608) (lf 14228676692) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1026937276495052932) (lf 8855211861385427648542) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990891) (lf 698139315632504846) (lf 1990891) (lf 1990891))) (node (node (lf 12013723795) (lf 3162467) (lf 972874287541846052) (lf 12013723795)) (node (lf 34637770711055) (lf 8264916043329066860560) (lf 34637770711055) (lf 34637770711055)) (node (lf 1958091) (lf 8264961092519480180776) (lf 1958091) (lf 1958091)) (node (lf 1080992018976014504) (lf 1044926383417786406) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 6715326495144419672198) (lf 13087473688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593337364) (lf 6420241640352802766872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 7896026214343152943150) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896947) (lf 828759097586679816) (lf 7986896947) (lf 7986896947))))) (node (node (node (node (lf 155659) (lf 69826975260759) (lf 8707908112678497615880) (lf 155659)) (node (lf 10330573028832560988168) (lf 10469269532) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 65424767508519) (lf 7896026202248525037592) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 8855446057362144362542) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 40133315338247) (lf 3277077) (lf 1153018271160598542) (lf 40133315338247)) (node (lf 88255274378863047984037892) (lf 95665967710243) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 7822230220953321111580) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 8855446078252865290324) (lf 1810589) (lf 1810589))) (node (node (lf 1171471) (lf 3227973) (lf 17181311104) (lf 1171471)) (node (lf 128104984289417) (lf 1597566) (lf 128104984289417) (lf 128104984289417)) (node (lf 48933166964745) (lf 8264961087021922041886) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 1107970730417373204) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525670547) (lf 3277173) (lf 8707836071577133973542) (lf 117108525670547)) (node (lf 8781505959783715651726) (lf 8855256889685120040976) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174882961) (lf 131952670539816) (lf 16174882961) (lf 16174882961)) (node (lf 15906676909) (lf 1071975468972752984) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 7158066364012550996100) (lf 17248985309) (lf 127552744914956) (lf 7158066364012550996100)) (node (lf 972878684850667656) (lf 1080953531370700830) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107859607) (lf 954846692342661144) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 8265105214304626065460) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 110512261111943) (lf 3440927) (lf 8707836061681529323540) (lf 110512261111943)) (node (lf 30239724216359) (lf 13087719478) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248493745) (lf 10469605404) (lf 17248493745) (lf 17248493745)) (node (lf 70925010313305) (lf 698134917183275016) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 11745222795) (lf 3457357) (lf 118760544075846) (lf 11745222795)) (node (lf 8633859947400709554314) (lf 6715317483540607893520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 954849990877544478) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 13288128539) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957683957892) (lf 3244417) (lf 9076770962947600744504) (lf 7822230220957683957892)) (node (lf 132503030833297) (lf 123154966773776) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762089264516544363790356) (lf 100067101294636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084202605) (lf 82472499068936) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 10000375941) (lf 17248952545) (lf 9445705820233207054348) (lf 10000375941)) (node (lf 86321998758028) (lf 1008898686447255592) (lf 86321998758028) (lf 86321998758028)) (node (lf 31339772813353) (lf 711654508132024348) (lf 31339772813353) (lf 31339772813353)) (node (lf 778333) (lf 116560447045686) (lf 778333) (lf 778333))) (node (node (lf 1006739467) (lf 3457321) (lf 7969822184643240591382) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 131952334995532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336097181701) (lf 6420223629252828135454) (lf 42336097181701) (lf 42336097181701)) (node (lf 876611) (lf 698139315498287116) (lf 876611) (lf 876611))) (node (node (lf 9731956873) (lf 3359067) (lf 135255903092846) (lf 9731956873)) (node (lf 97318390243469) (lf 711647914417700880) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925323) (lf 774711503340535848) (lf 1925323) (lf 1925323)) (node (lf 108807456308923179341512744) (lf 828752501791981604) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87421443301511) (lf 79173293465616) (lf 9003074076237361938520) (lf 87421443301511)) (node (lf 1482805) (lf 711652309108768792) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 8855446056262632734764) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856689) (lf 6125057697579801018376) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4764917767) (lf 3178761) (lf 127552879132686) (lf 4764917767)) (node (lf 999903581552459926) (lf 11543085091) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 833265998702641304) (lf 6715389547731715719196) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1728715) (lf 13422805064) (lf 1728715) (lf 1728715))) (node (node (lf 24740957888517) (lf 3359031) (lf 108862791794726) (lf 24740957888517)) (node (lf 92919941079177) (lf 117656200593443) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736542807803314182) (lf 6715398556030482104350) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990819) (lf 828747553117241358) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3178857) (lf 8560118002699601379364) (lf 1220629)) (node (lf 11142328850567594852390) (lf 6715398548333900709904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1630351) (lf 7896107275837910876200) (lf 1630351) (lf 1630351)) (node (lf 15906726091) (lf 1153012774474874918) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551489900678) (lf 734173611149213724) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973740181) (lf 8855211858086892765208) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 819750798149206062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 1044931879700856840) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1204357) (lf 13798700558169410289718) (lf 78074720927756) (lf 1204357)) (node (lf 119307280507029) (lf 89620667678748) (lf 119307280507029) (lf 119307280507029)) (node (lf 65424633258007) (lf 109961363914776) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 1080959576537169966) (lf 1777753) (lf 1777753))) (node (node (lf 40134926016521) (lf 3326231) (lf 9445408587055846572052) (lf 40134926016521)) (node (lf 95119098552453) (lf 107214463926324) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 810733703289798684) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 1080980467258097748) (lf 6510338079) (lf 6510338079))) (node (node (lf 25840603750411) (lf 3162439) (lf 127555697705016) (lf 25840603750411)) (node (lf 8560081976655523119240) (lf 6346364587667236257808) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259970569) (lf 8855337962174994251806) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 972862741730230294) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525703317) (lf 3309943) (lf 1044936280431722552) (lf 117108525703317)) (node (lf 11879702701) (lf 109960827043856) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 7895990184446622285868) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574823) (lf 1099009161364930670) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 2483101701) (lf 17181868252) (lf 140746884644876) (lf 2483101701)) (node (lf 253979) (lf 89620801896478) (lf 253979) (lf 253979)) (node (lf 135801968418983) (lf 963853891597418520) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509721) (lf 8855446060660679245876) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110512261111941) (lf 3178789) (lf 11812388886) (lf 110512261111941)) (node (lf 88859811120685952352403462) (lf 109956263641155) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17181425840) (lf 116558702215196) (lf 17181425840) (lf 17181425840)) (node (lf 1585337444088922204) (lf 10402988040) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 11745353871) (lf 3391829) (lf 135253218738246) (lf 11745353871)) (node (lf 11068316684945203691532) (lf 8855139796094808195088) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906181) (lf 963857190132301854) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 15570526312) (lf 16577847527) (lf 16577847527))) (node (node (lf 17044108140551) (lf 878296495001272336) (lf 9445624786226239815748) (lf 17044108140551)) (node (lf 8855234388183685070992) (lf 5829873772398985314328) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974726248130400518164) (lf 900814491930394668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1657386792662171752) (lf 90169080578056) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 82472901722126) (lf 13221666949)) (node (lf 990878240020267148) (lf 13087604776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11511025036863824265240) (lf 8855148809891132719132) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778323) (lf 963870384271835190) (lf 778323) (lf 778323))) (node (node (lf 13624254603) (lf 3440941) (lf 11812503588) (lf 13624254603)) (node (lf 57727112241189) (lf 10939777100) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 92369580261406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 96766419492876) (lf 1925349) (lf 1925349))) (node (node (lf 11879456909) (lf 3318163) (lf 792724804888477732) (lf 11879456909)) (node (lf 792728653582860428) (lf 8264898028930557345808) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551661581) (lf 8264925063722461151272) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608430249) (lf 1044925283906158628) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 118207768879239) (lf 878296495538143256) (lf 118207768879239) (lf 118207768879239)) (node (lf 33538930286629) (lf 711652312464211992) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002018649834406084) (lf 1080958477025542188) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314353) (lf 8560027915313891016712) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 135249460641806) (lf 11208302727)) (node (lf 319523) (lf 94568939765804) (lf 319523) (lf 319523)) (node (lf 516139) (lf 8855211860285916020764) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 116556688949324) (lf 1810525) (lf 1810525))) (node (node (lf 95117487743115) (lf 3211577) (lf 130853024677926) (lf 95117487743115)) (node (lf 128104984289447) (lf 15033172003) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503794375) (lf 8264925058224903012382) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 1098963530759962638) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190542357) (lf 3342697) (lf 828759099599945766) (lf 46731190542357)) (node (lf 97318524510351) (lf 95667175669776) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040681671) (lf 954855485617045544) (lf 16040681671) (lf 16040681671)) (node (lf 59930564993069) (lf 972878684984377400) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 31337759301653) (lf 878296495806578716) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702322573461) (lf 783709903146827800) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415315) (lf 963865983540887598) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204359) (lf 135805928259766) (lf 8559955859918876213260) (lf 1204359)) (node (lf 101715094446217) (lf 878296495940796446) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123407855638) (lf 1008889885857775640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 819754096684089396) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760605864921497911300) (lf 3375389) (lf 101165002326036) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 13087703092) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564847) (lf 100066027552796) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 1008923972731666518) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731956875) (lf 3342663) (lf 140749837434936) (lf 9731956875)) (node (lf 1400875) (lf 684626313297985552) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 963857187447865374) (lf 13490512069) (lf 13490512069)) (node (lf 7047274567) (lf 11007123492) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626117) (lf 3416479) (lf 1044942877501489220) (lf 99516339626117)) (node (lf 97318524493969) (lf 9664299024) (lf 97318524493969) (lf 97318524493969)) (node (lf 8929188018558074372242) (lf 783720901618548780) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 8707493781512778776584) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 4630618117) (lf 115457138711704186634616894) (lf 891809492638416908) (lf 4630618117)) (node (lf 1269899) (lf 878296496611885096) (lf 1269899) (lf 1269899)) (node (lf 135801968320663) (lf 131951596797976) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307448473) (lf 1080962875072053300) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 110512261243017) (lf 3309861) (lf 129752439291926) (lf 110512261243017)) (node (lf 100616656707719) (lf 13423108168) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 117658213859356) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 882790748243132424) (lf 15101305049) (lf 15101305049))) (node (node (lf 1224988445433233416) (lf 3359063) (lf 130856380121176) (lf 1224988445433233416)) (node (lf 90673421238057828838834188) (lf 6420178585559972954128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270217) (lf 131951999451166) (lf 14564270217) (lf 14564270217)) (node (lf 16577781927) (lf 16509747227) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650327059) (lf 954870333050617872) (lf 8707908145663846449220) (lf 30238650327059)) (node (lf 7717953587) (lf 7822122132363240767512) (lf 7717953587) (lf 7717953587)) (node (lf 134704470319301) (lf 94566456328236) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107241) (lf 107761266884616) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 9076473702282449567758) (lf 1006706695)) (node (lf 10551816850382935736334) (lf 878297596391964716) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 101717107974297) (lf 756690504405811228) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825608356753915930) (lf 131953610063926) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 127554355527716) (lf 7453250302387237781643)) (node (lf 31338833158153) (lf 963886881576763476) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276696404162) (lf 6715389548831227346974) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925351) (lf 1044920335097200652) (lf 1925351) (lf 1925351))) (node (node (lf 5570224147) (lf 3473761) (lf 8707610890496253411364) (lf 5570224147)) (node (lf 1062946280693858444) (lf 6420241635954756255760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12249124504285601153036) (lf 8264952085320225423400) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1080992019110461608) (lf 828753601303609382) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 100615985488007) (lf 954846689523949592) (lf 100615985488007) (lf 100615985488007)) (node (lf 64325524299813) (lf 8264898033328603856920) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002017000365523092) (lf 8264952088618760306734) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 6789149491433807593480) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355835527) (lf 3326223) (lf 792724803412082702) (lf 13355835527)) (node (lf 1368227) (lf 900827139535339566) (lf 1368227) (lf 1368227)) (node (lf 1564843) (lf 7822203199355556839452) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 117656200593484) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293082253) (lf 3440955) (lf 13154779204) (lf 95118293082253)) (node (lf 101716705222821) (lf 123156242088032) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503909063) (lf 810734799445983262) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 747682760227078164) (lf 7852564549) (lf 7852564549))) (node (node (lf 46732801187861) (lf 3408241) (lf 1098975077242667046) (lf 46732801187861)) (node (lf 131403519221927) (lf 810727102864588816) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040648847) (lf 8265096200508301541416) (lf 16040648847) (lf 16040648847)) (node (lf 13429734148749317144652) (lf 972885282054144068) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 48932092846103) (lf 878300893853155356) (lf 48932092846103) (lf 48932092846103)) (node (lf 134702322458773) (lf 95667712540696) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 7896161322331974303790) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 9445615746041636225032) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 155653) (lf 16443416757) (lf 8707836055084459556872) (lf 155653)) (node (lf 10330428896601853558792) (lf 1008892084880957468) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1098979476296204436) (lf 98966247473176) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804116066455) (lf 8855401021365870575662) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1122313) (lf 3490065) (lf 1062946278613024782) (lf 1122313)) (node (lf 29140078338053) (lf 11677319203) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094074925) (lf 783712105525526556) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 8855401042256591503444) (lf 15101304989) (lf 15101304989))) (node (node (lf 774704907479523466) (lf 3547567) (lf 15973351534) (lf 774704907479523466)) (node (lf 128104447385737) (lf 131954482593904) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 819741998700740638) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1044920335634071572) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190675) (lf 3539315) (lf 8707691956389057855526) (lf 99516071190675)) (node (lf 7010555477762724118670) (lf 819734302119346192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1974497) (lf 8855446054063609479208) (lf 1974497) (lf 1974497)) (node (lf 15906726061) (lf 972886381565771846) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1597579) (lf 1040507) (lf 107761535320076) (lf 1597579)) (node (lf 972861642219094152) (lf 107212987531294) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015777091751) (lf 8265096191712208519192) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 98964502839348) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 92918464454791) (lf 3522845) (lf 134150351650836) (lf 92918464454791)) (node (lf 8412526037914533249156) (lf 1080963977066709046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819308721) (lf 963856087936237596) (lf 12819308721) (lf 12819308721)) (node (lf 1826975) (lf 1080987064327864416) (lf 1826975) (lf 1826975))) (node (node (lf 11745239183) (lf 3375437) (lf 134153572876356) (lf 11745239183)) (node (lf 15772000427) (lf 5829873768000938803216) (lf 15772000427) (lf 15772000427)) (node (lf 15638012103) (lf 7896161313535881281566) (lf 15638012103) (lf 15638012103)) (node (lf 7986798663) (lf 13153894427) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822122132367603810436) (lf 3473791) (lf 1108004267401068632) (lf 7822122132367603810436)) (node (lf 97318390276241) (lf 8855401004873196158992) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327403610133) (lf 7822239236948668891180) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 81372987424776) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 10000343173) (lf 211114890608752) (lf 9445561705045130936332) (lf 10000343173)) (node (lf 10478164998020038606860) (lf 900812289283219496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653869361651826838) (lf 6420178592157042720796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 977398781112287384) (lf 1008906378532192310) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 7379454317793767399558) (lf 3309863) (lf 7969741119849947774998) (lf 7379454317793767399558)) (node (lf 8486322024707362447522) (lf 116553870311491) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728707) (lf 131951865233436) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 1098963530357309448) (lf 827459) (lf 827459))) (node (node (lf 97316511015053) (lf 3178841) (lf 135255500439656) (lf 97316511015053)) (node (lf 95119232770189) (lf 7822131135164449013776) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 7895981175048344272936) (lf 7181279307) (lf 7181279307)) (node (lf 62129453998121) (lf 17180917883) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 87421443301523) (lf 9664225296) (lf 8707908156658962727000) (lf 87421443301523)) (node (lf 16308953267) (lf 702645113209454616) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 8855401020266358947884) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248952559) (lf 130851011411976) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 107761669537806) (lf 2617368583)) (node (lf 105014031999119) (lf 963864884028997667) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416622745) (lf 756690507761254428) (lf 12416622745) (lf 12416622745)) (node (lf 1827027) (lf 117661166649416) (lf 1827027) (lf 1827027))) (node (node (lf 24740957921293) (lf 3391797) (lf 11812519974) (lf 24740957921293)) (node (lf 10920940896786378424328) (lf 1080981565829988387) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1630279) (lf 94568603549726) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 10403037198) (lf 1925315) (lf 1925315))) (node (node (lf 14161207443) (lf 3195235) (lf 1044931881579905060) (lf 14161207443)) (node (lf 61027123585063) (lf 8855211853688846254096) (lf 61027123585063) (lf 61027123585063)) (node (lf 1663119) (lf 100066832859176) (lf 1663119) (lf 1663119)) (node (lf 7449976939) (lf 1071947981182058534) (lf 7449976939) (lf 7449976939))) (node (node (lf 7895918115861830975622) (lf 89620399243288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025196665124454420) (lf 7822194189957278826520) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254295) (lf 8264961095818015064110) (lf 65426915254295) (lf 65426915254295)) (node (lf 111830139851395719213236274) (lf 882802293115224072) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975162455) (lf 9445777875628221857800) (lf 77978150488493595035746308)) (node (lf 10330573028832560971784) (lf 10940022812) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 65424767508503) (lf 8264961083723387158552) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 123156980039726) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 22541129293829) (lf 3162391) (lf 8707836058382994440206) (lf 22541129293829)) (node (lf 88255274414891845003001860) (lf 95668451393582) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 7896017197248293535772) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 123159530176596) (lf 1826911) (lf 1826911))) (node (node (lf 17043571204107) (lf 3260741) (lf 107764488110136) (lf 17043571204107)) (node (lf 128105521160329) (lf 5756068777307456864272) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 8855256897381701435422) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 10403102742) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136283283) (lf 3309941) (lf 9076770953051996094502) (lf 117110136283283)) (node (lf 8781505959783715618958) (lf 100065222246416) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131956429357200) (lf 1080956278002286632) (lf 131956429357200) (lf 131956429357200)) (node (lf 1080994218402152620) (lf 1098997066737025112) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 1089541) (lf 17248919773) (lf 129751768203276) (lf 1089541)) (node (lf 972878684850651272) (lf 10940039198) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135802102669479) (lf 8265105198911463276568) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764553) (lf 8855401024664405458996) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 84122371432581) (lf 3473695) (lf 9445705824631253565460) (lf 84122371432581)) (node (lf 88858040197222780681601030) (lf 100066497904694) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12752191664) (lf 85770363306012) (lf 12752191664) (lf 12752191664)) (node (lf 12987084341976450695256) (lf 698136016694919176) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 96217938911367) (lf 3490125) (lf 127556637229126) (lf 96217938911367)) (node (lf 1417261) (lf 7379400270195359711248) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 8265105202209998159902) (lf 14564270277) (lf 14564270277)) (node (lf 16577798375) (lf 13288824902) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957885309060) (lf 878285499884830736) (lf 8707908139066776682552) (lf 7822230220957885309060)) (node (lf 11879653521) (lf 1008885489824694288) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 819749698637578284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084202601) (lf 6789077433839769534472) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 8707908114877520871436) (lf 11074117765)) (node (lf 990878240020267148) (lf 1080956280485314600) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 31339772813337) (lf 7822131141761518780444) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 8265105215404137693238) (lf 761939) (lf 761939))) (node (node (lf 2885804043) (lf 3244331) (lf 9076770944255903072278) (lf 2885804043)) (node (lf 1384489) (lf 1335372) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 756691603917439006) (lf 55531042086981) (lf 55531042086981)) (node (lf 942147) (lf 10403020812) (lf 942147) (lf 942147))) (node (node (lf 11879456911) (lf 3391835) (lf 140753461313646) (lf 11879456911)) (node (lf 130304007577765) (lf 6420223621556246741008) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 6715398561528040243240) (lf 1663115) (lf 1663115)) (node (lf 13282128667113555558440) (lf 882795697320525860) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615985504407) (lf 107212048416784) (lf 9445804941206451241048) (lf 100615985504407)) (node (lf 31339638579237) (lf 8264852997332330070040) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 123156845821996) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248952557) (lf 792723703497785352) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 4765048839) (lf 3211529) (lf 129751902421006) (lf 4765048839)) (node (lf 999903581552459918) (lf 11544059948) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516157) (lf 774704902915325980) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 963886874261880908) (lf 1728667) (lf 1728667))) (node (node (lf 42333143932933) (lf 3408183) (lf 118758396592166) (lf 42333143932933)) (node (lf 128104447402149) (lf 117660831432790) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821732469624815622) (lf 7379481342685233922078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 882790748645785614) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004465171) (lf 3211625) (lf 8560262117887677497380) (lf 29139004465171)) (node (lf 11142328850567594852366) (lf 783705505100316688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1958111) (lf 8855337967672552390696) (lf 1958111) (lf 1958111)) (node (lf 15906726059) (lf 108863463579718) (lf 15906726059) (lf 15906726059))) (node (node (lf 7896026205551422750854) (lf 711654507528044572) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702591025331) (lf 94568200896536) (lf 134702591025331) (lf 134702591025331)) (node (lf 103366625961301253300994070) (lf 7896107279136445759534) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 1098975075229401096) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1335429) (lf 135805995245751) (lf 81373255860236) (lf 1335429)) (node (lf 101715094462601) (lf 85770363232284) (lf 101715094462601) (lf 101715094462601)) (node (lf 65424633159703) (lf 900803496814116888) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 11677974574) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 40134926082057) (lf 3408153) (lf 90169885884436) (lf 40134926082057)) (node (lf 125905692598437) (lf 12080021539) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 819740899189112860) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 14228111444) (lf 8523604055) (lf 8523604055))) (node (node (lf 25840603750407) (lf 3211591) (lf 129754720993336) (lf 25840603750407)) (node (lf 8560118005452542083208) (lf 6420151563962208682000) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745161) (lf 109961766567966) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 1044920335768289302) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 3449251) (lf 1107986675215024184) (lf 99516071190661)) (node (lf 97318524526737) (lf 954842291477512208) (lf 97318524526737) (lf 97318524526737)) (node (lf 16309199059) (lf 8264925065921484406828) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574767) (lf 1108016360619688046) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 4630585349) (lf 17181802716) (lf 792723703766220812) (lf 4630585349)) (node (lf 1286299) (lf 86869874860062) (lf 1286299) (lf 1286299)) (node (lf 135801968418967) (lf 8855446045267516456984) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441666201) (lf 123157382692916) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 92919001391241) (lf 3195173) (lf 101165136543766) (lf 92919001391241)) (node (lf 100617059377319) (lf 954873085252239432) (lf 100617059377319) (lf 100617059377319)) (node (lf 17181376688) (lf 954848891365916700) (lf 17181376688) (lf 17181376688)) (node (lf 1585337444088922200) (lf 738675560167014408) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 6420178585566483398790) (lf 3424597) (lf 140750776959046) (lf 6420178585566483398790)) (node (lf 11068532865973856059428) (lf 85771570872336) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502109321) (lf 8855446048566051340318) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 15838961772) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650343447) (lf 783705503086960656) (lf 8560262135479863541828) (lf 30238650343447)) (node (lf 1466419) (lf 6346382606463792283672) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 963864884029259820) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657395039200723052) (lf 91268592222216) (lf 1657395039200723052) (lf 1657395039200723052)))) (node (node (node (lf 13221798021) (lf 3227907) (lf 792716007318929422) (lf 13221798021)) (node (lf 1302559) (lf 92369916510248) (lf 1302559) (lf 1302559)) (node (lf 1405154423445192728) (lf 86871887822876) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 778315) (lf 8855446061760190873654) (lf 778315) (lf 778315))) (node (node (lf 11476787339) (lf 3457325) (lf 101166076067876) (lf 11476787339)) (node (lf 31338833174537) (lf 8456339523) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 756691607272882206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 828747552983023628) (lf 1990885) (lf 1990885))) (node (node (lf 11879456905) (lf 3375457) (lf 6789149506826970382372) (lf 11879456905)) (node (lf 1062946280693907620) (lf 8855193839290336739344) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124504285601153092) (lf 8855220874082240544808) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132506789388457) (lf 1071946881670430756) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118209782161559) (lf 783715955561054232) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638464533) (lf 6420223625954293252120) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 11543756844) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175145137) (lf 8707601867903835865096) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 13355786375) (lf 3162383) (lf 140747018862606) (lf 13355786375)) (node (lf 352291) (lf 107213927465004) (lf 352291) (lf 352291)) (node (lf 417835) (lf 94568469331996) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 1008923970718318668) (lf 6510321749) (lf 6510321749))) (node (node (lf 95118293049483) (lf 3277113) (lf 135251071254566) (lf 95118293049483)) (node (lf 101716168335497) (lf 15033720928) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512007) (lf 8855220868584682405918) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 698140415546802196) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 3244397) (lf 972874287676063782) (lf 46732801155093)) (node (lf 131403519221931) (lf 783705508455759888) (lf 131403519221931) (lf 131403519221931)) (node (lf 13624729743) (lf 1008898681950797864) (lf 13624729743) (lf 13624729743)) (node (lf 62129722662989) (lf 1044936279022436408) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 48929945346069) (lf 783715955829489692) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973625493) (lf 7895990173451506008088) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1008901980485681198) (lf 119311441748119) (lf 119311441748119)) (node (lf 1675403390463279188) (lf 7969876220142187741192) (lf 1675403390463279188) (lf 1675403390463279188))))) (node (node (node (node (lf 1335431) (lf 135805928128694) (lf 90169349013516) (lf 1335431)) (node (lf 119307280490633) (lf 783715955963707422) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730988573316399126) (lf 1080947480969445400) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348761) (lf 7896107282434980642868) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760605869319544422404) (lf 3391773) (lf 107762072190996) (lf 79791760605869319544422404)) (node (lf 125905692565637) (lf 98966986276916) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564831) (lf 819740902544556060) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 131955757547606) (lf 1843423) (lf 1843423))) (node (node (lf 96216999387271) (lf 3408201) (lf 108864805060676) (lf 96216999387271)) (node (lf 3154485291) (lf 7822104113566684741648) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 1008893184392658974) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 11006861348) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525670533) (lf 3359103) (lf 1044943977013116998) (lf 117108525670533)) (node (lf 132503030849705) (lf 79173293539344) (lf 132503030849705) (lf 132503030849705)) (node (lf 1744981) (lf 810742496027377708) (lf 1744981) (lf 1744981)) (node (lf 16175194343) (lf 5534662808028219293704) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 2483200005) (lf 115457138711704186097745982) (lf 972874285931233292) (lf 2483200005)) (node (lf 1286173) (lf 783718705078321192) (lf 1286173) (lf 1286173)) (node (lf 7010591510958326464662) (lf 1080947481909264408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622395033) (lf 12080627764) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 6198790635083801870468) (lf 3326245) (lf 130851950936086) (lf 6198790635083801870468)) (node (lf 127004935774343) (lf 13422362691) (lf 127004935774343) (lf 127004935774343)) (node (lf 680003) (lf 963856090620674076) (lf 680003) (lf 680003)) (node (lf 17248821465) (lf 891797947497889800) (lf 17248821465) (lf 17248821465))) (node (node (lf 149534722342924) (lf 3408215) (lf 135254426697816) (lf 149534722342924)) (node (lf 11068532865973856010252) (lf 6641539514444890226704) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638012041) (lf 1080950780444147742) (lf 15638012041) (lf 15638012041)) (node (lf 15503777959) (lf 16510050422) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836371475) (lf 1008895936393117712) (lf 9445777908613570691140) (lf 47830836371475)) (node (lf 12282405043) (lf 7895909108658213191704) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 7896161321232462676012) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363565) (lf 108860778528776) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 90169483231246) (lf 1543577607)) (node (lf 10551960965571011592206) (lf 878300894926897196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12416639145) (lf 7822176177757792567324) (lf 12416639145) (lf 12416639145)) (node (lf 1827037) (lf 1080963974583681078) (lf 1827037) (lf 1827037))) (node (node (lf 1155085) (lf 3408175) (lf 129753378816036) (lf 1155085)) (node (lf 57728185999397) (lf 1008922871206674499) (lf 57728185999397) (lf 57728185999397)) (node (lf 954873085387358340) (lf 774706002426953758) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990887) (lf 1098963530625744908) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3490145) (lf 9445480653445977653284) (lf 10134659219)) (node (lf 1433647) (lf 6641602564839673528336) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 98967321215016) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855486620552901755048) (lf 882796796832153638) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118208171532423) (lf 1080953530968047640) (lf 118208171532423) (lf 118208171532423)) (node (lf 64324987297813) (lf 8855193843688383250456) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834291348) (lf 8855247898978539700270) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913395) (lf 7969741112153366380552) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11208417415) (lf 3375377) (lf 828759097989333006) (lf 11208417415)) (node (lf 1400995) (lf 963865983540641827) (lf 1400995) (lf 1400995)) (node (lf 1564827) (lf 7895990175650529263644) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 15033172044) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049477) (lf 3473723) (lf 13288996934) (lf 95118293049477)) (node (lf 97318121808009) (lf 123153758814275) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430036103) (lf 8264952079822667284510) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 96767426330644) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840616371656237074) (lf 3457393) (lf 1107982276497424422) (lf 83418980840616371656237074)) (node (lf 105015240155279) (lf 7822230214356251344912) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978770662473870) (lf 116559507521576) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13429734148749316948012) (lf 1044942876092203076) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 31337759285257) (lf 819740898585133084) (lf 31337759285257) (lf 31337759285257)) (node (lf 828761849185206420) (lf 783709906502271000) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441649815) (lf 8265096203806836424750) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662549) (lf 7969885227341442498568) (lf 16443662549) (lf 16443662549)))))) (node (node (node (node (node (lf 286727) (lf 1103514964915290292) (lf 8781623031379431981064) (lf 286727)) (node (lf 10330573011789929414664) (lf 1080953531236483100) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499191) (lf 810731504266543128) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 117659421818926) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 13745036271623) (lf 3522833) (lf 1071953477867782158) (lf 13745036271623)) (node (lf 55528894341157) (lf 11678277678) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074909) (lf 6715425576528734748700) (lf 4094074909) (lf 4094074909)) (node (lf 1810645) (lf 117661971955796) (lf 1810645) (lf 1810645))) (node (node (lf 774704907278172292) (lf 3178821) (lf 16376004724) (lf 774704907278172292)) (node (lf 101716705222793) (lf 1335422) (lf 101716705222793) (lf 101716705222793)) (node (lf 40136939708425) (lf 7822239229252087496734) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1071941933398343700) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108257235091) (lf 3195253) (lf 7969885243834116915238) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 7822239221555506102288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843345) (lf 123156577386536) (lf 1843345) (lf 1843345)) (node (lf 16175177957) (lf 1044943975603830854) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1335443) (lf 1007731) (lf 108861046964236) (lf 1335443)) (node (lf 972878684850667668) (lf 963857187447529502) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015777091735) (lf 8855392002071987912728) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287234073) (lf 8265096207105371308084) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92919001325703) (lf 3359007) (lf 135249863294996) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 12215148598) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248542905) (lf 1008892084881031196) (lf 17248542905) (lf 17248542905)) (node (lf 1843297) (lf 15033417824) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911371) (lf 3391821) (lf 135253084520516) (lf 96217938911371)) (node (lf 11745452171) (lf 6420169578360718196752) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 8855392005370522796062) (lf 13490512009) (lf 13490512009)) (node (lf 7986798631) (lf 13154607172) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957885309074) (lf 3506559) (lf 1153040263674855512) (lf 7822230220957885309074)) (node (lf 11879686289) (lf 117657408552976) (lf 11879686289) (lf 11879686289)) (node (lf 64327135043605) (lf 7896026213243641315372) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 8707529810309797806088) (lf 1974385) (lf 1974385)))) (node (node (node (lf 11074084997) (lf 2105585) (lf 9445615748240659480588) (lf 11074084997)) (node (lf 85837127663780156267462668) (lf 900827139132686376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 6641539521041959993372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905540248) (lf 12214435894) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7379454317793767399556) (lf 3326247) (lf 828759098526203926) (lf 7379454317793767399556)) (node (lf 8486285992611741450374) (lf 116561319460940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 1080949680932519964) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 1107970729612066824) (lf 942183) (lf 942183))) (node (node (lf 9731956877) (lf 3277145) (lf 140753058660456) (lf 9731956877)) (node (lf 130303739125925) (lf 8855148803294062952464) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167996939) (lf 8264916056523206393896) (lf 5167996939) (lf 5167996939)) (node (lf 13282160193960349040712) (lf 747687708499165220) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615582834835) (lf 13087408144) (lf 9445777919608686968920) (lf 100615582834835)) (node (lf 16308920467) (lf 6420178589958019465240) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 117659287601196) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194289) (lf 135249057988616) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 108861181181966) (lf 4764852231)) (node (lf 855771350710796430) (lf 963877534184423468) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101716973658265) (lf 6420241642551826022428) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827019) (lf 123158724870216) (lf 1827019) (lf 1827019))) (node (node (lf 42333143965709) (lf 3424565) (lf 101166210285606) (lf 42333143965709)) (node (lf 97318121824421) (lf 14362001475) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504451858498) (lf 774706005782396958) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925283) (lf 738675560569667598) (lf 1925283) (lf 1925283))) (node (node (lf 14161436819) (lf 3228003) (lf 1098975077108449316) (lf 14161436819)) (node (lf 61026049777679) (lf 94567664025616) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827015) (lf 819747499614322728) (lf 1827015) (lf 1827015)) (node (lf 7449960491) (lf 1098969578946330662) (lf 7449960491) (lf 7449960491))) (node (node (lf 7896026205551489900690) (lf 83571339976728) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93091568025198314593222676) (lf 7895981166252251250712) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 8855256906177794457646) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896691) (lf 891809492369981448) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1106053) (lf 69826975031351) (lf 8781713103371979554824) (lf 1106053)) (node (lf 84122774184073) (lf 10469531676) (lf 84122774184073) (lf 84122774184073)) (node (lf 30239992635415) (lf 100065759117336) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 1008901982499110958) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 22541666230281) (lf 3211543) (lf 8707908115977032499214) (lf 22541666230281)) (node (lf 88255274414894044026257412) (lf 107214061682734) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 8264952078723155656732) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1008922873220038740) (lf 6510338135) (lf 6510338135))) (node (node (lf 17043571204103) (lf 3293509) (lf 108863999754296) (lf 17043571204103)) (node (lf 6789194545579406164104) (lf 5829855753602429288464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57730333745221) (lf 100066161770526) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 738675561106538518) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657349) (lf 3252619) (lf 8707908129171172032550) (lf 86321931657349)) (node (lf 8781505959233624260750) (lf 819734305474789392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 11275321384) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1071984265065775208) (lf 1957999) (lf 1957999)))) (node (node (node (lf 872488965) (lf 140753864851676) (lf 130851279847436) (lf 872488965)) (node (lf 1269787) (lf 10603749406) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 8855401009271242670104) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764505) (lf 117659824472116) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 92919001325701) (lf 3490079) (lf 8707908119275567382548) (lf 92919001325701)) (node (lf 88859811084653856798556166) (lf 100064014393398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750240546992) (lf 8265096193911231774748) (lf 140750240546992) (lf 140750240546992)) (node (lf 1585320401457348696) (lf 698139315229851656) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10671480967) (lf 3342675) (lf 129755660517446) (lf 10671480967)) (node (lf 59926403964965) (lf 7822122127965194256400) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012101) (lf 8855401012569777553438) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 14496235547) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 878287698908119056) (lf 7969885260326791331908) (lf 1237015)) (node (lf 16174686377) (lf 131951059927056) (lf 16174686377) (lf 16174686377)) (node (lf 102762974708232082422267924) (lf 7896107278036934131756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 70926084186217) (lf 8707538817509052563464) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 81373390077966) (lf 13221601413)) (node (lf 120956816408724) (lf 1080971124227833896) (lf 120956816408724) (lf 120956816408724)) (node (lf 31339772715033) (lf 7895918118056491204636) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 8855401025763917086774) (lf 761931) (lf 761931))) (node (node (lf 9597722763) (lf 3375405) (lf 9445705825730765193238) (lf 9597722763)) (node (lf 31338833174565) (lf 622659) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412128261) (lf 8264898036627138740254) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 9396248588) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 97316510998665) (lf 3473755) (lf 135256305746036) (lf 97316510998665)) (node (lf 130304007577741) (lf 756683907336044560) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 7822203205952626606120) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404873) (lf 891802896575283236) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118208171548823) (lf 702645109250031640) (lf 8781713156148537688168) (lf 118208171548823)) (node (lf 29140480991253) (lf 8855148807692109463576) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 1008900882987483180) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177905) (lf 6789140484234552836104) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 9597689991) (lf 3260681) (lf 130851414065166) (lf 9597689991)) (node (lf 8191210140077751713934) (lf 11543273516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499755) (lf 7895981168451274506268) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1008922871206674508) (lf 1663131) (lf 1663131))) (node (node (lf 42334217805837) (lf 3424567) (lf 127554489745446) (lf 42334217805837)) (node (lf 101716705222823) (lf 1080987066810892384) (lf 101716705222823) (lf 101716705222823)) (node (lf 12027736550504384708614) (lf 783713201681711134) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 972862741193359374) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190509587) (lf 3260777) (lf 8707836070477622345764) (lf 46731190509587)) (node (lf 11142328850567594819598) (lf 7822203192758487072784) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1826959) (lf 109962437656616) (lf 1826959) (lf 1826959)) (node (lf 1071986469458493610) (lf 118759068229720) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1253401) (lf 878288799225069596) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 774702707247513624) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 109962840309806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 8560117987306438590472) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1597573) (lf 135805189939383) (lf 6789068428839538032652) (lf 1597573)) (node (lf 119307280507017) (lf 107212853723164) (lf 119307280507017) (lf 119307280507017)) (node (lf 93694038668630720082395158) (lf 954846689524023320) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603593) (lf 8264961099116549947444) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 79790579942186610048679940) (lf 3424537) (lf 91269397528596) (lf 79790579942186610048679940)) (node (lf 99517145063557) (lf 12080930868) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341855) (lf 7896026204447548293148) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 8855446079352376918102) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 130854232637496) (lf 9961448974183116652550)) (node (lf 8560118009301034123400) (lf 6641512492847125954576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12101460469257547055112) (lf 900806795349000222) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449944167) (lf 1098963531296833558) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235077) (lf 3187075) (lf 891820490170613828) (lf 117108257235077)) (node (lf 132503030849709) (lf 1008885487811264528) (lf 132503030849709) (lf 132503030849709)) (node (lf 16309215443) (lf 8855220876281263800364) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324271) (lf 5460866824533992112136) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1409392645) (lf 16376496348) (lf 9445471633052583362572) (lf 1409392645)) (node (lf 1302683) (lf 107212987940894) (lf 1302683) (lf 1302683)) (node (lf 105015642742935) (lf 123155503644696) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622493385) (lf 1008905281033994292) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 110511187435657) (lf 3227941) (lf 108861718052886) (lf 110511187435657)) (node (lf 96218610196615) (lf 963880284506996808) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 8265105201110486532124) (lf 565315) (lf 565315)) (node (lf 1585337444088905816) (lf 747682759421771784) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 1187857) (lf 3473749) (lf 127557845188696) (lf 1187857)) (node (lf 11068532857727317475340) (lf 702640715162943504) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 123155906297886) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 15973179502) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836387863) (lf 878297594512916496) (lf 8781623064364780814404) (lf 47830836387863)) (node (lf 3691421747) (lf 6420169582758764707864) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 1008900880974053420) (lf 134704738771155) (lf 134704738771155)) (node (lf 1657395039200723048) (lf 11812274184) (lf 1657395039200723048) (lf 1657395039200723048)))) (node (node (node (lf 7231862348606289805445) (lf 3260675) (lf 6789077437138304417806) (lf 7231862348606289805445)) (node (lf 34636696838159) (lf 107213659029544) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416639157) (lf 711654511487467548) (lf 12416639157) (lf 12416639157)) (node (lf 1007711) (lf 123157516910646) (lf 1007711) (lf 1007711))) (node (node (lf 13624270987) (lf 3506477) (lf 108862657576996) (lf 13624270987)) (node (lf 57728185999399) (lf 13087260748) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 6420241643651337650206) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 882790748511567884) (lf 1876163) (lf 1876163))) (node (node (lf 792713258540826760) (lf 3408225) (lf 7969741127546529169444) (lf 792713258540826760)) (node (lf 1062946280693907596) (lf 92368640737296) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12249052438445024641036) (lf 95668786282536) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 128108474212521) (lf 1107975678689460260) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 100615985488019) (lf 878297595049787416) (lf 100615985488019) (lf 100615985488019)) (node (lf 64325255864357) (lf 7379454317788934766616) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 7822230230848925761582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952497) (lf 8781388844198808289288) (lf 17248952497) (lf 17248952497)))) (node (node (node (lf 10134610055) (lf 3211535) (lf 792723703900438542) (lf 10134610055)) (node (lf 417827) (lf 819750793317302307) (lf 417827) (lf 417827)) (node (lf 94905178124558540946620442) (lf 774704906270769180) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 1080981565829988428) (lf 6510321741) (lf 6510321741))) (node (node (lf 86321394720901) (lf 3359035) (lf 140748629475366) (lf 86321394720901)) (node (lf 128105521160359) (lf 15033172035) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023060679) (lf 95668115193886) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 10403086356) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004465157) (lf 3285391) (lf 1044931881714122790) (lf 29139004465157)) (node (lf 105015240155303) (lf 6715425569931664982032) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040681615) (lf 11274911784) (lf 16040681615) (lf 16040681615)) (node (lf 62129722466349) (lf 1071957876786708536) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301641) (lf 878297595318222876) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702591025317) (lf 8264925054926368129048) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 11677564974) (lf 122610110881991) (lf 122610110881991)) (node (lf 1675403390463279156) (lf 8560172030501967134728) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 1597575) (lf 1112522164304265398) (lf 91268860657676) (lf 1597575)) (node (lf 119309428007061) (lf 878297595452440606) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107957927) (lf 10201169944) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 109963242962996) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 79791760605869320014209030) (lf 3440925) (lf 108861583835156) (lf 79791760605869320014209030)) (node (lf 6641602578041397330052) (lf 98964502765620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 109961632350236) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 1080981566769725526) (lf 15101321375) (lf 15101321375))) (node (node (lf 9731956871) (lf 3457353) (lf 118760409858116) (lf 9731956871)) (node (lf 90068884478223274941366282) (lf 8855121781696298680336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 1080950779504328734) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 11141341222) (lf 7986864231) (lf 7986864231))) (node (node (lf 117110136348821) (lf 3383707) (lf 1062958375522631750) (lf 117110136348821)) (node (lf 11879702673) (lf 8855391997673941401616) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 8264952087519248678956) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192058031) (lf 78074452492296) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4630683653) (lf 115457101795695841518534718) (lf 1062946278478807052) (lf 4630683653)) (node (lf 10478020865789331144716) (lf 878297596123529256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076653869361651925158) (lf 10201579544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638600) (lf 109963377180726) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 7379382255801213173892) (lf 3162407) (lf 135249997512726) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 13423370312) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 8855446047466539712540) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 972862740790706184) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 149534722342920) (lf 3424599) (lf 140751984918616) (lf 149534722342920)) (node (lf 97318390292645) (lf 6715326490739862650896) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 10604232734) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 16509788278) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47830836371463) (lf 1080971122617221136) (lf 8560262136579375169606) (lf 47830836371463)) (node (lf 12148170899) (lf 8264843990133075312664) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 116559775957036) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194349) (lf 118756383326216) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 91268994875406) (lf 2617319431)) (node (lf 10551960982613777399830) (lf 900827139401121836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12416639129) (lf 7895963154052764991516) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 12214845494) (lf 1810643) (lf 1810643))) (node (node (lf 24740152582155) (lf 3457327) (lf 134151425392676) (lf 24740152582155)) (node (lf 57727112224777) (lf 14228414548) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026930679425286276) (lf 7895981169550786134046) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 1107970729880502284) (lf 1892547) (lf 1892547))) (node (node (lf 12013707411) (lf 3514795) (lf 828759099465728036) (lf 12013707411)) (node (lf 25841409253391) (lf 6715389541134645952528) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285601103884) (lf 819747496258879528) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1049465172316979368) (lf 891803996086911014) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118209782210711) (lf 10939990040) (lf 118209782210711) (lf 118209782210711)) (node (lf 93089501971846011145191444) (lf 92369177608216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 98967723868206) (lf 1761367) (lf 1761367)) (node (lf 7852679219) (lf 8560036922513145774088) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13355901063) (lf 3408145) (lf 882802293517877262) (lf 13355901063)) (node (lf 1466531) (lf 963877534318641198) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 8264925057125391384604) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 123153758814284) (lf 6241755165) (lf 6241755165))) (node (node (lf 6346382602072256233604) (lf 3506491) (lf 14496956504) (lf 6346382602072256233604)) (node (lf 128104984289445) (lf 16107462768) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486466154191170060422) (lf 8855247890182446678046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 828747553519894548) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840614172431630340) (lf 3482023) (lf 1153018272771211302) (lf 83418980840614172431630340)) (node (lf 131404458762415) (lf 8855247882485865283600) (lf 131404458762415) (lf 131404458762415)) (node (lf 1843401) (lf 8265105207707556298792) (lf 1843401) (lf 1843401)) (node (lf 13429720636300764741676) (lf 1071964473856475204) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 48929945329673) (lf 107212853313564) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098979476296319140) (lf 7896017195049270280216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415255) (lf 116559910174766) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662517) (lf 8560181037701221892104) (lf 16443662517) (lf 16443662517)))))) (node (node (node (node (node (lf 548871) (lf 2023543) (lf 9445705818034183798792) (lf 548871)) (node (lf 10330573028832560988180) (lf 1080971123422527516) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772698647) (lf 819738700165857304) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 963865986225324078) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 22541129293831) (lf 3178773) (lf 1107982274886811662) (lf 22541129293831)) (node (lf 88253503491431971867082756) (lf 13087653934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094009373) (lf 810733699934355484) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 963886876946251860) (lf 14832803997) (lf 14832803997))) (node (node (lf 774704907479523460) (lf 3195205) (lf 16510222454) (lf 774704907479523460)) (node (lf 128105521225897) (lf 1032259) (lf 128105521225897) (lf 128105521225897)) (node (lf 57730333745223) (lf 7896026205547059920926) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 1098963531162615828) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626131) (lf 3228021) (lf 8560262118987189125158) (lf 99516339626131)) (node (lf 8781442908838841073806) (lf 8264961079325340647440) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1974417) (lf 1008898683964227624) (lf 1974417) (lf 1974417)) (node (lf 16175177901) (lf 1044953871208480856) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1597587) (lf 17248985325) (lf 118756651761676) (lf 1597587)) (node (lf 7969822186296669536392) (lf 1008895937332641822) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802505339063) (lf 116558433779736) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691760790363645214744) (lf 116560312827956) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 110511187370119) (lf 3408159) (lf 140747421515796) (lf 110511187370119)) (node (lf 1368103) (lf 12214362166) (lf 1368103) (lf 1368103)) (node (lf 17248542897) (lf 1080949679992700956) (lf 17248542897) (lf 17248542897)) (node (lf 70925010329689) (lf 16107159664) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 10671480971) (lf 3440973) (lf 140750642741316) (lf 10671480971)) (node (lf 15772016811) (lf 6641530507245635469328) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 116558836432926) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 13154345028) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230218758660702340) (lf 3539327) (lf 1153052358302761070) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 8855446040869469945872) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632900) (lf 8264961094718503436332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 9445399573259522048008) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13221568645) (lf 2105569) (lf 8707836057283482812428) (lf 13221568645)) (node (lf 121506572181645) (lf 107213658619944) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515577) (lf 6715326497336932417564) (lf 1515577) (lf 1515577)) (node (lf 1008925627771322520) (lf 8265096208204882935862) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 1138699) (lf 3424553) (lf 1107982275423682582) (lf 1138699)) (node (lf 8486322021408760414342) (lf 123151745384515) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 10470015004) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 1153006725885853704) (lf 843843) (lf 843843))) (node (node (lf 97316511015049) (lf 3342681) (lf 135255768875116) (lf 97316511015049)) (node (lf 130303739125901) (lf 86871082516496) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175328511995280900106) (lf 94569274638376) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13282160193960349040680) (lf 747687706351681572) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 118207768879251) (lf 89619862372368) (lf 8781713147352444665944) (lf 118207768879251)) (node (lf 8929043885775664726162) (lf 6641539518842936737816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 963864886713696300) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175177961) (lf 140746616209416) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 118756785979406) (lf 2617434119)) (node (lf 999886538786652302) (lf 1080971124496269356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12416524441) (lf 6641602571436743295004) (lf 12416524441) (lf 12416524441)) (node (lf 1826971) (lf 131954818023496) (lf 1826971) (lf 1826971))) (node (node (lf 42334217707533) (lf 3473717) (lf 107763280150566) (lf 42334217707533)) (node (lf 101716168335525) (lf 14362894422) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027664485213765386246) (lf 6641611579735509680158) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990851) (lf 96767426281486) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 1153018272636993572) (lf 7748434236364146507923)) (node (lf 11142112669538808283150) (lf 774698309201002512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1958087) (lf 7822320299542938452008) (lf 1958087) (lf 1958087)) (node (lf 16040960235) (lf 1107976778201088038) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026202252887867526) (lf 107212585287704) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973740197) (lf 8264916047727113371672) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 100067235512366) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 972874285662797832) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1138821) (lf 13798732086116386390102) (lf 9003074032256896827400) (lf 1138821)) (node (lf 101715094462613) (lf 13087506460) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424633258023) (lf 8855337958876459368472) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 131953073193006) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 40133852274697) (lf 3277079) (lf 82473304375316) (lf 40133852274697)) (node (lf 99517413531813) (lf 900827139937992756) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 98966515908636) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 131955623329876) (lf 8523620447) (lf 8523620447))) (node (node (lf 25840603766799) (lf 3342661) (lf 118759604551736) (lf 25840603766799)) (node (lf 8560118009301034123428) (lf 6198790635077291409424) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933166948361) (lf 900806791993557022) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 882790749182656534) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339658901) (lf 3277175) (lf 972878686393663544) (lf 99516339658901)) (node (lf 97318524526761) (lf 7822320286348798918672) (lf 97318524526761) (lf 97318524526761)) (node (lf 102158438002440724053245970) (lf 7822203208151649861676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826572574827) (lf 1108013062084804712) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 1409359877) (lf 17181868268) (lf 135249326424076) (lf 1409359877)) (node (lf 237595) (lf 13087522846) (lf 237595) (lf 237595)) (node (lf 100617327796375) (lf 117657945423896) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 963869284760207412) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110511187370117) (lf 3522847) (lf 91269531746326) (lf 110511187370117)) (node (lf 88859811120682653817520134) (lf 107214598553654) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17181425848) (lf 8855392004271011168284) (lf 17181425848) (lf 17181425848)) (node (lf 12987084341976450695256) (lf 698140414741495816) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 11745222791) (lf 3375445) (lf 130855172161606) (lf 11745222791)) (node (lf 59926403915789) (lf 8264843985735028801552) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495625) (lf 117658348077086) (lf 13490495625) (lf 13490495625)) (node (lf 15638257831) (lf 14496784472) (lf 15638257831) (lf 15638257831))) (node (node (lf 17044108140563) (lf 878288798419763216) (lf 8560181070686570725444) (lf 17044108140563)) (node (lf 16174686353) (lf 9664708624) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726246480931749908) (lf 109962706092076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577380161132323242088) (lf 9445408580458776805384) (lf 13577380161132323242088) (lf 13577380161132323242088)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 792714907807285262) (lf 11074183301)) (node (lf 120956816408716) (lf 11275624488) (lf 120956816408716) (lf 120956816408716)) (node (lf 31339638497305) (lf 8264852999531353325596) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007709) (lf 117659958689846) (lf 1007709) (lf 1007709))) (node (node (lf 11476770955) (lf 3391789) (lf 91270471270436) (lf 11476770955)) (node (lf 22542605918217) (lf 1597516) (lf 22542605918217) (lf 22542605918217)) (node (lf 55530505150469) (lf 8855193846986918133790) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892581) (lf 96767426265100) (lf 1892581) (lf 1892581))) (node (node (lf 9731940489) (lf 3539291) (lf 140753998184566) (lf 9731940489)) (node (lf 130303739076749) (lf 7822176171160722800656) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 7895990182247599030312) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 972867689868099620) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 100615582834823) (lf 878287699444989976) (lf 9003074085033454960744) (lf 100615582834823)) (node (lf 64324987412517) (lf 86871619387416) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 131952938975276) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248952553) (lf 7969732104954111623176) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 134149948997646) (lf 10134560903)) (node (lf 303139) (lf 13087637548) (lf 303139) (lf 303139)) (node (lf 1007677) (lf 8264916049926136627228) (lf 1007677) (lf 1007677)) (node (lf 999920077649821850) (lf 14227767372) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 86321394720907) (lf 3178809) (lf 129753513033766) (lf 86321394720907)) (node (lf 97318121824393) (lf 1080987068958376032) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430052551) (lf 7895990176750040891422) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 1044920335231418382) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004497941) (lf 3309929) (lf 8707908128071660404772) (lf 29139004497941)) (node (lf 97318524510375) (lf 8855220860888101011472) (lf 97318524510375) (lf 97318524510375)) (node (lf 1958031) (lf 900812292907139112) (lf 1958031) (lf 1958031)) (node (lf 1941613) (lf 882806692436803640) (lf 1941613) (lf 1941613))) (node (node (lf 13745439023113) (lf 756694358065217564) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702322573477) (lf 6641611576436974796824) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748167) (lf 954858784151928878) (lf 119311441748167) (lf 119311441748167)) (node (lf 16309182643) (lf 8707691939896383438856) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1138823) (lf 135805928259798) (lf 7969660049559096819724) (lf 1138823)) (node (lf 119309428007063) (lf 756694358199435294) (lf 119309428007063) (lf 119309428007063)) (node (lf 93696104730989123407855654) (lf 963853888912982040) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 100067638165556) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 79791760533807327459983364) (lf 3522841) (lf 11812372500) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 12080144436) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564855) (lf 8264961085922410414108) (lf 1564855) (lf 1564855)) (node (lf 8523603999) (lf 123159664394326) (lf 8523603999) (lf 8523603999))) (node (node (lf 96216999387275) (lf 3293511) (lf 135252279214136) (lf 96216999387275)) (node (lf 8560118009301034107016) (lf 6715299469142098378768) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12101532535098123534344) (lf 954849988058906654) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7986815079) (lf 1107970730551590934) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136316053) (lf 3219847) (lf 972885283463430212) (lf 117110136316053)) (node (lf 11879702697) (lf 1080943082922934288) (lf 11879702697) (lf 11879702697)) (node (lf 14430134419) (lf 95669054717996) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 76974940848136) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 2483134469) (lf 70927023792239) (lf 8781397853597086302220) (lf 2483134469)) (node (lf 1269907) (lf 774711505823563816) (lf 1269907) (lf 1269907)) (node (lf 135802505322663) (lf 1008889887871205400) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493337) (lf 131953475846196) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 110512261177481) (lf 3260709) (lf 118757322850326) (lf 110512261177481)) (node (lf 127005338443943) (lf 1080973874818842696) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 8855401011470265925660) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 828747552714588168) (lf 15101321433) (lf 15101321433))) (node (node (lf 9346855575561) (lf 3539285) (lf 129756868477016) (lf 9346855575561)) (node (lf 11068532865973856059404) (lf 6346391609265000529936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638143177) (lf 1008893186406088734) (lf 15638143177) (lf 15638143177)) (node (lf 16577781959) (lf 16375832692) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447000599) (lf 878300893047848976) (lf 9445705851019532632132) (lf 47832447000599)) (node (lf 3557187603) (lf 702645109854011416) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530389) (lf 11543347244) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657395039200706664) (lf 101164197019656) (lf 1657395039200706664) (lf 1657395039200706664)))) (node (node (node (lf 1105927) (lf 3285391) (lf 8559964868217642598414) (lf 1105927)) (node (lf 52228882882575) (lf 783720896249823267) (lf 52228882882575) (lf 52228882882575)) (node (lf 101717107974313) (lf 6641584557038233780252) (lf 101717107974313) (lf 101717107974313)) (node (lf 680011) (lf 1008906380545622070) (lf 680011) (lf 680011))) (node (node (lf 13624500363) (lf 3522861) (lf 118758262374436) (lf 13624500363)) (node (lf 57727112241161) (lf 963886874261880867) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571875973) (lf 6641602572536254922782) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 972862741059141644) (lf 1876131) (lf 1876131))) (node (node (lf 1543675923) (lf 3440993) (lf 8560036937906308562980) (lf 1543675923)) (node (lf 1062944631225090188) (lf 756683910691487760) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124496039062568972) (lf 783718702595293224) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080992019110461640) (lf 1153011674963247140) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118208171532435) (lf 107212584878104) (lf 118208171532435) (lf 118208171532435)) (node (lf 64325255864341) (lf 7895963151853741735960) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 7896017207143898185774) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464107210014896) (lf 792724803009429512) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 11208351879) (lf 3244303) (lf 9076536752677232869390) (lf 11208351879)) (node (lf 1351843) (lf 819750800632234030) (lf 1351843) (lf 1351843)) (node (lf 1564851) (lf 783712102170083356) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 14362001484) (lf 6510321693) (lf 6510321693))) (node (node (lf 95117487743109) (lf 3391803) (lf 12349472824) (lf 95117487743109)) (node (lf 128104447402121) (lf 15033983072) (lf 128104447402121) (lf 128104447402121)) (node (lf 118210990497927) (lf 783713205037154334) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 738675560972320788) (lf 7315693605) (lf 7315693605))) (node (node (lf 46731190509573) (lf 3375473) (lf 1062946280223637542) (lf 46731190509573)) (node (lf 97318524477583) (lf 7379508356586416799760) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966907023) (lf 7896161319033439420456) (lf 14966907023) (lf 14966907023)) (node (lf 59930162339885) (lf 891820488761327684) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 48929945346057) (lf 810733699330375708) (lf 48929945346057) (lf 48929945346057)) (node (lf 134702591025301) (lf 8855220865286147522584) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 95665967956014) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724904574675183108148) (lf 8707745983091911983112) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1204363) (lf 135805122822326) (lf 11812306956) (lf 1204363)) (node (lf 119309428007049) (lf 900827138461597726) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107957911) (lf 83571340050456) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 1008905279020564532) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 79791760605869320014209028) (lf 3473693) (lf 118757188632596) (lf 79791760605869320014209028)) (node (lf 8412526040113757855906) (lf 107214464335924) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 900805695837372444) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 14362329174) (lf 1827031) (lf 1827031))) (node (node (lf 96217938927759) (lf 3293515) (lf 127556503011396) (lf 96217938927759)) (node (lf 11745468587) (lf 83572547584016) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 10603823134) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 1441947) (lf 7449927751) (lf 7449927751))) (node (node (lf 117110136283269) (lf 3408255) (lf 1062968271127281752) (lf 117110136283269)) (node (lf 16174686383) (lf 116557896908816) (lf 16174686383) (lf 16174686383)) (node (lf 64327403610181) (lf 98967589650476) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943791) (lf 792711608869699592) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630814725) (lf 2105473) (lf 1107982274752593932) (lf 4630814725)) (node (lf 10478164980977407000588) (lf 819747502097350696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9076653869361651925142) (lf 6198817663272125448220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8265118743802991411352) (lf 954863182198439990) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 7379454313395251101828) (lf 3211559) (lf 140747555733526) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 109959619084355) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 123155772080156) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1044920334828765192) (lf 843877) (lf 843877))) (node (node (lf 149534722326536) (lf 3490135) (lf 129757942218856) (lf 149534722326536)) (node (lf 97318390292621) (lf 7379409277394614468624) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 6641602578033813061672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 17180917787) (lf 1908841) (lf 1908841))) (node (node (lf 47832447049751) (lf 9663963152) (lf 8707836089169320017990) (lf 47832447049751)) (node (lf 16308936883) (lf 8855139800492854706200) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 954857687458938924) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175194345) (lf 127552476479496) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 11812323342) (lf 4764803079)) (node (lf 10551960982613777399822) (lf 107213927055404) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 101717107875993) (lf 8264898035527627112476) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810635) (lf 13422395464) (lf 1810635) (lf 1810635))) (node (node (lf 15944059559941) (lf 3506479) (lf 135250937036836) (lf 15944059559941)) (node (lf 57728185999369) (lf 14227767363) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 8264916051025648255006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 1107962482402443276) (lf 1892515) (lf 1892515))) (node (node (lf 14161191059) (lf 3539297) (lf 891809494249029668) (lf 14161191059)) (node (lf 61026049810447) (lf 7822194185559232315408) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663175) (lf 7896026211044618059816) (lf 1663175) (lf 1663175)) (node (lf 1080992019110232232) (lf 972868789379727398) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 118209782145159) (lf 10201096216) (lf 118209782145159) (lf 118209782145159)) (node (lf 93091568025198314593337380) (lf 756688308737998872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 810743598894448686) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896979) (lf 8707610875103090622472) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 13356032135) (lf 3440913) (lf 972874286065451022) (lf 13356032135)) (node (lf 1351717) (lf 1008901984982138926) (lf 1351717) (lf 1351717)) (node (lf 1466523) (lf 8855220867485170778140) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 16107044940) (lf 15101305045) (lf 15101305045))) (node (node (lf 702640716170477700) (lf 3522875) (lf 15570698344) (lf 702640716170477700)) (node (lf 101716168319113) (lf 16107044931) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 98966650126366) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 882790749048438804) (lf 15906709733) (lf 15906709733))) (node (node (lf 83418980840616371656237060) (lf 3506545) (lf 7969822193439333613606) (lf 83418980840616371656237060)) (node (lf 96218744414351) (lf 98965710602256) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974473) (lf 117659019165736) (lf 1974473) (lf 1974473)) (node (lf 13429734148748914294828) (lf 1098986071620747332) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 48932092846101) (lf 954848888547205148) (lf 48932092846101) (lf 48932092846101)) (node (lf 1098979476296319124) (lf 8264952076524132401176) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 118211661586583) (lf 954858786970566702) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 9445624753240890982408) (lf 16443547861) (lf 16443547861)))))))
set_option maxRecDepth 524288 in
private def p38364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c24d3c9a711ff11d448188fea54f1064952c9a111db264c47644e1897a1c3427086870b9e4742951c68723a14a861a98359064203fa135c4a104d54a7e06680fe930b265c4c2529d84f60c84014529b8e46017c274927b013949f602f927ca53310241575297893212aa94ac869109b213448884e8a527006c37552918e4e13a625b84e8a51f12dc03584eaa51b1bec14687f98ff222dc4c4c97513114a2e1dd8480a51309e439a86eaa50f47e4434528582c617cc2cc528380da419a459c8b32503265c435527fa3f225a293ec4b709d2026493dc911132a21a293cc31f070524ce4c98932a4ef12f42999275808e137a939c7ef0cdd1fae37587eb0cdd49c63948758a4d7002c45889951095134625a84d089cb12dc2725267932a2442911d0d121fe0b4487151ff84de0a22897c06f0179443613c87350dd6007416350e987d61202857c34109011f9e3f3866ea0d70f4c379803b051523be378850d0e9522f622888bd132a23ba833c31f01a604ca832c8031061041e0ad81a28207040c0078106a0c7127c8ff504d846212340d9825c92db1ffc3fd86ea8c9b08d4134455d863e0e441c445578aae19342ae48f38bda218445441ab906220cc3f287070dd506960d280110355031613b80450e1e0fd417f82a28187031400680c291e301bc061489580a2136a428c86b109f002c428884e90db034408048578d6220ec2ffd1e312a5114e1c884aa8737082c4ab808993262252043c70309b1021613c842905ea0b1a003c94510d9001602d805d00be016409a8089010a021c1cd800720ca42d487d90e900ae0ddc937912b04f217fc38987390e6a44c48978857058210a421a842f221a00143ea857f226620dc6b740059e56001400083b10656114c24088f1067a214486a88b311771bcc144485780ae49bc89582e505da435488686f310ad17fe02b926f225609e42ff82c505924434172843921aa44c4379871710af1d2c4b6885711e6114a003c05b00b2001c2b490508bff09e48314007800e01642b4856720d9001e04380850112017402c805724ce001c2ff88bb24de15a483448bb84f21cec1bb90690a460bc4826926a800f499c04380850112017402c88bb0bfe12fc02b873b246e15a400384fd03a6304245dd2670736021c042808900ba016445d85fea0c70bb421482c691770ddc39d8279097e015c00384fd1176413685782c691770acc71e400784f2148428c906720c622ec911800720b6154482682e520d6013c1a5870b054117262e386408b7316e42e4866ea4df09e439782f105890dfe069837f026549b61e18480a4d712fc291872d09f949a61dd843ca4c7496c4785239a3aa32a40738c72a1cf056c0f350af83a62f521cdc05b00ba016402b840521ce0e6c82890af21620ddc91b50e7880a021c044805d00be016402b80050002419487d90e906ee09e416482c10d9e1b64389872f05ca44ac86a86f30e9625ac42888b305120cac197926322590e6e02e8059073617fe2b4905c8737015c202923704f21cec16384bf026a017402f805924d2439c28c84fd0d3e17fc91c855f0ad20e6c771866f0d02162a934c40500ae09e439d82c7246e021c044805924ce0de41bb82f105ca41b483488bb20b5499e02f80592471499625e84e0a4c71f343c5498ba4be1d2a42dc85b131549862af85650bfe19ba92fd25b12d54976388805309b9496e4cb88b2a4b3177431352578736162a92ac15d090122ee38a86f1000a0004911874b01ce25c4144885f90be22ea06cc23901b1001e2d08006a4a70dd41b78480800f001c00086f10e2a1d2c91084d2a4a303940738c70928b25d44a25241852200a2433c8af0d62219c4af48a5a4822292927c78d071149364a986b0a4971c2c3c550e7a0c643e41bb90e6a4931ce4163524784f20b22922c16103c1490e0ad81e0849f1a0c1275241933a254a91fc19b031200a291ec185032a00a2126c687049948ee22384aca473417c2b490fa84d71a8c11a813104d548de13c873b0591488e38a9222a46b1bc437a87b6a46708cc1275231921622264ba888892e726344b949a9931a26a2917c997120d48b639d82c69273267449c522b9106255249fc999119d24f64ae893e90c3218449e522584664892914c3970959489e486895111714896344824ea447001c00086f109a21d2c910c907132e25aa90fc397242d48764bb87b2a4370c7c1c252198e561d5a3b0c6cf10311d7e3af86cf0ec1266e398881892ef266c4ce897692f702347da486390c625ea90bc4670955485623184aaa42709ec13e8480a4230c7c1aa489b85a2437a441c999113521964328882a41f0a3c1a848e39332238a906c4c1098619ba905c58d0bd948261f39204a40f0eec902c31f0901480e0b48206a403063c8e851ff846a072c13451fd8e1a137a8fdc8b123f3265445e51f781b604ea8fac10f20bd258642689610d9947ce41d91f1934623764be88dc91b3267446c51ef82b600a28f6c23504d547ae2c885d4a3d30b7c3db51e7933a22928f2c9a5115b257445651e3933a266a8f0c4610955477e2388336a3bb219445051db845e038c12191d98276475e44d899910f947568ea8db701ca2d928eac0e301da2e628e9c6e10da21a248e8824d106a063c402424d8466064412651d18466093235ac0b904551ace35a86490d65) (ReplayFast.packedGroup 6 0x212e4ca884a8fc7260c3f146cd92ce1b32490c9650d9919664a78658923f253432c48fd9292196247dc94b0cb1163e496858e8a8f24842a348f9923e151a23ac8fd08e923de47c8474919723ec23a485591ee11d218ec8cb0639002e42a800a90a7214c005484b9096002a42cc8590015217642e800a849708cc125531780ca4c6297bc21d25ed4b7e03e92dea61301ac98452c58a124c5a164c27905914a4613b92c485131bdc144528589864a12835c06b2521225616d906a8e6f12f444a44538932114a043c4bd010d0dfe03b837e849f08cc1274167846e059a194c27b06510b1613c82c4858709e4161424984660922128c23304a10a9613b82a4854709dc151429f84ee0a7a150c27705410b0613c82c089b712f426d44fd897e13f21e3c27d078d16662618598853b09dc14e4267846a099a136c23504d9099611a826489bb12f426e44d9897a136221cc07b0871180e39b8602810b01ec042499184f6264298fc077263d48de03f9236a4bb12f492e539788fa11e421e539580521b7416253938b221812478c2ef028e23c29c8c1c300514b5e28692d6a71f0bcc91642af8e3609c492482aea71b01c413c82ef06ee0b129c5c305028e02ea9c4c7a70e894ba628692e8a70f051c97f5385819204529c1c03d25d14e060d0801f01f94dfe3849326a40f127490348a1914211d44ae88fca6fb0f240d348c592022312995c2d526554dee20e8480a6f31cc440b4443808e14cc221484d8e32213296bc03d11de4884974527f85aa4b5a924d27f0e9510e613c843924914dde4278912a6eb19a4307537386b60452215c27908561ce416142c784f20b1c162841d24a54c4613c9310a6e3169c9b7c9551263266449852e9896a1bc4974536d85da48b24b8c05d0e9625c49af535b896e4d6a9b5d2f1102d16ee2e585baa6d309c41b282ac89a712d426953678dde1d2a9b2c271055d4cae138871b265526463b58990a52b1c6494a5363826e0262956c07b04f210e495653618e3213a2916c27924594d7e01781fd01354d760948028a6b71784275522d885248b29acc0d10cdd4d5e37792c6a6231ce49885355868e12024b8c97110e14d4e483809aa68f08649a3452780fa149a2dbc5b70cdd15de2bb866e8c0712fc03e860309f94d46184934c8013002408a48578d1e215a9a7c61f184d4d363e0875aa6971be42d287f690e72654439534984364d1e02180c0a60b1c0c2e2930491eb267447a8474a68b055c0f985a1007a05f29a1c1fd0b46189a9a0c7e5102d4cfe48a9318a6774cec04b533d8dfe1d9c3dc878aa67721c4480891909cf12dc2735339880e4c224a1c21b008602f2488c911132a250c313533784f248b299ac20d0181176e2e386468baf175c32e85da928f216c3fb489182ae16840e08627112224044a344df897a137a48ac11510ee2452125c68704954cce38093318e561d62997c6690cca181294cc72f05ee14d494c532d807a16840ab84d303822414445c99511154cae20382aea65319a43025327897a013426e532587ee171c402532387d21202981c05f2606026a04fc271013d4c863f6881884d309a495a52dd82ae0702293c72d097e149c96e531f86ee49ba98ec6dd0dbe00a298dc41f09014c6638f84e893230dc41a080d30651203e2ef89171322203a98bc05f26014c563f48480a6271f243ac4437886210dc24049978a3a1d6a4b1c99712c61b32857d0af0f1526464a88990921b09e4163485b90b6243294cc7030eb91c964838096813f1c9494c409d8ece1e2a000c09d0002027a988c42b058d439e10790e6a60b12f4982530f9106229a940c3270901241e9408906a61b00cc93a530580a24c12985c72f05e21f443ac530984e21c9c15740858e5e0212983c9550d594c1629884dea60721c4480891925214c0625b87230bbe13aa97fc21f060a030a97ec96f0e954b5e20383d7117a4b5a97dc00d003a1c342e184de867f0cfc24052f9a45e244a97bc00d00324bd62e383f7034d4bce398899b25e31b843d145f78dda1d2a2f9c5f70be619ba977c74b24ce25a293ac4b50df2167c269460d897e147c93a460b8c16198c30652ed8c5a4bae2c88608a5d3168426952778e1a170c93b51fd897a47f2973d2c700be25bc972c09b10df25444374443842a01bc0604441888211dc22152e38082050440f52e18e021d72835c26f20d54b5e13892d69183230443bc98d10ed4b7e37386db25bb17ec27e52db802200340f052d9801a078a96bc71b00ce0aba447c975111d4b5611888230d1e125441c91e504b94b4e34f84ef0c0948b603f922ca5a3010405d8017020107a60f4909903fa443a0f4c1fb0402427a0f2c1e900320792966d2cd259e436416c9110a59f0b7416f90d2a59b3efc7db82db1f614b2e13b804b05394b260ad81a091a725f446948d79206235a963c7190e954b1638882a48b7716ec33752c38ece1e8a093c1270051109e213842109010b2624f84a105914b0624e843aa57f056c0f152bd8d9e4aee36887a2a3e70dac41191f2a563039c6524971920225c2467d2b1119d21364268968851309bc01b832f05114ae60ad81a6a56f06741ff52b5819a04ca959c69f0cdd207e06681009037206c36d881ea56326644cf52a383124a8a957c279255b1ce4164455d89321572134c6a304d14aae23c92a98742)) (q (ReplayFast.packedGroup 6 0x11f41a954c588f20d4aa61c6530ab153060ce91d0a97f0ff492e85d0a97b269c41e54bb873a52e624c84b0a96f12641c445b58b6a19baa5ac68323a152ce4068838a9630ed447a54a78d32529aa57c91f0aa552b6241867901da52ae0bc8244a953119c1d584b2a94f18a435e54a59252227a49ec93d1349528e387829ea94303e491948939106224aa4fc49708aa12aaa4ec04f0539526e0d68807087d52661598382a92f1c1414f5495853e0a74367800d0589524e24b845d095d5246073810f291f097ca46c13b291722044555489893a4dec1c6548780ba1424393809b24f613aaa42c04505414d5e2949356932f1c0c4cb53cfa86a0f54228421182b6084402493cea90701240d48233048e19ba8f7c07523dd520639382aca8ff4a2c402438182ba0f1a002c0770701000604d8005000151f63df875aa8f700cc1009353a6a649d2a3cc7050eb14ba6017935f120e4ba29cdc5a52735238647a88e107c151de437896f28eb1c6c3a548ef8e3623baa39c0490352484c94654718dc22012a37c8f5119a0cdaa36c02f0a1e4fd2a35c04b054151a62538480a88f1c44a23543d809e50f29bec6fd26f9519e35091eca8cb003415154638fd20f1a9f7c71100a64fba903c2c5240e2432a30c07b08522432a2fc04f0e1e0fe4151545d927617a2a2dc04d09b5516601781fb12cd515e388805324c9515624b9214a8a70f1c36982a2a8a30ca4240544f8066026aa26c6e10da22012a15c37728554d8e016805926c5512e2fd851b1319512617c83f50545511e02984dea88b157c2fac5f50bde19ba9e9d3d305154bf643792fca7970d949e554438b8a1cda2b6c5bd0b66158c2b6866ea8831c0c2969326a87f014c17551fd80a247f29f8c559123f24a448f42eb85d64fc2a0dc703283515de2b98576a87b0c04382943b87e60a8aa1ac3d5286950e63808756a86f1bf426852878e4200b409b9286a86b1bec14554338fa614b43ad54318fa61d7aa17c72d0eb550b61dd843ea857052c1d8526389fe1d7a228d26308a14f4e9e9817ca853056c32654278e420ab2a12d39f10d1508e03f82c6a50f0d9404c92870559508629b875ea83f03241b28114a83b0b1c36782a305420f9c19e92530902108c160541b8a3a1372a0cc73b0589505e19e8480a82b00b409b941380b24c5c93d8096a82301c4060540f842a44baa06c03d07a60a2aa05c5dd09d95026033840726c9501e38782a2a7af4f5c4b554058776127421f54038cb61822a00c6cf054147ae0cb91eaa7ff071c0b353fd80de084c06053fb8606011403893f0a7f31c1415052b38b224aca9fbc03f0dfa4fd41e9890f10be0a2a9fac5a109a54fce9cf88b0a44f1bf48ff922709a54fc6397870527df243416282a3240e0a829f6c71105454fae255847906a94fa63e9875aa7cf1c4415053e586920a829f1c1f327c324b42f08910a6ef055c064803526ed4f7e037821301754dde25b937712594f76022829c93172254379898a932b00f425a8157132a4d129edc07105de02ea9ecc69f0c094f5e92d828aa7ab1a8c32653d3911222da9e8c0470a6a02fa9e7c5c7034d4f36379874aa73b1c6c9ce537d807e134c145859b26f94f2e38d82d705594f2642a93c791d610629e2c05d05ae4d7a9e1cba517524d6e3098b9e87030e042e0c735248d16de2e085b6925b01a49ad48118fb649d4408892d12154f0622e84aaa77f12049dec34727771dac9d653b9892e12b29dbc6af11f625529dac3bb07f54ece39c82c4a763186c5d252f9a5f24c5a9d7c5cf24c94eb60678328a44348843a253ab893612c29d4cc390c363a6a3dcc7290dfe1ee43ac53a78f8249c29d2c6ff0eb120b6340882ca747107c0f3532b80ce4caa9d0c3f70ba14e7e933906aa5df1c6427486f125dd4e76378874aa7371be4269485390a604529ccc04727171c0c26e515d893e09925d1c3bd02cd2e2617b8071017d26765c481bf174521de4ce915c90a721dc429538385de01c44cc51fd8b9e47f271ece63037e38f29b5c7d10ebd4d5e0398982a6a33d3433753398d46099a996d32d0de200f44b5922f09a54cb63788748a6331ccc27e50afa15e41aa97ac70909b94b9e0ad8992a51b03bc01451db8d3a47b2857c919118a0ab24ced16305aa45424ccc3790e6a0b124cac8890015264e0f181e7093e263e35191ec931b1cec27e49838e5a13f24bec707215d25d60f9932c912307cc44842c785da0b1a4b3c50b25cd2596137928c92bb121c8ed495b8e624daa4a8c06d2715253e10e92f4929b141c9ab494b8e524d424a4c06b267122ee13788ba848308bc12042598462096212fc23104bd0a36137828c850f09bc143428b84de0a2a121c22f048509161178244847b08bc11e423f845e08fa130c23104c10976118825c84b708c412d42b184e20ac2155c271055513ae25b84ea855b09c4156483d904620f241cc823107113b625b84ec9077208c41d49038a1a4e0a457c903115d228e48188a2912f240c44b488592062212495c95d12b524064ae892a90bb240442e4879920221e2438c90110e123e64a888f890b3254442c491792a2245a494c97d125124764be891c919325f4464488192fa2202472c99311c9231e4c988c691f7266447d485593322152492c999124923f64ce88fc91d32674474492d92ea263a18ec98d0639) (q (ReplayFast.packedGroup 6 0x3d34773c2cb0a763b9c78f4efb859601b403880731df63d361658f1f1dee3d2c78c4efb8cce19b477d4c2198423c7a77dc7b90af530861658f4b184208dc11a8f0b00de078c0f0842d08523c6477b87c91df53d2e0228f5a9df71d7c333866b0a5214f43024ef98f921bfc3c54ee78f921d7a767c7c90dfe50ba610cee70596030c7678043008e14e429286670cd606b430386610ba63cac6108f2e9def3c741688f309d9f3b3c773c1531e3d308677a8c211e493b3eb0681ad0596199c330866b018602ec27f85390a76149402b806d00e2181c9d085d31df23bdc3858f5b05420d3c7678f7b1e063e146108f869d9f09c438d8ee71d9e3db47b593771df53bde33586610ba6199c0d686071dee3d2c7a68c211e9e0b447c34f4d9f0a0b447a64f4b9e960b447bd4ef79e060b4477b4f5b8696555277cc66b0cc2174c33381ad0c0e3d7c7ae8f5b1df230862f085a103e630829afc90726bd51263879448a7a71bec1ed93d2ac531c143e982fd0eb5589e4598894ac4b1c34af844e98a0a13a2b11c04901f958863e983072841587e2e18804ac3b1cb43ac561b859e0262b0cc4290581585e34b825eac2b3c7416b8f30ac2714442898f78a83301fca0c5611a3aa2ccab07c54f11f9582e37f875aa90f07dc2f094869f071f1c3ac4f779eee582c281850d1f053dde7bb8f7b0a0e3de2b05d60b1f09583638480470a5e1372aefd5df1e49582e2808f86ac1308dc11c84bd008e00a2b03c3510f1558163978758ac073df47828f75273657447c84f059ea63dd4a1e8f04abff1cbcaff49118b422442b00d39b261a3c02affc2f50eb157f611c82350b0204caafdc7c72bf31bfc3c586d90ead56e602795b889d7177427555f785961d62afac0ed16b157ce384809cabe314ac2e184d8abdf18b427e44eb80be13aaaf6c2370466013c0d152898ece4a22af5c4bd097e14fa9d0c2370466198433581a327420682af4c52b09b9579602f82d92bc9579e16995e58402026a98ec23704724c72af1c42d0c091d1e3d38746abbb577414455e180b607bc04a55df9e56140c79855dd917221bc00055db8cc220d2aecd5d900a6011c75955d99d7201147a555998d22566296ec5dd080a016c0f792dcabaf1cbc16255d58bf210faae9c5810ead4c060da825a881f0c6c411833728de23348f188d9107a103c1b450658d0a4192488c5df12224c029f7c73b00fe4fbaae8c3f5053d573e0768242ab9b187c5c855cb898612fc30355c984f609e41c155c78d0e035433755c58cee5322ae1d22500925622ae0c1d703b600a2adfc68f104608bc33b88faab7b182c30785910c8d56ee2c8862b0ba556e61fc9586ab6f1e143c086eaab6b1ff440086eaab67023409f55b1893e1a840ee864cab5f1b6c3678804ab5b19dcac855ab893e072c13255a98d42073413355a78d42073432655a58cee5644ad1d22b0d5d568633b95912b3f48ac358559d914a1aca4afc6b302762216442895eab37024409f559984be0cee45286ae866b0cec2368334ab2f478c8f384952ac6097c3c69595821215ea9bac69f26ea15eaac9c5910d3e13bc31592d30c0e4b5640381ad25a9564624380e3048502763de809cab1f1b6c36e86df100a4a8c014558d8b1a185c2d5558b8d1220caac4c68923a145667e9916f05ae4562ac3c70f0549117e34492008573117c15c830c87171a7c27d857a870f0e2c23c8386ab0b064412555838ede20caac0c2b308814e5e9cb8384aaff0744114557d8d064802abdc0db2a3d55e649488aaaa9f1a04aa755778e720b0aabac59702cd55ce24c83b0aae30ecc240521f8932487aab7c847292555b646c88ccaad7118c257556980ee0b02ab3c31b05520da2ab2c7932ac7125434b883aaac323941ef555f88ba556aaaec54b01b1556e24c9559873a12aaaabc18f0491555638582a0aa471264a915553908e20c441995518e0e51c6a38878aaa9f211c419554d8bea15eaaa5c15d034d4bc636d92f0aa930ad415e8468aa8f10a403d9242aa8b1fb41c05543a54a20f2aa0c3b5134d493e084924eaa7f23d44668332aa7b237c1b5553b80f60b02a8fc483076a112414083dd2a3e0ceaa9cc70b053d237e45688dea94f19fca5355378ab2194c355553585020ccc23983deaa672114a98c3ad096554be14f952d8e1e1c2c41a552b872e12c2a94c499073e12c2a93c33b2a4b547c1f25523873a4852a90c31b066d547e47288d0aa3b05a42d4551b8f1a20ea08cc54b0231546615e92c0a783125c9e045ed927a17b2a69d21d0f66194ca698978aa2f116c255551381ee544aa8ac7931075544e07880288233046406c551187460a3c186550f87760ffaa86c16907c9542e38484deaa13201c0d68440aa0f0ae421d55058d0220c2a81c8ed1151540639a82c2a9ff478c41d54fd859e45d2a7dc8a3126d53e634194a0a9ef0d54a7ac35129e71c2c15154f188ce029411454efa44a1a241a68832a9db0a3ca7494eb904e0d4aa74c28f07f9539e1c894b8a9cb164430354e381f2489220bc2a9082d538634c86310d79537e0cb83fea9bb01dc01454db8f264872a6cc69b0d79535e3c38832a9ab048c2ae521da43a20eaa69c9250ab1232e1da82a91196534646e8368a97b208c40683b52979533e24a883923ca097aa66c7e71009532e4068e9aa99305bc12054c78802) (ReplayFast.packedGroup 6 0x3b3e3578ec98bfe20e2762c61324153b0e24e94989d83072c24f843a9d7f0e141c480cd29b93af603b92ae9d7703941214eb980e20bbc05f4eb7808a0bec7ad4eb580960d3c15242c985921932759c0310de6259a0bec5a307b605f2757c15d28c53ab6917925b26f93aae02893ae9d531bb49c44d238a524e62610c03f0dfa134a574c1b5036e34322fcc5f910352b5e76581371dc5298e1ed828a944b1c24af84a01880e0aba4cac3072661251e233830c912308dc11c8a45148200a23f9c06b0fe5221e01f86fd23fd212e00e9292902314b497a480f8f7607ec97288b88fe71c9c85747bb8dfa5032392c725162a05c4593472582f205cc58546679162222c0e044398ece1eec3d142558a324bd20f1c51924b9001e0038f1e837313fc92e400980963082003cf33059619b433386610cd63c2c00386ff0f9200240f18255037210e439287f30eb21cb430288271eae221c7b3884b1eb91fce785800903c610e4392866704aa06e433686610cd61fcc389872d0c0a20447ab880f110f0b3c9a88f551097177c41b8e9e901f3d947b38f5d0fb620dc40792c49023078c21c889109523aca3f9c7c90dfe57da392cf5f059e3d3a21cc2cb0dfe0d2c3e484390e2f1b643c544398dfe4c4a12ac7c90dfe0b2c99841b985961ee40f180090dfe3c2c1658f631ea63e247c982cf05a63d6c1a581b91eea3c14015829f1efa57441e4850f1f22221cb0141e385961bfc3e4960480131f2437f82cb2c0a22440048eaf1d6a3c2c75e87c90dfe0b2c333847b08fe19ac9988609088a3b1420985e31c9d002644882cb0012078c759822d809e3d6a0f1cf0b0f921bfc16582370cce19ac11a9331041e08b49d0800d03c6587430240098f920024116c2cb0a5a1d7a0dcc0531eb500264488ead1e163af43e486610cd6174c75c85a10012224475e86ff0596199c33593311d8a1d643dc872d1d823aec30288270bbe3b1c41b8e86801300244488f0b1d7a3ab42d0803d0f921bfc1658ec30df249d4485898926623b143ed87f2801322447858ebd059613fc2808ecf1d75001e7998f0b11220b2c11b82351d6e002413f870b1eb60d2c02795d1001a00ac14f83c9000e5854aec8ebf1d7a3ab476186f10a1a4fd42d0890b111225144c4934526963abc3ed8ec5085a07840f581ed24b1001e79980090e160b2c1a5829f07923adcae88f0b1eb6014c02785d700560034025827f1122199c33584391da64c44304884b045a001c7778eed1dc23bc4775961303724c32116cf131e1e3bcc7888f171e2a1bc4a3685a10fb6251a003c059000e3e1c7bc8ed71e023e2cb09813703de1c94b004007800e178c7c78f811e121bc4a3681b9a4624d12003c22d046608d4003827304ea298c5008a2515d2121c12a88232a7d001e0dc8f09000e3b720dcc0590bae08d44ca8f031e0e3bfc76496130e2e4c342cf8811096a03244878d23037221724cac0071db23b6c76a9613261a221e3ed8f48800f07dc02c8137019226547bd8f7f2c264d0c00380969097199c33586090056576475e8ead1d523abc7558ec5096a4d142d08157019201842f1888715ae212a004c0091e6d3b4e03b8ee890e701dc7a5400991223d847698009001a01dc7728873026a04dc7738ed890e70b2c7858eb711223d8421c8f0d1da63e1c004807f1f0a17842848f51006207dc02d933a80130b2c7858eb711223d8421c8f0d1da63d440188f8703ee016c333866b26223e3c3048efd001221a404b84ff0a1226347c240098bc607dc02d82cb24ce21cc44592c51f0a506499b835b06ee1014772800903813bf64488f611da608cc09a8f4b1dca04dc76c834d020510e611b86670cd608d403d8439085248b430281ea9dd3052c7a54ed385ba3c6275bc8911da63adc7b696089d6f3adc7bb8ebe9da722447a68f0b05963d6c1a5804f00960034015805313321f34a158eb111223d341658ee91e8a01647698f871ee63b647bd850f0402032409b8097282621a47c2887326e65062769c0592c260b7c77e8ed31ede3dc40fe8903026e1c927a6cf4d1d7e3ad416a8eb69e8b3dd416f8f8c9dd33bbc16f8ee89d673d147598eb5059a3ada773c23304723b9a7a9cf63059e3d4a7abcf57059e3da27b0cf61263a3afa7a4c85b26953b9677782dd1dc93c3678982dd1e193cde4488eb09e17224475887cd059608dc330866b046a3d243858f5b0696013c0068053053e3e0cae8845508c617647928f371dea07842d28f0b03de309a7c1c2cb28423d6679082df1e613d367c1942e9e930b2cb0596210a6e3d347a2cf4905b20b4c7a24f499eb20b3c7a4560b9e320b7479856099ee60b747a44f6d85be3db27b0d6091ec20b3c7a8560985ae0b747a2542f9ee60b5c7ac531d9d6a0b447594f8385be0b4c7b04f7785b60b7c7594f6d9d7e0b647a84f6b83a608927a6c7c90e5e582a7a5c239046a0ddc0994efb841a02ea773c34d01f93086385834f0541224677388909223244416d82d51e8924467a482d11eb1224644882cb1e423cc416d8f191e963c7a448c2cb0cce19ac61081ed0432087c1098efb1e9a09e498896090c123dac448898d1eee3c2c7958f2f1dea3c9479d80691221224613c96090426087c10c8237047213fc057931d0052243425f84051e163cac77a80691e4a3cbc2f088909ed71bfc3978f829e9b)))) (q (q (ReplayFast.packedGroup 6 0x3e6e7cd9499081641c2b4ad6951ca95a5e036969101755a5609a90551a6a43941548bf5011a06cc7db90b300de4914b1c569380da02fcb48c00f02655a3e29d875ead0712bc41f96832d1b59fc6f15683826a5a0c5fa8cf1011a11340d990b31f6e5a2e96d806f01755a0eb41848b21ca11346198bcb2ca630dab44c5990cdd5a1e20990e4ad0b0b3c8695683855259fab40c695092a3bbc0df95c6acff394c6848e572cfb1244b29567ba82e59e6b3c82d905a6433ab3ccfb3059a3ec2b3bd67705aa0b4c7df5677a1da0b7c7d956759aa2360c6b08ccd1b0e122cb295673a26e44e43d39134a0af1b4c3ac5055889a30d27cdcf9b20aa0b7c82b563980de58e405d56718776072cb368ec0ac2b1a8c326961523d959be16d90ceacdb10fc39c82c500ee0992b35d3db2c730a5cb1c566990e63b8a828c07700f64142b33c04106a1599624b84ae86db043c9a8879306da22aab31cf2120c21204b30c07520cd479618f8383243604243c691e52c2d597e24d84aaacbb0e241c187352cb701c44865659893612bab2bc3a10965595600b80fe8b8301c42e056538f264d448f2d1e52ac5541e0ec9506aca31a4c7b9564fa5b64f7ab26c0fb06a1592e0d98418ac9306b432656479cca188c74552918d0e4a42b22c6972099590e2159501246e0b04ab4964180f64dd2b1fd577246e0b0403d860aac7b02346c2563b836642c2b1cc04307f558de23e8400ac6b234c455553d8f2654f2723c3f506a516764118e471c86342433c859d0a9a1a5c32c56339c164d4469a5631900e3bf27c7c12723d91dfe40381ad1f1d1dee98793508d831dfc360877aabc35784745562f8d3e2632b16c66d0ed958ae0cb8402ac3b2264776520ba4160feab0ac1c3024d4e8e19393a2ac2715bc8f6440da3ce043c206865504bd582e3ba8e7cac1348340d5560381c6407a14ac29507f5580614a8402abef3bb474555f19b923bb47444dfb9bf60aa472355e786320d9aaf2c357104e100aaf0c67b0485577665f8ebb1cf557666a8810f1999574610b864c82ff0c94240417b83a213dc305400382fe000c0bd55cf9dfa571e8f2825ca9373bf4a4d825caa8f09fc201524faac6493cb0b551586461202206c23123ce236420688f4a6a31a5c9a8539183924e42a6ec06d017d0db646e836ca7eb4fd4704412d90ca2352093c12d024d536e248825ea6bb04bc9ae54cf846e0ef490254c98c6608a2092c12b0249530614b8193080552ce83d956922e149fe087849124fd5266830956921c9524615490e4a917234c44f548198fa3aec6f9544b852e4a7aa1bd2b5001a207aa19c07b058950be30b8e8aa857061c0cc8028a847100c78b85d6a83b11f49198f01002e0334486838ca81b1d9c1a953f5821e34ca9f3c319090130ae61581bf17954f9623e83fc824b049401453cb9816392c0da8d08a78b0ff41ff8aef809e0a82576caed15de1baa9d7c19d0d0e09441a78402a74715243b6440d86ce103412c53a1801210029c4c38527120e229cdc32507194e6602593f8a62301dc988538980ee24329bed23323a2012440f50698552438a82ec28f06213e7682d906905ba0b447ce92ef20b94dce1df8480a6a3043c12f534b837e0962736ccad1d7639b29a2ce0b021e34d29a1c48124260c8c375533f9ae63aec62f533b9b0a4c760468c34a6270f9ca0b530d809a4992980cfb521c64bbe03882c0a4130c7c78f920906a14ba6239836881a7034c19452e5852e0d62962c35325270f9c2405291833a094277fc6871dfd4a1e2c985d0a4ff1a5412f527591063aea92cc36b021247b2918c49f090148b602593e4a44f06fc34a825ca41711f41ab51db866e156448088d4a15f1e643cd86ea9f270c7c1a94f9181ce56ca7c7c4ef0c153e3624894909f17124ca6d4f8985ce507242bc82310ad3b7624c8edc82fb00ec0be4f878466571a7c2c05d2bcd3e0e28495e49f0300dcaee4f7f8a1a4ba27bec73b28453dee032933e9ef3018c9434f778a064bba7bac70d09b13dce24995149d8b126c76d4ea98d1a3b12531c7151d5113a637d8a628573017c27440a5814a0ae27b8c69526013dbe01795e09edb1a5ca674f69890a5322000c02d000123be16a88ee9ecf144c9e24f658e0650ca7b1c05d27953d7e01f92269ebb00f49fa482582c24e8a2c7c4bb0b1d1f8e41287e2863b09cc18e45478972151a47cc4b911f13d5e0f8927e9eab121c7824efd8d2e3bf2777c48f1ddd3d4e01f943688731cc421c4f5180d652024cbc72d132d3d3e287930c9e9b00f49cd4f4b841e551a7a4c68729813d1603e944a9e6f126c8ed426d8d4609b275ac70b1d693abe1f88eae9d571c347554f1780a64f9a78ac68910613c4e29a9398931b01fc4c64f1180a64a42786c49523ce478c7864f0f8936569a786c6971dfa097440381ad0c113c2615b921a9e0f19d43584f058cfa573a781d25d26fe0d42780d2332b86040277fd1d12466033491f4efd892a20e2779c19710060ffa778c2b325813bbe34994b29ddb19ecac84eeb8d2e479c8f1825d081620e275dc67d1d7509b6250813104d93ba634686770d5d3b9e0ee915c91e723cc12e4ee584be522c09e4ee18d2a06d412e4edd873e12b276dc3a509613b66348882310821ac442b89530f1a479c2ae810904bd3b5e42284b09dab1a8c090c12123d9) (q (ReplayFast.packedGroup 6 0x2062b41d1dd13492146428809aacf7043c09d440d881a2262b3bd48b066159b61b68dcaacd70b6c8ba4fdd8922124c69b4fd99982038c6e64fc99fb23f2416d8fdcaccf337c0718c4eacc704d4b2ac36d020558e644f961391a60cd2af3c8990926479c9a855e5acee3edc87282d7222157861fb9588ab2b2494440855902761504aca55cf91065782479c58d0d2a23caad3c31f071e0d4aa69c4930f26534aa7ed1d7027d224e449820aa1e319ec8785417a56a003494f531da9660104b2a51158d1256241fb8834a21b4cdc2bd4dfb9bf6458ca7e8fe89bf737ec16b82dd22a144163449225069a20d2878c171048143be16890e4a12b01b40388382a0ab1e8448683829f97073ca8c4f9b88fa0fbc1a94bf587f20d3c128436d86da0e8423084ab08c20e8423b847929da12ca2cec8450f0e5314256436d9b0a16741b68499063e0e442d287830f121dbca73884508aa001c9028e47077e2fd4938910d24452fd62ce836d09320c7c1c8920908c604d41c2855d00ee52cc98e8fb48b4b4b141a9866107ea20d21b6cd850b3a11542d284a3074e12a483e836d2ad20b04b02807b04ca2fd41a593451f392fd62ce85a508aa0db4ab484a92a0248dcad3436d8b3a169425483a709461154231968f1c1639541548bf51d4a3a841b691151a6a1a84b094bf59e3a4194af390f117ea0d041a68481203a3e6c1f4909520aa1e4c73e80e519812fd6832882f21de0fdc3d4909520aa30ca2d2c59d08aa118c2d293550b3a3f2c78f85a508aa118c4bd8bf5220a209c72380432c6e3b029aad569058201ec13296b297eb16742d2845508c625ec882829700820d624bdcfb512f602345fa51058b3a04d49ef93d52d453f2e2d284b09da71a2478a958b07ee0fac9aa82509c8f0f9c1a24dfb9f960b447eb45a58b3a115423c849b094a419483e8e470f0e442476985a52a0255a4b02910320be43fc3d593f48b4b438c2d28dfa9da74994a2b804d06a1169619583c921f216948689223007e1d7c3ac872d09fe5a9a2d2c3f507e644142d290969c8f391c417459d88a61672760c2972ccd16766c2859d026a3b041d38ed3046a126cae795e52c720eeca0b84812cf6439419e96851f6d58e681b8e0b1f6e023461b8c0b18660aa43c9908321c957969ea963900de11f4a5980bb052e010caf255cfacb23b4a843ce8b02e232fa82accbd02e23a2281bd0551ca93e6e61b8c0b186630645de87930552039481b4ed39d820e9c2ce8135210e20fc2538f9b0776598cb3595cf259a0cf41a484811da62b5c7585663877604d421e96b52c7259b479096631f6e0cfc09b9020acdb59e4b4d96769f375a0c15382c32a0255dcab482c125de1cbc03d8f9aa10f421c25755e784661a2478a958b0f060d344be83f104a1421e2ce83a708ee125cb4a92372a0255a49779087259a0d2cad3d08110653b06b2f8ec09f571cd43d14ec18956167424b969525de3eaa2cec1350b3a126c25583a71b0a569c72a83bb282e3b02ad3d5a71c160aa47509115880a206c7528e970f2620348799501229141f64008789105d16762ce83a720fa445441f84a72d1a579c69a5669aa2a1e8aaf3cea5077620fc09a849520d20a9c705810f26a259a4455848111ba579aae7d66d2615445683e94931ca9421e3979086a0fb41f469a5083aa02445283ecd851d4a16741d3836c8b3b167469a4f9f908a12ca2cecf9f0b3a527c259883f2d1941a634b8495077610f4b5a8807035a573a2cec231026a21143c39065095a562c41784790912125c1a983551bc6395c14b83f928ae043c9a8929f209e22bc841859d20f93e7e6c2840520d20a9c161956925de1cbc7cf810f1c155b0e42287870fad415e395905710310db62468ea11c160aa41b656c1997a1e4c63e56bf81ca08fab5ec66501e60362b58d6b111515aee0939338a0d336148348e0aad730aa470556b78b1a23caae3c4950d2e571cab151e5892a4792b5ac3bb08755ace72a8c35268a34d40d99052ad6302241044fa783e63e9a1a2c34509015a8eb51845508c2118cb1dd6b12c765adc036905f2bb2043c8348d08ad6301bc03a96b2ad4711542308463026a5ad4b5196b106a20d6483396b92c77378c5fa963b19e15ae6b52905f0f72488caec56b1826a4ad4a5996b11aa2378c5fa8cf1011a06cc7d456a388c6118422a96b5026a0a5c05d96a32d6f25ec5ec8d612c763332b5ac13525b6078405d801f02665aceb5196b192f6576482f497ba0d225ec60556af81fe0d42b56c64d00ea47b20ccc19901f60922b55c0bb29665aa60218248ad4f438c86890f921f641ac37e891324b60a32b52d0e320be0d9488156a39aa225ec5fa569d846a09a413254b3808202ea840c65b0cbe15ea7d5c2a7058655dc16095690e5e01ec8408d511bc62fd4678808d089a06cc7d55081a1023e7c0878d092d3a2f2a843d66d0eb142066b095d920a652cc20590869f3f3e7ca5982df21015a8603781e0ad3f419c95a8354ad3b02342268fe0ad370a649985699808202f24a8c06d0266003c4a8568f89523d0425483a721ea4c4c87082d1059e4514b478fc6acdb0a6438083fc9eb33d6475854178776505cb36567f8e7201dc1625417846a0eec0e581d92c7249bca0b92cc9f373e6c5fa8de3011a11347db4f9bacfe3e6c9fa810f1a6e2f2c3c9844d2229) (ReplayFast.packedGroup 6 0xe7c76b425786da306409c849909560e5c1cf8d792df6598c3449719106a1dbcac4822d030e41547909213095e20fc09a970f25a23edc5e58c0b2dde123483095891af204e41b6813525a25c0c92290b3036606fc12b8c37221a1e3490e4c19827212646bc84ab072e5bec79084af073e0db409a8829104e444c60c958907e23ece2408e8d864a3c0260cc36d1af2372cb7d8ea10eea04d4b788c191f6d39b626390229af30db409c84992ad6211490f883f08c6588c22f81352df25bcc65f8dcb1cda5c2c6bc96d09cdb3a34231836d08be5bcc09c8499243e5be465f8dcb2c463b2cb6983bd242a1dbc736819708063c5c7ad80450bae0034110862d03d539b66e58cbf2de639b444f88812e125bdc73d4e8d82721264ab5882710060db4422921f107e118cb11845f2df25bcc65f8dcb205635e66bc8e8d1f661dd473d4d799af2361ab11c13508be59520bfc17f2c455c7e2bd84ef0b155c763b4857a97972f2c0468cccae3700340d150699a6641a47515719ad9620d2b8bc1070e1d5c5600a95b52e270ffc02783fcac47588ca355711adaa5912b87caf726b95c0e00b800d02014106011801501f90a5614a80fd047212027ecd5d911313ece7298d331f663bae2478eeb11313a366608dcd1d1a3bb444f88d31fb23a8cb818e7d0eea410416c8334ae1b1a5c24a825cae17200cb0ec685106935e66b08ccd1af2123c775961cae1332fc736889f11a60cd416c8d84ae0f1254775570580823ae2b0bc4952c2d5c0e6e68e8d1cfa330477691d72ded421e8438c34ad5704d408196f32de904ae25096ab025601bc1325701841a5bfe387804507f5591eb238c34adfb302c7da8135192e5bc4b01564f826a06cc04690b12c9e3ed2b7dd0371b095be609a8103283b5bcc810510d88fa0e34123886d283a4434397869f259a35f2886d10d07195bde073813ead73036cb5c56ef986602346c156ed8e0a1c0420156cf8f1a0e1a60ccc19011a35ca695c1b7036634aab5cc16904a15a9e3c68109070d5a36192955caceb09ec13c83848f5f218c3d7563b8a924acaa81d50308291c3e1fd870f05412606406883c91af235c4c055f18f3e1e8437555d9a3c657643c69562abb3208c246823123ce478cb0b9301021223d418c838883b35a141c341d583b2075401455cf826209b49aacbd900f60e0a980c48f0d2e3bf4208825ca0ab01240258402852b11f419280fd00920a525ecd055071104e65ec845502713eceaf88cbc9ebb3efc7d982d11f6125ee2a58f0092a3191c813413997b20f2409a846308c204e441f84a5095221144bd808301864bbc4a8930109fe4894b7a8f5d27aa01bc9ef80110056011402381e709de4ac4b534f5dad1a5ae4b3a497b9b0a4d544bd495197b212a4252846108c604d497794b32dda58ea09ccbd908c2118c1b690652bc2382cb7c81392dde5bdc07196cf0ede20bc1fb9013186a05c40468d788273382cb7c96fb09465bcc2238e0b026a3e5c06192ef09fe40744a88c3527aa06b403793df0022010c022804703ce404c80d90230bba1a8437e91ed021213bc09c902510fe1c9c03584ed0112244c104922f1eb92546977901d026a2544808810f2b9e5762b7dc13509623ed480f849b2cce043cb4b905eadf304d408155e1abc23c52b7bcbbd011a317ab7ad01f095240c2b79d2b11b955bc6a598041002e03f2b77cbe7011a3512605cc0b011a3582b76d3d500de52cab75c76f105d4ac607192b0add316442ec85d50c564dfa7cec5970cdd2f667ce8bd90d1208cc24d95892b86484c0c38f8f8d4648347c74f9d9f3a0db44228e0b1b96237e18d8fdd11be34d295bc803256d5b9e38583fcadcb22a40448206adc71fc40b4958ca8d71c3ca3583faadc3129c82f56dfac663a92a4dc697092a479c8f1949a8e1f0fec38783feadbb201c30756db924a24c42aa86570b4d541e24f9506a4630eec9184f9dacb234d41b68e0b1f3a59646e58fdd0636237e0878ea52d36237c9a84f9d97b25964705836d095e34d424b958b1e2a04d408784b3075a1f24ac492252b7250dc7ce8d84adb3081c0b49588ad6f1a5430b96b6aa7b043ca9e9350adaf18cc2c556d5915a11d2b65c3fd0e164f12101c8a90112080ab36c623098e169c32b8552ac170c3c18b8071248d573e1548d08aa8f4eec240525991ba49625ecccbf045e2f64b658e0b2cda121c071831b2a8e573c1d983bb2d6623d4411864f1d46564444f88d32c165482b69d3e72b9d5b46081902aad9f121c071831b1cda5b36a458336ad972f64422882f06da1e14b65953327895b2e23b87cd09595a3e153843cac03064cb0055f780ea0782aa3c4871132233411e95470661573e24383fd07fe09fc0b496770479551e0b4954697b332fcb47849b1006573c1b68e0b2d8e372c5ec95f70636226446c969b9d4a3a84b1ec4930f260daa5ecc0e3090e0c6c42284ad2d3639b41d688d9113e22044698139066258f461b8bd909260b3c1b356c9893647b2b63c49b2d455b16a469616ab9f0db4401968f093612bc4228dcb1c165a8cb4a96b32b9e32fab59c48b0926395ab4ac6a320c5573e071848706365a54750879306d6573c46d56a38212263ab4dc8991cd95a3eb368e0b10063f7469a8cbf021e5a3cb4ace8d0cf62572b47d351114e220cafb4e6d890e3bb473656858e72))) (q (ReplayFast.packedGroup 6 0x1fa437582b72be2486a236c1071c663a94b778e55076a4e047508e0b1a6a043c9cb935108da229c45588e311020f84b5c813a9c633c54ac586892df238c424c8397020e04d438382330f161d9c193928107123abca3182510022207a718d6f91d4a38c470596d51a695c7e95985490f155b569cb831b1b954fd634f971e9fbb112c1f04e31820e38c472983b51046041c6e48e0927ea38c4699848306363f74b0b82312da95cc6ac495c3034d5cbe0699547ab163c54119849b2cb24894ac484b108b63abc1cb83a12a8d5be624b96f8ae5b24fc42a83cf06655a3e45388ab10aa23741d9968f06cd5bf6b7e8480ae571c3440257298042006c099441988961062a58c48b29615c9e24583b511415c96242816f210e3da2b91c0490341034e0698ea4ae431fbc2cb83c6ae1f1e1c14a882e81a7034c6c2570982d20f72aa1c5250179106e247954308355c0673980e51969306660c8e54878b0f1424056fd8dce009c1e35603803e004407f4ec3803e03fa069d60301a63b0c65f8f05107e12640838e33071e0c7c2428d352df62264aee56fba3ce478c9274ec39d8632fab78c1310ab93b0e0838ec31c655b7e06896de9d871214aee80d32c0608d424c831f09023b0c1d98899243e5bbc242822f09320e3c4118e55091e5bc2761c38f063e04c476156039d4a32fcb018e0aadeb0e84a8b5603ac06041c7ee96f51c664d444538883090a5772b7ad6031a69545e24b9516ad371fc41f149818d262602656c1731959597e13b8279061d580e6c281071c6632fc069969b1d4a382c1d096c52cbe1a8c24d82352c06211432691ed2d5a30d40b781071d42425c3c981a521ce440c342857525655b7e14880fead8b126c90b56a3836e4a9a9f3d3e711e95a6e06983a10936545ab3dc3c1087d580e1d093aa81a7034c6e55561836a081aa83d1e723c6585cab181092a0d54f605c822691ef558447b552b8d2a3a62a83c78d0719034e65f80d31b0952063f8883481a704d40698103072e580a958c7e510313c1624c952a8c9f0e5c1c340d39b9604d495896f30206034ca9e8c5e81a704d495881032de6034c243864f2902541c44c477b892e116c256464f890e041c7ee864f19f6387c71a877b1e09193e18d8fdd0c9e21f4b3d8ccd2a7b0eb480f52b181a64ac46278c7d197a0c6c9cb8cc0a563034c08392b119f638c46ec831b1c6a4e5e248953ca5634ac40698cf11c1a4d149cb5507a3ce33c470684952dbd4e5e071933f892a5b12958c31b01a63f7432788a72dbd193e0718883272e193cac843cdaa42522c78240d39b96034c65f41cb8fca56bc40c40d38396126c76b8487045e04d40e5884502064ac424d8235020e0eb46a88d87267e3b3418d84931132227c47a88d307660cdc35184810ede47b40698833105e1b84368836b8d0a20120e5ccbf0936041c07181cb1ab235446c38d830636208c2498793272e236c1b541cb83960f349c0d6b31bc6123c70643cd879a49621b5d6a306d549660838e32879b382c071849b2d463a9418d8823272e236cb4d41cb8396382c2498ea48397126c08396fb107e56c40e58e311c6a37647148793063659444d186a324b1072e705845b09363a9418d80e3090e08bc083813510464e5c4cf81cb2b2219247b98ea08397226444f88f511a60eccb7a83312a0e40841e6969d03964e02b7dc49b2df3116c2575397890e08bc441893f10aa08f41e683309de30e5c24c845b1de220fc2564ef1893a0acc1cb845b1de222b44d28efd2ac6201c3c693969de3116c1cb84950d2e585c12e8109035a3b0c23e8ef0adef0c6c6f15381a04242640249380a97b122c3c9869329795bd623983cb06615bc647488f5063209b409881ad07060a9c20a52a7891e20349538eeeaddf30d4b69c44b1ca9598e3859662ada310bc1c156ab87821202b33c7050545231e463887eacc701141515655a3ce478ca4d847d249d593e3828358ac47074c976c69f25d95076719844f18694fb6242867b02f20902927c495249d4b4602181a0a44f1234913511191060902877c05327d9421e44e88e507b941a647288a89f670c6447a48bd89320e4425643719d5e12021b6c011003202ea14ac35506a6095e02594068273008400980fe820f04d41b6813904ae0eec24e810704661a247d9417fa1de4442083c25708aa04e412b8107072e527a083c13904ae1274257883f293e0a5409a836d077605fc84396f31d9609ac57b9213250212049298373087a5ad4834902d06e25c641ff83fd0d0a013c0834371904e56d4815872b0f4e40a214ac139243e095c09a836d02720eec24e817f293e07b4202835b07925bccb7c8ecb0902494c1b983712d6a407481690112e02018c3908f9705620b4c45e417fa21a03f414a823902fd4436025804907f5421e5e581389df357842574257827209ac12b4d799caa30de7528c19901a3a5a605d30f1ea9095e6bc836d04ae48946058461183230dc41f84a92dea372cb3396fd01c63614b278bbc986f0db409c8bcb244a12648328831105e12c475086612de65aac77c83e9186d3be694084811df20dcc82ad0290f5640b261bd0872025306612b8c0b1af2200c1fb922506da421cb7990129817095c9128139093235e41b684ab072e5beca0e4257827212641b6813504ae598c11986892b120fa47d94bcb8932) (q (ReplayFast.packedGroup 6 0x131c7f94515811e145246cc68d0bd1233e8f191e7063e0e4c24e924e919b4fb4987922684b3124411882588f5f1b9c36a8804882f54844678f72881f03b43ba96391ea90f3624f8ed485c303b43ba83cc81bb037471940f98f5e268a06ecea5082e0b8406980dd01f22ea206ecba701ba105c1709759024252ec9c088cd0966111c2078c97046231bc69948cdae9252ec2078c97046234cc3c98c6f089234ac6d38e430502120c3ba8333119a23641b4958b244a0b4c16a814d1faa4cf47e84c6f99e231bc6e54d339bc6364c6f987752b12549c9124cf19a56369c721828109061dd419988d111ca3c54ac487f12a19325e66f8cf11a12346c140848313020c6c3ba956c881f33346b08d451ae63544118869709061dd43c996f3081d31be247848310465cea5d3c497174e3b6cbac4ba7882e0b84a4993cb1e2a562cac492250fe21dbc0b480db29790376411841705c2034c5d381211a6652ec11884951c1231bc72983b501ba03e607c83a5049212c423c835106aa013ca7940dd81ba3724241831b2a7e1dbcac54c6f81a62e9ca5d8e090466125c25883a501ba3724241831b2b1648943b793bb2ae254fa619d645115623743c982a925d242ea20bc4171c6526063c99566882f3a9465f8ea1082e549417092bb186612cca738e0b1caa0ed422387930552260474b964321c530ce95d8ea12a4a5d640908c4f1b9652ec6198e0a882f3a941709759024254941d2839d2702313c4118d85082e325c6378c7d2d82120cb9c4417aeb20e7470582e12eb20484a9283a5073a105c6c28c4f1b9630ce3c9848510464e0418d88cb1ca9105e9c08c4f1d4632f46c18d331b9238247298823090a1a5c18d8449076a41a4b2588f51866229c4758899244e097420b93ed1d2a06b440392ed1d11549671994932a4955b6ab68332aa4b549417093ca8cc3117425940078cc2560c0035525aa4a5d5624b84b0ae9f1a144b68830aa4b524c65f8c3505c25d641d280e1090a0e740b792bb1b960a0484981a51c161a1418d883310621dbc3f8952506654aee1708d84a0d30ed40b7906921760b3cb09508782f2421c9f65069876a12140b7964520d20f7285dc49503665d52615d2710e524aea170ce331d4a5d3c22d84672eb204847509757046652ec3448f152b16538c38382e10f16382c0f28c2b0ece1e4c85d575788ce111cbad975d186a0ed4bab9644aebb048469a575b88b63952090c6a309360482bacc0d317515d3eba784b2aeaf229c44188e3197e12140b78f6907c219c43f88830aeab540cb224259a3ce23a447a825906ba1052ba9c7930d2e08c41da848f1046592c18d899f114e236c41e825d08260da2ba8c8991ed15d3e06983ab17515d361da964aae97073c15e8440ae934b2ca4e8248ae8f120420e8382a83b10c492953cba83a3612615cc2b279523b624688ec901f00cc40757458d0e48caba1c45b08c20f1aabdd7292af61baab48c06d2d2202f2ba0c70b05495bde03d9246abef58ccafb4d2badee369a615cd2b18555936148964c886703ec0c6824882c310cc0b056c7a03e3ed409b905eacaf501c151870b105d5956109864cac93011405d5633803e006409947eba41a1faaabdc84b004604ca0b0c161254b1fb41e34981891e20344c092a5082d55ce3428832a957121433d94aaaa97119cb2b4c4f845e08c462754bd9b0a372c14094bcaa4f05a4abd54bd8906549aa48c6a32c9151c618d94bca7ab552c8e852a7837e4a9a9a8c461095d4d160e8806d0451034e752810701a638ca99dc4932ca634d292cc0e529fa3aea656d4ef27552bc603d924491cf126c9ea40d381a63a82464c25128be0d42236c48f1301034e069846d11923614a7380d32b161e0c78a846d020e382c3c994ef2b86440ca038fab0f461ca491148df821e3b92464c0d3119232fc73d84851d76039444f888102764eaca7393449193034c1c88cbf1cf6382c24280e51d76124c44c889f23ce2204b1988c7ad8e04ea3a0c49326a10f7e0b78cac86e31124a4842e3893a595206ecd8305023722069d25901a603746e542e18e0e51c206ec46d01b9080e14090e081bb041c6c2828101ba039c73d412baae612ba070d4a32a7220ba06ed03125964382069c10701a638ccac5876f020e11b478a94a30fe21a246c282331d42372c241828111be126406e8e55076a11241ef88e711a60cd419980db06320dc412840dd880a524c1ad828109062bd45788107026a30d4a0e933b118e04ac06d80e101ba34d412884950d2e05a41f2820311ce06c40d788c910b20b8417188c30e820ac246fcdcb08da04d41d88e0b2756237ab79c0db244904ae0958fb0ac27123c34b81b30407080c12e48c7918e0cd446a88652b65231e3d682e3118e56caaeec28121a1034e0838e3301a63a8465f96f31b96121414095dd1cf6227c3ba9612ae7f1fc4b75573da0424b2c869573b8f265ce618d88caa8e35c7ca3857378dc21e2a8bec36522f911b6165846cae6b04249fa57338d3e3c32b97c4fb01015bf62ca866eaddf1a1c959560bae065a62476c8a911da582ab6ac4672a655ae624684951cad592e18d848310a9582e1da844b2c954e5e29c89429c631b3c385960a88db5cbc069958b1e2a1fc434481071c620e843c1877b272e11b423384b2a72f0e84383823309320c7c90996fd0902) (ReplayFast.packedGroup 6 0x58e43ab90009fe31b5436e84ff097e3fc428097e09fe312f425f84ff0dba1b547f88ff30a0e1d5c7fa53d9897e130c9ec4a5fafba5f7c2808509097a141c7fa84ff0daa1b742c1875693e327c40728a5eafc73fc42868ffcafbf160cbee84bd097e13fc36e86d52fbe3fc4bf0c50d0eae3ff2befd7dd097a12fc27f86dd0daa144c2878757235d5f7625f84bd2fb7447489485051f795da6348848d2ed15f6627f86dd0daa1f3c3ab57d789fe1b7436a8756afab1a2c35857d3872a4842be8c58115795cee57595cbab9612fcb9d81dd14695f3e35d8f410d6e1ae4906537b8a7650c2211c42326f55ee63b3876b07111c5e3678716a24701c49a34095826e02527f1c05b1fc51d2637987489fc700c40fa82d901353dee06481371ef535de6bb8fe2a16b200ca6f50a38dea5ee22f0d7cd19a1177e2ef90b50bc644c22efc5e10bbe42f284dd1232136167c85151238b461684891526b82ae49aabe6c7431a71252e29a870312955f2e6c28ea10e863992be4c03f09a55e2634097889df701bc77d4fed8a4a054c7f657b980725ee2be3c1f927c15f164b4926705731c6415c57c380be00bc0fd809aaf83054cbda57bf843e5ef2a1dc04f28755ef60a980c2a8fb1ca4a3e48c58f8e1d6a158c8c50561575699b95d513195eee02d81f5289d2136426894ca83f017409b941e8287050c40f46ed8dda259abdcc55109a1513e288944e8e8f1bb43a357b7ac1a451abdac071008a0ba405f57b38d7217d2bd8c6f10a064b1abd7c7290e6a0c42bd6c70505fa0d2c14f57ab9eba0b7416b90ceaf532634bd3c55f25655b4623e96d0af4b0e9c25857a38f26215abd0c69d09361932bcfc1b3209a112cb72425787ea095a99ac06f00864cd23fbd25b28691b1636287f6af3b01b405e539985fa4e62b0dc0312c354e661a49398af37177494753e98a764fa2947c727251d4fa618493e8af331014b2d50e5a1a643941678fb6af2f1a4442086b10bfe3bf2bcac091181d5e4e334865f0ba13b263478ec8ae370064b8d5761aec212babc8c23f2f1f48ac356578d8ce61a34ac6936f0d595e2e0d9848d06755e264238830af0f4c3c12e57859ed24c3c77056a3876a5a8abc1c8470961537e1dd845929bd5e061d093c0aeff1ecc4318958aefb19dc59949a790460c6c4d38f72aef71214120577980ee575a130c49504c146562498ece9aef35dc288850b23295c1616182c10d9e5192b61c29d053e0034367890cad7f0e9cb61568d8cfa5afa759c2dd1d653e0e0188f82a69712349a55675829a5c12b00c4652c0113a601d84e8abff1c04aff55c5890a57129d1c1292d191e7e3cf93a29db3125476c558f8d9e563a465c48b1195554e34095529d7f59d475f55978d2e565aa9ac4832a694dde032937692eb12d44ba43c5846e0f12bbbc68f1a7953fe34794ff0d5d5db62fd976ca0ff2fac30d8dc49fab41fc7ea917295b3121c1214ab58d1e1a446694ab395b22ad43098ab2820b005c006810495b3186430f8ad8a72b09e49ca530d83064c3262cc6770cea3162bbac10f1ca55dce347869116914afe03d92beaee31a7c2bd54db821e536abb7c69f0c0d33c63318cf0aedb01f427e576b802e003407e57699fb61ac2ae6c9550d61466e24a8856a33330f47f4c6251cd12c3e5a78621161d35c633a86731ae135de8cc85052335359e6bb8d670c2635a26bbc61f0c3235da7f2cff32b9a40027f1cfe91fc6140c7f257678d9e13f2bb2c48704813b2676486b0a9ff53fc4a95763a03e44042a890f8aec311dc1fe5329a65215eabafc01f00220402a25c35328960d52baec68910695d6e24a8d56aeaf3ed487f82d721c513c6278873ca46308d4918573b89861b9c36e88190c095ce634786b0ad830a5ca608f9b07f555c6ab891b30a0a46f2b1cd5711fe657362818ffaaae3142c28891acaadb19d43398deeaacf017c7bb530d8b2e4c32a93cf552703220c4aa86b2972719d43398b92a3531c0438283fc971f57349c08b8ea2ff4894ae1881ea19343248d4841322fd328633b86750ce63282562c6750ce62b12a92ce9f0c263a4a767c68f1d9d54368b09173059e3f9aa5ec6890cdd52160d6833aa7ff124419d53cb84ee09e418942c98e724ab4164516b84ee45aa9ddcb6516463d545a053b181ca31029c0c625163d38f630c8e3ca67b1c2ca42530d877a4ffa886d10d01fd05fe0bf90d2a30f003c00681328b7f4ec458f45b58b7e16d28c0ccb9244e32628b5c279061945a64418f54a2af1c2426c51558e124c328a9c1bf06753fb60398045017d3f6e452825c86771a4419d825c9fa32d040768b229f9b088c1f982289f933f447ed8fcd05a20b747e44fdb9fa20b7c16a8fc89f9b3f3416b91529fa33f447ed82cd05b23f227edd181059e3fb27e8d16922ae0b4c7e84fcfa2d63f3c16882dd1fb53f3e7e782d722a945ae8b59001059e461a976cc6f185e184c6135175a5da45c48ba82df1fad4bb69768fe905aa3f82976c2d705a64642974c18303264d7295dc7050e024a841ac8353009258da927c6210c4a39820e6c1cd0c66181a8d0c5912566157c3035069ab9a2e7a7eac36523413b6e5e786211a4d3b5669786131a4d3a8e81d832f22c1394e24895989c131a443468d2e9a67219c12f4d2b8ac619ba678c6690af5325e49586b298df186c3108e84974f))))) (q (q (q (ReplayFast.packedGroup 6 0x12444da4f618d1e1a345754aa9a43e485c51c84bd15ee126c24484672a662a669068a5d14ce26d44e597a31379299e5078a5914e6463c4ae4a598d1e1ac44a9895523c6220cad68a671ee62962523d6fb249928e636a801514720eac05994a908ce291c3e783171532548c1524a999472119c05983ab0dba1b5400e8015062e0c541529455248d291e51c846701660eac36e86d5003a487c9e092472ba60c5251cc4bd15ee2a640a983af073a291c41f84a709525f8c51c4a47803a009c00a802315320e749ca83af02a61b5415084bd15ee1b749148759155228e65268a3914aa28f43478f8b0eea291a554c0270dce3f247b0845d08c60f1c554522995320ebc25e920d15ed2a6625e8af70b0e2a64906cb0110822c2254cd20d0966118c54c520d8b0e12f457b86dd003a20fc9e097e9121a48343479229134a24ac52e86b0a45345cc580520d8dba00749e0890d0b0e1b543ac80150542488c52a5173813e1a3c7b98a8702460e1a795c21f0426182a327c2b30c9d3c9641f94ba9deb12641cf84aa95cf126491449f193e226c225ed1730d7645cc35c84bc9553128c1ce97f8897b553cbc49173013e1b5425f86e7097a1adc906847b000e3c7c25787cd2c424c94be78f351e4a3bd479595df1e621c7c3d5932d149a166c93a4a4595522c244068ae6813f291457b8583013d46468b882d123215ffe24d8ed6affb117422957d788c62072bbfc1a704a1459e23184b29533005436a82a31532459aa62d4c52f492b062bf8ac0abd7123c42b5467a70257129ecc0e5156718848d74a45813e1f143de87bf0f86519c2bf8587096620cc342882f0d4a1b74013801d002a1b9c0119275272a02fc3d7845508c60fd432388192fe24f645598a44a8cf2f2c04f527588c21eba8d1c4632cb1466eab986aa9e173c542e3958894475dfc3594a1f88e211ac19b489190821254a7f42178dc61b543c5970b13f1027e36e86e30f46027c36a84bf003a005425e856b042e1aec2be86b9241a3c7c3ab88331e1602741c788908987130425e84c30b6e16d4beb421795ee085c2b58a1f0dc61b743d1856b042e2bdca338a229123577c4484a1fa8ce287a10bc6e30dba1e8c1ce8f1f0dba1b8c3d1839d013e15ac2c08585097e1b9c261919b241a556c9e086851336085c307863ca33748343428646960745cc57b868f0d221a34b9d42e1890e0b8256ac68f0d2228d255bc4bf098229ccacb8a1894bf0e4452f409f813e15aca33409f8dc61b743d1826b22e62bdc3c68a5d013e160450f8a23944621045804a23907e008c00a80ff0dc61b545818a1515aa272c07294e70f16468c5394a1f8046005407f86e30dba1e8c135878d143e28d450a8ad513961a4478380e512aa3b2c81888830ad63d549068a731056467250fca5d0d1e215c358846b092a25544d789ed24ea288a04fd17315ee027c5608ab7143e21048cd4fcf8cee2a82559cfcf2bd62acabfdd33124455fe63718023096212041d28328afef19c452e823324195fd6bc793ec91e706fc47957f392522562bf8c4ff0c8e027aab9d16912a92a46bf687872ae61eba52dc0e7206127e65488a5b1eaa27e254cca5115320a0453757ef8cee2572550c6ad24565712452c8a50d592a3e248978494f311542574a5d8cee19d44fe48df8922237a4f0c9e10c362b9a470c8451e2a1fc4ac587870d121b5437380232b1254a47808169075e3b5c25993ab0912125c22395e1264a027c2c48a5d14f22b045508a8f143e120c18d8823076a08c447057e9849a1a2422f87af1e2a20d442297e8afd71a24bf5958aafdb1e1c41757eb8f0e3c02a7dd3ed29f616aabf4c6e30daa538c3c557e78d0a5f9642294d69f271e1c7c957e385961b7436a801d002a556c25582c5075e0e943ac82a11f915f864229064afbf0eacbeec46109654ee622a93b8afb312f426188032faf1a142ec57918a0a3efa0e6c6a1039959e605a822aac7312f426195718d0a174aa33c2330d124832a05c3bb08aa0ffa9f4c3bb08aa125c21d425b8212096a93ccfc7059e43d2872d67921c946be0b897908bff17fc35551a38eea40aa7e1cfc3205a04dc836519d872248428cbd02b0f5a40a28c7ca35021e2a328b9c57d208145862ef90b6a2bf491c1885041813e2af281ccaf70c4a27827fac49b28cd3f9e8ce915f065e40e27f2c463252d297e24c9278903b0ebc25947c78d061af204fc09f14be1f1c40e84bf1fca14348954fe5897e12f488d481d897a1404283911e8f8f1b7436a84bd27d21f1c28090f88f8f12fc87d409f9fca297c7fa830b05ee0c247f382cb231e45cc03587c7116247e49339309013e10148d191730e4e01ac36e86e7281620723e3c4bd1fca297c7fa8309232e0c0c8b087c7233e46bc165888705120cac81d814f2b1641028d7d7d91fe92b8632d91d08f8f2b848d787c7226946be57097d722693fd689a8ae19fce12f45704ff18e2a1d1a7f3c4bf22513f9625f912909fe1b7436a875d097a44d4570c5032239297ebee84bd097e3f947f384ff0dba1b543ab8fe5097e12f47f387cf0f8e297c5704fe7aae21424289850f235d3f967f88fe70f9e3fd47f24fe79fe2297c7f38ff50f8e2b8657b861f2ae62b827f3cff11fca1f4c7f34ff5897e12f4bf185010a0e3fd27f2c4bf097a3f927f8c6d50dba13fc7f884bd097e) (ReplayFast.packedGroup 6 0x1baa8d3c40b080e45ea8c8d0c7081243024ddc0d31375463e05780a7005145f6378805d05ae51dca274015819a012400a517390065ba4b8541ab8e6220cc3b381aaa15f07bc53249078dfa299448397c88e671d9c39986eaa11301640168094a0c719cc35750418d324e4a7edc6911fb61ab2462c6ff118940e639a837908460b0a0a2c145103d3fb6026915524ca1c3441a4015802a47ba7b0c01526853bfe00a92e89d7f0054ba74ead802a50aa0eac01503a934fe00a939096130054b5d4b03802a57c2580c015215d2bde00a961495d700549ae4127802a049a092c01502492b5600a8efe959f005475f4ac5802a4a22560c0152b812af600a923c956f0054adb4aaf802a56d2554c015247d2a8600a9472953f0054a894a99802a4a724b6c01512d906ae00a81aa8dd700543754029802a00a2548c71b00ba1bcc16c803115224d9454c809b08964f5ca3a4a998de64bf2548c71b0de60b649244a8d869a050a0a4c14929b91b1637786c526cd0bae02782ea950f0b949f74a7d85f63fb2539d35f28d929be5378fbb0a023ee2537c50f0a12446a533c07105de4d22532c03100b6026a530c15b041a010c75647478e2a497c3a34a5d865e34fa52cc38f072602fa52ac07105ee4d22528c2ef2821293602e961a947b144c6b64a3986ee586251ac14d25fd1f3e3e7875e945f0c14bde4a1d829e5a6250cc4131c9d2856021806f041a02f2507c171047d27f600a835506a6033492049f99e3e12024fac4f926e927c623e83fa93db0a0419a49e1802a03d494649d5a2aa5cac41a49c5802a1c2c94449b980224b62493c6770d61203e0d693748dc7179c89446d5823e56aa260c933124d12fe4038ea8897b0c7c1c98388842f1a3c2ff8f72813f0b64407401593c2085c4e283a5097a2bdc04f89b90dc61b5456a86b112a6479c8f184bf002a26c426089d513ce45cc54649e782125a924ead61704be124454644c1946a3dcc50e44bf842e2714a7189ed0daa278425e8af713722b54358895323c61b8c4e28217013e12fc51a8f7329aa287225fc6d513c212f457b89b915aa1ac44a991e323ce1b8c04f84bf098227c44ea84911ee6097412f89e7036a0424bb88aea93e31b544f084bd15ee26e456a86b112aa220c4a991e70dc6085c4e283a51db2279c82695c5155e527c54f49d5a3ce12fc2608a8d13aa1254acb8ee10d3e29f24f6c6d513c212f457b89b915aa1ac44a991e30dc6085c50a89ed1ee63b644fa49e1938a085c25e8af70ce219dc33a94a113f91b5625e8af70daa48324e8d5d12cb127164e889c493af2104bd149d18daa12f457b920d13721b5410b84bd15ee2c045178b09159e1254b2986751db22a1a4dcc6d5097a2bdc90689b91611272e235824293731b5458089b913961e4c54349cb937212f457b86a32fee215c2498a869373085c04f96f08dc71b54580401d9082007236ec4970dc5009e22a926880471a3c7b9401d89265e8a00ac217013e1b7400a849907220c7c90f97fd2711005610b86dd004e007400a8023248e5e049ca49b7a11245f48d349b189320e4490d49aba1e645241b2907091c3126cbd247af83665da236ac217074e00544708787108a20bc548858725420fd425942178daa085c50746e7875a1dea261c8850d59085e25e87af0dce26ac25e8af70daa085c37387af14ba130c4e286ad12aa220cac889d113e22a848d789f92fc22982261caf70d161a3c348868d15aa2b04b9d823509865fc24d5d03914711ebe25e8af7241a1b5450784bd15ee1b9c36a82170f5e19dc4d58955110657144e589b71362121c12090f102d25f644dc49cb897a2bdc37386d5042e1ebc33b89ab12aa220c4a991e72b22272c539869f0d4629945038a18939f05a412049cb897a2bdc33b89ab12aa220cac8895314e6296404f84bf09822adc098857a935712f457b86b10d661a2c3088b028f5f027c25f84c113a2273c4d586772b222574441810912aa5f542bd42178b0e12f457b920d0f5e12f457b86e70daa272c33b89e112aa220c4eb89d12b8a085a4ebc4bd15ee272c33b87af0dce1b544f08955110619dc243824102d258e43088f55042e519c4eb49e18dce12f457b86b10d661a2c34786910c22572c4f049cb8daa283a4dac48721e11ebe25e86e72fe25f42371c45528591b5625e8af70dc61b7436a801d139623843448a51158a1e2c41a87af136a5624adc83f7244a556c0a8814f293e12ac9238489061a1d648ba8a4d14aa5e8c51e4a518d12238437186d5107e29163c58832947315fc55e4a07892a3b824e5c68700463c0434386e30daa23843c588350b0256242e39040937b49e487049ad904a120243bc3970ef5208643b9191059a59aa373c9bd002a1b544d682a11e1e126c36e86e70d46418c410801d004e0054011826b272a291452890df21e60b3416791172caa3f124deca39097a2bdc4de8bcb159e27145378b09150e28bc3478f8c937b28e425e89bd15ee483450789c516121a3c33b86b112aa220cad68a6e825704ac25949ad935a26f651c89b5802a008c4d7c101244926b655483ad1472008c371921f065212f457b920d135e08d424d8f0f09023d841d989ad161226f44fa89b5140d26f633b8a58936b124c52e97a2935b26c44d689b5139626f41178487134f124c4d349afa41a2a6452e8a67135e)) (q (ReplayFast.packedGroup 6 0x2de1e081c5258100960a8922480371b7c36b827904ee006c01282cb0eb202dc25384a5104102de36f801b0dae0094165875904f209ec13e8277090227e425489111e61009601086e50dbe09ec13e8025090227e41ce83ab0f46292c51d8a530f263cd2012c01b108e16d40108499092e129c252840b29c600945258a3b13de294c5248a3f0f2619dcaf540258dbe1b5cb2f916b016e1d5a00dc5b504f609f400d8f410901006e2da827904ee006c87a90e1059a44242519118803700847eb85b52976125c37286df0f461ba48a5801b0f26294c1d591088037006c0128a1b14ee28eca5481e12a26274a374c0212976125c7eb85b5003600945148a8115461ba41548a4b2952276c0f095128dd316d413c90f48b6b2bf42da8841160916d65798585004300844e04139913643ca07ec67d12b900862da8135002609ec13e80211fae03f45e5813929ba03fc20589c5075a3b2c24084a328aa292451d8a11142d04e642297ea81fb03f4a398499150a16d47eb80fd28e604e491280db14221b9436f84990f4628c451487931082440c253914a827304d424c97290dca1b7c3d186d70dd229fc51389bb15da2be408784a70f26421207ec1391076102c1cb81350026008407e849924261b7c36b827904ee3c647658a370eb23bda41dc499072227e209ccfd70b6a04d437286df0dae1ba409c8a7f144e26ec5768491107e2a6a09ccfd71482122441d8139146228a44eb89e882733f5c520848910761b9436f87a3026a5ca4087906d13e65b8409c907320220394564884115a120ee5458a81108220ea520cfd7026a5ca437286df04f2484c3d18a8514573c7477183651e69282e0728a1093bb121475d483b95fa28ac5829653150916d6423883b0b6a1a0409a802129de3c0241dc5b51e2a1a040098025296a12cc4a794d88b6b16d4555858315961aec36f86d7002615f43ab84dd1416039455c90272046143481445b58d021a6c35e85b50c6e07b400986d70afa13745558135003620ec05f8a0b159629ac56e80e51cd920ee00d86df0d361a042be86bd0b6a18c427e80130dae13742c1875704f209dc5208f5d20a6293a2dac69b0d0215f435e89dd0b6a529c83a45b58b061a0436f86d70d3615f43ab81350026006c05e904f279620ec522844715560e3c56b883104f216d42b085631f862b2c54289f301ca40741b29010a0eb18445058acb15ba2ae4072936e948b1a0437286d71489414e37286d72a9e0e843c5504f84ee09e409a8013003602f436f86d70eae3d7452745b5804a1ba435e85b52d113f5e11a94fa955704d409c4aa5821247da54dd65315f1275e33b89d69423497c502c10f291927ce4f98a050f26284207cc0f92ac52a562f7859894e312a487a4a6b93ba02e455c49e38b1a486a4e3d6172d4e558a4a3c8991ea9232e80390cd03de42aa41dc6df0dae09e4009801b04ee02f43ab8310881727e424b88cb1076126424d801b004a102c230846303c209e45278a2b150a277415481b32181102e37489f9092e1b7c40c88cb1076126424d827904fa09dc1fd840b149e45ac4a38413938e104c8c890c48827104c8d39170938f464c8d390c6928f006c012820d03c1102e13c8277150a0aa48a8917b22e2102c22682d9218227741068fd6919727e424b8aa4907727e441d849b145520ee4fc8499092e126c13c801b04ee008441d8a9b14e22aac54588cb13c6294c4a3846714d604cc4e3810f20ea41e483d840720a60f4c106904e93c709e413b82a905024542465c9f9092e2aac4f181b3004a006c24d81e1216120ee41d89c113f220ec46584990036008424d813323e9232e46589f8907727e441d88cb89322a1241dc83b13f2125c4658aa494d702cc4a348cb93f2122454a82312b1920ee54a827913f21a5c4cf8489114e097c41d883f104608c424b8aa52c8a2774a5489e70f1a29ac527831b0906232a41dc48910761e344f3558d90460ed4b258a6aaa2706cc85f5179914252b28b2c52f0a72175a7f5d16522f20b3c7f5494784f209dc4a34a4184f209dc1888dfb1aee29024fcc27b04fa27e2a7dc49b24255376009827b04ee00841d396ae94df29bcbed4f5daf563d7487682cf21b14ca69309328a8ef038c8154f93901a10621cac3951f2511461e9889503fe1142a39c2332425515613c827720364074166902095af04d411a97291e3e3c8456b83051d6128de51b80e313dd271650580e314d510661da84188713127418f8389046612041e083c3138a03cc07d8028a85702b4148830ca3d7200c8f553ef81ce039463a53d787122b141c153afa66e26c29cac48d1cb94e4600b800d01fd26b624d869d2d5a5e8479b82352a9e211cbc184af132226b29b7c67d02e2283c263889f113a24a4499935f8aaa195c2d4535d88ce2b9a9a4c803275e5c2a9a1c1b50c360cea996c78d10ad4bf6250811f04c94ba633c966ca5b312641cb91e0a53b221409e528d8c361aba934c683049e49a48e85289a3da5ab456a52798d1a418a93ac61b1dd149a6bd080151e6d497e34894daa493038cb6695aca41b56349068ee0a48313bcbb7523f8c261634356936f0b55271618f89c4a47b0c7c25e8393138b0e0c90889c506a104a618f80f302525572914d6e504b9486e33d817929f5485e0da96b6a41b24cc45451ef88524bba8d7c72b0fda) (q (ReplayFast.packedGroup 6 0x6e486f82d112e2015c7e28443009a40bc51a914d09d222c445c886f26c641c49cf8a8a946b58940a4474790d616f692d8746888709c40dc90df012a450c168897100ae3f140a48443229a1c342e1852b09bd110e02e809522860b44852814909d222c429585bd1555015e852803b0292441c023853324ee0c149c3821f0886030451a8a43229a41c485e8057205e13a4064926a92e306e486f8149220e078c7e2830504c5078e27f809522860b44153805d0a1644c42de804d0ace40bc3a388b123f2078c1564747829242942748289229a28948a345bd8292441c79d8255228e1d1c195832f205e4c9c0a886cf28b65c0c43685bd0bea13f23a3c09522860b44852803b054e22ec45891f9055a159c0f1c569135506e60dc81e284c713fcbdf41e3829202548a181e305ae3f14299925c83c7441c029871105f20a8479d82a3262648b48179449229a052404a9143214a078c7e285332f7d078e377805d006a1d2c157896912de10148fc886f055a026c04c936306b607b40f7813520e242f413195f68293441c04a9143214a3cec89d81491f8a144c3a3913103c6445c4cb8a5521be014ca248a87229a43cc37782d712e1295604a9143220e1d1c89881e3222e265c89d81491f8a144c85286f305ba29544b890f294ab02548a181491f8a0b7488387472262078c88b90a5227607f4289936d05da088c28c8bd4932f1c6c38a90f3229201fc228c2ed1331078e3a39131012a450c89d81491f8a144c88390a505be078c86f8a91131611448798715080a45241bc923683c71d1c0f191308e8f429489d81491f8a02548a1851300be1d1c88b82df12cf4a54be14747812a450c38c90a5227605247e281fd0a2600bc8838f3b0e8e437c0299449229a1bbc2d1896727c60b5c85e90f300f63e223a3c1fd1d65052689d814921be2954898809522861c643a386f3220e42944cb8aa3222e2b2448b896f0e960b4487993832292298cbdb4ac9812a450c38c8047125a42f429793fc95470b6c4c5499785960c144cb4a55a276052486f90a5012a450c88380470e8e147c03981530ace02fc8a482cb060a1c544cbc98b222d1d1e0239107012a450c85284ff0a0e44c4039960d02a6159c8a380bf22920b2c18291170e8e22520a4d13b220e02548a181490a0e265a0a4d13b220e05244cbca7d2261052604a91430e321c4488382fb245a40bc02390a50a5e054c0a497b5017e41c4879806f04e24ddc85e48c1a0d643ca35fc5c3288d15b68a483d38ace44c204ac095220d0a1e92e90de812b15b48528095050d0bf6a099148812b14c483894412c4240bc88b803513d23f1455183d305960bf4178809487a7510481787d30e063d94a3e89970e5e452489890f305a62302143c2871e263f12143d13b0ada429401781fd14aa0b2c18382fd05e2445c04ad0df07a643cc8388059288240bc04a886b10d2496c8fc828705160a2419586bf228e0ab4af989aa94ab41c438187d3288214b4a3e8997205e45248988509282915b6852856d001a01b403c80771f8a44c4879802f1592437c88382fd27f2599c568913b14aa142456b927b251d15b62b690df159644ec568c53124b92b2e79d856d21be2b44898943f21e6014c8528acb1f8a00bc284910705fa4fe4b33942515af3cec7c2911709464c4a568c05328352b2e02983030a6a05222b6d0a50ada43cc98f91068adb2a2c88381471f8a00ec79d8acb15a2142489d852d0ada021a568c2cf26052b2e0fd81fd222e588489d4ac9a20e051c7e282cf00621c0c006807500f242f48989487227614c498292fb09be42948a6859b03de2ae60ab93d295574e7c8984aa3840207ec89d930521492a6e274914c828f01b40a3830927a12a2e2b49130950b159c8a44a818bf644ea53fc2df1f8929ae29c852f06ef44ec16584ff224a1494898871902a629ac879938322920ddc88b82db21be3adc8a38a6312d625a49179267120624b485289f921790dde9c191490e3229fc02190a512062414933892d262e42f4838837723dd29fe9ed93df03da086485e93e10b42429253bc071008a3e22535c71905960b4416a90df222e011475b80c527be451c8a690bd0b3e24b49f0891303e648bc85290a307e640bc1a493dc91df23bc38c97b125ae25a4852926713f224b485e48ef8de20c1417d82ef222e437c879806727ee23bc85e8a61a14a29844b54a5580ea01e42ef4a5383fa07dc85280152179293e22e881a949716cc3374a4987ea501a522c0330a1e4d4a520c50f28f528fe022941094771ca438282fd269923061b2941f11823d421c1c49d072657241c1426dab8a48ac93a41d583aa09b251bc49d07820f0c54f923c8707127418f8383057a28dc54f82372d5528de24e831f1e3e49b491e498185be5162033c067130128c631691ea94531a148b94a0f8cf6283a513c2df2f75286e23b96d0942f112cb51459d874e1672500c6911f19008e420802284fb09f48d749f980863bea4f9c6292081009e24b80268a7b14f452a49ef85e6448a4f4c30926f5098634b826093b7120cb9649d7891630ca4e9c49d2e8d271611a8f8e9383177471e49bb890651c24c0c2d5140124460c996c09137122c4c0483b8dfe38c2009c0132e291ba625095ce8dcb08cc76946df892e3b5a2dacd8910823632205c5910c56490213dc6751ae9) (ReplayFast.packedGroup 6 0x15e79d82d921be441c02793f92cce0dd41f69204805f00bc7e2805f09fe445c01691250a6e44ec2738913123248bc4388f4f1f064534a2f90de805f09e403880432bae0d6c017933502b627e427f8529005204d408b9131018e41c4032891509cd00be03895d70e5e596c24e9405087e14ec021827900e21cbcb2d83c1005211f4aeb849d1e764fec86f853d227600b48928b890182045c51b802f22624d5cb118aa1023100be27185010c1635a470d82811b5900b60168fc500ae450c017929921e500be017805722864c1489d802d1f8a14d404a9131054e01ac3938149266a42f42ef9107028e252c4d597bd043213b488b8919080e0ac20a4c057228600b47e28309220d015e0168fc50a5e015a04ac02d1f8a348c28f8057228500b6017802d22861c0c028852d09b900b6017805709fe06e4879809522621c64755914d0a5644ec01690df05ba3acc4a6820103ee25a488b90bd24ce01ec21484eb21cd00b601780570a5644ec0dc90f3012a44c438c84ff0e2200b40a4945700f6445c2cd97c7217906e602e82d700ae13fc017852b0a3244ec8988eab109a4532016c02d220d0526173943a805b00bc0288f3b005a0b7c16e91171f12437a016c0952262015c0a4914908a2445c016852b2275052604a91310e3209e402b84ff005e014479d8149227600b488b82ed1f12437c0dc902f03c642f40fb892d24f629920f1c279005e01440ad8f4b08520b041ad81251ef641c20dcc1492276015c27f802f1d5645344a68eb312d2294c933931720e105262958056805b00bc1008eb321be1c44172922d045a40bc8a3802d0dd9025628c805680cf00548174057805e01448fe914d0dde015c04a80671f8a497486f8031286a496c4b581492a16451c7f8914903724b1c1e941b98a160f4a0a4d25d21be025401791fd229a015c0338fc5006250d492d896b116e26241ea859b0b8a1b14289913a80cf019c017805100e2052486f8711288e0ba41518197018105260f1913b00ce025402b802f23fa453479d81490b9606e492d896b129a5ea489841b9805e47f48a69435006e06e20a4c02f00ce015c028950b228e052414481b9a05e59d48834149805e0144a85914703c644ec8fe914d00ae496c4b5894d1fe215b2033c02f288643cc01791fd229a025402b80512276019c28985071f8a44c4039960d0ace451c8a48ff112d625a492d91f9265642f40dc933480cf025439f802f23fa43cc38d914d00ae1bbc028936700ce35b44b5896f217a496c43781491f8a01bc0dcc20d017a441c17d814d21be40bc01b94348293111c0178d6d2276020c1008313062a00046089447205e065c1a48f10812b00bc88b814921be025417c91068293445c0dc90f302920bb488341b9a22e06e40a48057005e47f48a686ef1e723cf438d9107060a3f14018805d03c644eca3a82af12d625a44b7925b23f221bc45d828b055a026c1e783d909160c6c0fb93c8837305240179107060a3f1428981b8829305247e2805703c628f489d41e3a88600ba0dcd4432275052601782192f7a441a02bc02f0596015c88b809521be0b741688fc513de43ca04ac7112875015e165802f00a20b7c16d82d51f8a437c8798a3f0e22511c0cb82a2805f02548a19107029200bc88b826300ae0b2c16f82db05aa3f1486f90f3008e49dc51f8711288e0a84151807114b2537c977405780ae44c413181b9217a078c0179117220e02548a190a5050e45344c08f571f8a43cc02381531d710a1e1318057226200bc88b8149012a450c85292770b863f14a23850b2f86589c86f426380ae44c40179117029202548a190a509fe14cc7e282df00be259a0dcc1b903c7052404a91430de61bbc86f86bf229906e60179117012a450c85280572262052488389811f8a011c0dc40578292146c14381490a3600bc88b9107012a450c852803b05b6015c7e2804724ee45340dc90bd1eae07c487993cf0e760bbcbcc41b982a6503a02bc057005e445c04a9143037243cc0f18a90837300bc88b90a503f602548a18895117221bc458888b05b6052428d91071e763d144c690bd0bba016c0ab8f6f038204d4202855f2f664cdc92b923680af00bc88b8149220e02548a190a51e761c6438d8715226243cc8a4851b150e3d144c6938306f2437c85e85dd1f8a48dc44a805b03de055c2028666805f441c04a9143005e014e38c8997226100be0a49107012a450c8528f3b00ae43cc17682631f8a06e401790df00a61c445438f89245a0a84898807700f640bc19e850b20e242f481c813703de0bf20dcc14900ae43cc221852b0371110e04a91430292441c17682631f8a0b748528443111a496c2749625229906e6883805721e60bb40a482631f8a16f44cc9149012a450c16e81b9205e4dfc8a387630f4e1bcc852803b04de290c3a4896b24b6258c274828b0fb245341e4870d2c3d16f604a914305ba42940a4807f00f644c485e850b215e21ac295925b25f62a6a131c0470a66087ca0841b9a20e015c87982ed029242940dc914d24ee3f141318747215e4d8c85e907120a228e2131d107012a450c85284430b7a22320dcd10700ae43cc1768149012a450c85284e91162222c0dc844304c63f12221c4ff05da142c898936d266e263496e90bc83734294274925b12d602549e6914280af02548a190a504e2)))) (q (q (ReplayFast.packedGroup 6 0x4c5c85e9071042623c2035c02f21e65f048834067a20e00bc879898d0bba1cecb17807104f200b4892800322861bc41779675271a4cdca0c9071080a4e8c02b913b00ce4294481890f10be01ac02290df112a445c9c790bd00c225d2035c07104f2294401481d3078255d2033c043266a00a40af860880af59d4177941927460dd41ad9337080a1cec9c69071131a177403882790006450c53385fb214a42f40ab806100ae445caea81f107820704014888d008a496c44a90de80af59d481780c9005a449401c84b51e7629dc97f90df026a09bc429402f805e437c02b914700bf3adc8834057805e437c0228003228600b4892910705f629f40a99131017e015c91790a3205e0d24b81405780d6244c9b0402f805e44c4001914305a2015c4b491f9054e159c2b4907100c6025202bc003228600b49ce9124805f00b4892800322860b44017891712de5ec2017c003228601ac9b04009a5f24522001c00300ae3f12001c02d224a017c88b80030a1e0262001c05f222e00bc879802d224a019c0018009214a025c86f870506024e9c883409780ba1bf41678a728013000c033805f222e00bc879943d21be441c18387c1012e00243dc9146812f0c1c38093a68013441c167802d224a1bf4308805d00663cec8a6859f1e9e29147af8905121e07b40fb832b065e47e4438885f217a40bc526828b02b6012409a83c90342069c1d8824706b60df41b985d1055612042c984050701000e033805f222e00bc879805d005a44940019147220e002404b943d0dae1c0486f914d059e167c7a78a451ebe24140fb832f23f242f481780150129025e8a48003228e1d8c01691250dea00bc879872100ce017c88b805d006609c425a8f391e7a0024a1e90df059e025c8a6859f1e9e29147af8905121e07dc8fc896110be0ab49b287dd05160d8cb2588eb0831025e02f911700120c1c00180970db61f4c3ac409787ee20142e684a91065002601790f300ce00b48928003228e1bd4852946d120a499c02e8a73059e437c9cc902f006607f44878871012e04dc0a390708007019c308805f222e00bc879805d005a4494019809b05960b3c86f9107287a0024bd6834b214a40bc1e483f50b4207f48a685d71e9a242c487888910e2000c04b80e308c62f8a04dc06700be445c01790f300ba00b4892809b21be50f48528a730df245341fa97ad220d026e01790f322921c84033805f222e0174016912500663cec37e910714e60c1c3e490a5013640bc7bc90710ad226440a59131290e42f4107809f06564fcc8ff409f80ea0ec41ad837b055a12044618825122e5e6a04dc7c9069a01240a883b1028a12649cd8100813344ecb10910680cf44ec0339106810b1efc938406780be588488b405f805e43cc02e802d224a00cc169806700be230c43789171f0a026c89d81f5217a149c060406780ce437c016912509fe1414898872d018d017e02f9131005e43cc169805d010a159c04a40859516017e03390df04ee00bc87982d300ba00b4892803312923d4498490bd06b61014042891910e23e1402f809b013244ec85281ed026a013c0ad809f024e57da04fc06721be00bc87982d300ba025429b8a3b220d021601788c080cf00bc87982d300ba00b489280330dfa019c042886b10d248bc92d9267110e0a2ca1a83cb07a2027c0a3c569018341ac898409fa29a1c04195802d224a3d4c610926723f200bc87986fd04e212d479c8f3d20e2025404e9147065a1dc42b391310e4e3d44947896106c2163447f87e2812b43cc8a489ab284d021601790f300ba00b48928067013e429416980331f0a3f8c89d90bd0a4e44c401790f3220e00b489286fd0fa614dc9f9828b286a0f248a694390b8e56ba033c02f21e6441c169805d005a449401984ff0a0a143c898913b0e5a149c2b487d3217a50e4203914d286a22c48fc82ab0ace26aa017c02f05e2441a02fc5052f8500be0169125005e429402b8fc500ce437c883931f0fa641c402c805f222e498c04f405fa20e1f4c03390df00be015c7e2802f214a02140a496212bfe42f4485913b229a055c444817c80cf441c03380571f8a4c7c9cc9071026e40ba033c05f00ae3f140169125005e429401e872f220e4c7c3e9907100b2019c435922f24b6030488b809528f2437a04ac2d90f75019e3e99263012d017e02b8fc5005e42940fd81ef222e021485e405793d2441a017c02f0e5e00b489281b91f8a019c29b8523227644c42ef805f010a50cc88b80571482453438081470eb1019e033913b028e5082033c1b91f8a00b4892802f0bba263489885050e5e23148a382791e76177c042807b2866445c175809500ae080486f90711f02019a0dcc02f0bba14f429d935722764cd42ef402f805e06e47e2853b13dd06e60169125010a42f40a4890b128a051ca1095ff2276453428781f70b3e189a0a4c0c1028f1f4c88340c1805a4494a1095ff22763d3c8a6402f805e0302063d629220d0306a189106812b1cbc4629147222e00b48928f3b00ae0254898807f2c5e263499b856705d6157c24e914921be0304287913b0a4e575497085ef0b6e501423e83c1229a520c1ea902f06ae2972060d107118a451c3e98d6b0f524dac8a740958e5e00b489280330a0a441c1bc87d32c5245243ad90df262e1c0448987f7229900be01785232261) (q (ReplayFast.packedGroup 6 0x553c3b791570c4e18545588f23295d189ebc487f12a9e1dbc34983d9096a12ec25b84b90b4e24bc49a89390b9624a42f582310aa606b4bd08a208bdf0f6433c8acc8b9b145457245cb897612e4411869311f90f661ec8b068adb12ec25b856c8b271a6c2d043d987b22b7c33f8637108e53621ecc5150afa2aec57289df0b260f644d68a2c8b630e94a4f45158b0a14544e145198cf213062aa84c10b51145656685190b5a18c43148611096a16c44ec8515123624942de89ff049e036c2ab876f2a9d16f625a84b901ca19f42aa45b18b5a184425a84bb0cf216f449a85a902d252d42d88a0c8b7b14642d686310c2212d425c891d125214542aa80db01ca093c4e645b18cf616b430884b509760f4e1e985a68b5b1a642d043f7896a12ec25c822f01ca0fda2d0c681108e1af221ac4bb096e10d202cc69900b1167e2f18efc8b272b9430e89de8adb0d8ca2e4515896a12dc28a4443880a110a29ec81b0005149e26d84d9001a5d9a292c7f12eb914662be8aba89db54748e844eb89aa56ea228c1fd027d110e40d880d000510d61b1893b0bd5106606d923287ef247c2aa43e7846212ec25c8659115e09721ecc69507b225044578a0687b312ec25b81b50bd50f4e3f8978887a31a84a7243cf811a113c10543cb8b5a192c2d843898d662214ad9437dae16200c9d0437b81ca2814a6d437785da0dd691589dc86e7122c154836686c712e425d88fa86c327a47de432f8f6a25dcab1432d9cc6187c74243058d0220d217ec18105110be6395842d25610bce34786911a510bc6358868f0d2234f2177c6b10d661a3ca9242ed8cea5ce2175c0290342069c079974485d3538c38b958a85cb1d9cb8e428b87b61fe41454141828252ca0eac7070ed2032200dc01b03a9005600d80148573006c8c742b180361cca0d5c01b03550abe00d8388855b006c94442ab803649a2150c01b13f90a2600d89e0850f006c3f5427980363bfa13bc01b1d7d09c600d8eac84c7006c69f424780362c22116c01b1605086e00d8b008433006c57b4201803627120fcc01b15d5049e00d8126824b006c09241f5803658220f1c01b15a906e600d8ac082fb006c55e414b80362ada0a4c01b155d051e00d8aa88273006c54f4101803625b2064c01b0dd500a600d8028818f4c5441840c18b4600ec55c409f916613a204dc49323e502662db8642812f456404b918d059e402204bc2dd05a23f7a04ac7d10f92562a035c6752ed1008618d963c8037008400d4069a28a0b4487a40218b0e008202ed1e323ce1a5c02e825c80cf06b4b6e405f821e404202ed5091df901662c886290c11015e14995a680a707e40fa8fbc805f3c5c02785d6805b10d42178480801301840648852800700b489280032286002427f85030a2214348988fc5227600bc883805714fa04e2017c003228600b489280090a223f142819131005e437c53e9106805f00bc88b800909fe00b489280032286140c898805d0a1a44ec2888fc500a6085410d90bd214a225445891f9281243cc02b910680a700bc88b800909fe00b489280032286140c898805d0a223f14039850d2276441c02b815321e6250c05e90a50022225445891f9281242f42fd8569132500be0019143005a449400485111f8a143489d84ff043e28bc883400980a63f14004802d224a000c8a186f1005e21a4437926712de0ae4033402f80a63f14004802f0006450c016912500be14842b484ef09e644ec83880591efe513c85281ed03ee4b9c85e405f805a44940298fc50012000c04b914280b72b843264053a20e00240178003228600b4892853902a6149489d88ef22610026004914700b6014c7e2405b80b643cc165800322863cec16f82dd220e445c03490de80a700bc0019143005a014c883405b8006450c16b82d11f8a017c86f4009a20e00bc01680032286002487982d700b50026017802d0006450c00490df05ba016e7e280538a720dda004c02f00a60b2c01691250006450c3788f3b001226648a487150f4e3e24025902f2442428a029c0032286445c5358a7e80130b2c0019143005a449479d8017001a01dc038807f20e23f1489882df222e014c1a4833d205e40e400490a280a70a7415083e70d9e1b4492982c30652108a017c02d224a000c8a186f11e7600bc7e2805b05960b7c16b82dd220e445c87990df00a601a48a3806b0e8a25ac91790a3205e012c1a481512e063e22035cf3b0596000c8a1910705be445c16b90f305ba437c03491470f5a12a48a740698e160d2c7ad829f001e00341f382c724a61b6419484230581016e034802f1f8a25a48fc8099226201ac8838f3b00b615a42b38f7d012902660169125005e3f1400195672285025eab3913080d7445c0169125005e3f14001914300d225a44b797c523f244c44378a27217a159c2b4907100b2513c04a820115022632034c02d224a000c8a186f1258e019e3a5913100bb000c8a187151509016e02e805b21e64db485e40538006014c8a1402f805e01ac6b6402f80d6000c8a1806722621c6401790f3005a449417482f321be445c03497b113162982034d0bd00d2000c8a1802d1eee4492035c00322860b2c03590df05b6441c88b80972f7e44ea04bc02f21e6000c8a1806b21be0b6c88b89ef214a441c9c1914900ce44c438c802d224a240c4829267125a) (ReplayFast.packedGroup 6 0x16c1ec812504c65af48f6405b8386060402d4771890a090a3adc3a12d8916be3f885ae8e97119c1d84749863e1f0c3e5938906a61b3c151474787223f923a2c8f90d991cee37a86cc8e1332dc6268ed919750c7618e87088e674c3cad64715996e1c5465d47279c0a37146978a011ced1c6e1768e768e331c6407380e518d91c666d980e319451c5665a801d18f5052e6a7801d1b0100260a580088e23052c428400b8296002a386c14b10b91c260a589208d9b052c36646fd8296258a37ac14b10b11bbe0a5884e8ddb039436346eb89320c7c98d84528daf536c8268de08da3023c09f46cb8616030a364d1270d764472363c10f027621ec43e91e7124a530ca6d46c59c96206c61b80028d7f1a3c358895511061b0c00e86be8d8738acae28cb68d7f31ecae28dd68ccf4bb432090fc8cb306cc7ed463f821e12440468ee48c1b33bc00e8d2c8bdf5bec4a982ec8bb3125411888230e82043c18d8f6d100e5a3a2e5d569058201ec99c45c58dba4afc0134015ab12005491245a78d125f922adc0db04911456476904c8977190489e44b98d3a126c42389ad13a2168225bc49b0d4645fc8f644b5892a208c11891e723c64c0447a402f853a528c017449fae92434220cc8492a510fde42394e687cf55cc7834363914e267c77e970d04cf201c0d686dc848f13648ab870d105d052e58385150d1e091c0a58677097612e4adf95cc848f052c28a8677097212ec583868f045e208c47e892f04ce228c1b18acd107e12d47aa8a6d2fca5fb434287f115be4fb42d38a97048e0fdcbeb89c287a7126c2ad4363960e106428a42678296145433b822f097612e4411868f0cb1078e2c89732839b1da4419414b87a62bd450681e30296091c0f1814b04ce052c24f81e302962c1c0e68529096a12dcac492252b8606041b195a9019a00a403c911a86c71a3c4118a2d04620d8c2e58955107e0bc20e6c1e302962c1c3448611096a12dc912845f09de171441f83e7145a07342ca89d522350f9e3478823046212541f38363035a267cb18860a8b9f1cac2e6c4e10eb1172e912958b22aa1dbc78a87f101b656240b484b5097612e479391270d5223f49f8892f158612d425d86730b5d1716ac584b5096e48948aa911a8a53172c7ba85c50491138638086ff2eb9066e27d976e8297078c2708b07049a277c3128abb0c2256240cd8a2d2b26562425a84b7107e210478a958b15fe1fec2e7814b09ea446a270cae50c3614a2123c24713bd0f4602684e084cf2b943098ade848f188456f419b8d4216440c4819b048e3e1c0dc802909ee0f42123c6a10b221a1c119826724664d640dc41e383c62b945838515141a147c1238a2c8ab70ebc76b441990822bfa123cacd04621a243478823096a12ec25c8675048e23f441f89232b161dbc20c855a8b9701448fe950b2eb914662c886870a32200cb85819d25224dfc2ec45c5a2aa5d722b6c62b25a514ce12486892dd25d72294c24d13bd147e3508ff509364894ac480150c99146634485911006067431585d4886b06640934247897612e41188691276d061e2cb81d7030e2e8a0f1ca0d0a2a078c28c95890d1a12d425d84b702d206340c88181093e146c56185a9125e24e42f581ad096a12ec25c8247144208c421a451983c656240b48191244a036c28c8ade8a3b07140e78288893f0f4c24f8adb0cf22b1a24fc6730cea2b0a21acf2711f9086624d821887b31284092826483c7277c21a81b503c627ac0db89fb093e52420f1c435036a0f6456f8a2d036e06b4553915d2b12078c03c84b5096e446c2e29128886b145434684bb096e17ac4a08897086a283428e883f145a596422396d88a3b145425b84bb0d1a17ac43089570d6510d625b84bb0d1a17ac4a088af2e1a2c1a125c14704950ab624d82ac87b30f4c1ec8a03086a166c28dc6891fda09240288eab24ca1c24bae44358b3617741e984b50c8244721ecc3d90bde173433986931046166c2ee86cb096a12ec36386c30d9212dc25c85cb0ada10d449785a90b4e05cc0f793b7108220dc3fa8987130a25cc4b587790a52183427f87450a66146c28f851d200114ce2998ffb0a623ff2299c5330a6a46f2306c3d3096e18fc30691bf1ff6011ca85460d8c1a40148019319001a542a306c0732ece1832294c3d3096a12dc294863f236a46b47f98073263114a625a86c70d8612dc27f87450cce46b47f985292365199e1e986408b9b166c2ee83d3096a12dc7968f290b9a3c8a2f7c5ef07b1189e24d805a8bdf19cc34984b5097217bc06d8555124a4c1a2f7c6730d261ab433984b5097612dc4a98955127224c446c85a90b4e20340b481730fe209244fd940b13ed0f661ec8a128b9b146c31f45bd875e12c228ac3d315e90f6625a84bb0d120f64346867309da24d4498892912aa1abc41f958b0ede2b4c25a84b92de6156a1eccafb07a714541e985ef07b2284c341824f23a2036c0b48ad30a3312d425d84b90a3114562f783d90afa173430a8abe87a717342f785150d2a16f41e98627036a2792313c5ef0a2a16f434a83d3037e55bc55643d387b219ec25a84bb096e17ac49d893107a516f61ec857d0c2a2aea28ac5ef146617bc42383d909361454090956b15a6272454e80e50b7a5294a5545158a2a26b22f7c5ef0b9a1a4c41183d90b3615f425a84bb0972))) (q (ReplayFast.packedGroup 6 0x12020a5c029057255fa07fc1870869007e005814b0f0e5fb407f80df003e5f4c76e82570729037e24b97a4803f052c0e797e50d0a01fc3d68ba51972007c73b80df1daa282c702401f974a002c0e780ff029601fc65c822710365fb41d3878708c63e6c256847906aa4e4488682c1003e07ac2098e41082637845058d06844f1a940a597e50d0a0e9c33340ff839e052cbf286850cbe196c32e800b074e1e1c03f87ad0d4a2e943bd92a908f20d4c1aa828f05224e4407f801f290607ac65c82db08ce39dc06f8611044e02e419642db8c821f8c87e41cf8296002c47040df8e4e037c356414b80fe002c5d2814b29ce21643e441c18d22219c92f414b8016539c42c849b174a1a94005807f0f5a1c5434581cf029655ac3ee872710661a14177414b974a01fc352800b0d161eb438a8859093608d416d90650c821f8c824817502960f641dd833e82eb0e84bee414b8d4a1eb4345814b185a3a74741868f1565052e0a5817510825ce400e895517e637e44418a0e82eb3a1c6188e5102e218840468a0f089a224a005c8471d2e2e9403f883f001632e46e295a101bf1a3c74f400b908e3a5c00580df0e8e20fc03f8ba504d605d206fc00b0722037ca4f883f0382002c03f826b0e11037e0058391108a2e94135885c8017211c5d2807f1d2e211406f871b2f0232e474f868f0cee211422e8497080a07b441f86bf0d62002cb4a855a8d7f59c485a83bb1c1221242ad40df908a211c41f871b092e0b6ca4f84550742037a16dc6bf1971037e65c883f0f960eec1e48677065620fc11a9231067e0d0419e970b13e219043f18169226e435c88790270dee037c07282ef051a25544ac88b51106218c4b982410d821df4235876310ae1ed416d8d808e37206c65c867700060494702801d1d3d1c2642287ad0e1105d665c86771c1205d435841c19d3e1c6c4aa8883185e571471641758e4e39da005c67712a625548f38883109a497c086810b14f6381c6eb970d2ef6055c0e0817500152126358884912a6526ca9247cb9d2e1f2670487ad10a21ac44a991e724be381235fc6771d3e1afc616801d17e51c9e4aa888313ba38b2362c9f129d6100a345d7010f5a1c5407281cf9cea39e400e8df082570a3c9078359104e4f9203fcba50d122094095807f2926073c5e597e50d89073e03f8f150d1220cc095824d240255445d28825025601fc0e79589078753bc259869b043a16820e7cf150d1220cc12692012aa21a2491980db29ce1f2203fc8250256093434492012466211c422807f0e4e125c22e8895243e570c3f5883f2b12060406d8689046634bc0e78029019e034493685990cde1a2c3e58e96839f20fc0e795192e960af423e83c3100e4de41c6810900da3db48728d808f971f2c3588955127e3a6c7168dc51cee22bc6bf484f911a2e92393c07f108a211c344812b2466036c9008825174a1f2424c95890daf1a241198f01019e12041c0ceaf07025d74369973680ff04acac481812b861a249199201049a08cc079802900fe125c22e93c12f02073c882834d067e0d24ad791d30fd2212c40b84e1088201c49668d7e80ff04acae1958903021a2491980f30052093428d8845108e036c4128233174a1f2424c921f0722114c18f8481159e425410e8eaf2eba1ee40fc8a5f00fe14fc2c5412b8d1204ac42288330dae125c3e684b08daf1a2409597e5104a2f2c5d286c58e4e160c362412b90be1b5c427812b2bc211a424b84b107621a244198f150e0e48cc119917f1e020274067948890bf1a2442788330ede48cc06d8825174a3c146978e050922223a427c8471d2e2e9441286d710be3824ac486892466036c41f88471112221c24c82331e02213c067895512b24a2c49f8881027e21ac44b8c2d17fa2f5c60b88af8eea27b244bd5b31afd22260b486c51c1234bc44486b30d621f8c13d819d185e02347168e9f1c9e113cb09485f904a211c44a83972a2e126441f86d70d1248cc78080cf10bd225642386892466036c4128ba50f931f2474b46d78dae2254a7784b10966125caf08468912b570cac48689246620941198ba5108e221c24c839108a60c7c42e89d3090205740fc4887910e3a5a36bc689246620945d283a12a2e217441994e7069e1b5c34d84b32bc23c54a8b95890b423c2c97b86430a6e14e4ad7915e911f34bc7028e77021e523c32486c68daf1b5c069485d907e211c36286d709320c7c42e488d8e4e3a5a445c019001a069a444c95312b2479c440813f185e41340468d5e910f036c3e4486b97ca02346a148698f1a33c242fce9710bb3824427895323ce34bcb7d8c31209a394236bce0910a21b5c8f3895310b2213a36bd25f0dae2fca42cce9b10823a7a429c01f02ba5142428cd190cea156a427c71b0d6219d473c484da4be585c70348498d66254c8f3949b24be381a412c6890ff3126c3fbd1d12b8608023f5d5871d6a5d723f1d2ed1d2d08063519429040116be2d7975c8fbb40c41a691088fb35fcc2ab47d38f9a44223e5c6730cea39aa3e4ce05142234ba3e1c1030e331c64818460d81f600a2142c283050a1cea2adc60d1a6106460c8855a8017223c00547c18b9244f23ddc0e70eea0cda3d6c6770cea328a3d4c08d089e08223bcc7890f0603221ecd2ed0c824692131c6750039049674e94cb1c99016e250831f0866) (q (ReplayFast.packedGroup 6 0x40427a87510a7d23ae956860690d31c9c76d871510d2571a435c4ef0c1649049798cf08e7b0704bb48de68c030a3c36242f3a46e0bca1a3c3470ee220e2290c4f701010bce179872d06290bce18a88eb06190006422800081f707847a591d08003000407d862b109103ee00084670d4a191c2bf8001107e184435989551106254c8f384670d4a191c29b85210a7214ac252846108b60e8434f80fb021215bc2b1886b2bee248ca0b8f1f0e7a201c2f8866f1056180417993ed11dd0bce65082f32ec637ba300cca10d662554441895323ce23c43009617232a339a300cc911c46039430048f185e6375239ec60f0b2a5c844a0951506fe0c4439e88f0924758ccb9848f1852655ea435c1090d3e20fc30884a5074208d432681270be60a44415835901b6257a41ccc811986007427246019922283c6024343803a377207dc4670d4a0004323869f0a6e148429c84a508c2116c1d08ff52d8e03ec9c881e10c024dd4307866b12820d0c331c3112f5e491a300d391255e4bcc18896df27e903eeb63869f04661afc07d82f906861204300908127a91806119856129790d1e6ee896119fd0be634f831105f242048e8888b25724abc30742f9a5e65ebcb7b860e80032114000428785fe4a82000c2f90d4a0004233858b0b22116c34f9241050e261c2b182350d0a19ba143c46108b6119c1d08ff525b64b240f096c705fe459441392a083c34b6c9c881e080031294230845b08ce0e844248981000215a4afb8987230e182c32e86630cd219ac4a08ebd06464a0c43582870eaa0a4c18840019302212417c84a508c2116c23383a10ac643f409380b105223284350864d046a069441f832b0e4e1a3c358895312aa478c441883910561e0c3c4866f0b2a25043008923068e1d4402a84ef212e000487d4839824e02c414884ef0d4219340eb96ad046a0a841ac832301b6013429f87510eaa248c06492d30fca201c84d8839139623c24c0cff51092119c23082f9034a0e8441f8ca1131202c429782ff2542209c87e8edb21361a440e08c791bde37541bb8980931343f4b638edb01b61a440e086b112a625548f3888311de090c11f846b090a09740f98bee824f1a7c32681d7024d26162cb8a9912811fceb5290e30fe643ea17cc5a7046612942308467074221243449589244a03cc4c28591028e02a492092d3255a05842408343068e0c4417c8834930f57dc9204985ab86562435f92b9248123168ce88c506a526067388d2906f637fa4bbc4790961078676181e092eb505c166d18729ed05fe0bf82cd05aa59ba166d0d9059a43b24b9c2d521e907fe1c8831f29ea46720f4c1e91f463edc0ff8fbc830f126c13281d7078e061a4b8c66b128125be2bc93ae92db25340e0975b112d25ae89a82d521d525a611b925492cf4e44b4c4963a46e55a4a8082c12aee59024b0c691114a497a4a6ccd319920074667494b9aa607046674949ac66461c0d3494586aa1c2c1a849438b221afa304c69f0c1212024a0d72109010366014860d01b124eeaf292cd28320cf4016860e925b5794b8292cc92471654b908f6092430cf4a344609ae42181430484fb24890bce17986b112a6479c92f8d29003a349248fc6332481246e33b861f2fe9245e1da816f1fb9245633b90f10c425e3a487c6251fb523b6476914492171a1451849058f1a5cd2481c2131f8d23fe2c8860500fa4baa47ccd1d19da007469048f191e232ca477c8ef19021d0462948f1995e3dcc63c48ef98aa497c64141f5993a187c65841cd839a07d2476c5032265139671d84e51d251d8e32e859510621d8c41948eb8e0a1d5a46cc6770cea32a2462c04b253d22e65cf871fa7da2cca273c6a5117113969f68cc680cb069439290a6800b139c83584e500ca43d438f9073000a452a2fac5710be91c8e5d08b9d003a2db22fbc5f70e46140cbc84723a25614447dd45f7a236447c2858fb889e308dc7ce44d785360d4a000c02b0bba13fc001872309ca245c4b7891910e2244c92d92d30cba515c7f684d7008e03242b784f12c7e0b2c000894d117617dc86e882721b500067df902903fa000245cc647117123062b395bc917306945c7909f0e4b1c945968b1b02de2dea128c0290c1a094245bc897168d09460c68250916b0d541ac804f153122ce1b290ea912f1a44699489583a2071c44448938f06223ea26975c911b2fe43108dfc911318349124887878e1b6c48648858c16221403c860d2465221632e94028def06b437b486b8d9e1cac932853e90cf2e7c3108b1e90972054409884a90bf599c877853e90bb4a7435948518a6e0c42426c65d0b2e5dfa424c6a50b151f763598885027d0e3e18f838f2c991f2e3bc975c8f9315dc307477d99e25dba16dc1d105b51836079860c8ec71e244024727987a1884749471b8cea3a02209c67308251c5634f976f25aa1812384c6730cea39ba37bc78d26e91b0634f82532ede19a4acb895305e11afe32e85972466474407d81a68d17078c4a9465b80e6550a2adc4792d5a2a6221ac6730cea345a0bdc63302f5104e33a8e70880b0e9c7cf43d983a253c21cad54903f2297a177d7fd0e8e114c24c8433063e08ccac4922509020604107821d2a8a03cc01484fb0c150b6e0e38028844f19d45a28b0d1686008c31085fe839f071c0c08224829718cc0a541879532) (ReplayFast.packedGroup 6 0xe4418f84270dd6274c21195bd0af226c2166c499063e08cc240826b08a60e44ae18689244a56241f4896902b60b342fa8ace859b1a7c24c831f128219bc210812f0aea07e416689b088431a7c2ae8a5f0f422bc4990860e859b0f140bed2452d0a183a0adc69f0c1225043f68161103213e4303400182b63c3c4788001107e15fc0be82cd08420934205868514621cf2210c1091e1e18fc9e086330eda485422f8479282e3284210835105e206b47e689590106220409e476d92c6461c27786330eda247c305865d0b2a072c40c883509ea53cc91146f783a25984afe8480859b056c787817d2c66461c2b1810911e215fc3198001107e12a425393452bfa419c95a84810c7e27fc9128ca105e22564440813d010608a411581d303520fb44b190e482fb23c42bf84ef02b618cc7878001107e1bdc9e0896310d627940d681d1038e0b3444a8813095611ec210817d13fd204e0d6857f0426083cbab84210a5a56ea37bc8f10afe13bc0ad86330952129c37b81d31ed6102c114891f12965ad402180a70cd2165c54c80d903511bde41f800102b63c3c47884ef0afe0b3435284a90c66258c43589e5035a071c44a84210b2228c4969816125e64fd4336854b12420ae4872442199420bc44a991e711190b3613d86f682fb152c15c817d0455056e478857f02b509f6949835082b7056c000827d084255a403b95b1293e419c95a82cc884309f408488f109de056c000883f084256c4a4f91872c6618fc21c876d0816182cb988813102a25d4a0b87792506217c1ac476d802a1cf6b3089748c7f09ec4b6442184fa158c084815b000220fc21084ab08f6126c4ff885d0c7d108613e810911e21a7c41f84a508421cf4326840b10b91cf6478815b084210e400084690792129413e8563021220fc1958075002a57dcafe812713fe00ac14b8ca1244614ec87e87270d1e1ac44ac88810276036c4ea83592662209c0018feb0fb627bc046862112ca3ec2210c00108d21294223827d02121a7c0ad88f1107e1084326863f84f62742210c563107e06b403a95f72bfa049c14b89ff13b21acc87e895312ae17cc8f18089105620a44e1820702d2531a13ec8f109de1a7c0ad800104fa258c24b84ab0856107421493750c1e3eac335951484fb0004478815b13f613bc41f843904fa125c255863f2ede1df4305866b0b2a1cc495e84211ec118fe24b84ab1fea13bc0d6842d25a616444e5427d91e2056c00089fb08723fd4277883f10d609f40d692db2d1612ac8ba96c721ca43f423b966703c24adc434427d887220fc13e886a887314e429b975684fb11a40d6968b2d8e5d5c0f094211e9243f431f873d1db5056e25384a911e200040ad843904fa55a4bbc807710e656c4162918720ce1b3c05d928b05464b3213ec4ef095227f413e807500da066c30590e52bca1974999834b106909f625489fd0ac615bcafe8a0321ca57941a5833d0e0a24843b6875904fa1b6c969865d0b2220d41f78804940714ecb24817e8873056c47884ef0d4a129c25480010872258c21d894b0a7214dc966833d12d63d6421b496b92c64dd4a168999257a51924a5c69f0c16181c3be84310e7219acb34443b92c613bc34f92ad00f626649378cf127ea18143368539127510e6277869f094e12a441f89fd12d6102c435860b0c0e1df421d88130cba19ac21c92bd08fa252a4b5c9fd1fea13bc34f81ad12d6164434286051406077c40988150ef220d4999817f2c925792501d68b25b6439442f834b2e1527f629c85372bc925ae4348361a21e43ac4b582d306c1056e4fe883f0002056a4fec00113f6158c11a89fd13ff1a1495949fd9ae225324fdc83f1fea056e13d815a93cb13bc32e908125e64b4a446c9ad13ca5c34af58d390f2633d242ec709111a27bc046885c8c7f192433a86732ada10d431f8c1493ef1a3c9ec49ef987a2fe44f5c01d187127966f381c11a19223676d81c11119278633b8ab2929b36346c4801d1aa9252ea3f88348def2ad4358895323ce478c4a5894d0382355cbcb970d2ac6201c37b49df8b2255c24eccbdd0c4235ea4eac6ff2c9d13d627a872b0c15059e23e8167153127464a681c1112e355c2478d4a93872f6c5e9802317bd251602284631e560a8c3b0c6d30ec123c6422884890735a4c78780c2868f4bcc305415b9aaa070466840cd8c5623c2000c9c30afe270c277869f07420004255849b091211ec23c8477107e53b40ad8109230e03349f58945244a20ac2b192b30cde49946508595112e0bc43bc88f912aa1d44441883901723b6c1a348398a7e18441a3c83901ca0d1a066d633230e033495a814b00ea102c4e8415b87420004255847908ee53b44e184ef092e056c43586330c5614e429b96c7062a273400c89d1ae624e424e6d2af248e272639a937482b7270c1d08001095611e423b94ed09de125c24d847b107e06b44e4806f017214bc29c92432b1207840ad89cb90d243f24e4d6c7138a22540e386330d6a01240d482db0d0a152c95949c589de1a7c96d81e12b12490c95c807b0b2218acb7783150c0a1d4429692b12f25270e0008405109126b669e81c11c2526ae2ca8818932f16444c489810179264664b89a4931733d4bc58de8916b4bd48fe883482b71a142c895bb0ba2056c41388b49313011c02185d2930301bc03994e491e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44d487582d121ad05866508292800b451487086f30009049e1a38001074e0e840938349263e1d7c319873d02c24394115834b28be20ba0b0c001024e0e9c78783a10e7a0d243af834708c6128c2b1800713fe05821f5c6331e1e58cc1f5888509ea26ac92043eb80ea083c95a824882c318cc277869f0ec6490430281610ded0d261a381271e1e00041d383a10e7a524cab483492bc9049e1a38001074e0e84093931f0ebe10c439e83eb095e439424b87050a6e57dc27a875887d7001c1d383a10ebe13bc34f84a30ac614dc4ff83eb08d21d8caf1924088630e9c1d081270ebe13bc000869f046a126cad884af08d214dc1f5c3a7074241f44ca87590c0a1b6432e883110660fac4be4127868e00041d383a1024e1cf41a484af2bca125cab44349800e461c1d084a308620d247ae4431a626595a093c431068e00041d383a1093656c409384af2ad211a414b8f5d08fb31644a64349aad20dfc21140ffacb256c407f8468868f00dc000869f074e0e8435293f50cd2197c1a3875f09de14dc302933310610d1e1d380370d4a4fd42a58669068e0d242c580af05b6247a1a4c347074e00dc35293f50cd2000434f83a101860db427785392ede18147fa96a1092e10b42574347874e00dc35293f500020e84336865f0e7a20cc1a0834b259a3d7421189628357419c95a8350806f15bc01b418788ba118c25182130e9101265ee8d5b2b8a318201bc03700020124259404d9bda25846894049809a012423387bf1855013600080370092198402480370002061c02681ab0ace1ef42598945298906ae0268187009200dc00087bd0966118cbd296c708f20d4c0259656809b012401b800125e2266c02685671e5612ca026d2f113364af402480370d4a159c2c5863325a614fc2c89265009a5b1a0c3c0490002552a042c6211cdd012601b8001035612cc0c3975508d201243dc92bb010901260d5818700924c74061857f0a72159c01b800109660d2402293df068d0d2601b800112ee0d42149c8410c1227ba024c187006e00040d584b305265d5423483490f321e6c3de804904ae5fb2024c353254211f4024814908010d261498187006e00042598349069e095c4174349830e1a9401b81ab12c6162c2b3869f25e2266c1a485910c5618121a4cca11bf62532149c0372d8d061e0c387bf006e00043bd81ab06924e440c386a50d3e15fc2b38a1d0cc60a4c10d8ff503c256f43f297ec830f00dc00084b3030e1ca418082878f460c8ca064187869215842b386a50b1606ac9c8800102ea00dc3bd869f1e3e061c1a786630a724bc44cd89ff0ec618120c3c5670d4a162c0d58349272200040ba80370ef612cc34f8f1f050e198c02592f11336061c0f0840b0ec6183a143c041050d0dae9558354869300dc00084b32d8e0bfc9558350861f125c93642b18d4a56f430281ad0c223f6a0d5c5a7000206ac39487a30ece562a0d5d2f1257a00dc000830f0356562c1a78ac524461cf20d5d2f1257a1a7c01b80011e2a562c3448249056223240d58479095a1b94992939310090c3e97892bd006e000478f86a5061e1a7cac58689069e2b141a48310861f4bc495e869f061e158478a958b13fe2b1482e8804861f4bc43bd899b257a4eac2e08f152b160924158830f051e20142e38578861f092478a8351061e11e437293250af10d5e086810b0de90d262c58561015213c4306403786d60e9c1d08001257a4bc49d38431006e0d241a6939113321cf4419882f0d0a2014231817e806f0e9c97892bd06d600dc00086a52aba0d5c1a58833105e19743428805052e0b6c26b435787420e9c95e93a725e20dac01b83570ece2b1415887a30e621cf47ae8f2b02fd1d264a0891e86d70e9c1d092bd274e10c41b58349272252cc4cc8f5d0e790dae1d083a7257a4e9c978869f00020dac24d84970946258c4cd874906961cf441995e50cba030cb4584ef0c1d1d261d0849712c6128c1d3817f0e790dae1d392f1257a0e840008749069612bc39e8007106620bc989836a8e930e841d392bd274e4bc434f803700020d5c3b38ac505621e8c3988ff5095e1cf40038f5d0902030c3a484692d160fac307865d10611d2620f85390c151cf613d894c8c1332847538e7f198627dc7474431800253ba217c963283210c4217896a806f0e9c000847906460d0401b87a32ad60b32146ce7f1c1e282c6614037867a0d0419183a70742000434f8fab0c124af43d193a709f21cc40138ff510661974338860f2d163d744a640058656177481890e1109200dc27f84ef051a44cc4589267000918261a08323074e000416687a28af3182c30292db0b222132166c833105e1a14ad74001800215e4bfe82cc8af300041c88f1f059a1a942bc8575825e487c34f84530e8e0c7c24c894109020bbc1e0882b0cde15d44d89311110e071c3e44579a43e114c1c88f1f0e8e0c7c24c89410aba297c5ec873528c200343a484d7923e162a157c39114be0af415744218cea3b621e0c391063e2312166c00108a612641c8831f1e3e0b34240926d13a6108c1e081f913621e84116877909ad0b3600083911e3e23c416684ef04d6114c24c831f107e12040be85950b2e5c84ba192c525261e241a893d7045a036c0f0810913624c44305861112bd05f634f8421025e491430787ed133605f44d8442788a6) (ReplayFast.packedGroup 6 0x3d644908437251610bc49d91870cba501c41a41e1a21e3ef416f82d9226a435c382930a815301ac00080a90b221a145aa81e109521294113840b0c564b4c21684692e163c7c3c48e472ff507862c8869f04ae18ac969828713020782143d5e521ca1caca3c42578ebe030caf240a9907e01ac00086a510ce02a412b90fd0872191a12bc00100d620fc05488670d4a12a41b089fd0c8d02a65a786730151089e3af80c32ead0586035816083c3262405d41ab96a62d2c5a6826316ad05860008b54819b4ecc4e482c481532d4c5a58b57161e085a035c06b2a9602a2058c89700e902a605483a100d61dec35280b1019a0356205858a819b4eacafb40b180d602c40008175034a1c945d690a7017321045d740a980d6552c42484ef0d3e0e84035877b00021a940ba80b12efa02a4244849b2ee602e42c8862b081618140d692db03c24bcc964836b27ea42042e9876f17322d1c2a084c504ba55e42a940b9834a0a4a058c3a100d64eac119884909de1a7c3bd80a908f2593405892a30d0e102cb5092332c763c541e880cc81630e8403581750ef61afc78a958903964ae430740a980d64aa203acb45167200745a4406b8742545c058883f0742000403581092c6601d403b837f2d3e4ad409981ab248e3c7c90780d50db60f1c1a289ff09122e4c45b4075816201ac1d0800100ea01b4941969f256a06ac9078849017257dc2058b931292515c29c88270e46426c87e4075816201ac0b083a1062a21243a885630a6e02a4113807529e1089e34f969f1e3e1de441596fc815313bcafb8127130d01ae0358849017202a405883a1000214bc29c90fd10d6219c92189de838f49747818352835313843ab406b82c20e843528849035201ac319834910d61cd4b7b406b87420584255847908ee21240d494ed09de0004035840b139a00644459731052501ae1d08161095611e423b8849035253b423d800101625dcc244869f107e06b4956807b138a01ac923924304924fac39a977d10564ca4308862b1fb62d041138b4883530e840b084ab08f62124058830d062a0a4414785370a5a279443590fd04ae0b6c0e3822b112a152c4ff81a884af0e84255847b0002219c4e295bb24664b220b0c0b10742058417f825700da06aa12bc16108ce02c4352858b04ae14e4435425781520e8400096a12486165c297853913ca43f42e9886682c302c400081611092119c23095f7081625241d089230525058612b884902c2118423384a507420004277840b10d614dc14682e7139a222c15d82870be20be4149c725212d0a1e1439374851b13bc34f84ff0596148478f89850526183a035cb6b167201ac5b44257909213fc230846701620e8416580010d4a13bc12b82e705ea4ab403d8f4b0cc6491c9fa95890e264cbc3158725051a3e8c018909284af0b2c233846102c22124277869f09fe111c41f83a104ae1644315860505274bcc3f94257835a13fc1d082cb0002219c95c86b321fa255c2fe8089000656243928fa3213a081c94d41618d4a058423380b125b60a448c3800d07422124277886b139a2142058d5b109360e842558ff50d42126c32681d707425ab405882a1046a11844a0882b1a5502c6350849b0c9a075c2ad82570162212212bc0010a3e3c3c350849b0c9a075c2ad802b2d5a11841658257059248dc9238713109213fc14685910ad90a360d287251f4649f484e42579e1e3fd4350849b0c9a08d40eb855b05220e841888849074200042b1853713fe219c87e41618162162a000c00129ce001209ecc3d108230e207dc2c32a021cbc3eb40378f0e5fb412b8352800b058409e84ef006e000400284b30962125c07d9643093611e4231857f12ea1cf41f59757128a488a0b0c13d006e000400284b30962125c07d964309ae126c23495f72d2e15fc1a3828c827b00dc000800501f612c424d86a50b16461c2d3941708f900de34f84d7000a0004258849b006e058409e863309de15fc840857b0efa152c0e881c704a20a320b0c0fb09ae001400084b1092e126c2598469027a15fcaf0828c827b000407d80370d4a0a4c2c540fb80020014259846108ce135c2588497093603ecb1995f7027a15fc20587632e62261c65081610c2210c44b08e12827b00dc0008005096612c423c813c81f7000400284b309ae12c424d8479006e03ec09e857f051904f64248787027a5afa07dc001000a12cc2588497093600dc29d82cb09fe13bc840923323a21fcc277846108ce03ec4e6840b111514ee35284f58b4e162a26bc001000a442223ec7872fda0d541ac8479149212b2149d7e52fda5afc840870105250a36218869108fa2104146447d9c263a041bd8cc6886334e44208d3c86934fd4334854b0b1618cc277891f265e0b6c956942a868f1cf4ac586891e2a1e0c5fa81491bf61d7c29b84f48603191cbb742d19c76519c663429389f21d720a0c6251bd904f61808352824f26ac30540ff9c765c946634005874e0e8400083470212049c041883900da0014787863325064ad409982390a76061c09e887b23ce524c2579569091203fc39e83610d521a9c77288f929de23bc072901d20520b5481040ff8c7e45144b99118800b049c4f48347024e01b41d080bb230e126c00088392c9212bcad88469079255a407f823502820e9c002847d0ac614e44ff81610e4e)) (q (ReplayFast.packedGroup 6 0x27fa03ac67509de077434786b112a6019c2c08075000202a40eb8cf282fb1604000851f02fa18440dc847d0899019e8f191e70d3e565cb8680671df9075e33a868f0d621a7c0c3853519a9061e34786b112a6479c34f95972f2e5c34033c66900cd02a633a81dd0b0213bc249801d232a215c403878d0152070469c40a98d1e1ac44a991e7015201d4084880f2e1905f633a81dd0d1e1ac44aa88830b020004277869f0a3e040c0eb84cd02fa0a6427090270c56139c3ba818683af1604000851f0206126c33a81dd0d1e1ac44aa8925110613bc3528493003a215c3c6828724a2409c29c852b03ae04244af41d7846a3b9c13293f52102075c0ed85410a92152c014855906521dbc24088351d5e518c1f78054850f2cc47aa8b6283bb16040008675050e18445d78727135a06e62c892d308161a1411a849b03ae07744ff963b0a960ca40dc848109aa132c95283f10ba10a1e2c0800109de1a7c33a86b3050e2dcc7088d990a6b1dd40738187830e288a143c5810a6a1acc00084ef0d3e19d41438961175d0a1e4ac8863169234ec1438ce48a771dd40738a1e850f0a1c3ba80e7030f1e340c345358b02000428f84d7175e1acc4ac88810d3e04ec08496c88a6719d434786b112aa220c297801d19aa0f9c621452f99c23d54628452d803a34e2275ccf71b32320c34883e685cf33dc5448c8305ce37fa273cc65141e363a0bec17d1649138627080e501ce3192270d5f51649135e9f78b3501da2d9a266cb6f18fe56946ca44cb8d0a13aa150c2a11bf912de679978b1bc90be692782f888fb18846fe8cb11b7a0b84747444d97f22f0461c82e117d5110e3128e5e8877014445a40d99532036221cc5910ec50fd634683f4886f08ccb77442f890a245a025c04b0fd510b630992788857048425b4429892e4a2a213c5dd08850f4624783d0800b04d4002401f8002007a13ec453063e12641c88f1f04f9107634f91a087eb19cc91f43f38c365e321f5c44d13ad0f460db8f9286ff121c924436b8cee1ab206bc0d706510d86113844484af208c12b4149829220c2146ce59051a3a3a1a4c1470a650d1e26684cb0e750c562c38b1e85ff055c00442f9a69e3042177c5811a250b9e34886750d622554441895323ce283c87880eb08d6225c12e81af00110b662c088c0859319d43398c14854b19d45cc42a19d1e007474942938cea0a4a12bc31b04ad0a665f08f5517690a4e0768ab28523200441742878eea1eca12bc487045e0ed48bc420d8c4a1b440d5c67510fa220449289590ab2194c356418792aa56544ac417d9eaa2d62027c2a5009e012c124416180825aa20adc69f13fe5332058c51122f900de8698f112215000601b800129cd02be24c8391063e066cbb7896f17b1019624c8391063e0d4ca298480800300dc03297fd00ca00dc177883f0722000478f857480030004bbe8baf006e00042ae878d2bd62e2a032c065006e12641c8831f015e4a5c78f9209264628a2057c065006e0e44352826b015e3c7c34f86eb0816109a057c3911e3e1a142c88499063e12044ff815b02fa17d42b9855c80cb20fc01b849907220c7c000886700ca5dcc5c986af12a62ebc053d6fb168d01961358037806e5f9c032403780ca0e9c053803722ce000401b8f0f2ee601942d3857f173e2ccc5bf891b172100de0538065074e5e942598479015e05d43c3803706a902be03280010b4e15fc27340a7908a0192035c3bb2516545454c81df109650b2034c045008627c4760406580020194057824d2efa029ca49806b0c5a58fc0b081e11e82212487a8257228a01a416a82d721c244647e39109067a061a057c001172601ac03280a72926258c00081e121ea3c3c0d580af09de18cc12b9145175e2d1c16a82d70d82240c88c40af83c21d7c8a28bad0e862e42053c83f00ca01ac00080af0c5a0934058977d0d0a28c40d588490816095c0e980a7125a05fc10690ef13bd02c64b18497050d02be424883f00022e4c0328f0f0c6613bc5d78b47092a1c5499680b0814f12a4252845d08c63c7cbab80a7015e084c4c2891e850f074c4b19419129659fc305425780ca18cc277869f00d630ac058891f0c0a074c82b40b189de0194787800119e20424054c075016212542488b7280cb01ac05480650b22095c4b182272cc9095e03285910b3602a403580010bba07845aa90f5109213fc277862b08164b4c899913d251e244c48c922f10e2095c14884af050e126c24b968a852310b4234829705320fcc9ef9331214e3f1c7b3914484af13fc87089bd00d2308429a91268173125c53c4065815201ac00080b912c6125c0f084af044e115435f8064817302a4035800110ce06ac42480b9092e12c4a7781e1095e115403240b980022eb405c8256851b188432c4257815244f403589fd08d23d0421c853909464c4c4de422792c61a7ca0c842b0852183a0f0cbaf10822eb2066ce4707ea20ba054c06b0d4a02a406694190d3e258c24b95b1095610ac214841d0c1e19a433584812a2a0dfc7d593f4819b000403580a916aa03342c8868503c2030c9ed862b13110786352806b0952089c98f875f0876102a066c4a9000201ac0548b5528321a944b195b103c2030c0389697087603320f0c00110ce12a403580a916aa21240f08537044f258cad8869f094e12a4966834b067a) (q (ReplayFast.packedGroup 6 0x1e2cb1d82a0841b1894356895511063f3c7aa8e371b9e41941d28ec527720a3469c4005800a147c002849300561a3c41f85a72b161dbc2c382b106920fc46718edb179e039c106804d8afe01321f8ca01044e25821a4c02b107e562c3c287811e2a1a242d38233163e2d1c433834902923f6c0d681b31716125c22a881528590d265cf815b100a2dfc2a5817306525e7c1878b8a8563562c3c0876f0b4e1a7c28c803f086e09dc2a082b107e228041a48bea87e3338c67f831b01ce120c8ed43499402258431283158afe36ba158c591163e2d1c5bf8315265e18ac1584315900e205428a8b8a85f3124c411974c85cf161c00f429bab161e142d3804f1e2a1e0408085bd075e125c2599225254611a4144874f0576028c188400580560a6c002883f055a04d408186a50afe0b9c17c895085cf1a1441987cd203d0ab607380e518e50a6e18a849300561a3c411883f0b0e00045b28b332c220c6c7aa8487045e226444f888323ba11d48f388d312aa0ecc14d8b47046a126c24080d710ce1ab206bc68513fe58ec06b429b9666121cb228b8b2df2125c5aa84af08aa0cc41408b7e805700ac6fa829b00560ab433b867306922c645db8c150a3e164460f8bc9007e0b9c308871487df59f473f434980563a0401582ad0532147c1a4844306461c221a4c02b05362e6468f82e7ab3a1d02156c02b055a3072162d3812b210ab60158e81058a1a7c01582ad05cd0c8eac98d1e85cf00ac14d82c505ce0004bba842b1a3d0b9e015829b17310ab631084431cde564c1568d1e858b0a6c015800117323a046db8ca90d1e568214dc02b1bea00ac740802b183a161c0158e7f0046269449586b30c4a160472f42998cee32a2113cbeb0c4236f20eec3ad2a2d076e81881d581ce4ec20dcc497293e11543ea84ae833f19d42968d3c831714dc966418989de019a0c3cd990b62377a0acc4cb17a105060908d3c80eb326cbc58bc280d75064033405d87564782015c07500ba00ac17c405d80ea1a9402e8647005700ac42286850fa620ca02ec02b108a44f2029cc4328ce339a015c0750cea00ac30882f90d0a1644035805d09263b2434f8053100e181411a85772d9101ae0a089ee80a7014c02ecfe913dd014e17c86110d1e1ac44a981e300a6007468886251799014e0a08bc4807f10dc2a58685046658ec27c84fb02020d22015c075109219d4029868f0d5e2554492869f026a01d4352806b0d0a164401582332942474421b85192c7610ec0c492250a820a2406d804b09f615542ac876f2eba176c3ff810111fe260486b912903b61c4c90c81511f7a29bcbab803f24f900ae035867500a61a3c357895323ce048403a802b0372124ca7f8d3900ce585c0ac84f909f60d941d582c514e2017472c964513dd0566342868f0d5e254c03381e31e3e5112015c6850cea1a3c35789551106254c8f3882302421a7c09a85dd003a33d41189797030e078cb86961702b2201c27c84fb2eda01841d283ab058a0a64bc581af031627fc278823908fe11ec0a88029088a3b2c0158a750011056633a801d0d1e1abc4a991e7104604d42ee82312f2e061cb86961709f2018423e8541031605649db418b8d0a166c33a86af12aa24942a08549276e04043ef88350b1e1dbc43c93850ab101ae03a86a50c8e0fbc03a867500a61a3c35789551106254c8f38121026a01ac0dc81d7031633d41d2970d2c2e06bc0cf41b983722fda0c5c6a50c8e19d434786af12aa220c4a991e702421a7c09a81d719ea061cb8696171e1a13e427d81af0b2e16540c5819f99023d542738a5701d600220c5c1390ef20d541ac832315320a6c064406b80ea1a94323867500a61a3c357895323ce048424994ff00d60e941d5853300ce585ca0c88b280d701d4352864721f9014e03a86750d4a1acc0ee89550d0a249402991d1086e48942a080db0ab21dbcbae85db05cd014e35989551106077409086750316014c6628c3b1a76519c7aa978b1c72374472d970b1006502c22a83a5092e01aa0c5c67517f6262c2758c83092e0e94a338ddf2e16200ca05845500d71e240c5819f1e3e01aa029c05300ea07742c8868502421a7c33a81d707e2089c832883310621fec78f89ff288a15842b181d5136e1ce422684cb98aa519c680444d89220ac21f8c6b312b2218c4aa8883074a0eac054869107e211343b787b70e863632113c1dd044e158423ecf1f13fd089e09081dd03ae1acc4aa88830b2219d469e978b092256644f38227095611f424b84b799363d546d54227844e116c2308c9b28ce386223ec4ab08ee11e424b8c9b12c6519ca768e18889b5c2c16843f19b620f9c64f405380ea07742c881210cea014c3428bfb1316320ca338ddf10060eec22a94be80a71acc4aa888303ba1a141f8913d0d662554441805287e3048433a8bd1178612447ed8f55035a2fb420e83a51e3d077603a86a50c8e07741f7d22505cf054487e42879826131c61441dd80ea1a94323913d024204d40eb82e703ae01d4359895511061a943238053824219d487e83a50952054c054910f0922014c7ed41db91d618120ebc67513dd06e6359895323c6479c63f8cf3096e519cb868efd04ce376a03ac57f00e905f60338952815333947aa8c5480eb13bc0ee86750d1e1ac44a980670b0200040be853304661a2403a8edb12f6) (ReplayFast.packedGroup 6 0x1a947538dd3087b039c3ba855902761ecc2a08904886f04243c6864e85df0bbc4a9439ba3c6479cb0b956302121e34033855f27e90e2e4a982d903362ebc177c1891091096e1599581087a06b412d8a1a856f12749454277908a5f8413b82bf056e11a2171c1db20622c8c0768b3685b32f2c002411bae12092208bc117023600a2138d7771e0d066e0028499073a0b8c258883f0956161c0cd922501b6081c76d827108c244543b78d3908fe25fc3db85e105dd09c6002839b05c5081e28c843683370014171858729c60e7424c84ab088e12c441f823303365624912816901b603bc1cd8f49222a0fa4138876f0e2e4a0408d878b0da620641038581249d081e34886750d4a1abc4aa8957124a02242ac82070a8206b434f82d907150e6eac486892b8610dcb9892b9073510de1ce8499095613e4aa4811b070e158421b419b800a0e741718675293e066cb9895c32b124ae4344839b8d4a0c062cb869f09e216042af830083371a441ce84990956111c258883f0b221a1c27c91d1057a077c08d8169033613ec30880810d5e020c1cd455b99a20a0467144f9ae8a4a8c14442e385c63c9400244b792a625548f38883209a12da07fc3611ba613e49dc877b090e03b444f889d1c76363446988e502de0a0415280fe8a6b3da47aa8d9e85c700141718c531a7a1a3c2ad85350adb19d468695eb0f1a53522adc68f0a7214d61f38ce285c714d466385350d22161c002839d093217bc295895312aa479c8268c9923c63bf4403839d23ce5c340d6831f0632125441182311de20b8c36e84470ab5154e471893f0aa5156e471893f198631cc6478c610eea154e4ed95348a6b001429a85530d220f9c6e94553800a14e42a94555a99e16943c48f1f24124dcc09c811b27ad154e33a87af1cb914e609183828a6b1a441ce84990cea14ac4a9895523ce478cb7d8883209a5c3477e831f1ed23d540d688071b3e1b746d4452b8d223c1a28fcf691eaa335a28ac7870b4913e627384eb908a4ee2273cf691eaa368226ac95312aa479c441904d1ed23862266c45508a509f606d827c89971dd423f88d52a4111fe33a892b120254da228d5890466125c21489692e610d264208cc282931a7c0ad87e70cde052410d84f919e10a4e41b913880575e3c7aa4005800a37d433a802b000a0ce441f85870002384c5fc8b711b2e1a3c07382931902147cac58f1519ea1dbc3f8849506923774bf08dfd0c423f6c0d581b31f22379c3738d54869312540738483025a35543738de72c8a06cc1da844b114e22ac7ed88e3110211441f0412d81ce3e4409689ec85273d54149889f113a37f444088e520ca1a147c88ddd106235543f883ad0ef610bc6f343399c1e210470942a587ca11cc3f896eb067100160028671005620fc41988310e0e1c241a4800111b208ccb8f800506920a9446c851f041b19d43248c1d1a3e237c047820c869300ac41f80050e1219c441988310e0e19d433b847f069232a43c582332c750d26015883f000a1c24832829b000a19d401586a90cee32841a48caa88ff19d433b8439a9c632a21bfcc73028303940b889e1141e194c328889f113a24a449985592e7e16aa002c0051d020504000800506fe10e46e9847f1402132c663447f85c23a9a21cc14106fe0784015437f800a050421c847f14020dfc265c51f1a790dfe015883f000a050423f8cc708720c6c000823b06fe040c3b788330d0a3d544418955113e24a407387270d5a194c2aa84cb0afe0a1a265cf550e4e227c44080e70d4a1b447c8857f0c8e35bc1d6903a88ff00140a08bae887300046e94141800a050474042e98242314a0a0c0050282161c0158005107e10e423f8cc70466562c78a82e92b12489438395b9277a132caf097df085212cc1618759029a3f246c644cb907e562c78a87070f161da4344823302b511fe21c813d107e11fc71d80b90d220d8223fc691027a3f3c2c09198887310e423ed4e3198d10e61d28491027a20fc21c906527721c9c32c8e5c88731244348813d107e10e471d8f691132479c12e81ad1f9e1844920919886c339741b08dd288773d5407696cc86c3302c8264005805621040028e7f06c20004002802b0d1e20fc60e8b991b6e0c6c21d847d1a3e147c654848706fe1dbc4198685122a39ba23ece45183a08c43a088a711060be4ac88e2119521464737862112c110ee6db843b1a3e147c7738ca9089b04244ae443b892e36dc18d8493104608c43a0810f114e22ac44188dd2b220d9c65482a704661a24ac58f150f021e1421d8027102a052221dcdb71c42056cb25854b076651421f8c22f114256421b0c005005621042c38e7e869300ac1e98d1f046230741d784930d1e208c41f85912fc25f9c3428e21053636dc4198831090632a418d878102de5714080979f113239148f388f5092e1dec40a970d076612b40d68360841b15fc72f40058056001410680010692147c420883f027a07846e78cc30c120c6c342958306fd0ac6420813d03c236246e78cc305623e421a4c005041a0004015884103c2373c5008d38856345a443e420d841a0eac00284930056210441f813d02421dec69c8e590366243c158420d800a124c015868f108220fc09e8d89000e0834158c5811ccd083631286ad12aa2494498820d19861a24ac58f1529c61dbc3f8870725d2)))) (q (q (ReplayFast.packedGroup 6 0x1a3c30d86af12a6478c77789551666220c30d868f1f9e3d545ad8b5d08aa0eec91882ff16be5f84401970b07fa1dac92542ff9262220c30d86750b1a05c450795bf05c7153c2d442a1836209ac16c82ff0d1e186c33a86ab12a6478c77782a11cb200746f342a183620b6417f82e30cea0a84661801d19010a86347861b0cea1aac4aa888301ca5a341bb8a0f02d20a841a18e3685431154a87880305410b8e347861b0cea1aac4a991e31dde0c3c18f839105c62ca47e78b7508a6118437442e38d1e186c26682e2861f2eb400e8b7085ff0e9cbff81b085c72ccc7e78b7e85b3001405441b18d1e19d400280a90c360e6c357895512b2220c44081b102064eec171884509e214ca0d8c005015219d4347861b0d5e254c8f18eef0736343400280a9036219d41cd8d39003a33d4229831f07223c7c18789d308460f044d887a10ef106c633a868f0c361abc4a991e31dde2554441839b074e1b7c2958b3d01ca283cbf38d0481532e94005801f0f85014e02980a9024206c2142c329277a223a0d8c005036109f672d8e9d1a76186cbc541b19c1219d474f861b0d56255c04481b12ab6111cac481691a7a186cab041b18cea0bfa08dc483089e0a044f6833301b611cc08d40a980a6161c09080a882b3480c8e840a98d1e19d40548f0712a6479c8f1815907360c020acc0051a5e1a3c8268e4e81531a3c00294e301523c1c4a9895523ce478c49f818702b20e74a4f922501b606c4671877519fe156c19a41b1873a1a944e382bd09f2199a0acc675003a538c0ac839b19e9061e1d5951682b31a3c7838955124a254c8f38675003a04d46778a7b1b22585cb86877500c206bc91280db0ab2155c2a2811510ea1bbc26485811bd502a635294e30d1e19d400280a927521abc4a991e723c605641ce8d2d138e43f415e84f90c8102a633a8005244a036c0548159873634e2054c68f104634b45718dc31c064ea41188495063646549ff8e530d5e53fc40381ad035e06c408889550f2a1e5c36e893f1c56120cb2583310fc20a1203acd3b05b23842029c121000a014c28f8e09015234f433a861b0d5e2554441934305b201d425b84d508d6262c13e8242815319d4704861b0d5e2554441818701520e94a4f8158830f19d430d86af12aa220c4a991e705b23dc4084818719060e74a4f82d0830f19d41f38f69030e0e741c1949f1b41147e7048675197634c478383e712a625546e391e711060e948268f691ca2527c7174053800a38242c385750cea0e6c30d86af12a6478c77780530a56342c1f3801d19b215b467440538cea186c357895511060e6c297801d00a60e74091949f0706147c629452f98a214bc7b483a5293e33f22bace090b2e16946978675092a4ea4783801d112e215c4a989551c0a04243c691e71106157482685751929169669786750d5e254c8f184952f165664ab18e4d192a04243c6801d07ce37842ae8da48b2f382433a85a50b2e4ea4783801d12a625544418e05119e15d465c45a58cea34b4626801d07ce33bc29c8cdc8b2f19d435789551106254c8f191e7092e208c11884952e1a3bf40d688070dba1b0c00e8597073a3bc4aad88cf2df6111c2ba83191916317463687750aa5165e6eb8fcf18f5014e02985b10a65163e69e8ae91a1a20348654579823e4d5497e45759eaa3712295c39b1dde311a1cdc49526850c067778d0c85ff34f47098e9f05b312449a14005800a066c60e4085806a0bfa002c00504d60e6c0cd82d9010a081e4208e7e810b066c68f819b05b2081c04286a506021aca103c19b1d0200141ce8499033612c441f80850d661a94002852b0336254c68f8499073a12c491280ef107e081a295c2d9033614ac68f444399b626d424384428a5714ac73f8ca91c8a210433b87ae8a57125473f8ca9108219dc04297970676519c40381ad0dba388228ccd751b6e577471044438482345c0b483239006502a042c0850646110a21ecc491ed233e21cdc19b1d010dfe6548f691c41089e33a8b651b7a089c1bf438b8d1e0f9a177c0e70cea56847aa8653113e24a42ac87751d4d066e002826b03362f3c177819b05b204f21c2cbe91eaa2efa177c2d90d22066c33a86a505de0004358838512aa256461d8b2117da2494440886308790e16352819b05b20bbc33a86910d620c061cd895285df30f42958953000a25544418499073a5bec18f83250d4a0ac4103c2072b861a248f3970d035a019c27d830100510ac65f58f551781066e0cd82ef05b210c2096c0e71f2204b40d58cff2fc23b6a146c46115cd066e16c800507160bbc41f819b00020c9c7828001070e1a441468e5d209a22ac4408f911b190a3641f80010cea125442082b1051a562c28c876f0ae90c9e41f8877070e126441f83850466562c78a876f0e0e1e2c19384290aea38ec0968d8c8aeb210471b812d1b110e1e6e988411b9d0e1641f8103056212bc6e984d708aa38ec070901b0502363213bc39f0932040413b879d0e9e0c441c3838500da4b8c192824a8ae70694809438b85de066c16c81e085df0bbc138c52b04e10bbe1c5895910c622044aa892505b2066c33a86a50ae610f40cd800105de338a2b9c2d905de34e2278c10303aa13c41cb901e89e3338c7aa8f91187d0e2e177819b168d0bbe1c582d903360004177895512b2218c44089250cea) (q (ReplayFast.packedGroup 6 0x42472e8cc706723aec1c181e081ff0ebc9dc40cd8502012615490ce807b0334029883f007a0124026c6890466126c1e996592a8e3be48bf8f01244a11a499c80cf26350126066803d009a0014029883f2b161dbc02480ff00fd0406ac587811e2a09dc76e40ff8c3619d46e98d3d175e06d44b080e71fb606ac709848d1f223b7472e845b1b19012641f800500910136066803d00a60014704883f1e2a1fc4ac5876f0cea012403f861b02025f8407f86ad12a625548f389251262281c5e58d2725d20132080c61b00a60014704883f0cea03fc356895323ce23a45038ce319fe04b41e88cd10dce343207fc61b0cea0b445a340499e2a1a2435283af0b7a52ec8e884b3244a570c24b85c92bc203bc0f2881b0536222cac7800325da491c85b90eb15d2286201ec005019a00f474f868d0c3619d40a08dd2807b00f40028053019a03fc30d80530d1e001441f86750d4a0f4c08180492fc2190411382e720760eb40808b3302e63182080c61b0cea00aa024c0530c361a3c41f81010c361a3c33a8c731666323c356895312aa2564474888311020f447c88c990dce0122080c6752f1e14d207fc68f107e371465c83d3090e3d545d2889f113a245444088e51f223a146bf86852fc21b9c4188e2d1c9e1fc4217403d800a014c06682a50c361e9441f86a5026203fc26b8103204e1904322859b0d0a13fc41988310f0217242e181012026408c3a6803d20521bc426989091352210a07fce09198e20fc1d786751a7a0d8407f8497247504c630d80051c12014c41f86a50262040c10097e10c82089c81382e781ce5842150c281203504c630d8e09107e1a941d782012fc24ee432082a115d2206c2c790cb140e203409888a68403186c33a86ad12a625548f38883140e0802152ce9f107e19d43528dc51a5e32e47aa80ed1132227c44e91e711a62394b228e4f0dce35fc15283af073e213a152c497090e4ee42568e2d088e0a040b782a52e4905ce2618f90828300ac66340cd80a60b9c17f8053107e08d4762849b00a620fc1d387872b161a94259800529ae1a1432092ed2fda1fc433a8173277205d428a80cd063e0d6407d931d2a1a35ec5aa814118c105ce34686750d5a0c3c6588173191d0c3e4aa89311106254c7b4825b1c4d0bfe41f8ec5003d0bbe23c970e85cf0b9c029883f29ae1a1400286a50c824bb41778d3d00a620fc00281b501be079485b42ef907e535c34287872b1619d41778d2718a605042c38b4685df19d4168c1b5092a3f6a15bc68d251902a6002807f015106761dd819d25224adc22b837c854307944dc83bb08aa5c5c1d5877a84fb0cf44f8425b845e16348788a0f02e20a82100cc531ed233fa0d8c325056d05666638f691c7504c664c82ff1c9101d683284ba80a7014c098815905a210ac10082ef0cea0014168807f0c361a345d786ad12b222040ac81b1061e01d413e8d3d0cea186c34686ad12aa24fc9a1978b08e211ac3dd8daa80eb118433a861b0d1a1ab44aa8931127e08cc1dd8429256e0c6403a8ce51a7634a40738775066a09fc9f296e307f501d624b86750c361a343568955127e254c49c91e724fe4d0c0da846b00ea1eec6df825b1b3101d60da84970d1a01d4748825b872e12fc12d430f8cea186c34686ad12aa24fc6c58cd3061e3522177c00505a201fc5d78159040210ac17786750c361a343568955127e368471c8d01061f14ec9a142ef8cea186c34686ad12aa24fc6e98d3d1d4e1dd4073848323be4d0a100c30f05a106c67c88dd283331a243fb4159800a0b4433a815903620ccc34482ef093647440cc820085df01fc30d86a505de0e8423093490ccd0cce11984970776489419f949e83630b445d78675000a01fc346861b0d5e256444096f32b65056600282d100fe2ebc33a868d0c361abc0d886750d1a186c3578957011238ec6c6868902b106c64ab808903610bbe669978b1ac90566b7a8e5d036e112c0ac41b1811a38ec22781b1041206d469e42d1800a2ebc1688333198e0bbc6e9433389ae0d0c1998cbb0c360e246318845075a5f72199c3331eaa283cbf08dbe8687331c33a84e70667220c4aa92751d3d0b4633a8baf003e186c34686ad12b222044aa888305a20b6616c8cc71b1a5a341d0817508c205a430042d9811a331c072813e85a3186c16842a18b5211bcb07413180a604c434487f9061e0a8416c800500fe0bb44a991e31dde19d41cd8d0d000a01fc33a839b05da14b467a895910c6220430d8d3919c6039c7c8877512be334421b87b285b30c3c176895323c619d4002807f1dde0e6c2968d0d2b12570c002807f0736125c16c8cf4861f001403f861b0d4a0cca0b9c17307e50a86002807f0c3619d41cd830f0856001433a82a100fd0cce4228f1506471f04ac4430f8d12001403f85a72b865624187849b04010c3e3478675168a1aac4a991e31dde008c59e8b39092e0b6618f82af12d207e2159c80d0bd90a861cd8b468363082c1048169035a189a098c05305b219d4347861b0d5e254c8f18eef054206c4187832319320c3c33a868f0c361abc4ac888102060ccc6398f910cea330c630801d0eea32045118397056604c4b674333908a296c63943238cea1a3c30d86af12a6478c77795a11b52186c33a868f0d5e56844aa82ff11065a340b483771b3e0c8c6de430f8cea) (ReplayFast.packedGroup 6 0x591a027c6892a5a013a08dc77502350cf605a94c886670a046b0411f87260c7c08f432787260c7c90883512cc60552191c0f102720b6c050822886431a5c24981bf101a11b420d89a308e65342173c8272d9507266e082e11969070e18b83210619047e97e86d50942047c0e181c90af204e417343218e5e574a187c11d2e5d08962c0863d04490bfea718cbe85cf02cc1cc815485b3060c0c9802885a31a24900824d2b16554478a42c78d0a1214bbd824302d2036c2ea882724210ade32a825c82330c8408c42b388f211dc1d1846529d90aae1708e0a84eb100c413920a84e709cc13a88f485371a64340829b0b410a964068c0c8527093cbc4954f0e0e211c3408f010e2e1e2c06780d10dc21d9c149428b898e41120aec453063e126424092252b8656240ae83e9072a183213ed30f29b501d661a858300e9099607696771ea9050e073877504ca105a03acc3502860fdc13e807518362efc5fb8c3b2a9e1dbc42386810b0a2c7414588a70e822f3411a869d1e6e5e8425c829b0d790a2e0728883124a27746009065184a15f42ab84c7181d01d660e858504fa050c1fb954f0ede0a2c2b78f3700ea0a9458f428b8b0a09f40a183f7051501d65e18b2117a219f40728074854b2f3c34b8bc106f62fe2145c69b2a9e1dbc42386810d7a15f41458bc3164219f4072807517a208d479b97a109720a6e2b185f28517211cbc4954f05160e841a0834b2f7a50845ee80071eba4b3421184a321d211a2145cbf90f26440a13ed54f0286093c1a69783092e211c25994f907ee211caf082ab296a093c11997892a9e1c1c340869b0f8e15f478593250422190c4a481cb25e251149ba4143af12553c383876f108e1a043c586e10ece1da40a18c1b17d209f45fb831b05162efc14cc487087509f60a18c3b17d2306caa797890e0e1e2c3b587670dc21c5c423868109320a6c58e80e704fa0e1444c889f23ce22041358bcd2c2e04249eb83970afa04fcbca8bda84fb09f41274143983a0a9434088472a9e1c5cbc487070f161b843b387690ed60a640a142a5983a1a04423954f0e2e5e24383878b0dc21d9c3b4876b05320a6c0818101206240b478287ab0eb240a214dc84729750a66127829384fa0a2e15594b5049e08cc34d85850cde1f1c2db975f286e55342cc427d84661264a5d84b1095e5c0c9be82c7071909de7c582658c92534a0ecc6070c1616544cd81d884b720d4b85829483330c7c24e96aa82b319f437641018202039c0728bb282872fe45f582e11781040658580ed162101d65fd86c71641012e072813b23ae277201ec6fb051500ae0ac8005005600f413b8e76807b01d40158207007a012c24d8075033200ac14c802b1cfe048424d8235056e254c4aa91e31106008c12d8455077648c40808143041b2e647378db71dda32a20a1c02b099a37d2080d70b10061dac1fe83452495014e34288032e31012e03a802b000a012c73b82070056186c34781430c960a9413e8d02809701d40158053007a081c0158e7f0c36083402581011322008a080c20d0c3600ac3848df5033a04047788292809739fca7192250e1206740258265134a22b45038d1e84cb061c0118df5073a1462029c075005600f410382650532014c1cd82b712a625548f18883004610f467684cd0885099668e8ca70cee0e6a106c39b020300ac68f407580563a0403a804d00ea0994338802b000a39dc30d82b3107e1c2468f883129ae419414d8e21173206d450387ff041a22a40278df5011204043d48d74856700140158e770c3619c43528845064620c2152d6811c890a4e0da8a07115238846ba8b9901121ea213eceef036e0aca132c15900ea013401e861b00560b4468f404d908a169c026415980563a0203ac02b053201d401e815904ca126c0158e81005620fc53c8277884e3912132c075007a05640158ca907a63a0441f861b06fe38845cc8899113a05bc4748089079e0f446ba86e71c8901d6015803d04b60014352861b00e9096e15b895511060dfa0acc03d0056236468f8e810c360b4203ac84500e9050e1cd8d1e80a732ac1cd8c48807b001473b802b825a08d401e8053107e126c01593ab2cb232b4ac58f152b124894ae1870702861e2c132876b0902107c757414187421dea098cb3510822cc2015c00500a600f409881410cea21641c382010d1a00aa0a0c00500a600f4098812d107e19d4762801f0d1a050442086ad12aa256444188810cea078416c8158828304c441f8ec5003e1a3433a86ad12a62554441893104023da412d8140844f48c422a827d277108061a48cc683573d546e74173a0ca36f2096c03d025a05cc0d5800500a6216441f958b1e2a1c1c3c581311c1219d4356895323ce0014704805308623b847b8904d091212440848e5d06725ee41ce832703c106ae01e812d02e6014c002883f2b163c54383878b0ece1b8438b868902620014352881723a2000c2e4829282e700f40968689000a014c0988e090cea06ac0b986ad12a6479c2188ee11ee2413424881091cba0abc19c41aba94201fa096c00500a600f40988e09025a216433a81ab0d5a25544418cc71eaa0e1a0d5c67502e70b44218412d800a014c01e81310259050674790651c6d04c630d8858825b382442c84310cea06d43568fdb12a625542358491092a12348f388831ee2))) (q (ReplayFast.packedGroup 6 0x124418d84831eaa22648f391e311ea5c341d983b9076e06b421f8807107a1e5c3ca8110839306fca81934a838b0714b3d41a1876a0aa491381bf2a05059e4f6948b04850536008800d03d504ae095814d05aa0b7c7ef414da31a0b4c8044139a26e3f040fe90a0825746ac7f782d72305046684f908f03ee3e8a07bc05109b9037680191c305ae4622035ccdf069233ea01fc121007d019607b92e4807f01ac01f83a500ca0c7c22984990aa9019603580dd02325f7c03285871a6a39546c28e0b1d420fac75240f983da03e208cc0dd00ca211441f8118823b258c87141199caa34d475281c91d41028ea7183a5051e118409586c501ee04641de80a2823311841d294ed08f24782051c1a32e16200c1d1812b29d204e41df80a30ef20aeca8840dd80d616c401f40cb90065c2c1fe8f1f068901ae0908e3300d62f2c06e8065007e538c0658cbf2da601ac24c831f074a20fc7528119076a34d485d82a723c904667218d090cfa5becba840cb80d614e401f406b80d6032c719803f00ca5f943388787074a5b4c75288231c165acc17f8e55076a0462065ce3300d6019406581211caa3a8469a83510391032e032806b2da600fca718e0d198239f472b96b30cfa04841da8cc1090a34dc7b481b31132479c15b825880d700fc24b806b108a5e92035c1211c66125c01f94e3074a01940358447095a39ec7058d351d423a9465f883f0cfa5594b418f6880d739ec69a803f29c632fc032867d189e0cac08e8ea506a23da444c91e323ce125c411970d2ac61254b0b8efd035a201c06583b32936111422d806a81971c747b4889d11ca47740b784852e4a0f8423a826f0df61f6c065876506be0c720a3c00d0341047633e8f691132478c8f3834301ba20fc08e8a071c023dcc74a411d9c1a2a3c74c411982de12141179725048209fc44c8fb306a503e6a1787e280cb00fc03283a900ea2114141954b05de12c2078c3b5210d019601f83a500ea0194259846301b9019603a8ea500ca118c01f83a5242a11dc159849b0e8e0cfc05593eb1222031472a8ea11c1634d46c28e970f260aa419040c5a61a03140508138818b03c498682db12c60c3c09c40ab904e53041fe83ff069e060c08c8029014204740aa4065807e02ac07b8075067e0e94062831f0932487c09184bd17b200642b0856b01f20d04aed806481f30c7c3c4882b27ae3c7c9398480818b02ac06d883f00ea3a9406280f91d42048401f8075067e0e9475282ff1c66382c69a84850f2655940a6899f0632220c0a394ab1d15051e342825a81f33a8401f8ea500ea02ac05984670242036c41f833f1caa0bfc73d8e331c1634d4242867d076a1e4c34b9565029a267c4d28883115a52ac1228e8b02d208ac110862d035a3064130835d08350316090883f007e0cfc1d28789069e0314750834f0ede39547198e0b1a6a36141da879308924a9c07c8e970e7e5f2c4b180b51bf5031623380b3038502ae01f8075064e01d4752834d007e0e949f5846706b20d542c097cb0ebe02ac1b081471d4102ae05580a1018a084c9a388350cba059a1b0c1550ade45021a6c83f0ede3a8403a803f02420cfc7528e551c1634d424787930d2e48721a0c3a5063e487c14a4327a43e048c193433f874a4f0217fc2ff007d0a0e42297d68227088405996fe82230c6c241843b04ca585c3bb82830226044439d41e38c5a078a01fc587007e3a82194cd59076a3582155c71727490a1622a83bb23521d64b02872b004d05364118d351caa08c4ab184952a81051e3c98e0a82370be44cf40d79c1a395c1548d86807f048401f409b81ae3a9201fcdcb013600fca91803f0136117c08d40d790363064001409b9a6a00fc06b839d093252ec90f883f1d4a361473d809b028e32fa06bc14d01ae3a920efc329277a474a0a6c03f2782009408d403f9b9634d40ef814d007e5ae47528c35050a3954b2288a7110632fc7aa8e7a850b30d434b8499073a3d24ac484ab02d2111c72a81b3067e48a20efc03f029a30d47528e552c8a22ac46e81c9107e5f7c705889b1b090726b2288ad134a5594705414d807e05347528499073a07241a88e3309063954aec8cbf128e39ea0e4ce3304661264ac4838109020c647528c3510465ae411884831caa0ed4b88414d9d4a00fc06bce331caa5d4c705403f892e00fc22a9559007e035c08dc2ab197d035e012949e807f00fc06b811b1c65051e24387751eaa10ec44c83192df5046e752839d1de201d408d86852a5e57746c2411b834a0f7c84b40d7807e3a9403a811b06a21a5c24b823101ba051c0ef814d075612a40e484831e42035c24083b3134e31f41a08d5083bf06941ef9097075612a484c81c9889e36120a6c4830d2e08c478f80d709020ecc4d38e0a828f387c6ec82e11919046e1a88e0b0f26571c0da81c91ce500fe0c3803f073a361404dc49f050238ca01fd22501de30d4ac4804f030e0d34142814706a2046c0ef8e0b02361a5c24a831b0f26559404d89a3021223741b482a72b1248940778147007e102c040875f2f96053487f411b8236382a1a8c83f01b9046e3c995652b8e267c0da893f11c638a4739811b1af90a16912828508a10d3671a8d87089e0a0424f90d309520372155c2ab1cf50d060b78281068242621a4c28119990d0e34b952a86835274869433f8b02) (q (ReplayFast.packedGroup 6 0x314089801f067e206c00181251cee098c74f4113873604b461740c586fa00840328d2f018a044c22f819b1b8632dc18d84871eaa22644418e9d10b212d41b18e4c8337117c6e2826305c232ea089c12d185a098c61840c580420df40328d2f018a216473a8db308c6117c65187ad03822e9473c80f5890e19dc34882310f26008c4d395c7133e0ecc0d68883139e044a062c39b00cb03d403280c50506066a062c02106fa0004062819b0cea117cbf0819f035636f45b289610c3e0c520d5c6910cea28047aa888312aa15fc83486ac833f02ac5994131820619d40e08baf16662d940768f5520862264441970706c62e2a062c19b08c6031441f81310cea117cbf08d3d0d1e338c6298d271eaa220c4aa835d0afe344a062c19b08be0a0c4228001020609c44aa888303b64eea032c0f50336118c1be819f00ca20fc0628131877e0002062c19b08be20fc248869108c60314a4994a904020e1c18d82e11eaa121c1328899087609fc8f3876f04ba20cc0d6865d12c6247c3af817f1b1103160cd845f0cea06ac1e080c5026106ae420827d09ae2842062ca0118e102ae5008c7280cb0df407a80210336118c0d58001067e0e9490a84b308ee11e415980ab00ca03141aa41ab8336117c1dc8cc3035619d41d443b98336117c1318cc705c2374a13ec26316ce0b8459a419f81ea0df4010819e841b310462a8c5109260c3a07ac00507720df407a8207107e5f5c000869108be5f84106827d1731081e1038e80878307841c3810f12b903d607a858701ea00141be83b908be5f8465083c081eb00141be83c71cfe242c23180f519420f4410b8e8087a316041ca43cf9d1e187c73340f5a61a063caab80ef01ea0a2416d80a104410f1e00283b906fa117c1e3890b19410f1e0e08b97003a2e6a1e0c1c117310efe1d284b284bf1244348825f2b3222b433b8673134a32ccab28cae8773008468f43b7871214b21d4c88312aa0bc21d1cd3d042e34e21cdc02b182d0e56737861f1cbd0e36749861f1cd10e2633b867318950e16a1b93f4847f03ac0bb823e870700ac61741d583aa347a1bfc1bf1fb50df606f8ddc86e71a2c7834361901a23ca1aec61f0d590d4e34895a081bf0b540108cf501be0d4cbf08dfd0c3e15fc6f6435386a6381417f8613216a37f21a9c3391c1e117c6408e1306ba242c1a9435d8cee1a445b897970d6256844a98d9723ce007c2f1970c81bf117c348836105065f84422835d16e21ab44a9895523ce220c1a780df003e489c6f3436186720d8422f8e051902384cb408677092a3b3c6f3826706750da69a0908110690d8619c845f12160d7434884630d5e254c8f38e13092a3b3cb868807035a019c36e92371bce5c1cb43435d8cee19cc63c4243910615442a6824308de23ea1a9cdfd0c3e16046f64351837e5da213ac1bf2195008601082751e1e5a5417f434f990256b46cb4321a45656b213ac2d5004304840108e3b00420c8400f827500025a541a6c81b0006203470b4321864200845bf432180420c8424d8c8f0cee367c351844d23d90c86190883f04ea5964ac4917f041e4ce21a4c4672a610c8613a8f0f08560c842339659001600841a68c8e86871fbc1e34321804209d478783430856126c1d884b12782002c35191ed02120d34190434380420d2442281030686323a1a6c68d2b42367a1a4c2750936562442297eb244a596400b820f2d390d0e81880e501c6366a190cc671922315c642831b1dde47c41b942979c76210471b427580420b4a10cc955085905d63a187b4808b4fe48724021824205d41908045175e01141a1849b2ad63c3c005921508c62eb401189a11346218446e86a32d2a19348f68b8b035a042440680211d522d941a48b9e815b109c5c54045893655ac41f92151e1e002c2318677069a01141a495251dd2256444082190d46064c14b91ed154a09d2022c49b2ad63c3c00580450cee0d34346883f242a118c1d88219032602b411586112b4a374a022c677069a126cab5921508c60eb43e896710b963634af2817f008a08621a6c01d084e0d0cb4a8e588687126c422956a8643117c663845f093655ac787800b0d1a20fc90a846306860e9c11389a512560d241a283208693200cb85834b2c550d163098cb08687117c24d956b1e1e002c346883f242a118c422822707622694495821903265804056880304561844190cca10d5505d60ba802b104a2f02143c80d1715089e0118cc282eb0484113802b163e00ac41f8327050e1a3c83280050cee08ec35292ed0c82307461386ad12aa220c158857f02ea304412380c317ba02445d34287a0ca00ac00286770d4a307c618868d06421ab44aa88831eaa2fb42bf81750c82304c123828701862f7c0488ff2864f00ac09e422780560c9c58f868f000a089c00f8341ab422f92113c341000a089c422906525d9089e1a0868f0cee08ec8ca86af101a25544418c1d2d1a05a442282b1044e30321a0c67713d50c9e0158b21183e0014618868d0cee1ac44ac888101ca231a190c61b0c2630a218ec6131c4d0c3e34787930eea487217fce051bce109c70942d580562fe2169c02b18050ade0158b1e854f36f430f8dae84df3a4c6638eed1ba509860158bc084b72034777893d1d51096663a8eef18d109165d08eef1709084e1da848b2c964f1a088c6971046) (ReplayFast.packedGroup 6 0x3d476a86770262037c0298283074503d61e48013018a0894309805304f211640f281310bba037c1418e8f01ea549213cc3c9002603142ee8021036208960f283c90026037c24881310cee03142ee80530d4a3ba419d8955035a220cbb2816908c608920f2c1310b0e0f240298131002603142ee818f03ca037c2488677067606b4acc810904f109ee2c0863c84f311641dd94930dba4fa40c3895b0e725064173836883cb0f2400980c501be124433b833b037e36a20c9c73324fd04c61e48013018a1a342ee802102623b540c98ce282630f2400980df018a19dc098827b00a611641dd82b2826319dc11d83c9002603142ee802102623b54774895312aa478c4418301053104c61e4801301be03140f28021108a09e41e4805308c6004c06f84910cee08ec06285dd004206c4098833b037e2e0a13cc6770bba06c4bba41e58cee08ec1e48013018a177401080df04f20a941e4801301be014c0f2845907760314159c497090e177435282b32a4a17649e142b38cee3ba4bba895329362eba152c3c90026037c33b80c504f717740c7977516c9079633b823b0792004c06285dd0042037c0f282799daa0edc774895511060a620fac0130042338a0f2c677092207940fa8353171507d633b85dd0d4a06fc19d83532785079624885dd031e5dd419d81bf16b9064ead28b468027004ca91805282fb18440d6953d138105de5c695a11935004e96c801282db08ac1108611290904b6277817c808b576464c401380a6004c022812d032e4194b858803267a100cb1b8401043e12a423b83bd0bae597402381f8825b004c02986a5025a117c0b6906903ca4f0a0b6c12d00a6004c022826b06b65df45a386910d5e25544418b9f166626fc5b28b8b033e2b64246816d02ee064a0e8d70d0012585a096c05308be04b20c1c7cd0faa562a096c12d00a6004c0c1869104f24c340fa81d1054d09e60c7835304830d1465c418f848237120c1c013010609ac6718c5301c653f4ad6412d80a6117c02980130106063c98681830d22118c77a86b312a6256448e812d2b4a318466181d1193a09e4663412d8306014c2318ef50d66256448e89551106254c0c7930d0026020c6a38dcf03a236bc09682798e86145c2718066830709ac1c4818304eb1acc4aa88832b22314a0c7c053002601140c7869104ea5694359895323ce460213ac18f00a6004c0228ca11b5237142469152808b0eec22c8044831f004c041826b0306063c62680e30fb9063e346818e83eb4c340e895a103e909063098dbc83cb4c340e8c2b902064e8a0c9c33b001256620c7d5a518a5060e1358ce2808b0534b7f401380a6118c1358053002608a411581830326063c0a6804503a2090448686cf0e5e2bbc966418f84d6014c009822b031e09ec15282f08363549476a86132d0239220a6c3bb1f9606c416c404583d6079403d8044802709ac02986111dea004c22f802704ea126490a84af029a09e4a1092cd2bca0fe41f6933706f24204b8c414d80a61a9411096d7029a0794b7693f92616439213acab504ea418c152c9551106068a013c90b032e5c2c401822108060534aaa40139dea18441358053093a0eec7e590b503620b64387946b049208840d681d3242a0a1425782e7001638240098027100e1acc4a989391d52579413acb4f18b656946a0401387760afc1bc925306de58b400941a38346351a0d8c2390361079696695e500f607ac48680112801068e63095ad16a903fe339842d0b1a4dc2029c0530792028c054845309320e4c18f855481530f240518053099a014c01581a3003d014e029883f015200ac00280ff0792028c83282a5185e1a9432092ed179e206c0f280bb04ea3032152c39f09d50a6662a8b492b22339213ec169033d044e015800502260e6a0edc68d03b502a61938053800a03fc1e480a30d4a09f41ce839701520eec22a805325da19047978429033a0c944dc89af2e2d02a61e480a3073a02a401581a284fb527c015800504bf068c6174241808a57920dcc32106d506ae88889548347177440d800301770a9461e407180e202ea0cfc4870cee09020cec3bb24a64fa2093c1270c0d04b61378bae81ff0f2413580a281731ce49a040a3818a0df4010802b014620fc2ee813d2fc24bb45e78491017203fc6138c0d06c230f205ccbcf027a5f8441f80b90bba4bb4346812d0e122292092c6131829032e18d8298814700ac062837d004206ac0dc849708aa06741dd85dd0146200cb85940b07fa1c2c2e280cb0f161c5c3708816819711541dd8497074a032a051c5dd092e11540ce8125179e124434692ed04be04240518953085a3ba45dc40a388aa0eec24b85dd23ce24e4a4d825d185206b42c693e90dba1ce4403895b2682205c2f4940b07fa5c4c37084e32e3657b40d190812766214c0518830824b11541dd823329c6061c3448429244a5624b8c93ad024a17120cec3bb179e09f44a9842d033e0acc0ce8bc08567309458d967d185109f68f3949b24fe2c820edcf07183906ae01080c500562f3c60696811879067e346892683370d44606412da44e497c58b41258db24d02089cc072d02307a062c0c500ca044c00f82830705044e062806506fa0084089845f05062e947048d2f29b6229c44181252b5a3712092cc6d1402328a089c065070503161be802100ca))))) (q (q (q (ReplayFast.packedGroup 6 0x6ae0d5802501be09040e18e850c3239843089525036209e422e889904fa59e20e1c6910c260f9c73b41ab804a037c76a41a98026037c67f8691191e05f61f38e20828b1a440d586ae804b037c0098025075e2f2c4228ed727822074a5480e10912111c12b817d035205141b495dd18c106a60e18d1e82fb388467f8369191d05162418e45195235d473783b50502421a02ed2252b120bf405083ab08ce0c3418b82bb03510096009817d05ea56240b4922501b601740a283150d2208c43848351092a00941ae8e8f05ce399a1aec3510e12085c3ba847f11aa27b41ae82e71af6487c6fe435d9ada487c6f640259046120cac48013046639fc01282171c8a0e043558df5076a254c24c93e686a33a4c74082e71cd10c5618a8e2085eb05f409a801305ea0d441b18cc286a305f417a8691046204d40098ca106c6331c411849519521dd418786ab1902254c4aa839d243e556c8f18c61088e558c2a9878d0632048ca5b42f582fa04d4009835c82fb017406f817d2b1248940b480db028a0bd468f417d81be004c67f82851a7a1a3c0be43259a7a34e410b8cf4814b478c69e83011a5d01761b080df00ba0ebc5e588451dae4f0440e8489014a095eac4821d2279029600980a503860da405c41c398a6349c69e8cf504ae3432052ccff06d20c9202ec01301be0d841a8804f014a38241ba81c31d363a9c747805d004a39620e1c4832b12489417e80a101b605a434486750eea132c23f86ab134a23544aa89ed124a24c42ac86570706070c6bf921f1c09070e0e18e491dde3a4a0e1c5ab038652021c1c18727820e746aa41c387060eac233921f1076070a1c1cd8d00ba358a1bace372b12489417e80db0eea11fc4d28e2d1c76389c02e8efd1f16385c403837d08ba5d2a052ccff1a7234bc2419589244a0bf406d8775099611fc4d288d513da34f477780a486d31a4433a919a82fb19d4629817d1a4d0d861b080df1a3e009473b8e6f1d0201747224025804a4f021b0c0df00260d441d78ca91c4239bc68f8e7727822334722435180260d441b08ca1026a0d8c6618cc701721174aad821719010d8e3488ca10d5e255444184e527da0a9474740b9996202e465c4361826a0d7671b8c8f054a38ea1a8cca101be34bc69c83511a790d4e154915a86a31a342ff96511dde33d4aaf8d0c8163449c7e39145016243d21a2cca7192632ac65189bb18ed0c966488c891916017464240ff8cea1a44357895910c6255449f848301ce1dd43dd89ed06420cd43db87dd08e21444483833a806f10b44aa89310b1a004c07f85a907ae0f6c01b43218fb23c1a18ace2705ce387217acd2705ce344a0a2d589244a0bf405095c301de0b6c0c0824d0a3618cc0bd8589029613dc29f81450b9e0bd429042e78cea131c30f82e712aa1aac329865109810b9e492893126bd056e068815a85c3184c74742d98c2639ba052ccf519a234341cc80a4857f19cc17842b9823640c2159c6750381096e4cf88a712aa096c35742a58d2219dc357821701d1055e35880e992a6479cb868955110619dc243819f15b203a40ab81d1a3ce08c4411849504e6074214ccf0719510a1606f8d1e850719dc33a8c4884f7226413cd1e723c6096e2cf970c84b3004c6cf424581be314a112c055292e17da08dd2392c21037e090811b01be09347878103174a002c38c40df81be093408d40df844a037c3468121002609146cf8b6506ee36da122c67700262d9c6dc8da1044f0dd4358422598e6037e06f868d2b420894b4a85dd01ea14f2112c0df0d1a568466340df81be04845b240df82422ebc06f81211666089411781211dde267c17c826b16e10896b4a8b8a832f004c6474131895e1d2c258411b88563c3c0cb81310236089434782272b4236ea113d695044e109c6d14227ab5a22648f18eef1c9108967438dbf0d1a5494ad2411b84d600840cb822f026204845b68ba502362d7a0cbccb1026304843398131032e1a3c06f81f5ab3e4fb20cbc013032e220c4aa842d04d607d4787800b292507d600981971106255421681f50ce63c3c2428dc71c0e002c5d28e5106363d0c1da848b07e107d67878e2e832f4fb45c08eed1b4104c6b4a8f0f04d600843398121198e1a3c12086af12a625548f18131032e002c63d8c951e7e0be20cbceef193105f6ad194ac82ef03d4663411bad2a2e845c2811b048904c612c8c6c81eb203464c40df84d6008205cccc7193201760df825a804f4fa436e80b92789004e07a8053049a009c1e48013018a1a34010805d18a60f9c68f405d879207d4013c3c900a603d485a970b1006004c01084631de658ac23b80df0956017475b802681bf0f24029846301ea5f8412690b51006004c06f8491032e031434681310c22508c0be825d23ce22b44a989a502ee19dc1138cc682ef0f2400980c50d1a1ac2098c1312efa567493f413189221a342ee9775067626740df821702ee36a207ac3c90026008409880f500a6117c62941318792004c06f849101ea0314029845f08c604c414181e50776524c0c3828505ce32841e480c501be12440f2849707761774120805308c61a34352833b0d5e06b44a986dd2936256c662827b2ce507962ee824119420cec0df8c988263014c22f8ca10792004c06f80c501ea014c22f85dd04825dd459940f58792004c06285dd0042) (q (ReplayFast.packedGroup 6 0x1ec15340b5816a02c491280db2b1205a401986910ce600940098db705ce1aac6d7895300f6478c10e8f732ab6365a058c0250066096405a80b1090a4fb40778899054e06240c740b5804a374a058c02518e5019eb0b8547021a1c32030c48501dd00ce06f8ce3004b02c403080670066009406f8013009e2114b6a8bcb22fe349c8709073021e0df41408d4c816302d403080b100ce489401980db14223a3c7498dfd243e35ec05c82ed1cdd02e606d8955127e22bc73740b58066004c71340b18066037c693406781be00cc69380610d2256846584061804a00cc5cf40458eea039c4f640378a964fd2019c02501be004c0198845006e08cc34492252daa54a4bf5958b1e2a524c8bf9703058203443c28781008a0184839810f02920bfa030c013009e33fc2ad8cd119ea0d4c686404596fe489442295892926562c3b780db02d25b545aa951f171500de0198845004a040c15c4033808a009406f801300ce00dc03080331a721a443398ea70162184c03f8189249902c63398691244a036cac481692eea1abc707895312aa487c0c4893f1262362403f89ed0b1a1dbc29285aa8067019c05a8037244a036c33980df0026009402282f112b2220409d810d021604fc4aa8931127e254c0e0804f00c256240b480330c2601fc0c480f113da1dd474040338106479c118848309fe19cc0f680b901e2208c24a970d04e602c42c681bb0b5200cc38840b98502577486b90e10952062a05ac0670026037c0128045006e018424186731a7a1a3c05a86ab0172487c67a81431a3d02e606f8ed50d4a009491280db2b863344436917f1a3e4fd43ba878d13da235c3d940b58906489406d958902d2254c4aa91e3127e238c7b98cf5243e33442ad89ed06621dbc239969b2eb9018671b922501b656240b4867319fe0704178837d12a625544ac921f1262220409f8061027502c60c4807e80c3478c8f386731c762a4c6ad97972e1a558c04581890e3a1e3c03f86130b1a06ec1fa88090b520d5c37c86cc806f019c06f80371a721a44ad08cc2806f019c05a86910ce61ac44aa888312a6479cad0804504de00dcbcb970d0c221dfc120403780ce19cc05a86910d622554441895323ce568400980df008a02c413796170216062434886730d62254c8f396172e1a0184448878f2f2e1c744118a0912b2218c1188cb90172163440481bb08ba23f401b9235068e1d1205ac06701be314cbbb95a0816333fc34895a1191d019e0128bad004a037c5a38067175e2dc424a830f1731019e0098025008a019c06f9589244a2d1c5bf81812b86013c33986a5243e02c45aa8baf27860a04aee849521c212a40a581f901a24cb49fa40b1a43e489406d8b5517321dd423f88d513d9019e012806701be2ccc9f6888312aa0afa033c01316fd011606f80b500ce011401281ed0026013cae192250a52054442296d51796562c78a94932e061e14ad782c1017e1d740584151a44a036c3398d131c3a1a440e08ded0d62487c4ac875f1ada220414095dd027e436487084a9259d045e140874321b102d60338045016a56240b4922501b60b9c339861f12c2045c90f8df4822f19cc30f86910d56036c4ac88812b3635d2078ce13243e363205ac0452b1205a491280db05ce0a12040cd1d1a42332c10b921f19d9019e0128b91008a0094ac48169244a036c1738b98808b037c00980450c3e344c0d88e1c808b0094022801301be019c33982c51939019e3398b2b167e2ddc2438080808b19cc0128045108a03c403382c50206046c1458ca880cf037c00980b50906019c0778b3281e3211412340ef8ce602060bc814480cf2c8c7e88b4102f20b9a022c0ef0ce60b1401280df002603c408b81ab02a2330c33986910d56254c241895512b224744418961058a0d3c24c806709c602040d18ef1072e01120d5c6730d221aac4ac891d12aa220c4a991e323ce258416281512e1a32e477e849503ca179c661834f1de2020463041518ce60b146634117858a323a078c67304e903be01280df002603ba05ac0b5164d03be3399773168e1abc4aa88830e3e2e045be82a5164d02d659d836916f1020604887430a2d0176751919e804b01741d7802500262114a5480e10b12070c71382031af501762c0805c80f702d411995892b86489428d82d1030203bc144807b08ba119c10784a5070212040ef811709e614fc04080a18e5e173203dd58903024894144851b009e02d4114807b00fa14fc0a8830d0b9a0aacad7975c80bb00941e780f10026013cac495c3244a0b4402e818105121d7c05081ab08ba083c254838d0d1e0e5430887751f16070c122832d1bfa045c34f84fb03b1091630c8e608387187c70e95dd1ad906ae07786112ab608a428e953b05b63f246b341a99a1e34541318cea81e3070c07881a9048a06ac22e827d1d1e1a441f382571bde5d4c71f427d83863a4a12bc6770d2204d41ad81568357091407881ab004a184412b80b5067a067c0e984952729095e07882450d2200941f38394833f19dc348816d045205a40d69787033d09160e18cb083eb1ac4074c01d01d1070e0d480f1004a187c2c081b18ce61a440fa8c9c81e3037c6938245045e06ac0d4802501be187c69c8d1301e234f434781b081e3120c223845d08ce34342ad80f08363120caad833d19ea074c4d383b51a19) (ReplayFast.packedGroup 6 0x39620a8c10510b1052e2418281089e0f9209ec48501da1dd40b34117876a0c6c14082a908923d1c47b4105907e52ec2c38105022e01ec100813d052e19dc0a888410296384a0a8c587020a080408b813d00f60a5c33b8e0f02972a3c0908430822f20fca49814b108220fc2c381050bba080472e8e130cee122c08b829700424194218952506fd045e0a588411c2620fca548d8d0b0e39740908117086105366308c53022e32620a5c83f2926161c72c84271d4d051633b868d0c265fd20a1c61313c504b622c83bb05222004b7341178892045a091c5dd25da2f044f18c26823f2f045f58bf917ba0a0405cc31b0171045e24881a0820b161c08283268227208ca3741058b0e20fc07cd4e305a103be0118005005630bc077802b004603e40898675033503e60158023187a03e40778ef10046014c1ce802b03b6254c6018bdd119e03c45f5804f2bb903e607c802301ff00ac60e40f98b0e00ac01181d681e300ac60e8c3d17822fac158827b06d103be01180df004600ac00283cd04bd037e0158bce8047160406f80250b0e008c077811f1cd219dc7338ed91a2503be0118e690046161c06f86771bda007473340238b0e037c33b802500460d6c08f80ef067e1d1c90f875f1d4e03c469e8e5d1c761d0c348976912363cc40d681bf1d263a7c342862d083903be0128023023e0c7c1c980df067e114c3a38499243e071c0778d0d01f2184430c861f1a5e349c4b889df041e02ba07cc48f01be009434786770d56254c09191e32a361572077c68f0cee291a011c0df0cee08ec01283a5067e008c72e81211a7a1a44bb486b1035a06fc4aa80671d3e220c27286850c5a3c7c20e402381be161c012833f024203e433b8023003a037c33b84930d1e208c1178e592d02019c42b8ec90d62225cbb48e3706be10444a9848511e9008e06f8587004a0cfc09080f90926208c1d28677045e34e41928d0d00461e4c30886190c3e03bc1da899f134634bc693848510aa218c2c88685063205d40e38cd10ba6174423394a9032a0614413832327d503e6347867706fa33d4358891b12a637f40f182fe81df18640338cfe81d30aa405f40df8b0e037a05fc3b5089202fa06fc02529c6330c01294e301be03bc07482631901037e01294e3074a0c7c24c80df0d2203a4b7d8953053103be21c802481d311f401240dfa9c60ba2062c459029902fe24681c88173121c13240338cca00ca05ac005073502ce33c823e816331bc07c40a3859201d2042c237033101ee1e480a280cf0f24062403d82ca0d0a015c1ed005500ee34f87c88067197c0e6402f807600f2012c02f0066009412680df00f6019c34886b112aa220c0098db716ca31cc4ee8d9e80f7004c66b8c4119b633941bb8b368067161c2c08033005e0094126806700f61a44012802f1b8a374c6db862d06e501ee6d78691026a004c30c86af12a625548f391e31106373c6398d9f14d2374cbbd87712c2e5c347b9808480cf19dc33a8c6a8067037c671802f8066019c017857f0d22568403d40818952440203dc6770d221ac44aa88831eaa3a040748e7e80cf00bc2bf8025049a330c00981ed004a166c1268033005e331c03395930d22323c46c8ca919721ac407f827912a5019e012824d16661604017c0812daa02040198691005e56840338025049a004c42286852a5e040c5bf8b5523aa01ea040c03300ce00bc34895a10cee2eb45d7801d0d22568433b8157175d00be01796d5005e019c012824d0026323c0128845049a004c070810318c2046c03dc281206900be01780670066009403d8483049a330c663824d166659f46408499072e3bc464c95d912a60bb4654402f804a093464e8025049a004c017807b0ebe330c08b8c6080cf161c033407b804a09340cb402fa5965274788829d053e4f740178225001a1b3caf7406780f602cc23383ab0066009412680130d0a12ac0c3955b0912019c78880b5010219dc243819f02da18440b481448103330c04080b1198d02d63168591045656e42e840b184620d141878c80810332441be830f190d01ee019802500261a14a97807b010219dc3af81350d2202c46c481f51b1902c6348828101620f9c72f40b19e32436434287430162435c28985071f6243540a997a9244502c630883691cfd020603d869102f901ee3af824d191e318412682811986331c64e874322c60cbc1ce8793190100ce03d8587006601ee012824d01be34f43478b472b42314a019c07b004a093400980b10756119c04086390d6a06542558685092e12640198066810302c4059846707560b2c012824d01be004c255849709320bcc0338f11050606a453786110c5a020417f9527041902c6012824d01be004c05880b50502314c2078d1e816b30fc55a83e7199502c66228d01071633e2045d7cd1a2501ee06f8d3880cf02cc18b830d0e5e491c03b810502a900ceadc9741106900960128dbd00f6019c0198673004a2114a948b650382365a03dc58700cf00946e780330ce6009406f8067054e063c6e9812d05e1019e06f80b100f6489406d958902d200cc34882310ce600945b28a691ba607041788823092a2244bcb8d9712a625547ed95990f221e3c90f91e71262042c0868d470fba02440458daf031201fc2c6880903764edc2d4834700cd01ee0128dcf0026009405880b50c22))) (q (ReplayFast.packedGroup 6 0x1c176895323ce5c3424a8675112e215c764871d005620242f28bf902160434003837d06ee031c1268c80818f001c11886750d220bb44a9827910464edc2a191e72e1a06ec4aa893106fa0ddc6408a831bfa1a241a384ec8177001c15983ef24be22ac440810f000e0acc0158c1f038219dc209813b032232aa055c005174a001c0158691046202ac5b98b1313662dbc5b58823092a3c1c33a88971d92215c4a989551012202c3c791e704f224c4b8681bd037617949db8545022a21d437786fd0ee6133c19080db01d600d459285a92b0a2db2055cbaf175a098c5cc4061800e184c03040a9800e2e7c45c88830431019e0af81a6800b001c0028001004901960128b1e809b1a3400386b0804f03bc003c00700ca009c066883f0862468c05440078d22019441f8027009a03340f080a908be118c1008007070e22f4103837b06f9001e01380cd03c220fc032804d0152117c10095ad1132479c92f837d051a16d40038463093212b434890652fde06e4084861100ce21640558153091a09740d680bb09de0e3442083ce81771a7c3be87a1024d02ae0e9819c80cf019441f9065004e177417088412a490196013804d052d009e01380ab2fc201340808021086a01ec231845f00ce1a341be8065107e055476a8d1f18a608bc0dc836b12aa338c07297ed0f0e0e9c2ce87f127720a3c6868cd101f6349c154858d2db6090c8bb40ab804e013467f8bcb0041009e07c810100f6117c231804d06fa019c41f802702b61e1c1d384ad08f20d5406d8a10804f03e4080807b08c6117c026837d00ca019cbf080cd107e1a949ad802720fa15fcbf68787074e167431e87fd277212b4147821b08f203eca258fd4804f03e4080807b08be02ec055804d06fa124403280670d22033441f80c71eaa22648f3922704ba06b45c58463025a0eec373802681f3047c02680cd107e048c1958bcb29ae007c07c837d0ce22582091c11f009a048c5e5837d14023882091c04d1b3d047e02680cd16fd040641f952881f30c74bf38d9e809b013419380f9244a036c080804d107e047c1c394e7195a0ce45088430823f013441f80f92926054c91280db2b1205a4ac5876f023e4d74a8f85b4823f120c19580f9244a036c41f958b0ede040402680cd02620ce424d831b08620cdcb1a925e81f3013410080f90cee20fc9ae8101009a16d4103811f29ce0e1a08fc9dd113a239444f88d301ca1214140813d13da0cc43b78473106620bc34287f107c605e474740f9809a080433b8101009a20fc19c820713ba226444191e711d2255492f84311e1e596442c9493088e119c527868d02a616d400186ad076a122c15480f88203013406681e0819f5e94aa583a705dd032e346868f186101365e5804c818f03345b240bb819a2cca055c0cd17310136066883f009a02acbf385a72fda007c3f88c81028637f2055c04d00562fe40268d97079202ac41f958b2daa355414087cd093d02ae026802b17f25b540268d97019a37d42708103079220fc07082a11aa90136065883f009a5f9c2d397ed0fe2033400f868d1942000441f80ab11c2031c4ee824112c2314a026c83f009a032c05d95472daa001401580ce817720fc37383ad00560334081811f000a2f0407f822f090a04044ee889917d6206c18d8ed1207e52c405d8c08823f20fc1a4404d8056032c066883f009a5f9cbf285a72fda007c33887f10246033400f868d074e000441f88e10cc202ac06389dd0299031e44c888323ce255492f8ed50d5902ae65481431cdd013601580cb0156031c002804d019f03fc5e78675140241fc4b040c7907e02acac587851e2a1a2411983c901c2032c066824d2fd648948bf9493100a56bc06782c3018e047c3de96a4823f126c91280db012a128c0bf8a1119a102ae01580ab023e03fa055c0cd020620fc1e480e1019605449d580ab03aa156c8194151819620fc1e480e102ca033408180ab02ce3c3c40d85cb000605440bb8cb882a319dc0b680e502a240741b287c5205905b633b8db7090a08bc18d959101c62264766901b29620a046ae4167819a040c0ea855b2035059641f845d2cb20594055c0ab24be229c44180cd0cee046c3b841658ab6314c68f80b919c5056e0ad80ab815632a20adc193141636da0abd76b2d310416140973c8197032c01580cd107e0414787965929262e94527800302230a1c5d740cb819a0f2441f8157174a032c11986891e2a562c3c297eb02b648ca065c0cd2ee6032c5998b9f123615fc5c840cb819a5df4088815502ae007c118802b020a20fc34288330ede032c5d7882316662e2c08d8b65090a1dc418d972682af00ac08280cd107e524c0568bae82ab03345a34111819a2dc2065c0cd092e11740888b9b166a032c5b34111846203345cc89bf166604445b24151a3b21dc2082c0cd163d03e62f18414819b20fc08280f90b0e0a5c2c3883f019a52a419340f980ce0e74a5c8066819b0554193815502a20f2441f949301f2596425994bb095e054c2da843104020e9419c84890462121407080cd070d05560a8883f103905462c383270b0e16d441f858708ba0544a5d815502a60ce4154811c82ab20fc2c380f908ba054478794bb07920e94070843104020e1c118848502a6123419c80cd876a0a0478d83c906360334a9f82c30ede0b320a9ce5d1082) (q (ReplayFast.packedGroup 6 0x5a434493c1073e008c24c82331d1a02140008e7b00020a0424083b309063a843ba804511a2235449f88e510ca25e41ee91e9027d02160008d8480f7000472a40658002372a02dc0e70eea0cd2029d4d701a5007e0008d348027004c00f858300265e24aa7824d2afa554200fc0132afa211c2d3801e8027004c01a804d8002041c5d44035800238ca009c825002500ae36b9224804f00040134025800235e2010c0011c15004e0098021244a562442296d50b4e036c0b4958b29261dbc0128583000235446c9951f1bc50096ac4884529263c547578233244a562c9de848109125b542d397030582160c000958903022114a4985dd244a169cb8181eb2b161dbc0b480db2daa009466f8d092a3e3332012c8451e2a1fc42d3868926fa0f24ae196d5053a524c1188025021e00042ee8c191036416483b81bf004f0ccc6d3402580022d845c38b510906045a010c0210792211c00f40218026000412680231c16000469a80011cf6000411880d3107e56240b4922501b61a4c41180250b1a19e4750956504ee267c3b78931004223ea012c0011d15008e0008ba8804315342d7401fab120604ae18f150d120934a6c894f2aa60076a7784b28027004c42296d52926160c0008bab1a6e383406b8d871cae043c05f4013802609341e49553000d004eac48007108e0f0a003c0011d49001642280cf08c61012000c00100a6001c00987470039000600380ef000200141694001800a00840038025000200741c8801f27820d3200fce3b000b001c0778035009a1a3c013801f0046001c015800506822e92011c023006a009c01580051775009e0268035004e008c00385dd0c3603c42df404d806a008c01580c6806b009c01080a3000e0094000881b003a0e44346803500b619dc18f84990c22008c0268f1f12aa1204441803d29ce0b1c065405b8042008c0bb8002806b008c0038cc7175e19dc24286b112aa220c03d4027804e001c02d868f006a029403286770d5e254c4aa91e31106571458f95a506ee02145f5406580ca02960038021014a3ba44a991e31dde037c5c540a5800e0094000881b0042008c07a8002810b001c00f8eef180d00d602d868f000e028c0528677090a1abc4aa88832b8a1dc4bbd803502d6021434780072b4a19dc357895317d6007424e8007063e0e44b7d826b0199021634780070d5e254c00e835b03a2021458640a581460196011826080b7001c02d8065000e00847748955110602ac5d7406580ca519c33b800716420b145f640658046001c00f826d018d016e66380238056008c5e5801c8047016c0298c0300b6008c0328c388047008c09a800500b6097a032c01d04d6008c09a800500fe016c03280a5179e007460e8beb1de219d43ba80e717ba02a449f89ec814b019402d8bcf003a108460e408584d60072032cc3d00b7008c032805a80c3109c686405b803a001c012805b014a04d40008061010902961268434810b0084346801d000e009402d86b1014a254a032c0a30042001c042968100ca19d472240a3803a001cbfe8024810b1c6c032c01d17960192030c061003901960108065000e5a04012801d010a3b6472c4085803a001c0128065092a225c084831f093a008434686b112a6541c15e823110463b248f3970d0bca23f42a08689010a094400780d880cb008400e804d12a6479c9138e5d00c3001c01281290d120214128812f055d008e00380ef0046093458f4023800e03bc00e8baf04d6028c0038b93009a254c032801d0932001c18f8391014d008600380250046007a00ec02b01d602b403080b5003a008400380f197820ddc60e40eb800e009400e8f0f015a018405a80212d2a04d400f8007084e206c00180f501bf0ddc72240cb884e206c00180f5028a3922056c01d02422c7c00e8121016a001c0129695015a007a05ac02b003a008403080b5018f031c00380ef000a2f0c60f8b210196089a05ac00701de031c00e8baf2d2a02d2063c6770cea32aa05ac01d000e03bc012801f000a008440d804d000625540bb88830157121403dcebb1d010186412801d804e007403d80ab00c202d406380cd00562ec2066c00700562f241bb8bc6818f00ac586401d803a01840038025016a007c68f827112a6478c1d388450cc20c02055c0610156037a05ac0611a7902a6348800704b50186054801d00c202d40038845000a040c38c8ba4816b001c0308025015203c2030c0612fce0072054c0610152093416a40a9800e02a403082b3049a03fa054c061049a0ada051c00517490186003802b000a0334054807b018e018407582b3014602d2075c00700560df45f883771769018658d8ba5162a018458540a9819a001c012801f015203ac1be8c8100c237f2075c007004a007c65082b305b25dd2054c007004a007c06680a906fa2db40308b248153001c012801f19422ebc24880072d022e2c9ad80a906763b3c1338b7e819b0014015807f01560adc5fc80a3800e00ac05182b3024a5dd2063c0070056307c5fd82b3164102ae00e80070b4e009200ec0ab1a72033406380ab1a7a0074003802b06fa2f146768377049a310a00ec02b003a098c141824d179103360558435000a382400386b112a6478c0038d3d1ee633d2063c0ab168d02ee11c8132815702ac05d8e131bea0df4002800706ee031c03f8c7a818f) (ReplayFast.packedGroup 6 0x2ac07f80af0046025441f811f01f259f408a40f9824a00b40918499063e5bec44c89dd01f503a641f800700f600d400f80c702ce12147ec89dc819702bc065802281cf1d6c04240e180f6008400f803501d20542055c0af08be028a04ac17d01a61e941d386610009009e787809a804b19f4498888321e205c430b858d08de0b8c47d400582ca04bc0be80ef031a00140838025004e04d40964027908a02ac2594025820e009c092812102ea045c07d848301ce2114016831b0916009411d958b01f21dbc118811302010096090831b01f6039c2418117026a040c07f822f012a5964787849b088e009440d8edf2922084a04ac0ff0916047c2068eba804f041c04a80e3026a040c422839f005a038480d815b004e40720adc5cb2ad2017c0354095826a013c04a8845073e5fac0558017058205fa013c2a9004e056a0c6c4672a6603ba071c13501c5061609a810301c640820b2c1650136049e093801e82db018c8fc816a825b040c80f80e3855a038c096416581de00fc01180071796013434b823100f6413445388830042059c01a82f913ba01942d380c6822b2114077403b802a00ea085cfb5031e425a076c035025e113c04240e381c60594076810a81c7039c071811482d71c849b44127824e059a09dd01f09524082095c1710275049e0c28ff5021205f4129804b01e5046607f80e501f503c68c2918b0bce430a062d0b91f8207bc85040b7823202dc0f781fd216d02de7de81f31f5101c62c280a6808b1a5c24a96b104b900b601080f1017601c4042839f010200b41ce83910932049c09780b7018a08ecac4818d22fe04ac077800700ca03cc0b5839f01a620fc4038efd133e24fc022816682d7004c03f81d32e9611040148379006d03161c8839d005a02040628065020a031c0718103203504ae0628034816f08dc05b941d0389049e01683910102041c093807b089200d2093d0d3020b02840324071804203c405d8081005a0e44038806503da02140b6810721a60286140803480e3008407880bb01020e440838071010a019401a80e3089e0412038c0bb004207b41cf8081005a0e7404280c700e2439405092cc80e3562403889f902fe173c22040f981fe209408f40f3803e209406340f1832a0082062c0c5276902061ce839f010100b61cf839d005a020625480a8805b0e7c1c881932a724b2ca4b949d27ba528c0ca9749005a0204095812701e638dc07180f902f25874078412b80ca1dd40b340f9a032405416f8f94810303e4090877501f500b61cf819501a60e440c992cb2a7252749ee8081005a5d24a4b812b28ee03fa095cfc122260b7c89f402daa723ccc9ee949d292e04840b5812b04425b0c1b7802c832b0e740114193873a01320c8c13f23ae08f20c7c36d25a102ee1cb80bb004103f691295c310da0e1205dc3970176034467a40bb87420eb41cb97892a9e1c1c34d878b0176064c17240bb87560e5c05d8b73031e094caa78df70212461c546824f01fa320a05dc3a1075a063c1d5839716e2553cbc487070f1615243b3869b0322064c2bd810901764cfa0c9c8472df20bfc34d85a1108e1a04a5394452aa611ec9a841918d3616842a486e10d02553c4238233049e4df4785866f2ebe2a54172418f87420e5c6cb40bb89c2038c63b40ad846a02ea055c689108a02ac4198469092e1f3476b40ab8d122114419878110621c1c056823300264894055807e80e30584038418bacfa0082040c081030d06260208248830f444c7e081fb2141061601a8181820e05f601f802282f7157c3374177aeba4efc912400180020f7a0bac001065100fe000803e80eb000403a40d38002034a083c001020d05b6000903682d700045f34167800239ea0b2c0011729056e0008e1482ab000472b41538002308a0a8c0011d2d05360008d1a829300046844145800233ea0a1c0011b3904f60008bfe827700047124133800238d2098c001177904be0008c34825b00046da412780023722092c0011ab1048e0008d50824300046a2411f8002333208bc0011ac104560008ca4821b0004646410b80022cba080c0011b0d03fe0008c5e81f700046b940f98002360a07ac0011be503ce0008cbc81e3000474440ef80023a82075c0011a6d037e0008e7c81b3000470640d780023732068c23509725e8414d8f36819f3f1c0f790a680e701cc27e40cb8002552c41f921f0eb6032c75080011c160336000933b000d032e2338404818f000465f40bf8002443c7db90b3045207dc03a40b58bbe1b8c00140af8002161401f40ad8002160c01f40abafd645fc068814881530004bac406b800201aa053c0011cc9028e219801300fe028c18f8499243e5ff44b881ff01e60b6c05780a308a60874ac440a3802601fc05180a58c6216b2051c001015202940518433002601fc12682330b4e2254ac492251126173c0c080f3005202ac0e5963f0ec25514bae91051e2a0a8c9de8481094a029a055c45d102a08a49a287a300e61df2054c0a5002601fc23383d9039e2222052c5a70149029e4108d84814b004cb6b807e8147004c03f92252b120604306817b09e9014e00080528027004cabe804c8027028c009824d0832211caa7978929ce5542051c001014638ca015c02b2b11028e05185dd0137000404d40a38026487cbfe9493107e019491280db2b12)))) (q (q (ReplayFast.packedGroup 6 0x4d4412802100ae0d6cbae8181049a474cad787a3108e02540098845104a03f2010c8470302211434481350042004c04a81050e2e3c04015803709324b0a010c847047603cc413803b009e00840878028809f441482f4029908e051c06c4021904a20fc4238181108a03bc01d8075007a1e24b3e802905960234027802d004211a42ae8a5f1fc21e84b2d4029908e20fc04d8021093204a42ae8a5f063e1e3411695c7078a045c1c782b50051026e423804f855e008201dc84703022114077883f026a209401d803d108e0604422810521ee1294015403d81da039c003801f1de2062a01dc135104a04cc011c0490152129c0119589244a00b41ad93bd12d208cc41381770302013c34480ef022220940828121013600f4952803a820b060434492331d6a570c0548827104a03bc0888023020a207c0904105904a060401181332a2e0412099c1a10059048682f905b20de12a4016801f20c259f41ea813281ff052c03891ba81d303fc80340058ebe060c90c4003903603a400140018b06000402487a502420012000c5870b06008c00085870b06008c0c9857f0186061403a419383ba067208bc1b3022d00feabe80a28073209401f802301d6031c35196c90212012c0b340258c2e19ec0b8858d0d2608bc0da8495140e5e1490b920d114e22a44048883126202244308a0f0b5208142f580250df200e40ad819310b61fd200ec0230b060a4c42395e10039017e02f800281b7036c06341a1821e007a0c1c7530eaa060c37f870106090286050807102ca446a0a9c15302ca01c48d841539ffe054c7fc419f82b647020ccc567239506160478fb4830700fc2c540998abe511404c409d836e02720b9c1731b3d05fe7e0912102b644b20aecfc7224e056c89941518e2e20ca0a1c81b00063d7402fc05f1afd04f67de815d1f7504ae09e8b9e81af3efc06b8fbc81b705bc075409d82f2023c10440578042015c016809d003e001c0c0804f21a23bc406d409d8932060401540578042562cbae82330f3e0c7c0c0802d093204ac04e87e900ae08b478480c8824f01ec0a180070222285c0938150828722644ee8166824f479cb2281268173030c05c405d80ba05947f34121908a1982086c08f1f8d03ee09e80fa81ff402c0bf8ff881f7032c7f940d782fe3ee205cc75f009902c6803900b02ba3ffa050cfbb02a63ee2009c01300fd01360268fb91f7e05547dd409d904e0a52035c0cb2045017e6b1880d1b190136026911f02b644aa026c16b031a446a024c3af0002160c01140018002160c1d381830f4a211404e8685000a01d441887f101f6031a000c58300920e9c0cc8183055a0ebc08187a50302211404e800500ea00040d295b10162190480b40498b0601241d3819903060ab41d78103073e0eb4016805f009a406ca4a949727ba407481482d71f2d017e07f80b902410126024818303320e9c1d68583005a03fc090811f020219f4af395908093160c1d3819903060ab41d78103073e0eb4016805f00ea041c0358491021e012416780a118e6050c4ee889923ce1d0406b40a186360a041b3810d22d2236a024c3a7075a060c0cc82ad075e040c7cb80490142061202fc1ed011a01347cb806b2d2e017a0cec58303371e9400241978d06065a0ccc58302cd065e00994e100fd065674d818f1afd0386024821f0b25022e0458cd081030204895913502a6447a042c18f16a90206040815d02fe446a040d12902aa4472024c45d08c602549ee80e121a2118c04a93dd01c201ec0428081005a4bbc02440e188c60382082c085020a43420c9c4ff09a101c62878070831f1d0c038418d8a2201c20bfc50d00e10246048807082f3187403841758c2a01c20b5c50b00e10596284807082bb141c038415b8a0a01c20aac50300e1054e28080708297144c038412d8a6204b2019c66d00650476342811c80c7018c0b54149aa0a06020a3c23302b902b6056826881ef1c0c07b41458032051a09ec62300e104c60058832816b02d48b0412d80ea18dc043412b863e1264240408f811e01c2092c22b03d201d205bc223016d04763fd9286822b01c44769126822735dc0384111907e034c0be40fb81f603ac242816f0476038c11e889d11ca052c03240fb83ba021207cc3a1018503ae083803481d304445d240e780f604bc22580348127024c03840cb898e01c2050c107012a032c050814281c3025406dc1050109032e04283c901da025408240a181420212053d6032e450276a49800480e301c40658e6680e339a40538071026a034468986972f12211caa78e5f01b63274072837b013a0fdc6f640db814e01c409a80d11a26397c34088470f4a5364aa7876f049e3c2c06d8e610cf20a4c1fb86c71bd901c60388b90816f02dc03a4001800204c409e817902a50006000812b0219032e2c180a6813b1e9438381030e2e0274818943920a9025604a883f015e008c0c080cb01ce03e4070802d09520e9c1c880ef01d20524b3e815481d30b2c074814501d611241b88793210503a615482cb021e59f407d949881c302ac05780f901ce0604011809501c2126407440e1815e03e407380cb0302038401140fb889204ca070c2cb003e01ec010810f0552047407040f9815e008c9e083a701de00b404a883f01f259f400340f9803e039eb4a80268197039c06581010302) (q (ReplayFast.packedGroup 6 0x104025800100461d7caa5815080db034c036804b22ae0282006c0af0116034c025806d014a0004233845d01c21d7c0068091076202841a581428123034c03c803b0002012c233875f01c2118c03680a90142028ca2695af0e0e289423d80c90fce157c089400d8ebe506416182c10d9e003426f804c81171264069806d00020104a73956b012900562338014810f148c06f407f81d63efc89a8165225501f6057807e80f711e42564065ab12010c50a979d2671018e01e8fc680bb01dc0734049a1f243fc0aa90fa8063408c8128155205100be05783090185004e32180af00da019c018806700da02bc061804900da01dc03a8067015e030c758805d0ebe02e47df802f11ce004c7d4404980923ed2018c03100c62c7a02ec03d00b9018e0488bdc80bb170c02788308063024c0478b54802706540da808a8023004c7e08011225a05ac89f4011802605fc029801100263f040189441015e497407b80870492013c071805d06b22d941568db6802300440f680d080234c143818f332bd2004400680d1010e03140c380ff00ee079c4dc84250ac6263a018d4412055005605d84b28027004c06f80151f8100be01d807d020a01ec0f680ec802b063489f4013805e004c79980af0abe15a40328031002a27fc053945b0e6e021c8e1904b215a42348e781370b462e7a00acf33006249742b48567131a149c00a8097013e018a032c001002604048dc4063a2de42348e6918d239e42b403191fb09d100be0098f331fee402438184d909ba013c00697a71305004e79980131fee00bc80780319eea014c2af85b8805f00c480180af0e7e3ccc01791470aca180c7d6925d1fa6157c032898d0a4e025c02785bb02623e940bc80c080cb157c30189ff0e6e02da017c7db0e7e3ccc92e8fd300ca166c02797a9012e00bc7d2809f80a6157c2dd4065a4ba3f4c0189003015e1cfc799945b09b61cdc26c8f99001a3e9436785a307b600bc00082cb031e025c5d68e7f1c6e481c12482ac806300c42fd9443018a0192018c73f131a3f7c799925d2886149c7e980971f4a013c2e185b300a615dc807866f1f4213a42b888b102da4032009cf33224200c40098527009e16cc03dc05302f5004e00985fb28860312018d12100263ccc018855f13fe1cdc09c40319e66014c2af85270b7604e2009c14b0e7e0194057807b131a03748c485690ace422c03a925d238e004c8b68f63117e230c92d803110de22ec844832b0206411a03dc14b00ca3ccc03d925d22da0b7404f804f0b2205ea04fd25d22da516c82385690e6e422c7ba90a92112027c8e4406580ea01b40328526820b00ec03c92df0abe19bc03a806d25090406396802281ff013c03c8a4a81af1ca4011407181ae01c40c6814b223903a607480ff238a06348db40fda26603f40aa816b1ff103f6805815b237503d60a991b7033e401a076c16301d903ce4dc912e80e301c406b40ef829e582a076c56924c2264a038d13500e2447a075c13d029605ac89440e780f6013c4cb403f80a6013c01f40e3807e049418387ce81c3119c07040df8e5a036e000802281b300043af40d5a192101c20490ca800f20b400340d38b26001a068c12d000d0336a828006818f034400340a5814a001a05fc6c9000d02d62d0800680b3016400340ad93e6001a054d789000d029ebd9800681475e0c00340a1aa9e001a04dd4a7000d0256aa9800680f71a6400340798d6e001a03bc629000d01b631b800680cf18d400340658c62001a02bc62f000d014e34d8006809f19fc003404b8c76001a020c847000d00fe35e8006807b1aec003403b8d72001a01cc681000d00de33785b700cd00d646580351f4e3eba01ac1fd03ee4242016c57d000d009e1fb800680471d7c0c18756803f02847de912902b6447200ac983001a4e2a003c00702f9003e007800d0082092a003c00101a60054075811101de031c01c8007005a007c099804b2cfa037a003c0232782034c0118095026a038c08880950206031c013813b003e001c032816700f63bac7aa4023804604ba015c08f027d008e0118039003d008e08381ed0046008407580c701b604d4015802d212e545c053810b203e023408c402b84a603bc088835b021e012c01d4023820e04d40548035002a049c0634021802a04d40108049004600a614980a88043570c91295890d1200544188135046612cc25895e1092e00a40cb80208053066c0544023802a1a2441881350466014c12794b5007e570ca7784b32f06578424b80218d361af42be85c7042202644a786430396057c3074015826a005401488470302028c0a34015908e21140778135104a00544138057107e033200ac825004204d4b1991870046211c42280ef030220fc34488350052028cac4922505d63ad40368077002a0c446fd802a802b211c4228825026a0084344883500520604b1995890146461c1759731006e002c03c80150b1614dc408811d0f961cac05a403b829a037cb3e80f4806f005406a402b823e0404b3e8122805304d48bf80208047008408488470d1204d40148835220a008a014c021244a04d4ae1881f0042211c2539225002a04d4016835b015a01b441295890952060405183a1129203b42e380be804300a409a8847108a2094010805701de060400f810f107e209482f84a9007a4182014c847108a) (ReplayFast.packedGroup 5 0x2e7c01f80cb02e20f2c4978935126e479c494886311465914b8696170aae02cc5c581af023600240a08793008500960578047092a2e6433e800300ea5e14012803a808f02bc5d74043800202bc5d680850f6100fe057812a80772dfc0088b9e805f00bc02c402b8076511200dc0ab1285006603e8cb8802f000c00c4015811a0052008c04120c900360578103107e046c0068e7f1986373c33e8f55113e227444089330056015c0338e9b1d1e1634008400d815e046c41f802d011e00346db8ca9090e06440b781711c424194737400d815e20fc016808f0236040c0068c73002e166c0b9816f0029005e8ab806b1b79004630881ed02e216ac3f881490ae500360578611107e023c15681030f4a1dd400887172bf200fc015887d10fe220c49f892501123d5402d85570416082413f84c5019605a4658906500ee323c65c800d090602740da807309fa548464c8c5300aa005c00d8c80807f1dd441f8447005621f444189251eaa155c26280cb1962419403b8c8f001a112cbb6898d015232649a08440802340f400889e9232d00d60018642805f013c93080ac803302bc3654007804600640f68007145e4422003c1ed005e02bc0038019006a010c32d8114806b00d485f402f8032000c0179108806b44640f890a6800f00640238007007e136a003c0192c1a49dc00340198032000c028800300ea000401a91450202057201ac019006a00ec03c80030c221cfc02f80fd1d8e026202fc18d017d0146a218075006b033c85f40198046006407490bf006a47f4028805f03ee02c412a800680bf03a400080af200e47140b5808f23822eb412a80110f4e066200cc01909c603d4011803523fa02a200cd0bf0032037c7ff81f70047000c03a4019800204048e04013a81e28540c4400b815e030c006802f06164a5c03a800d000a008c36c80d7002602bc061818305ee0c0c185802f01e65a44840800b02f203c47ea80d51bcd002e03e800b0262259c03d9606802702bc061800d03060bdc18580f324321102006c081009202bc00180130c8600f41d0804d25fe0bec00693970b8e017c00c976104664b42006c0af009a004c00183a12b12055c006405f807a01e400180af272e010c2e385b72ec221b49128144809702bc06140138006004a018c0af0235005607294fd2d19003608d803080070104057808b01a602940068083042a239ca4982ff0006005446f86950d2e3a7a00acd2f00c234f2006c091001a034c02580a500da01344c695e500820054a4985f900bd0056069804b00da02440268567008202942b4898d001a07b4aa58015062628ac08282212b7202a2048c0d30076))) (q (ReplayFast.packedGroup 4 0xc400740018012000400640218002035a00fc02100110076057979c8037023c0044015a4b20022009c8df001100160008004802302bca07400f827e0022005c00901421dbc01380410016384c007968d002a22646aa91e7028259146f3400f82de05c46ee80111bf9002e0ac8008800f00b400480af000e002c08d800300ea023c0208fc701f24422005c003000e0104057800900ea40c401689670219001e01680af0006002c009800f017a01bc02080068027002400180750016004c03e8179011e3ef4004800300ea023c0314013815e0004001823300ee27fc02e802f0abe001403f400b815e0004001800b005a14a4009801b02c2196c05e806f0c160014040401b805a004c294801f010e01c2009c0af001600b42948233007a00ac003801302b9002e005802d001202bc001807500fa00d4047817900360074693400b801202bc000807d000600b401a817500ea14a4047801b004a347c07d81610cb6002a012c0af0012000c03a808f003b01947de401b801202bc0478253036a3ef407990b6801300b4057801b01521fc4050876f018e01045a38b330012009404d8ba4803702bc0008053016a02a40208039000608ccac49225003a570c785802901320844ad78037006a006c019860e8013000405789bf1732000c03a8047175a) (q (ReplayFast.packedGroup 3 0xc03a801b1d6200ac0264001800601d400380ef244a0002005c0d31e3e00ac002800900ae455c02440058012034c02b8003000e20fc00280db01b200840c195fb0db6033440283a10016005c0348011003a27d2005c0d300ae000c03a801b1f690026003883f0136007c01680090046006c0638023000e20fc007800b1a3e314c8328015090a33fa005c695002637d4640800d0016365a007ce051a5e3a7c34b80128013008c00d826b003e002400c8e77004e00346e240098036002468f8c53001a009c671400982f2006c0048cc71d0200340138dd2801b121c00a4009836a001c41f8a07008a22ac2238881117a) (ReplayFast.packedGroup 1 0xb40048001006a034a000c0a101a6015c001800922ae0014005800700960e84000400780ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38364 : (runProg 6 (evenMask 217) (s38364,get4 s38364 0) p38364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h60 h80 h94 h96 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z2990 126),Z6863,(R u1 Z3 1)⟩,⟨Z585,Z4165,Z585,Z585⟩,⟨(R Z1358 u94 94),Z4987,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2231,Z5572,Z2231,Z2231⟩⟩,⟨⟨Z139,Z3395,(R Z7112 u24 24),Z139⟩,⟨Z894,Z4406,Z894,Z894⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R Z5112 u60 60) u124 124),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z296 u102 102),Z3613,(R (R (R Z7429 u16 16) u24 24) u80 80),(R Z296 u102 102)⟩,⟨Z1030,(R (R Z4712 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1820,(R Z5246 u127 127),Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z6206,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z486,Z3832,Z7582,Z486⟩,⟨Z1193,(R Z4837 u127 127),Z1193,Z1193⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5407 u127 127),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u126 Z2762 126),Z6562,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3051 u127 127),(R (R Z6935 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z612 u80 80),(R Z4219 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1390,Z5036,Z1390,Z1390⟩,⟨Z2255,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2255,Z2255⟩⟩,⟨⟨Z172,Z3456,(R (R Z7197 u16 16) u80 80),Z172⟩,⟨Z932,Z4476,Z932,Z932⟩,⟨(R u93 Z1593 93),(R Z5158 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3670,(R (R Z7448 u16 16) u80 80),(R u103 Z335 103)⟩,⟨(R u93 Z1076 93),(R Z4750 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1849 104),(R (R Z5284 u102 102) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2588 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z506,Z3883,(R Z7669 u24 24),Z506⟩,⟨(R u96 Z1238 96),(R Z4888 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2151,(R Z5442 u127 127),Z2151,Z2151⟩,⟨(R u103 Z2832 103),Z6743,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3272,Z6987,(R u65 Z62 65)⟩,⟨(R Z694 u16 16),Z4274,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1410,Z5058,Z1410,Z1410⟩,⟨(R Z2291 u124 124),(R Z5674 u102 102),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z191,Z3501,(R Z7320 u24 24),Z191⟩,⟨Z983,(R Z4588 u127 127),Z983,Z983⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5186 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),Z6014,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z380,Z3724,(R (R Z7475 u16 16) u80 80),Z380⟩,⟨Z1125,(R Z4775 u102 102),Z1125,Z1125⟩,⟨Z1871,Z5320,Z1871,Z1871⟩,⟨Z2635,(R (R Z6346 u16 16) u80 80),Z2635,Z2635⟩⟩,⟨⟨Z536,(R (R Z4038 u60 60) u124 124),Z7781,Z536⟩,⟨(R u93 Z1292 93),(R (R Z4918 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,Z5494,Z2175,Z2175⟩,⟨Z2873,(R (R Z6788 u16 16) u80 80),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3333,(R (R Z7071 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z750,Z4344,Z750,Z750⟩,⟨(R u96 Z1450 96),(R (R Z5085 u60 60) u124 124),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2317 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z259,Z3563,(R (R Z7410 u16 16) u80 80),Z259⟩,⟨(R Z1010 u24 24),(R (R Z4664 u60 60) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1763 u102 102),Z5218,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2515 113),Z6102,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R Z7505 u24 24),(R u65 Z446 65)⟩,⟨Z1165,Z4808,Z1165,Z1165⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5358,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z2680 u124 124),Z6426,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z559,(R (R Z4112 u60 60) u124 124),Z559,Z559⟩,⟨Z1330,Z4952,Z1330,Z1330⟩,⟨Z2198,Z5526,Z2198,Z2198⟩,⟨(R u49 Z2908 49),(R Z6818 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3011,Z6869,(R u1 Z12 1)⟩,⟨(R Z590 u16 16),(R (R Z4177 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1369,Z4996,Z1369,Z1369⟩,⟨Z2238,Z5577,Z2238,Z2238⟩⟩,⟨⟨Z148,Z3417,(R Z7117 u24 24),Z148⟩,⟨Z906,(R Z4417 u127 127),Z906,Z906⟩,⟨Z1553,Z5120,Z1553,Z1553⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5843,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z300,Z3635,(R (R (R Z7433 u16 16) u24 24) u80 80),Z300⟩,⟨Z1034,(R (R (R Z4728 u60 60) u124 124) u127 127),Z1034,Z1034⟩,⟨Z1827,Z5253,Z1827,Z1827⟩,⟨(R u113 Z2554 113),Z6226,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z492,Z3847,Z7613,Z492⟩,⟨Z1198,Z4845,Z1198,Z1198⟩,⟨(R u104 Z2075 104),(R (R Z5412 u60 60) u124 124),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 Z2778 126),Z6638,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3196 126),(R (R Z6940 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z616 u80 80),Z4238,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1394,(R Z5041 u127 127),Z1394,Z1394⟩,⟨Z2269,Z5638,Z2269,Z2269⟩⟩,⟨⟨Z177,Z3463,Z7273,Z177⟩,⟨Z941,(R (R Z4504 u60 60) u124 124),Z941,Z941⟩,⟨(R u96 Z1650 96),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2447,Z5954,Z2447,Z2447⟩⟩,⟨⟨(R u103 Z342 103),Z3675,(R (R Z7454 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1091,Z4756,Z1091,Z1091⟩,⟨Z1854,(R Z5297 u127 127),Z1854,Z1854⟩,⟨(R u113 Z2602 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z510,Z3889,Z7716,Z510⟩,⟨Z1243,(R (R Z4895 u60 60) u124 124),Z1243,Z1243⟩,⟨Z2158,(R (R Z5451 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2842,(R (R Z6764 u16 16) u80 80),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 Z3310 96),Z7021,(R u65 Z66 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z4294,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1415,(R Z5064 u102 102),Z1415,Z1415⟩,⟨(R u45 Z2297 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3512,Z7346,(R u1 Z195 1)⟩,⟨Z988,(R Z4606 u102 102),Z988,Z988⟩,⟨Z1725,Z5194,Z1725,Z1725⟩,⟨(R u49 Z2500 49),Z6034,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3733,(R (R Z7484 u16 16) u80 80),(R u104 Z386 104)⟩,⟨Z1133,(R Z4783 u127 127),Z1133,Z1133⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5326 u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2651,Z6358,Z2651,Z2651⟩⟩,⟨⟨Z543,(R Z4047 u127 127),Z7824,Z543⟩,⟨Z1307,(R Z4928 u102 102),Z1307,Z1307⟩,⟨Z2179,Z5499,Z2179,Z2179⟩,⟨Z2879,Z6793,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3351,(R (R Z7076 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z773 u80 80),(R (R Z4357 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1463 u124 124),Z5090,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2322 109),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z264,Z3572,(R (R Z7414 u16 16) u80 80),Z264⟩,⟨Z1018,(R Z4689 u127 127),Z1018,Z1018⟩,⟨(R Z1788 u39 39),Z5223,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2519 113),Z6126,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3793,Z7516,Z459⟩,⟨(R Z1170 u24 24),Z4814,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5376,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2713 113),Z6446,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z563,Z4122,Z563,Z563⟩,⟨Z1336,Z4962,Z1336,Z1336⟩,⟨Z2210,(R Z5531 u127 127),Z2210,Z2210⟩,⟨(R u113 Z2928 113),(R Z6823 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3023 u60 60),(R (R Z6886 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z595,(R Z4186 u127 127),Z595,Z595⟩,⟨Z1376,(R (R Z5018 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2242,(R Z5583 u127 127),Z2242,Z2242⟩⟩,⟨⟨Z160,Z3430,Z7187,Z160⟩,⟨Z921,(R Z4436 u102 102),Z921,Z921⟩,⟨(R u29 Z1567 29),(R Z5126 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),(R Z5849 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z314,Z3642,(R (R Z7438 u16 16) u80 80),Z314⟩,⟨Z1038,Z4736,Z1038,Z1038⟩,⟨Z1834,Z5273,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6266,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z498,Z3856,(R Z7637 u24 24),Z498⟩,⟨(R u96 Z1229 96),(R (R Z4865 u60 60) u124 124),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u109 Z2110 109),Z5425,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2792,Z6690,Z2792,Z2792⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R (R Z6945 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4250 u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1401,(R Z5046 u127 127),Z1401,Z1401⟩,⟨Z2275,Z5643,Z2275,Z2275⟩⟩,⟨⟨Z183,Z3488,(R (R (R Z7295 u16 16) u24 24) u80 80),Z183⟩,⟨Z962,(R Z4555 u102 102),Z962,Z962⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R Z5175 u60 60) u124 124),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z5970 u16 16) u80 80),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨(R u103 Z346 103),Z3708,(R (R Z7459 u16 16) u80 80),(R u103 Z346 103)⟩,⟨(R Z1116 u24 24),Z4764,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1858,(R Z5302 u127 127),Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z517,Z3992,Z7740,Z517⟩,⟨Z1250,Z4904,Z1250,Z1250⟩,⟨Z2162,(R Z5472 u127 127),Z2162,Z2162⟩,⟨(R (R Z2863 u24 24) u40 40),(R (R Z6779 u16 16) u80 80),(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,(R (R Z7053 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z722 u94 94),(R (R Z4304 u60 60) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1437 u60 60),Z5069,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2302 45),(R Z5697 u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3530,(R (R (R Z7399 u16 16) u24 24) u80 80),(R u65 Z227 65)⟩,⟨Z993,(R (R Z4618 u102 102) u127 127),Z993,Z993⟩,⟨Z1735,(R (R Z5205 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2507 113),(R Z6055 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u104 Z395 104),Z3756,(R Z7489 u24 24),(R u104 Z395 104)⟩,⟨(R Z1142 u94 94),Z4794,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1943,Z5335,Z1943,Z1943⟩,⟨Z2664,Z6378,Z2664,Z2664⟩⟩,⟨⟨Z547,Z4064,Z547,Z547⟩,⟨Z1318,(R Z4936 u127 127),Z1318,Z1318⟩,⟨Z2183,(R Z5505 u127 127),Z2183,Z2183⟩,⟨Z2884,Z6800,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,(R (R Z7080 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4366 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1474 29),Z5098,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R (R Z5801 u102 102) u127 127),Z2329,Z2329⟩⟩,⟨⟨Z276,Z3582,(R (R Z7419 u16 16) u80 80),Z276⟩,⟨Z1022,(R (R Z4697 u60 60) u124 124),Z1022,Z1022⟩,⟨(R u103 Z1797 103),Z5230,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2525 49),Z6158,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z472,Z3800,(R Z7567 u24 24),Z472⟩,⟨Z1177,(R (R Z4823 u60 60) u124 124),Z1177,Z1177⟩,⟨(R u103 Z2015 103),(R Z5383 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2744,Z6506,Z2744,Z2744⟩⟩,⟨⟨Z568,Z4132,Z568,Z568⟩,⟨Z1343,(R Z4970 u102 102),Z1343,Z1343⟩,⟨Z2218,(R Z5553 u102 102),Z2218,Z2218⟩,⟨Z2946,Z6839,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3047 u124 124) u127 127),Z6911,(R u65 Z25 65)⟩,⟨Z605,Z4196,Z605,Z605⟩,⟨Z1383,(R Z5024 u102 102),Z1383,Z1383⟩,⟨Z2247,(R Z5597 u127 127),Z2247,Z2247⟩⟩,⟨⟨Z164,Z3451,(R (R Z7191 u16 16) u80 80),Z164⟩,⟨Z927,(R (R Z4460 u60 60) u124 124),Z927,Z927⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5135 u60 60) u124 124),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 Z2409 109),(R Z5856 u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3651,(R (R Z7443 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1042,(R Z4742 u102 102),Z1042,Z1042⟩,⟨(R u104 Z1845 104),(R Z5279 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2578 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z502,Z3875,(R Z7646 u24 24),Z502⟩,⟨Z1233,(R (R (R Z4873 u60 60) u102 102) u124 124),Z1233,Z1233⟩,⟨Z2133,(R Z5430 u127 127),Z2133,Z2133⟩,⟨(R u103 Z2816 103),Z6726,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3234,(R Z6973 u24 24),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4256,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1406,(R (R Z5051 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2283,(R Z5649 u127 127),Z2283,Z2283⟩⟩,⟨⟨Z187,Z3495,(R (R Z7302 u16 16) u80 80),Z187⟩,⟨Z970,(R (R Z4578 u60 60) u124 124),Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5180 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2472 104),Z5990,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3716,(R (R Z7470 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨Z1120,Z4770,Z1120,Z1120⟩,⟨(R u104 Z1862 104),(R (R Z5307 u60 60) u124 124),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2616 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z524,Z4024,Z7754,Z524⟩,⟨(R u29 Z1261 29),Z4914,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2170,(R (R Z5480 u102 102) u127 127),Z2170,Z2170⟩,⟨Z2867,(R (R Z6783 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,Z7066,(R u1 Z89 1)⟩,⟨(R Z745 u16 16),Z4316,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1442,(R Z5079 u102 102),Z1442,Z1442⟩,⟨(R u45 Z2312 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z244,Z3536,(R (R Z7405 u16 16) u80 80),Z244⟩,⟨Z1003,Z4652,Z1003,Z1003⟩,⟨(R Z1759 u102 102),Z5210,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2511 113),Z6078,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3761,Z7496,(R u1 Z421 1)⟩,⟨(R Z1147 u94 94),Z4799,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1948 u40 40),Z5347,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2676 u124 124),Z6406,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z555,Z4095,Z555,Z555⟩,⟨Z1325,Z4947,Z1325,Z1325⟩,⟨Z2187,Z5516,Z2187,Z2187⟩,⟨Z2893,Z6807,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3390,(R Z7095 u24 24),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4384,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),Z5108,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R (R Z5806 u102 102) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z287,Z3593,(R (R (R Z7424 u16 16) u24 24) u80 80),Z287⟩,⟨Z1026,(R Z4706 u127 127),Z1026,Z1026⟩,⟨(R u103 Z1808 103),(R Z5238 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),Z6182,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z478,Z3827,(R Z7575 u24 24),Z478⟩,⟨Z1181,(R Z4829 u102 102),Z1181,Z1181⟩,⟨(R u103 Z2022 103),Z5398,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2755 u62 62),Z6542,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z575,Z4140,Z575,Z575⟩,⟨Z1353,(R (R Z4976 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2223,Z5566,Z2223,Z2223⟩,⟨(R Z2971 u62 62),Z6847,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z2991 126),Z6864,(R u1 Z5 1)⟩,⟨(R Z586 u16 16),Z4171,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1359 u94 94),(R (R Z4988 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2235,Z5573,Z2235,Z2235⟩⟩,⟨⟨Z141,Z3397,(R Z7113 u24 24),Z141⟩,⟨Z900,(R (R Z4409 u60 60) u124 124),Z900,Z900⟩,⟨(R u29 Z1505 29),(R Z5114 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z5839,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z297 u102 102),Z3620,(R (R (R Z7430 u16 16) u24 24) u80 80),(R Z297 u102 102)⟩,⟨Z1031,(R Z4720 u127 127),Z1031,Z1031⟩,⟨Z1821,(R Z5249 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6210,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z488,Z3841,Z7583,Z488⟩,⟨Z1195,(R Z4840 u102 102),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5408,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u126 Z2769 126),Z6574,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 (R u29 Z3121 29) 45),(R (R Z6936 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z613 u80 80),(R Z4220 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1391,Z5037,Z1391,Z1391⟩,⟨Z2257,(R (R Z5624 u102 102) u127 127),Z2257,Z2257⟩⟩,⟨⟨Z173,Z3458,(R (R Z7199 u16 16) u80 80),Z173⟩,⟨Z933,Z4498,Z933,Z933⟩,⟨(R u96 Z1637 96),(R Z5159 u102 102),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5865 u127 127),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3671,(R (R Z7450 u16 16) u80 80),(R u103 Z336 103)⟩,⟨(R u93 Z1077 93),Z4751,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1850 104),Z5292,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2589 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z507,Z3884,(R Z7671 u24 24),Z507⟩,⟨Z1239,Z4890,Z1239,Z1239⟩,⟨Z2152,Z5447,Z2152,Z2152⟩,⟨(R Z2835 u127 127),(R (R Z6749 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3286 u32 32) u60 60) u62 62),Z6991,(R u65 Z63 65)⟩,⟨(R Z695 u16 16),Z4275,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1411,Z5059,Z1411,Z1411⟩,⟨(R Z2292 u124 124),(R Z5675 u102 102),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z192,Z3505,Z7325,Z192⟩,⟨Z984,(R Z4595 u102 102),Z984,Z984⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5187 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),Z6018,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z382,Z3725,(R (R Z7477 u16 16) u80 80),Z382⟩,⟨Z1127,Z4777,Z1127,Z1127⟩,⟨(R u45 Z1879 45),Z5321,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2647,(R (R Z6347 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z539,(R (R Z4039 u60 60) u124 124),Z7818,Z539⟩,⟨(R u93 Z1293 93),(R Z4920 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z5495,Z2176,Z2176⟩,⟨(R u104 Z2874 104),(R (R Z6789 u16 16) u80 80),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3335,(R (R Z7072 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z767,Z4345,Z767,Z767⟩,⟨(R u96 Z1451 96),(R Z5087 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2318 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z261,Z3564,(R (R (R Z7411 u16 16) u24 24) u80 80),Z261⟩,⟨(R Z1015 u24 24),Z4677,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1765,(R (R Z5219 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R Z7506 u24 24),(R u65 Z447 65)⟩,⟨Z1166,Z4809,Z1166,Z1166⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5360 u60 60) u124 124),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u49 Z2682 49),Z6434,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z560,(R Z4118 u127 127),Z560,Z560⟩,⟨Z1332,Z4959,Z1332,Z1332⟩,⟨Z2199,Z5527,Z2199,Z2199⟩,⟨Z2916,(R Z6819 u24 24),Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3016,Z6873,(R u1 Z18 1)⟩,⟨(R Z591 u16 16),(R (R Z4178 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1370,Z4997,Z1370,Z1370⟩,⟨Z2239,(R (R Z5578 u60 60) u124 124),Z2239,Z2239⟩⟩,⟨⟨Z153,Z3422,Z7153,Z153⟩,⟨Z907,(R Z4418 u127 127),Z907,Z907⟩,⟨(R u29 Z1564 29),Z5121,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R (R Z5844 u60 60) u124 124),Z2382,Z2382⟩⟩,⟨⟨Z302,Z3637,(R (R Z7434 u16 16) u80 80),Z302⟩,⟨Z1035,Z4733,Z1035,Z1035⟩,⟨Z1828,Z5254,Z1828,Z1828⟩,⟨(R u113 Z2555 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z495,Z3848,Z7616,Z495⟩,⟨Z1199,(R (R Z4846 u60 60) u124 124),Z1199,Z1199⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5414 u127 127),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z2783 u102 102),Z6642,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z3198 126),(R (R Z6941 u16 16) u80 80),Z35⟩,⟨(R Z617 u80 80),(R (R Z4242 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1395,Z5042,Z1395,Z1395⟩,⟨Z2270,Z5639,Z2270,Z2270⟩⟩,⟨⟨Z178,Z3464,Z7277,Z178⟩,⟨Z957,(R Z4510 u127 127),Z957,Z957⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R Z5164 u102 102) u127 127),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R Z2456 u40 40),Z5958,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z343,Z3677,(R (R Z7455 u16 16) u80 80),Z343⟩,⟨Z1095,Z4758,Z1095,Z1095⟩,⟨(R u104 Z1855 104),Z5298,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2603 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z511,Z3976,Z7718,Z511⟩,⟨(R u96 Z1244 96),(R Z4897 u127 127),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2159,(R Z5453 u127 127),Z2159,Z2159⟩,⟨Z2845,Z6768,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,Z7022,(R u65 Z67 65)⟩,⟨(R Z719 u80 80),Z4298,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1416,Z5066,Z1416,Z1416⟩,⟨(R u45 Z2298 45),Z5693,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3521,Z7381,(R u1 Z206 1)⟩,⟨Z989,(R (R (R Z4610 u60 60) u102 102) u124 124),Z989,Z989⟩,⟨Z1729,(R Z5199 u102 102),Z1729,Z1729⟩,⟨(R u49 Z2502 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u104 Z389 104),Z3735,(R (R Z7485 u16 16) u80 80),(R u104 Z389 104)⟩,⟨Z1134,Z4785,Z1134,Z1134⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5328,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2652 u60 60),Z6362,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z544,(R Z4048 u127 127),Z7829,Z544⟩,⟨Z1309,Z4932,Z1309,Z1309⟩,⟨Z2180,(R (R Z5500 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u104 Z2880 104),(R Z6794 u24 24),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3352,(R (R Z7077 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z774 u80 80),(R (R Z4358 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5093 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z5796 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z265,Z3574,(R (R Z7416 u16 16) u80 80),Z265⟩,⟨Z1019,(R Z4692 u127 127),Z1019,Z1019⟩,⟨Z1789,Z5225,Z1789,Z1789⟩,⟨(R u113 Z2521 113),Z6130,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z465,Z3794,Z7546,Z465⟩,⟨(R Z1172 u24 24),(R Z4817 u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5378,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u113 Z2714 113),(R Z6458 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z564,Z4123,Z564,Z564⟩,⟨Z1337,(R (R Z4963 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2211,Z5545,Z2211,Z2211⟩,⟨(R u113 Z2933 113),(R Z6826 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3041,(R (R Z6902 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z599,(R Z4187 u127 127),Z599,Z599⟩,⟨Z1380,(R Z5020 u127 127),Z1380,Z1380⟩,⟨Z2243,(R (R (R Z5585 u60 60) u124 124) u127 127),Z2243,Z2243⟩⟩,⟨⟨Z161,Z3433,(R (R Z7188 u16 16) u80 80),Z161⟩,⟨Z922,(R (R Z4457 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1568 29),(R Z5129 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z317,Z3644,(R (R Z7439 u16 16) u80 80),Z317⟩,⟨Z1039,Z4737,Z1039,Z1039⟩,⟨Z1838,(R (R Z5274 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2575,Z6270,Z2575,Z2575⟩⟩,⟨⟨Z499,Z3861,(R Z7641 u24 24),Z499⟩,⟨Z1230,(R Z4869 u102 102),Z1230,Z1230⟩,⟨(R u109 Z2115 109),Z5426,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2796,Z6694,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R Z6947 u24 24),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4251 u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1402,Z5047,Z1402,Z1402⟩,⟨Z2277,(R (R Z5644 u60 60) u124 124),Z2277,Z2277⟩⟩,⟨⟨Z184,Z3489,(R (R Z7296 u16 16) u80 80),Z184⟩,⟨Z967,Z4564,Z967,Z967⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),(R Z5177 u127 127),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R (R Z2460 u16 16) u40 40),Z5974,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z347,Z3710,(R (R Z7460 u16 16) u80 80),Z347⟩,⟨(R Z1117 u24 24),(R (R Z4765 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1859,Z5303,Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z518,Z3993,Z7748,Z518⟩,⟨Z1254,Z4906,Z1254,Z1254⟩,⟨Z2164,(R Z5475 u102 102),Z2164,Z2164⟩,⟨(R (R Z2864 u24 24) u40 40),(R (R Z6780 u16 16) u80 80),(R (R Z2864 u24 24) u40 40),(R (R Z2864 u24 24) u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3321,(R Z7056 u24 24),(R u65 Z71 65)⟩,⟨Z724,(R Z4310 u127 127),Z724,Z724⟩,⟨(R (R Z1438 u32 32) u60 60),(R (R Z5070 u60 60) u124 124),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u45 Z2303 45),Z5698,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3531,(R (R Z7400 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z997,(R (R Z4619 u102 102) u127 127),Z997,Z997⟩,⟨Z1736,(R Z5207 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2508 113),Z6058,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u104 Z398 104),Z3758,Z7490,(R u104 Z398 104)⟩,⟨(R Z1143 u94 94),Z4795,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1945 u40 40),Z5336,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2667,Z6386,Z2667,Z2667⟩⟩,⟨⟨Z548,Z4066,Z548,Z548⟩,⟨Z1321,Z4938,Z1321,Z1321⟩,⟨Z2184,(R (R (R Z5507 u60 60) u124 124) u127 127),Z2184,Z2184⟩,⟨(R u104 Z2885 104),Z6801,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3382,(R (R Z7081 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4368 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1477 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R Z5802 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z281,Z3585,(R (R Z7421 u16 16) u80 80),Z281⟩,⟨Z1023,(R (R Z4698 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u103 Z1798 103),Z5231,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2526 49),Z6170,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z475,Z3813,(R Z7571 u24 24),Z475⟩,⟨Z1178,(R Z4825 u127 127),Z1178,Z1178⟩,⟨(R u103 Z2016 103),(R Z5385 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2746,Z6510,Z2746,Z2746⟩⟩,⟨⟨Z569,Z4134,Z569,Z569⟩,⟨Z1347,Z4973,Z1347,Z1347⟩,⟨Z2219,(R Z5554 u102 102),Z2219,Z2219⟩,⟨(R (R Z2967 u60 60) u62 62),Z6841,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3048 u124 124) u127 127),(R (R Z6932 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z606,Z4198,Z606,Z606⟩,⟨Z1386,(R Z5025 u102 102),Z1386,Z1386⟩,⟨Z2249,Z5611,Z2249,Z2249⟩⟩,⟨⟨Z165,Z3452,(R (R Z7192 u16 16) u80 80),Z165⟩,⟨Z928,(R Z4466 u127 127),Z928,Z928⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5137 u127 127),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5857 u60 60) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z332,Z3653,(R (R Z7444 u16 16) u80 80),Z332⟩,⟨(R u29 Z1044 29),Z4744,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,(R Z5280 u102 102),Z1846,Z1846⟩,⟨(R u49 Z2579 49),(R (R Z6295 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z503,Z3880,(R Z7654 u24 24),Z503⟩,⟨Z1234,(R (R Z4875 u102 102) u127 127),Z1234,Z1234⟩,⟨Z2136,(R Z5434 u102 102),Z2136,Z2136⟩,⟨(R u103 Z2819 103),Z6732,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3235,(R Z6975 u24 24),(R u1 Z43 1)⟩,⟨Z671,Z4258,Z671,Z671⟩,⟨Z1407,(R Z5053 u127 127),Z1407,Z1407⟩,⟨Z2286,(R (R (R Z5651 u60 60) u124 124) u127 127),Z2286,Z2286⟩⟩,⟨⟨Z188,Z3496,(R (R Z7303 u16 16) u80 80),Z188⟩,⟨Z972,(R (R Z4579 u60 60) u124 124),Z972,Z972⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5182 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2478 104),Z5994,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3718,(R (R Z7472 u16 16) u80 80),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1121 u24 24),Z4771,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u104 Z1863 104),(R Z5309 u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2617 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z525,Z4030,Z7758,Z525⟩,⟨(R u93 Z1281 93),Z4915,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z5488,Z2171,Z2171⟩,⟨Z2868,(R (R Z6784 u16 16) u80 80),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3326,(R (R Z7068 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z746 u16 16),Z4320,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 Z1444 96),Z5081,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2313 109),(R Z5704 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z247,Z3538,(R (R Z7406 u16 16) u80 80),Z247⟩,⟨Z1004,Z4655,Z1004,Z1004⟩,⟨(R Z1760 u102 102),(R Z5213 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2512 113),Z6090,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z7500,(R u65 Z434 65)⟩,⟨Z1148,Z4800,Z1148,Z1148⟩,⟨Z1949,(R (R Z5349 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2677,Z6410,Z2677,Z2677⟩⟩,⟨⟨Z556,Z4106,Z556,Z556⟩,⟨Z1327,Z4948,Z1327,Z1327⟩,⟨Z2188,Z5517,Z2188,Z2188⟩,⟨(R u49 Z2895 49),Z6811,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3392,(R Z7107 u24 24),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4397,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1491 93),Z5109,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z290,Z3594,(R (R (R Z7425 u16 16) u24 24) u80 80),Z290⟩,⟨Z1027,(R Z4707 u127 127),Z1027,Z1027⟩,⟨(R u103 Z1809 103),Z5242,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),(R Z6186 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z482,Z3829,(R Z7576 u24 24),Z482⟩,⟨Z1182,Z4831,Z1182,Z1182⟩,⟨(R u103 Z2029 103),(R (R Z5400 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2758 u62 62),Z6546,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z579,Z4143,Z579,Z579⟩,⟨(R Z1354 u94 94),(R Z4978 u127 127),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2224,Z5567,Z2224,Z2224⟩,⟨(R u126 Z2978 126),Z6849,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2996 u124 124),Z6865,(R u1 Z10 1)⟩,⟨(R Z587 u16 16),Z4174,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1360,(R Z4990 u127 127),Z1360,Z1360⟩,⟨Z2236,(R (R Z5574 u60 60) u124 124),Z2236,Z2236⟩⟩,⟨⟨Z146,Z3399,(R Z7114 u24 24),Z146⟩,⟨Z901,(R (R Z4410 u60 60) u124 124),Z901,Z901⟩,⟨(R u29 Z1506 29),Z5115,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5840 u60 60) u124 124),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z298 u102 102),Z3632,(R (R (R Z7431 u16 16) u24 24) u80 80),(R Z298 u102 102)⟩,⟨Z1032,(R (R (R Z4726 u60 60) u124 124) u127 127),Z1032,Z1032⟩,⟨Z1822,Z5251,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6218,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z489,Z3843,Z7598,Z489⟩,⟨Z1196,Z4842,Z1196,Z1196⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z5409 u60 60) u124 124),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u126 Z2771 126),Z6578,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 (R u29 Z3124 29) 45),(R (R Z6937 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z614 u80 80),Z4229,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1392,Z5038,Z1392,Z1392⟩,⟨Z2260,Z5633,Z2260,Z2260⟩⟩,⟨⟨Z175,Z3460,(R (R Z7200 u16 16) u80 80),Z175⟩,⟨Z934,(R (R Z4502 u60 60) u124 124),Z934,Z934⟩,⟨(R u96 Z1639 96),(R Z5160 u102 102),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2435,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2435,Z2435⟩⟩,⟨⟨Z340,Z3672,(R (R Z7451 u16 16) u80 80),Z340⟩,⟨(R u93 Z1082 93),Z4754,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1851 104),Z5294,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2590 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z508,Z3885,(R Z7672 u24 24),Z508⟩,⟨(R u96 Z1241 96),(R (R Z4891 u60 60) u124 124),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2156,Z5448,Z2156,Z2156⟩,⟨Z2840,Z6759,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R u96 Z3305 96) 126),Z7000,(R u65 Z64 65)⟩,⟨Z696,Z4276,Z696,Z696⟩,⟨Z1412,Z5060,Z1412,Z1412⟩,⟨(R Z2293 u124 124),(R (R (R Z5677 u60 60) u102 102) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z193,Z3506,(R Z7332 u24 24),Z193⟩,⟨Z985,(R Z4596 u102 102),Z985,Z985⟩,⟨Z1712,(R Z5189 u127 127),Z1712,Z1712⟩,⟨(R u49 Z2496 49),Z6022,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3729,(R (R Z7478 u16 16) u80 80),(R u104 Z383 104)⟩,⟨Z1128,Z4780,Z1128,Z1128⟩,⟨(R u45 Z1880 45),Z5322,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2649 u60 60),Z6350,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z541,(R (R Z4040 u60 60) u124 124),Z7822,Z541⟩,⟨(R u93 Z1299 93),Z4923,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,(R (R Z5496 u60 60) u124 124),Z2177,Z2177⟩,⟨(R u104 Z2876 104),(R (R Z6791 u16 16) u80 80),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3337,(R (R Z7073 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z771 u80 80),Z4348,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1453,Z5088,Z1453,Z1453⟩,⟨(R u109 Z2319 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z262,Z3566,(R (R Z7412 u16 16) u80 80),Z262⟩,⟨Z1016,(R (R Z4683 u60 60) u124 124),Z1016,Z1016⟩,⟨(R Z1786 u39 39),(R Z5221 u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2517 113),Z6114,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3769,(R Z7509 u24 24),(R u65 Z452 65)⟩,⟨Z1167,(R (R Z4810 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5362 u127 127),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u49 Z2694 49),Z6438,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z561,(R Z4119 u127 127),Z561,Z561⟩,⟨Z1333,Z4960,Z1333,Z1333⟩,⟨Z2205,Z5528,Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R Z6820 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3018,Z6874,(R u65 Z19 65)⟩,⟨Z593,(R (R Z4179 u60 60) u124 124),Z593,Z593⟩,⟨Z1374,(R (R Z4999 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2240,(R Z5580 u127 127),Z2240,Z2240⟩⟩,⟨⟨Z158,Z3424,Z7158,Z158⟩,⟨Z908,(R Z4420 u127 127),Z908,Z908⟩,⟨(R u29 Z1565 29),Z5122,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),(R Z5846 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z305,Z3639,(R (R Z7435 u16 16) u80 80),Z305⟩,⟨Z1036,Z4734,Z1036,Z1036⟩,⟨Z1832,(R (R Z5255 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z6238,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z496,Z3854,Z7618,Z496⟩,⟨Z1200,(R Z4848 u127 127),Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R (R (R Z5416 u60 60) u124 124) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6658,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R Z3205 u125 125) 126),(R (R Z6942 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z618,(R (R Z4243 u60 60) u124 124),Z618,Z618⟩,⟨Z1396,Z5043,Z1396,Z1396⟩,⟨Z2272,(R (R Z5640 u60 60) u124 124),Z2272,Z2272⟩⟩,⟨⟨Z181,Z3465,Z7278,Z181⟩,⟨Z959,(R Z4511 u127 127),Z959,Z959⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5173,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5962,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u103 Z344 103),Z3706,(R (R Z7456 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1102,Z4761,Z1102,Z1102⟩,⟨(R u104 Z1856 104),Z5299,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2604 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,Z3980,Z7734,Z512⟩,⟨(R u96 Z1245 96),(R (R Z4898 u60 60) u124 124),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2160,Z5467,Z2160,Z2160⟩,⟨Z2851,Z6774,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R (R Z7038 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z4300,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1421,Z5067,Z1421,Z1421⟩,⟨(R u45 Z2299 45),Z5694,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3527,Z7382,(R u65 Z221 65)⟩,⟨Z991,(R (R (R Z4611 u60 60) u102 102) u124 124),Z991,Z991⟩,⟨Z1730,Z5203,Z1730,Z1730⟩,⟨(R u49 Z2505 49),(R (R Z6043 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z391,Z3738,(R (R Z7486 u16 16) u80 80),Z391⟩,⟨Z1137,(R Z4790 u102 102),Z1137,Z1137⟩,⟨Z1930,Z5333,Z1930,Z1930⟩,⟨Z2660,Z6366,Z2660,Z2660⟩⟩,⟨⟨Z545,Z4051,Z7833,Z545⟩,⟨Z1315,Z4933,Z1315,Z1315⟩,⟨Z2181,(R Z5502 u127 127),Z2181,Z2181⟩,⟨(R u104 Z2882 104),Z6795,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3355,(R (R Z7078 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z776,(R (R Z4359 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1470 29),Z5096,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R Z5797 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z267,Z3575,(R (R Z7417 u16 16) u80 80),Z267⟩,⟨Z1020,Z4694,Z1020,Z1020⟩,⟨(R Z1791 u39 39),(R Z5226 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2523 49),Z6142,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z466,Z3797,Z7547,Z466⟩,⟨(R Z1173 u24 24),Z4819,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5379 u60 60) u124 124),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R Z2731 u125 125),(R Z6466 u24 24),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,⟨Z1341,(R Z4965 u127 127),Z1341,Z1341⟩,⟨Z2212,(R (R Z5548 u60 60) u124 124),Z2212,Z2212⟩,⟨(R u113 Z2934 113),Z6833,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3045,Z6906,(R u65 Z23 65)⟩,⟨Z600,(R Z4188 u127 127),Z600,Z600⟩,⟨Z1381,(R Z5022 u102 102),Z1381,Z1381⟩,⟨Z2244,Z5593,Z2244,Z2244⟩⟩,⟨⟨Z162,Z3434,(R (R Z7189 u16 16) u80 80),Z162⟩,⟨Z923,(R (R Z4458 u60 60) u124 124),Z923,Z923⟩,⟨(R u29 Z1569 29),Z5132,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z5853,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3645,(R (R Z7440 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1040,Z4738,Z1040,Z1040⟩,⟨(R Z1840 u40 40),(R Z5276 u127 127),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2576 49),Z6282,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z500,Z3866,(R Z7643 u24 24),Z500⟩,⟨Z1231,(R Z4871 u102 102),Z1231,Z1231⟩,⟨(R u109 Z2121 109),Z5427,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2802,Z6714,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 (R (R Z3209 u94 94) u125 125) 126),Z6958,(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4252 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1403,(R (R Z5048 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2279,(R Z5646 u127 127),Z2279,Z2279⟩⟩,⟨⟨Z185,Z3491,(R (R Z7298 u16 16) u80 80),Z185⟩,⟨Z968,Z4568,Z968,Z968⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5178,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2461 u16 16) u40 40),Z5978,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z353,Z3712,(R (R Z7468 u16 16) u80 80),Z353⟩,⟨(R Z1118 u24 24),(R Z4767 u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,(R (R Z5304 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2614 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z519,Z3996,Z7750,Z519⟩,⟨(R u29 Z1255 29),Z4907,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,(R Z5476 u102 102),Z2165,Z2165⟩,⟨(R (R Z2865 u24 24) u40 40),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R Z2865 u24 24) u40 40),(R (R Z2865 u24 24) u40 40)⟩⟩⟩,⟨⟨⟨Z87,Z3323,Z7057,Z87⟩,⟨Z741,(R Z4312 u127 127),Z741,Z741⟩,⟨(R u96 Z1440 96),(R Z5072 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2304 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3533,(R (R Z7402 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z998,(R (R Z4620 u102 102) u127 127),Z998,Z998⟩,⟨Z1753,Z5208,Z1753,Z1753⟩,⟨(R u113 Z2509 113),Z6062,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3759,Z7494,(R Z400 u80 80)⟩,⟨(R Z1145 u94 94),(R (R Z4796 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z1946 u40 40),(R (R Z5337 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2670,Z6394,Z2670,Z2670⟩⟩,⟨⟨Z550,Z4068,Z550,Z550⟩,⟨Z1322,Z4942,Z1322,Z1322⟩,⟨Z2185,Z5514,Z2185,Z2185⟩,⟨(R u104 Z2886 104),Z6802,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3384,(R Z7083 u24 24),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4373,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1483 29),(R Z5101 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R Z5803 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z284,Z3589,(R (R Z7422 u16 16) u80 80),Z284⟩,⟨Z1024,(R (R Z4699 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1799,(R (R Z5232 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2528 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z476,Z3823,(R Z7572 u24 24),Z476⟩,⟨Z1179,Z4826,Z1179,Z1179⟩,⟨(R u103 Z2019 103),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2750,Z6518,Z2750,Z2750⟩⟩,⟨⟨Z573,Z4136,Z573,Z573⟩,⟨Z1348,Z4974,Z1348,Z1348⟩,⟨Z2220,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2220,Z2220⟩,⟨(R (R Z2968 u60 60) u62 62),Z6842,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3049 u124 124),(R (R Z6933 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z607,Z4200,Z607,Z607⟩,⟨Z1388,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1388,Z1388⟩,⟨Z2251,(R (R Z5614 u60 60) u124 124),Z2251,Z2251⟩⟩,⟨⟨Z166,Z3454,(R (R Z7193 u16 16) u80 80),Z166⟩,⟨Z930,(R Z4467 u127 127),Z930,Z930⟩,⟨(R u93 Z1590 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),(R Z5859 u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3656,(R (R Z7446 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1065,Z4747,Z1065,Z1065⟩,⟨Z1847,(R Z5281 u102 102),Z1847,Z1847⟩,⟨(R u49 Z2586 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z504,Z3881,(R Z7655 u24 24),Z504⟩,⟨(R u96 Z1235 96),Z4885,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2145,Z5438,Z2145,Z2145⟩,⟨Z2820,(R (R Z6733 u16 16) u80 80),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3237,(R Z6977 u24 24),(R u1 Z44 1)⟩,⟨(R Z692 u16 16),Z4260,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1408,(R (R (R Z5055 u60 60) u124 124) u127 127),Z1408,Z1408⟩,⟨(R Z2289 u124 124),(R (R Z5669 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z189,Z3498,(R (R Z7305 u16 16) u80 80),Z189⟩,⟨Z979,(R (R Z4580 u60 60) u124 124),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5183,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2484 u80 80),Z6002,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3719,(R (R Z7473 u16 16) u80 80),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1122,Z4772,Z1122,Z1122⟩,⟨Z1864,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1864,Z1864⟩,⟨Z2626,(R (R Z6343 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z530,Z4036,Z7776,Z530⟩,⟨(R u93 Z1286 93),Z4916,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2173,(R (R Z5491 u60 60) u124 124),Z2173,Z2173⟩,⟨(R u104 Z2869 104),(R (R Z6786 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,(R (R Z7069 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z747 u16 16),Z4332,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 Z1445 96),Z5082,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2314 109),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z250,Z3540,(R (R Z7408 u16 16) u80 80),Z250⟩,⟨Z1005,(R (R Z4662 u60 60) u124 124),Z1005,Z1005⟩,⟨(R Z1761 u102 102),Z5216,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2513 113),Z6094,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R Z7501 u24 24),(R u65 Z440 65)⟩,⟨Z1160,Z4801,Z1160,Z1160⟩,⟨(R Z1950 u40 40),(R Z5354 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2678 u124 124),Z6414,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z557,(R (R Z4110 u60 60) u124 124),Z557,Z557⟩,⟨Z1328,(R (R Z4949 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2189,(R (R Z5518 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u49 Z2902 49),Z6812,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3393,(R Z7108 u24 24),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4400,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),Z5110,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),(R (R Z5810 u102 102) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z294,Z3595,(R (R (R Z7427 u16 16) u24 24) u80 80),Z294⟩,⟨Z1028,(R (R Z4710 u60 60) u124 124),Z1028,Z1028⟩,⟨Z1815,Z5243,Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z6190,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z483,Z3830,(R Z7577 u24 24),Z483⟩,⟨Z1183,Z4834,Z1183,Z1183⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5403,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2759 u62 62),Z6554,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z580,(R Z4156 u102 102),Z580,Z580⟩,⟨(R Z1355 u94 94),Z4985,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2225,(R (R Z5569 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u126 Z2979 126),Z6850,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2999,Z6868,(R u1 Z11 1)⟩,⟨(R Z588 u16 16),Z4176,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1368,(R Z4993 u102 102),Z1368,Z1368⟩,⟨Z2237,(R Z5576 u127 127),Z2237,Z2237⟩⟩,⟨⟨Z147,Z3412,(R Z7116 u24 24),Z147⟩,⟨Z904,(R (R Z4412 u60 60) u124 124),Z904,Z904⟩,⟨(R u29 Z1508 29),(R Z5118 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z5842 u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z299 u102 102),Z3633,(R (R (R Z7432 u16 16) u24 24) u80 80),(R Z299 u102 102)⟩,⟨Z1033,(R (R (R Z4727 u60 60) u124 124) u127 127),Z1033,Z1033⟩,⟨Z1826,Z5252,Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z6222,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z491,Z3845,Z7612,Z491⟩,⟨Z1197,Z4844,Z1197,Z1197⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5411 u127 127),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u126 Z2775 126),Z6630,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3195 126),(R (R Z6939 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z615,Z4234,Z615,Z615⟩,⟨Z1393,(R (R Z5039 u60 60) u124 124),Z1393,Z1393⟩,⟨(R Z2266 u60 60),(R (R Z5635 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z176,Z3462,(R (R Z7201 u16 16) u80 80),Z176⟩,⟨Z936,(R (R Z4503 u60 60) u124 124),Z936,Z936⟩,⟨(R u96 Z1641 96),(R Z5161 u102 102),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2441,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2441,Z2441⟩⟩,⟨⟨(R u103 Z341 103),Z3674,(R (R Z7452 u16 16) u80 80),(R u103 Z341 103)⟩,⟨(R u93 Z1083 93),Z4755,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,(R (R Z5295 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2591 49),(R (R Z6311 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z509,Z3886,(R Z7684 u24 24),Z509⟩,⟨(R u96 Z1242 96),Z4894,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2157,Z5449,Z2157,Z2157⟩,⟨Z2841,Z6763,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 (R u96 Z3306 96) 126),Z7017,(R u65 Z65 65)⟩,⟨Z715,(R Z4280 u102 102),Z715,Z715⟩,⟨Z1413,Z5061,Z1413,Z1413⟩,⟨(R Z2294 u124 124),Z5688,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z194,Z3510,(R Z7341 u24 24),Z194⟩,⟨Z986,(R Z4603 u102 102),Z986,Z986⟩,⟨Z1723,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2497 49),Z6026,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z385,Z3732,(R (R Z7481 u16 16) u80 80),Z385⟩,⟨Z1131,(R (R Z4781 u60 60) u124 124),Z1131,Z1131⟩,⟨(R Z1894 u39 39),(R (R Z5324 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2650 u60 60),Z6351,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z542,(R Z4046 u127 127),Z7823,Z542⟩,⟨Z1304,Z4924,Z1304,Z1304⟩,⟨Z2178,(R Z5498 u127 127),Z2178,Z2178⟩,⟨(R u104 Z2878 104),(R (R Z6792 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3339,(R (R Z7075 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z772 u80 80),Z4356,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 Z1456 96),Z5089,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u109 Z2321 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z263,Z3568,(R (R Z7413 u16 16) u80 80),Z263⟩,⟨Z1017,(R (R Z4684 u60 60) u124 124),Z1017,Z1017⟩,⟨(R Z1787 u39 39),Z5222,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2518 113),(R Z6122 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3773,(R Z7511 u24 24),Z455⟩,⟨(R Z1169 u24 24),(R Z4812 u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5375,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2708 113),Z6442,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z562,(R Z4120 u127 127),Z562,Z562⟩,⟨Z1335,Z4961,Z1335,Z1335⟩,⟨Z2209,(R (R Z5529 u60 60) u124 124),Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z6822 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3020 u60 60),Z6875,(R u65 Z20 65)⟩,⟨Z594,(R (R Z4180 u60 60) u124 124),Z594,Z594⟩,⟨Z1375,Z5017,Z1375,Z1375⟩,⟨Z2241,(R (R Z5581 u60 60) u124 124),Z2241,Z2241⟩⟩,⟨⟨Z159,Z3427,(R (R Z7173 u16 16) u80 80),Z159⟩,⟨Z920,Z4432,Z920,Z920⟩,⟨(R u29 Z1566 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z308,Z3641,(R (R Z7437 u16 16) u80 80),Z308⟩,⟨Z1037,Z4735,Z1037,Z1037⟩,⟨Z1833,(R Z5268 u102 102),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6254,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z497,Z3855,(R Z7636 u24 24),Z497⟩,⟨Z1228,Z4861,Z1228,Z1228⟩,⟨Z2107,Z5424,Z2107,Z2107⟩,⟨Z2789,Z6666,Z2789,Z2789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R (R Z6944 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4244 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1400,(R (R Z5044 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2273,(R Z5642 u127 127),Z2273,Z2273⟩⟩,⟨⟨Z182,Z3467,(R (R Z7294 u16 16) u80 80),Z182⟩,⟨Z960,(R Z4512 u127 127),Z960,Z960⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z5174,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R Z2458 u16 16),Z5966,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u103 Z345 103),Z3707,(R (R Z7457 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1114,Z4763,Z1114,Z1114⟩,⟨(R u104 Z1857 104),(R (R Z5300 u60 60) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2605 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z513,Z3984,Z7735,Z513⟩,⟨(R u96 Z1247 96),(R (R (R Z4902 u60 60) u124 124) u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2161,(R (R Z5470 u60 60) u124 124),Z2161,Z2161⟩,⟨(R Z2862 u24 24),Z6778,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,(R Z7041 u24 24),(R u65 Z69 65)⟩,⟨(R (R Z721 u80 80) u94 94),(R (R Z4302 u60 60) u124 124),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1427,Z5068,Z1427,Z1427⟩,⟨(R u45 Z2300 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3528,(R (R Z7398 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z992,(R (R (R Z4612 u60 60) u102 102) u124 124),Z992,Z992⟩,⟨Z1731,Z5204,Z1731,Z1731⟩,⟨(R u113 Z2506 113),(R Z6054 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3741,(R (R Z7488 u16 16) u80 80),(R u104 Z392 104)⟩,⟨Z1140,Z4792,Z1140,Z1140⟩,⟨Z1931,Z5334,Z1931,Z1931⟩,⟨Z2661,Z6374,Z2661,Z2661⟩⟩,⟨⟨Z546,Z4052,Z7834,Z546⟩,⟨Z1316,(R (R Z4934 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2182,(R (R Z5503 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u104 Z2883 104),Z6799,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,(R (R Z7079 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4360 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1472 29),Z5097,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z5799 u60 60) u102 102) u124 124),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z275,Z3581,(R (R Z7418 u16 16) u80 80),Z275⟩,⟨Z1021,Z4696,Z1021,Z1021⟩,⟨(R u103 Z1796 103),Z5229,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),Z6146,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z471,Z3799,Z7552,Z471⟩,⟨Z1175,Z4822,Z1175,Z1175⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5381 u127 127),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2734,Z6494,Z2734,Z2734⟩⟩,⟨⟨Z567,Z4126,Z567,Z567⟩,⟨Z1342,Z4966,Z1342,Z1342⟩,⟨Z2217,(R Z5552 u102 102),Z2217,Z2217⟩,⟨(R u113 Z2939 113),Z6834,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3046 u124 124) u127 127),Z6910,(R u65 Z24 65)⟩,⟨Z601,Z4190,Z601,Z601⟩,⟨Z1382,(R Z5023 u102 102),Z1382,Z1382⟩,⟨Z2246,(R (R Z5595 u60 60) u124 124),Z2246,Z2246⟩⟩,⟨⟨Z163,Z3439,(R (R (R Z7190 u16 16) u24 24) u80 80),Z163⟩,⟨Z926,(R (R Z4459 u60 60) u124 124),Z926,Z926⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5133,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 Z2398 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z329,Z3649,(R (R Z7442 u16 16) u80 80),Z329⟩,⟨Z1041,Z4739,Z1041,Z1041⟩,⟨(R Z1843 u40 40),(R Z5278 u102 102),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2577 49),Z6286,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z501,Z3868,(R Z7645 u24 24),Z501⟩,⟨(R u96 Z1232 96),(R Z4872 u102 102),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u109 Z2122 109),(R (R Z5428 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2805,(R (R Z6716 u16 16) u80 80),Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3216,Z6967,(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4254,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1404,(R Z5050 u127 127),Z1404,Z1404⟩,⟨Z2281,(R (R Z5647 u60 60) u124 124),Z2281,Z2281⟩⟩,⟨⟨Z186,Z3493,(R (R Z7300 u16 16) u80 80),Z186⟩,⟨Z969,Z4576,Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5179,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2466 104),Z5986,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z354,Z3715,(R (R Z7469 u16 16) u80 80),Z354⟩,⟨(R Z1119 u24 24),Z4769,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u104 Z1861 104),(R Z5306 u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2615 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z522,Z4000,Z7753,Z522⟩,⟨(R u29 Z1260 29),(R Z4912 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2166,(R (R (R Z5478 u60 60) u102 102) u124 124),Z2166,Z2166⟩,⟨(R (R Z2866 u24 24) u40 40),(R (R Z6782 u16 16) u80 80),(R (R Z2866 u24 24) u40 40),(R (R Z2866 u24 24) u40 40)⟩⟩⟩,⟨⟨⟨Z88,Z3324,Z7062,Z88⟩,⟨Z742,Z4313,Z742,Z742⟩,⟨Z1441,Z5075,Z1441,Z1441⟩,⟨(R u45 Z2306 45),(R Z5701 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3534,(R (R Z7404 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z999,Z4649,Z999,Z999⟩,⟨Z1754,Z5209,Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6074,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3760,Z7495,(R u1 Z408 1)⟩,⟨(R Z1146 u94 94),(R Z4798 u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1947 u40 40),(R Z5339 u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2675 u124 124),Z6398,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z551,(R Z4088 u102 102),Z551,Z551⟩,⟨Z1323,Z4946,Z1323,Z1323⟩,⟨Z2186,Z5515,Z2186,Z2186⟩,⟨Z2888,(R Z6806 u24 24),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3385,Z7093,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4374,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),(R Z5106 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z285,Z3591,(R (R (R Z7423 u16 16) u24 24) u80 80),Z285⟩,⟨Z1025,(R (R Z4700 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1800,(R Z5234 u127 127),Z1800,Z1800⟩,⟨(R u49 Z2529 49),Z6178,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z477,Z3826,(R Z7573 u24 24),Z477⟩,⟨Z1180,Z4828,Z1180,Z1180⟩,⟨(R u103 Z2021 103),Z5397,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2753,Z6534,Z2753,Z2753⟩⟩,⟨⟨Z574,Z4139,Z574,Z574⟩,⟨Z1349,Z4975,Z1349,Z1349⟩,⟨Z2222,(R (R Z5558 u102 102) u127 127),Z2222,Z2222⟩,⟨(R Z2970 u60 60),Z6843,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3050 u124 124) u127 127),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u65 Z28 65)⟩,⟨Z611,Z4216,Z611,Z611⟩,⟨Z1389,(R (R Z5028 u102 102) u127 127),Z1389,Z1389⟩,⟨Z2253,(R Z5620 u102 102),Z2253,Z2253⟩⟩,⟨⟨Z167,Z3455,(R (R Z7195 u16 16) u80 80),Z167⟩,⟨Z931,(R Z4468 u127 127),Z931,Z931⟩,⟨(R u93 Z1591 93),(R Z5156 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z334,Z3668,(R (R Z7447 u16 16) u80 80),Z334⟩,⟨(R u93 Z1070 93),(R (R Z4748 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2587 49),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z505,Z3882,(R Z7668 u24 24),Z505⟩,⟨(R u96 Z1236 96),(R (R Z4886 u60 60) u124 124),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2150,(R (R Z5440 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u103 Z2829 103),(R Z6736 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3264,(R Z6980 u24 24),(R u1 Z45 1)⟩,⟨(R Z693 u16 16),Z4266,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1409,Z5057,Z1409,Z1409⟩,⟨Z2290,(R Z5673 u102 102),Z2290,Z2290⟩⟩,⟨⟨Z190,Z3500,(R (R Z7306 u16 16) u80 80),Z190⟩,⟨Z980,(R Z4587 u127 127),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5184 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6006,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3722,(R (R Z7474 u16 16) u80 80),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1124,Z4774,Z1124,Z1124⟩,⟨Z1868,Z5314,Z1868,Z1868⟩,⟨Z2628,(R (R Z6345 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z531,(R (R Z4037 u60 60) u124 124),Z7777,Z531⟩,⟨(R u93 Z1287 93),Z4917,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,(R Z5493 u127 127),Z2174,Z2174⟩,⟨(R u104 Z2872 104),(R (R Z6787 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,(R (R (R Z7070 u16 16) u24 24) u80 80),(R u1 Z92 1)⟩,⟨(R Z748 u16 16),(R Z4336 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1447,Z5083,Z1447,Z1447⟩,⟨(R u109 Z2315 109),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z258,Z3542,(R (R Z7409 u16 16) u80 80),Z258⟩,⟨Z1009,(R (R Z4663 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1762,Z5217,Z1762,Z1762⟩,⟨(R u113 Z2514 113),Z6095,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3764,(R Z7503 u24 24),(R u65 Z441 65)⟩,⟨Z1164,Z4806,Z1164,Z1164⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5357,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z2679 u124 124),Z6422,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z558,(R (R Z4111 u60 60) u124 124),Z558,Z558⟩,⟨Z1329,(R Z4951 u127 127),Z1329,Z1329⟩,⟨Z2197,(R Z5520 u127 127),Z2197,Z2197⟩,⟨(R u49 Z2907 49),Z6813,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3394,(R Z7111 u24 24),(R u65 Z130 65)⟩,⟨Z883,Z4402,Z883,Z883⟩,⟨(R u93 Z1494 93),Z5111,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z295 u102 102),Z3596,(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z295 u102 102)⟩,⟨Z1029,(R (R Z4711 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1818,(R (R Z5244 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z6194,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z485,Z3831,Z7581,Z485⟩,⟨Z1186,(R (R Z4835 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5405 u60 60) u124 124),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R Z2760 u62 62),Z6558,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z581,Z4163,Z581,Z581⟩,⟨(R Z1356 u94 94),Z4986,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2230,(R Z5571 u127 127),Z2230,Z2230⟩,⟨(R u126 Z2989 126),Z6855,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38364 ok38364)

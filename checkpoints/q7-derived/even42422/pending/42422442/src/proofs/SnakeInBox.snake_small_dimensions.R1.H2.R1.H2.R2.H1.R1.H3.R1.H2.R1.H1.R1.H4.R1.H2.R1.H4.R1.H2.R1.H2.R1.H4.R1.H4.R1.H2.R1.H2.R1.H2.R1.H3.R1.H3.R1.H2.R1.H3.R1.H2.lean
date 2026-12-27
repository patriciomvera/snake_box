import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s41377 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 132507192107185) (lf 7231952413996934955016) (lf 57349)) (node (lf 1269907) (lf 3383707) (lf 1269907) (lf 1269907)) (node (lf 105015642742935) (lf 7084333436405832597532) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 1071941932995690510) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 13356032135) (lf 135255501242552) (lf 7674638246268285353998) (lf 13356032135)) (node (lf 3825524773) (lf 918841537910636588) (lf 3825524773) (lf 3825524773)) (node (lf 499757) (lf 8265006130714777223212) (lf 499757) (lf 499757)) (node (lf 1827019) (lf 16845946950) (lf 1827019) (lf 1827019))) (node (node (lf 44531361898509) (lf 3473695) (lf 108863462883376) (lf 44531361898509)) (node (lf 8707709976289488437388) (lf 117656200593443) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1468229559387742274) (lf 864791192469504054) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1925351) (lf 1130522265537675312) (lf 1925351) (lf 1925351))) (node (node (lf 47830836371475) (lf 3211601) (lf 7969822193439333613606) (lf 47830836371475)) (node (lf 7717969971) (lf 1008923970718318608) (lf 7717969971) (lf 7717969971)) (node (lf 8707800064226900869260) (lf 1130512367248523272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 1071984265065775208) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1335431) (lf 7986896947) (lf 91268860657676) (lf 1335431)) (node (lf 10551816850382935736334) (lf 8456265744) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543157) (lf 918820094346887196) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164759) (lf 1130512368053829652) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 7453250302387237781643) (lf 3162371) (lf 134150351650836) (lf 7453250302387237781643)) (node (lf 7046897713) (lf 95665967882286) (lf 7046897713) (lf 7046897713)) (node (lf 8523341879) (lf 1080958477025542188) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 747687700647411739) (lf 6241820701) (lf 6241820701))) (node (node (lf 10134659219) (lf 3359023) (lf 118760409858116) (lf 10134659219)) (node (lf 91277957943850287122137102) (lf 954846689523597328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027382921) (lf 8855392024062220468288) (lf 14027382921) (lf 14027382921)) (node (lf 7315693637) (lf 936849887965347896) (lf 7315693637) (lf 7315693637))) (node (node (lf 118209782145171) (lf 3359067) (lf 7969930289725995352120) (lf 118209782145171)) (node (lf 31339638464533) (lf 7822194189957278826520) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 698139315498287116) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 8559919828922833928200) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 4630683653) (lf 16443547861) (lf 7969741114352389636108) (lf 4630683653)) (node (lf 1400995) (lf 783715955829489692) (lf 1400995) (lf 1400995)) (node (lf 499755) (lf 8264952079822667284510) (lf 499755) (lf 499755)) (node (lf 1549291054346977304) (lf 792718756635082774) (lf 1549291054346977304) (lf 1549291054346977304))) (node (node (lf 81000833945388945089052676) (lf 3211529) (lf 118757322850326) (lf 81000833945388945089052676)) (node (lf 15772016811) (lf 100064014393398) (lf 15772016811) (lf 15772016811)) (node (lf 106115691389105) (lf 8855355985369596788782) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376054815) (lf 792724797103849499) (lf 6376054815) (lf 6376054815))) (node (node (lf 83418980732527781374738436) (lf 3522871) (lf 135255500439656) (lf 83418980732527781374738436)) (node (lf 8781442908838841073806) (lf 963864884028997648) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476048404616) (lf 1080976069211586636) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7449944167) (lf 1130522266879852612) (lf 7449944167) (lf 7449944167))) (node (node (lf 48929945346057) (lf 3178857) (lf 48929945346057) (lf 48929945346057)) (node (lf 134702591025301) (lf 7084369463003828371480) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206733) (lf 936833944040112140) (lf 15101206733) (lf 15101206733)) (node (lf 13503521126143666995246) (lf 91268592222216) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 4764803079) (lf 16577650871) (lf 90169483231246) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 864777994370547742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1466539) (lf 8855401012569777553438) (lf 1466539) (lf 1466539)) (node (lf 1843417) (lf 1130537656955863062) (lf 1843417) (lf 1843417))) (node (node (lf 25839664226315) (lf 3211543) (lf 129753378816036) (lf 25839664226315)) (node (lf 97318390292621) (lf 1008918473160097827) (lf 97318390292621) (lf 97318390292621)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 1130533259983028262) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 117108525670533) (lf 3260741) (lf 7231952429390097743908) (lf 117108525670533)) (node (lf 35737416605713) (lf 1080963973643681808) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336231399437) (lf 1130484879457419272) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 1130534361642156102) (lf 16577781959) (lf 16577781959))) (node (node (lf 119309428007063) (lf 3309941) (lf 119309428007063) (lf 119309428007063)) (node (lf 65424767508503) (lf 954846692342661144) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 10403037198) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913489) (lf 7969732104954111623176) (lf 62129856913489) (lf 62129856913489))))) (node (node (node (node (lf 90119) (lf 132507057856721) (lf 9002839845076273135624) (lf 90119)) (node (lf 10478164998020038606868) (lf 3506559) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9076653869361651925158) (lf 8264952078723155656732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 698140415546802196) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 9739988966106397196292) (lf 958573) (lf 9002839848374808018958) (lf 9739988966106397196292)) (node (lf 3288653833) (lf 1008900885470511148) (lf 3288653833) (lf 3288653833)) (node (lf 12953559197) (lf 7896125292435443646508) (lf 12953559197) (lf 12953559197)) (node (lf 2056403) (lf 14496784472) (lf 2056403) (lf 2056403))) (node (node (lf 26939175837705) (lf 3326245) (lf 129754184122416) (lf 26939175837705)) (node (lf 61026184060971) (lf 1080987066810892384) (lf 61026184060971) (lf 61026184060971)) (node (lf 1761479) (lf 8265096208204882935862) (lf 1761479) (lf 1761479)) (node (lf 1990891) (lf 1130533260654116912) (lf 1990891) (lf 1990891))) (node (node (lf 84023517546404981246148614) (lf 3424597) (lf 7969876236634862157862) (lf 84023517546404981246148614)) (node (lf 16308936883) (lf 123153758814224) (lf 16308936883) (lf 16308936883)) (node (lf 16040730823) (lf 1044920334828765192) (lf 16040730823) (lf 16040730823)) (node (lf 9224444023324234301610) (lf 1130534364192292972) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 1597579) (lf 16577880275) (lf 108861046964236) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 918823944382414872) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288719541) (lf 8265105201110486532124) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 1130531059751780372) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 42332338626571) (lf 3227907) (lf 8707601874500905631764) (lf 42332338626571)) (node (lf 10920940896786848202788) (lf 918833290969448500) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 12953575607) (lf 7084369475098456277038) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 828752495148040219) (lf 15101305045) (lf 15101305045))) (node (node (lf 14161207443) (lf 3506479) (lf 118760544075846) (lf 14161207443)) (node (lf 97318524477583) (lf 83571339624464) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564335813) (lf 963875881829974080) (lf 14564335813) (lf 14564335813)) (node (lf 15906709733) (lf 1130531062167699512) (lf 15906709733) (lf 15906709733))) (node (node (lf 118209782145159) (lf 3539291) (lf 7969930296323065118788) (lf 118209782145159)) (node (lf 93089501971846011145191444) (lf 774702707247513624) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192721) (lf 16845471756) (lf 62128917192721) (lf 62128917192721)) (node (lf 130307497500845) (lf 78074452492296) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 11074084997) (lf 1103514964915290292) (lf 7231952416195958210572) (lf 11074084997)) (node (lf 3020201989) (lf 918823944650850332) (lf 3020201989) (lf 3020201989)) (node (lf 417835) (lf 819742002056183838) (lf 417835) (lf 417835)) (node (lf 14564384981) (lf 882790749182656534) (lf 14564384981) (lf 14564384981))) (node (node (lf 112711552835723) (lf 3195149) (lf 7969741119849947774998) (lf 112711552835723)) (node (lf 59926403964941) (lf 1008911880586788928) (lf 59926403964941) (lf 59926403964941)) (node (lf 106115624304824) (lf 8855392014166615818286) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321375) (lf 828753601303609382) (lf 15101321375) (lf 15101321375))) (node (node (lf 86321931657363) (lf 3473723) (lf 6494001601647080685604) (lf 86321931657363)) (node (lf 1450033) (lf 864786790262095888) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 8855446078252865290324) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 1130533261996294212) (lf 7986864231) (lf 7986864231))) (node (node (lf 48932092846101) (lf 3309929) (lf 48932092846101) (lf 48932092846101)) (node (lf 134702322458773) (lf 819738703521300504) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1130531059214909452) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 108860778528776) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 2617434119) (lf 16577896633) (lf 107761669537806) (lf 2617434119)) (node (lf 6912598055) (lf 1008893184392585246) (lf 6912598055) (lf 6912598055)) (node (lf 2056363) (lf 1080950780444147742) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 16845668388) (lf 761939) (lf 761939))) (node (node (lf 9961376916589078724614) (lf 3424537) (lf 96768163708966) (lf 9961376916589078724614)) (node (lf 97318390243469) (lf 1080976073842098252) (lf 97318390243469) (lf 97318390243469)) (node (lf 11953940565910645915652) (lf 8855355988668131672116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 843877) (lf 1130537658029604902) (lf 843877) (lf 843877))) (node (node (lf 7822122132367603810436) (lf 3211591) (lf 8781478931584518651940) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 1008911876090232848) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162573) (lf 16845438984) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621357445551800420) (lf 1062963871671484496) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 119309428007049) (lf 3309943) (lf 119309428007049) (lf 119309428007049)) (node (lf 93696104730989123407855654) (lf 1008889887871205400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 1130494775464869902) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 6494001586253917896712) (lf 62129856716849) (lf 62129856716849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1085498367919587536) (lf 8707836055084459556872) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 116553870237712) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076653868811560468630) (lf 8855256896282189807644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 747682760227078164) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1138699) (lf 14093884494345342271550) (lf 90169885884436) (lf 1138699)) (node (lf 7046750217) (lf 1080971124496269356) (lf 7046750217) (lf 7046750217)) (node (lf 864795044384964764) (lf 8265096202707324796972) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9224371956932425629850) (lf 15838961772) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10035244958226898321416) (lf 3424553) (lf 114361557975096) (lf 10035244958226898321416)) (node (lf 25841409253391) (lf 123153758814275) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430036103) (lf 963870384271835190) (lf 14430036103) (lf 14430036103)) (node (lf 1990819) (lf 1130537658700693552) (lf 1990819) (lf 1990819))) (node (node (lf 87421443301511) (lf 3408215) (lf 8560262118987189125158) (lf 87421443301511)) (node (lf 8929043885775664726162) (lf 8264843990133075312664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14966907023) (lf 1071941932593037320) (lf 14966907023) (lf 14966907023)) (node (lf 7584194637) (lf 5239505895649074839560) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 872488965) (lf 2007157) (lf 129751768203276) (lf 872488965)) (node (lf 999903581552459918) (lf 1080971123154092056) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953526455) (lf 1008892086894460956) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 1098963531162615828) (lf 1777753) (lf 1777753))) (node (node (lf 24740152582149) (lf 3318163) (lf 8560036929110215540756) (lf 24740152582149)) (node (lf 1400875) (lf 98966986276916) (lf 1400875) (lf 1400875)) (node (lf 12819292319) (lf 7527136368864564609070) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1130512369127571492) (lf 14832803997) (lf 14832803997))) (node (node (lf 46730922074131) (lf 3424565) (lf 129756331606096) (lf 46730922074131)) (node (lf 96218744414351) (lf 85770362912784) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564237449) (lf 8265096220299510841420) (lf 14564237449) (lf 14564237449)) (node (lf 16443613413) (lf 1130537659237564472) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026202252887867526) (lf 3440993) (lf 9002983999846767853648) (lf 7896026202252887867526)) (node (lf 93091568025198314593222676) (lf 8855220865286147522584) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396716473473078755344) (lf 792718755963994124) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1080994218401956012) (lf 7674485120582419595272) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 13221601413) (lf 69826975031351) (lf 7969930265536739541004) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 1008913529384468508) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548467) (lf 8265060166213724373022) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 972862741730230294) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 112711552966797) (lf 3375377) (lf 91270471270436) (lf 112711552966797)) (node (lf 59926403915789) (lf 1080971125838446656) (lf 59926403915789) (lf 59926403915789)) (node (lf 565315) (lf 963865986225324078) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 891803996086911014) (lf 1843297) (lf 1843297))) (node (node (lf 117108525670547) (lf 3408193) (lf 8560036937906308562980) (lf 117108525670547)) (node (lf 4362477615) (lf 1080959575597105168) (lf 4362477615) (lf 4362477615)) (node (lf 13758980235) (lf 1008923972731666518) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 1130537660042870852) (lf 6912794663) (lf 6912794663))) (node (node (lf 10330573028832560988180) (lf 3309933) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9002839869819446395028) (lf 8855301930079440338968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 1130534357749841932) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 129751499767816) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10134560903) (lf 16443580633) (lf 127552879132686) (lf 10134560903)) (node (lf 100617059360903) (lf 107212987940894) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575925) (lf 8264925065921484406828) (lf 4362575925) (lf 4362575925)) (node (lf 614427) (lf 16845766704) (lf 614427) (lf 614427))) (node (node (lf 11745222795) (lf 3391773) (lf 118758396592166) (lf 11745222795)) (node (lf 103915460010125) (lf 963886881576763476) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931077) (lf 954862085505450036) (lf 13758931077) (lf 13758931077)) (node (lf 942183) (lf 828759098861748272) (lf 942183) (lf 942183))) (node (node (lf 7822230220957885309060) (lf 3342663) (lf 8560262117887677497380) (lf 7822230220957885309060)) (node (lf 131953275027628) (lf 963882476215304208) (lf 131953275027628) (lf 131953275027628)) (node (lf 100344827885064449117683724) (lf 1130494775062216712) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145189) (lf 1130533263338471512) (lf 16175145189) (lf 16175145189))) (node (node (lf 7969822186296669536392) (lf 3375485) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93696104730988573316399126) (lf 8264852999531353325596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974708232082422267924) (lf 882790748645785614) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584194641) (lf 8560036922513145774088) (lf 7584194641) (lf 7584194641))))) (node (node (node (node (lf 1335429) (lf 1085498367650955440) (lf 7674485122781442850828) (lf 1335429)) (node (lf 990895282651873420) (lf 123151745310736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 31339772813337) (lf 864776898818342940) (lf 31339772813337) (lf 31339772813337)) (node (lf 103366625961301253300994070) (lf 828747553519894548) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 11476770955) (lf 8523751521) (lf 107762072190996) (lf 11476770955)) (node (lf 3825508361) (lf 1008901984982138926) (lf 3825508361) (lf 3825508361)) (node (lf 4362592287) (lf 8855401020266358947884) (lf 4362592287) (lf 4362592287)) (node (lf 794717) (lf 16375832692) (lf 794717) (lf 794717))) (node (node (lf 10035389090457605750792) (lf 3391789) (lf 134152767569976) (lf 10035389090457605750792)) (node (lf 91276186993368266130636814) (lf 131954482593904) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15637995717) (lf 8265060184905422045248) (lf 15637995717) (lf 15637995717)) (node (lf 7852597349) (lf 882806692436803640) (lf 7852597349) (lf 7852597349))) (node (node (lf 118207768879239) (lf 3211609) (lf 8560118009296671146032) (lf 118207768879239)) (node (lf 64325255864371) (lf 8264852997332330070040) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071971074081079438) (lf 1107970729612066824) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7315497005) (lf 6493884492663606050824) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1409392645) (lf 7852433461) (lf 7969732107153134878732) (lf 1409392645)) (node (lf 352291) (lf 734173611149213724) (lf 352291) (lf 352291)) (node (lf 12416622745) (lf 8855211861385427648542) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332377) (lf 16845553686) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 42334217707533) (lf 3482023) (lf 101165136543766) (lf 42334217707533)) (node (lf 11745468587) (lf 963870386754863158) (lf 11745468587) (lf 11745468587)) (node (lf 4362592313) (lf 8855301942174068244526) (lf 4362592313) (lf 4362592313)) (node (lf 6510338135) (lf 1062939682415673380) (lf 6510338135) (lf 6510338135))) (node (node (lf 46731190542357) (lf 3408183) (lf 129756868477016) (lf 46731190542357)) (node (lf 131403384938639) (lf 86869874556944) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638077577) (lf 8855401037858544992332) (lf 15638077577) (lf 15638077577)) (node (lf 16443547813) (lf 1130512371275055172) (lf 16443547813) (lf 16443547813))) (node (node (lf 13745439023113) (lf 3195235) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447589) (lf 7822230218754297856024) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948557) (lf 882790748511567884) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574767) (lf 82472499068936) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 1105927) (lf 16577880279) (lf 6789068429939049660430) (lf 1105927)) (node (lf 810742502000967812) (lf 774708756708950046) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1564851) (lf 8265096195010743402526) (lf 1564851) (lf 1564851)) (node (lf 15101272277) (lf 1130533258909286422) (lf 15101272277) (lf 15101272277))) (node (node (lf 918828892453707914) (lf 3490065) (lf 108862657576996) (lf 918828892453707914)) (node (lf 90673421238059478307651596) (lf 954875276826345507) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1614019) (lf 7084369478396991160372) (lf 1614019) (lf 1614019)) (node (lf 6510288977) (lf 1130522264866586662) (lf 6510288977) (lf 6510288977))) (node (node (lf 99516071190661) (lf 3547567) (lf 7305703376888051138596) (lf 99516071190661)) (node (lf 62125695688721) (lf 1080962874132037648) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535388921925) (lf 1130480481410842632) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257831) (lf 1044943975603830854) (lf 15638257831) (lf 15638257831))) (node (node (lf 101715094462613) (lf 3285391) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772796967) (lf 918817895323631640) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309182611) (lf 1130538755796418572) (lf 16309182611) (lf 16309182611)) (node (lf 7584211053) (lf 6125057697579801018376) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 11208351879) (lf 135256306680024) (lf 8560027918612425900046) (lf 11208351879)) (node (lf 1035923583015338118) (lf 819749701120606252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4094074925) (lf 810742499382820908) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 13154607172) (lf 1810635) (lf 1810635))) (node (node (lf 11745353871) (lf 3522845) (lf 134151559610406) (lf 11745353871)) (node (lf 8707709976289488486564) (lf 116561319805012) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125908377247941) (lf 8855446060660679245876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 891809493645049904) (lf 1925349) (lf 1925349))) (node (node (lf 47830836387863) (lf 3440973) (lf 6789194543922755797030) (lf 47830836387863)) (node (lf 3691421747) (lf 963886874261880848) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 1130504670667014152) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 1130537661385048152) (lf 1925227) (lf 1925227))) (node (node (lf 237595) (lf 3473789) (lf 237595) (lf 237595)) (node (lf 135802102669479) (lf 7895981168451274506268) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 1130522263255973902) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 7674638242969750470664) (lf 62129454063665) (lf 62129454063665)))))) (node (node (node (node (node (lf 90117) (lf 132507192074449) (lf 7969822176946659196936) (lf 90117)) (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 135802505322663) (lf 7527055294175667142684) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 1130534357884059662) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7305658333200028598407) (lf 134155989614776) (lf 7231952417295469838350) (lf 7305658333200028598407)) (node (lf 2617548809) (lf 954857689941966892) (lf 2617548809) (lf 2617548809)) (node (lf 499741) (lf 8855301941074556616748) (lf 499741) (lf 499741)) (node (lf 2056415) (lf 13959913552) (lf 2056415) (lf 2056415))) (node (node (lf 26939175854089) (lf 3490079) (lf 114361021104176) (lf 26939175854089)) (node (lf 1433647) (lf 117656200593475) (lf 1433647) (lf 1433647)) (node (lf 1468220762288046086) (lf 8265060179407863906358) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1990887) (lf 1044931880975925296) (lf 1990887) (lf 1990887))) (node (node (lf 30238650327047) (lf 3244369) (lf 8560118003799113007142) (lf 30238650327047)) (node (lf 92487031301390908245950482) (lf 1080981565829988368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132620) (lf 936833943771676680) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 1130534363923857512) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1597575) (lf 16577896691) (lf 96766418878476) (lf 1597575)) (node (lf 10551960965571011592206) (lf 13087260688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953542169) (lf 8265096193911231774748) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 972862741596012564) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1155085) (lf 3187075) (lf 135249863294996) (lf 1155085)) (node (lf 7046832137) (lf 107214061682734) (lf 7046832137) (lf 7046832137)) (node (lf 4228243487) (lf 7084360467899201519662) (lf 4228243487) (lf 4228243487)) (node (lf 761933) (lf 747687708499165220) (lf 761933) (lf 761933))) (node (node (lf 12013707411) (lf 3408175) (lf 129755526299716) (lf 12013707411)) (node (lf 97318524510375) (lf 963853888912556048) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638143175) (lf 954868682575216704) (lf 15638143175) (lf 15638143175)) (node (lf 7852564549) (lf 972878684984377400) (lf 7852564549) (lf 7852564549))) (node (node (lf 100615985488007) (lf 3391835) (lf 8560226100085774745656) (lf 100615985488007)) (node (lf 64325255864357) (lf 7895981166252251250712) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 1130484879725854732) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 8707493781512778776584) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 4630814725) (lf 16443547829) (lf 9002758782482003574796) (lf 4630814725)) (node (lf 1466531) (lf 810737553593761820) (lf 1466531) (lf 1466531)) (node (lf 499739) (lf 8855247890182446678046) (lf 499739) (lf 499739)) (node (lf 1549291054346960920) (lf 1130500273559961622) (lf 1549291054346960920) (lf 1549291054346960920))) (node (node (lf 81000834017446539126980612) (lf 3227913) (lf 129752439291926) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 107214598553654) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115557171377) (lf 918829989951537198) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523603999) (lf 792724804284579878) (lf 8523603999) (lf 8523603999))) (node (node (lf 83418980840616371656237074) (lf 3359035) (lf 135255768875116) (lf 83418980840616371656237074)) (node (lf 8781505959783715651726) (lf 1008900880973791248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044953874094915720) (lf 8265105231896812109908) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7986815079) (lf 1044942876092203076) (lf 7986815079) (lf 7986815079))) (node (node (lf 48932092846103) (lf 3211625) (lf 48932092846103) (lf 48932092846103)) (node (lf 103915996881045) (lf 7822239225953552613400) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948557) (lf 972862741059141644) (lf 16174948557) (lf 16174948557)) (node (lf 13503584176538450182190) (lf 96766150443016) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1543626759) (lf 1112522164304265398) (lf 91268994875406) (lf 1543626759)) (node (lf 1368103) (lf 954849988058832926) (lf 1368103) (lf 1368103)) (node (lf 1466523) (lf 963857190132301854) (lf 1466523) (lf 1466523)) (node (lf 15101272217) (lf 1107970730551590934) (lf 15101272217) (lf 15101272217))) (node (node (lf 17043571204103) (lf 3326231) (lf 130852890460196) (lf 17043571204103)) (node (lf 95119232770189) (lf 1008918473160097859) (lf 95119232770189) (lf 95119232770189)) (node (lf 11953940565911115702338) (lf 8855301945472603127860) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 123709958095056) (lf 1071947981182058534) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 117110136348821) (lf 3293509) (lf 7969822192339821985828) (lf 117110136348821)) (node (lf 4362477585) (lf 100064014286864) (lf 4362477585) (lf 4362477585)) (node (lf 59928551710733) (lf 698140414741495816) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 1130537660177088582) (lf 16577781927) (lf 16577781927))) (node (node (lf 101715094446217) (lf 3211639) (lf 101715094446217) (lf 101715094446217)) (node (lf 30239992635415) (lf 8265105198911463276568) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 16845488142) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856913457) (lf 8560027915313891016712) (lf 62129856913457) (lf 62129856913457))))) (node (node (node (node (lf 155655) (lf 132507057856689) (lf 7969876220142187741192) (lf 155655)) (node (lf 10478164998020038606860) (lf 131954482479139) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653869361651925142) (lf 8855247889082935050268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1130485979774369812) (lf 1761367) (lf 1761367))) (node (node (lf 10268778631) (lf 1711431637323710524) (lf 82473304375316) (lf 10268778631)) (node (lf 7046832167) (lf 1008900880973979692) (lf 7046832167) (lf 7046832167)) (node (lf 12685058221) (lf 8265060173910305767468) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 16846094424) (lf 1728667) (lf 1728667))) (node (node (lf 44531361882121) (lf 3326247) (lf 134152230699056) (lf 44531361882121)) (node (lf 26941189316623) (lf 1080987063388209219) (lf 26941189316623) (lf 26941189316623)) (node (lf 1892551) (lf 954863185017077814) (lf 1892551) (lf 1892551)) (node (lf 1925315) (lf 1071953478740197424) (lf 1925315) (lf 1925315))) (node (node (lf 87421443301523) (lf 3490133) (lf 7969930279830390702118) (lf 87421443301523)) (node (lf 12282388627) (lf 131949851967504) (lf 12282388627) (lf 12282388627)) (node (lf 14027382927) (lf 1130531058946473992) (lf 14027382927) (lf 14027382927)) (node (lf 1941613) (lf 1130537662727225452) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1597587) (lf 16577880243) (lf 114358605185036) (lf 1597587)) (node (lf 855771350710796430) (lf 1008895936929988632) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107974297) (lf 8855401011470265925660) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 1130533258775068692) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 24740957888523) (lf 3260675) (lf 9002749779680795328532) (lf 24740957888523)) (node (lf 10920940892388130586632) (lf 1008905283517022260) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 12953575599) (lf 7896026214343152943150) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 828752501791981604) (lf 15101305037) (lf 15101305037))) (node (node (lf 7748434236364146507923) (lf 3227955) (lf 135253218738246) (lf 7748434236364146507923)) (node (lf 131403519221927) (lf 963856087935844368) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638077637) (lf 8855446067257749012544) (lf 15638077637) (lf 15638077637)) (node (lf 16443580645) (lf 1130533261190987832) (lf 16443580645) (lf 16443580645))) (node (node (lf 6715326495144419672198) (lf 3318163) (lf 8707836088069808390212) (lf 6715326495144419672198)) (node (lf 93091568025198314593337380) (lf 7084333434206809341976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513271053890756684) (lf 738675560435449868) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1080994218402152652) (lf 6051171642093026263048) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 13221568645) (lf 2023543) (lf 7969822179145682452492) (lf 13221568645)) (node (lf 6778363941) (lf 963856087935901724) (lf 6778363941) (lf 6778363941)) (node (lf 417819) (lf 8265006123018195828766) (lf 417819) (lf 417819)) (node (lf 119311441764505) (lf 1130511268676403222) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 95118293049477) (lf 3244301) (lf 9076545764274534137878) (lf 95118293049477)) (node (lf 26941055082509) (lf 1008911876090257472) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115624304816) (lf 954858786970566702) (lf 106115624304816) (lf 106115624304816)) (node (lf 1827031) (lf 1130504672680280102) (lf 1827031) (lf 1827031))) (node (node (lf 99516071190675) (lf 3506491) (lf 6789149506826970382372) (lf 99516071190675)) (node (lf 3288719405) (lf 918829986595848208) (lf 3288719405) (lf 3288719405)) (node (lf 12175328511995280900106) (lf 1008922873220038740) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449927751) (lf 1071964473856475204) (lf 7449927751) (lf 7449927751))) (node (node (lf 48932092846089) (lf 3178861) (lf 48932092846089) (lf 48932092846089)) (node (lf 6936804533563976614036) (lf 7822284261949826400280) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1062934733606715404) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 114358336749576) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4764917767) (lf 16577798361) (lf 108861181181966) (lf 4764917767)) (node (lf 30239724199943) (lf 1008913529518686238) (lf 30239724199943) (lf 30239724199943)) (node (lf 2056347) (lf 7084333445201925619756) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 11141341222) (lf 761931) (lf 761931))) (node (node (lf 9961448974183116652550) (lf 3490073) (lf 101166210285606) (lf 9961448974183116652550)) (node (lf 130304007577765) (lf 112158642372675) (lf 130304007577765) (lf 130304007577765)) (node (lf 97926681115943859833552900) (lf 918833288486420532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 1107976778201088038) (lf 942181) (lf 942181))) (node (node (lf 7822230220957885309074) (lf 3227975) (lf 9002839860469435924516) (lf 7822230220957885309074)) (node (lf 132504104607919) (lf 1080969471201902608) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928551661581) (lf 738675560167014408) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145191) (lf 1107999867945271376) (lf 16175145191) (lf 16175145191))) (node (node (lf 828746454143238280) (lf 3449251) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123407855638) (lf 1080947481909264408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 792718756098211854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194665) (lf 6789149491433807593480) (lf 7584194665) (lf 7584194665))))) (node (node (node (node (lf 1106053) (lf 1085498367919587504) (lf 9002983960264349253640) (lf 1106053)) (node (lf 846763051944411276) (lf 117660831105040) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1515577) (lf 819740902544556060) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 1130494775867523092) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 1006739467) (lf 1040497) (lf 91269397528596) (lf 1006739467)) (node (lf 3825606693) (lf 94568939765804) (lf 3825606693) (lf 3825606693)) (node (lf 1564735) (lf 8855392013067104190508) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 16846258284) (lf 1810525) (lf 1810525))) (node (node (lf 10035389073414974177288) (lf 3457321) (lf 118759604551736) (lf 10035389073414974177288)) (node (lf 61026049810471) (lf 123158389571680) (lf 61026049810471) (lf 61026049810471)) (node (lf 15503909063) (lf 8855446061760190873654) (lf 15503909063) (lf 15503909063)) (node (lf 8929278100447367282850) (lf 1107982273275625499) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 100615985504407) (lf 3424599) (lf 9002983976757023670310) (lf 100615985504407)) (node (lf 1482805) (lf 8855139800492854706200) (lf 1482805) (lf 1482805)) (node (lf 16040648847) (lf 1130534357481406472) (lf 16040648847) (lf 16040648847)) (node (lf 7584194605) (lf 76974940848136) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 1409359877) (lf 7852679253) (lf 134149814779916) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 83571339714584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416639129) (lf 1080949680932519964) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348821) (lf 1130537656821645332) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 42332338626565) (lf 3326211) (lf 8707691946493453205524) (lf 42332338626565)) (node (lf 3154485291) (lf 98964502765620) (lf 3154485291) (lf 3154485291)) (node (lf 12819226783) (lf 7822284274044454305838) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 972867689868099620) (lf 14832738461) (lf 14832738461))) (node (node (lf 29139004465171) (lf 3506485) (lf 134154378182736) (lf 29139004465171)) (node (lf 131403384971431) (lf 963857187447488528) (lf 131403384971431) (lf 131403384971431)) (node (lf 15637979273) (lf 8855392030659290234956) (lf 15637979273) (lf 15637979273)) (node (lf 15906676933) (lf 1107986673805738040) (lf 15906676933) (lf 15906676933))) (node (node (lf 7896026205551489900678) (lf 3473761) (lf 9003056057440805912656) (lf 7896026205551489900678)) (node (lf 101716973740197) (lf 783709906502271000) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513271053890756624) (lf 1130500272888872972) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1067481769849749676) (lf 8559928836122088685576) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 11074183301) (lf 13798732086116386390102) (lf 8707800028486463782924) (lf 11074183301)) (node (lf 99517413499013) (lf 1080971123422527516) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548459) (lf 8855355976573503766558) (lf 1548459) (lf 1548459)) (node (lf 1777879) (lf 1130522263792844822) (lf 1777879) (lf 1777879))) (node (node (lf 774704907278172292) (lf 3408145) (lf 96768029491236) (lf 774704907278172292)) (node (lf 90671650296583557193433100) (lf 105564056043584) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 581699) (lf 8855446057362144362542) (lf 581699) (lf 581699)) (node (lf 53332690018385) (lf 1130512369261789222) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 86321931657349) (lf 3440961) (lf 8707610890496253411364) (lf 86321931657349)) (node (lf 3288719377) (lf 95665967710224) (lf 3288719377) (lf 3288719377)) (node (lf 1925323) (lf 1080981566769725526) (lf 1925323) (lf 1925323)) (node (lf 16040927463) (lf 1107993270875504708) (lf 16040927463) (lf 16040927463))) (node (node (lf 10330573028832560988168) (lf 3342701) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9002857884217955877012) (lf 864774699795087384) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 1098963530625744908) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 130851011411976) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 11208302727) (lf 16443580601) (lf 134149948997646) (lf 11208302727)) (node (lf 127005875364007) (lf 783720904101576748) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575917) (lf 783720901618548780) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955020955674) (lf 12349300792) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 96217938911367) (lf 3440925) (lf 127554489745446) (lf 96217938911367)) (node (lf 130304812884133) (lf 1008922871206674499) (lf 130304812884133) (lf 130304812884133)) (node (lf 15369674949) (lf 8265105214304626065460) (lf 15369674949) (lf 15369674949)) (node (lf 942187) (lf 1130504673351368752) (lf 942187) (lf 942187))) (node (node (lf 1237015) (lf 3244363) (lf 8707908128071660404772) (lf 1237015)) (node (lf 131954281685166) (lf 1008918473160097808) (lf 131954281685166) (lf 131954281685166)) (node (lf 100344827939109294114947084) (lf 792718755695558664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145189) (lf 1071975468972752984) (lf 16175145189) (lf 16175145189))) (node (node (lf 972878684850667656) (lf 3391869) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107957927) (lf 8855148809891132719132) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 1130511268139532302) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722499121) (lf 8707610875103090622472) (lf 62129722499121) (lf 62129722499121))))) (node (node (node (node (lf 1597573) (lf 1085497268139327664) (lf 81373255860236) (lf 1597573)) (node (lf 8117414155484147122316) (lf 123158389325840) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543159) (lf 7896125283639350624284) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 1130504671472320532) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 13624254603) (lf 925793) (lf 114359142055956) (lf 13624254603)) (node (lf 7046897701) (lf 1008901980485607470) (lf 7046897701) (lf 7046897701)) (node (lf 8523358271) (lf 963864886713696300) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 16846323828) (lf 6510321693) (lf 6510321693))) (node (node (lf 10035389090457605734408) (lf 3440941) (lf 135252279214136) (lf 10035389090457605734408)) (node (lf 91277957943850287122169894) (lf 702645106632753168) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13356277897) (lf 918839885556187200) (lf 13356277897) (lf 13356277897)) (node (lf 7047258181) (lf 1130511270958104632) (lf 7047258181) (lf 7047258181))) (node (node (lf 118209782161559) (lf 3277145) (lf 8707691961886615994416) (lf 118209782161559)) (node (lf 29140480991253) (lf 8855148807692109463576) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071978771065159822) (lf 1130538755527983112) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 110016382146554406048989228) (lf 7231754255613330292744) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 2483134469) (lf 13724904574675183108148) (lf 8560027917512914272268) (lf 2483134469)) (node (lf 417827) (lf 711654507528044572) (lf 417827) (lf 417827)) (node (lf 12953526425) (lf 774706005782396958) (lf 12953526425) (lf 12953526425)) (node (lf 1549291054346977364) (lf 738675561106538518) (lf 1549291054346977364) (lf 1549291054346977364))) (node (node (lf 24740957888517) (lf 3514795) (lf 107762206408726) (lf 24740957888517)) (node (lf 11611234443) (lf 963877534855512118) (lf 11611234443) (lf 11611234443)) (node (lf 4362592305) (lf 864786794422992942) (lf 4362592305) (lf 4362592305)) (node (lf 8523620447) (lf 1071946881670430756) (lf 8523620447) (lf 8523620447))) (node (node (lf 46732801155093) (lf 3424567) (lf 134154915053656) (lf 46732801155093)) (node (lf 131404458745999) (lf 783720896249823248) (lf 131404458745999) (lf 131404458745999)) (node (lf 15638143113) (lf 963882478899740748) (lf 15638143113) (lf 15638143113)) (node (lf 15369543845) (lf 936856485035114564) (lf 15369543845) (lf 15369543845))) (node (node (lf 31337759301653) (lf 3228003) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702859493557) (lf 8264952076524132401176) (lf 134702859493557) (lf 134702859493557)) (node (lf 1843409) (lf 1130511268005314572) (lf 1843409) (lf 1843409)) (node (lf 69826438324271) (lf 6789077433839769534472) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1006706695) (lf 16577880247) (lf 82472901722126) (lf 1006706695)) (node (lf 1026919682631049378) (lf 783715955963707422) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564843) (lf 8855392005370522796062) (lf 1564843) (lf 1564843)) (node (lf 1777877) (lf 1071941933532561430) (lf 1777877) (lf 1777877))) (node (node (lf 918828892453707908) (lf 3178773) (lf 114360215797796) (lf 918828892453707908)) (node (lf 90673421238057828838834188) (lf 954875282128011340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1630403) (lf 8264961099116549947444) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1044926383417786406) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 117108257235077) (lf 3178821) (lf 8560081973902582349860) (lf 117108257235077)) (node (lf 4362477613) (lf 98964502642704) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162635) (lf 698136016694919176) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577847527) (lf 1130531063107223622) (lf 16577847527) (lf 16577847527))) (node (node (lf 119307280507029) (lf 3482023) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772796951) (lf 7896161310237346398232) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 698139315632504846) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 6493992579054663139336) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 13355835527) (lf 135256306679992) (lf 7231871352502177021966) (lf 13355835527)) (node (lf 1035927981061849222) (lf 864785697394393132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4094074909) (lf 8264961094718503436332) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 16845930564) (lf 2056413) (lf 2056413))) (node (node (lf 783713206178758790) (lf 3359007) (lf 135251071254566) (lf 783713206178758790)) (node (lf 8707655931444491223180) (lf 1008923970718318627) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117111747289221) (lf 1008905281033994292) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 1130512369932877872) (lf 1990885) (lf 1990885))) (node (node (lf 30238247673863) (lf 3457357) (lf 8560081975002093977638) (lf 30238247673863)) (node (lf 3557187603) (lf 1008922871206674448) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 882790748243132424) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 1130538760896692312) (lf 7449976939) (lf 7449976939))) (node (node (lf 253979) (lf 3506557) (lf 253979) (lf 253979)) (node (lf 135802102669463) (lf 8264916049926136627228) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 1044920335231418382) (lf 134705007206597) (lf 134705007206597)) (node (lf 7583965233) (lf 8560081958509419560968) (lf 7583965233) (lf 7583965233)))))) (node (node (node (node (node (lf 155653) (lf 132507192074417) (lf 8560117987306438590472) (lf 155653)) (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (node (lf 135801968320663) (lf 8264925057125391384604) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 1098963530759962638) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 1122313) (lf 2056435) (lf 7969822180245194080270) (lf 1122313)) (node (lf 7046750245) (lf 963864884028997667) (lf 7046750245) (lf 7046750245)) (node (lf 12953559221) (lf 864785694911365164) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 16846028880) (lf 1826971) (lf 1826971))) (node (node (lf 44531361898505) (lf 3522847) (lf 118759067680816) (lf 44531361898505)) (node (lf 26941189349415) (lf 117660831432790) (lf 26941189349415) (lf 26941189349415)) (node (lf 1468229558381068294) (lf 8855355989767643299894) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1892547) (lf 1130531061630828592) (lf 1892547) (lf 1892547))) (node (node (lf 47830836371463) (lf 3375445) (lf 8707691956389057855526) (lf 47830836371463)) (node (lf 12282405043) (lf 117656200593424) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 972862740790706184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 1130537662458789992) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1204363) (lf 16443662547) (lf 101164465455116) (lf 1204363)) (node (lf 10551960982613777399830) (lf 734172511369134104) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3825639449) (lf 8855392004271011168284) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 1130522263658627092) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 15944059559947) (lf 3195139) (lf 6493992585651732906004) (lf 15944059559947)) (node (lf 7046897673) (lf 864790095440904244) (lf 7046897673) (lf 7046897673)) (node (lf 8523341871) (lf 8264952088618760306734) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 792723697592205339) (lf 6241755165) (lf 6241755165))) (node (node (lf 14161191059) (lf 3440943) (lf 134153572876356) (lf 14161191059)) (node (lf 131403519221931) (lf 1008889885857349648) (lf 131403519221931) (lf 131403519221931)) (node (lf 14564253833) (lf 8265105220901695832128) (lf 14564253833) (lf 14564253833)) (node (lf 7852564517) (lf 1130522266074546232) (lf 7852564517) (lf 7852564517))) (node (node (lf 118208171532423) (lf 3440987) (lf 8707908139066776682552) (lf 118208171532423)) (node (lf 64325255864341) (lf 8264916047727113371672) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 698140415009931276) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823917) (lf 9076428662987640897544) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 9463472261) (lf 16443416757) (lf 9076545758776975998988) (lf 9463472261)) (node (lf 1351717) (lf 819744752848519196) (lf 1351717) (lf 1351717)) (node (lf 516147) (lf 810734802801426462) (lf 516147) (lf 516147)) (node (lf 123709622509781) (lf 828747553654112278) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 95118293049483) (lf 3260681) (lf 135249997512726) (lf 95118293049483)) (node (lf 1417261) (lf 954868679756505152) (lf 1417261) (lf 1417261)) (node (lf 869299194305118384) (lf 7896161322331974303790) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321431) (lf 1130500274633703462) (lf 15101321431) (lf 15101321431))) (node (node (lf 83418980840614172431630340) (lf 3391803) (lf 135255903092846) (lf 83418980840614172431630340)) (node (lf 8781505959783715618958) (lf 1080958476085461008) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044953874766020744) (lf 8855401042256591503444) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7047274567) (lf 1130531062973005892) (lf 7047274567) (lf 7047274567))) (node (node (lf 31337759285257) (lf 3228009) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702859460773) (lf 7896026202248525037592) (lf 134702859460773) (lf 134702859460773)) (node (lf 132506252353741) (lf 1130522263121756172) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194347) (lf 101164197019656) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2617368583) (lf 16577896681) (lf 96766553096206) (lf 2617368583)) (node (lf 3691372583) (lf 963857187447529502) (lf 3691372583) (lf 3691372583)) (node (lf 2056371) (lf 8855446048566051340318) (lf 2056371) (lf 2056371)) (node (lf 1777817) (lf 11006148635) (lf 1777817) (lf 1777817))) (node (node (lf 25839664226311) (lf 3375385) (lf 134151425392676) (lf 25839664226311)) (node (lf 130303739125925) (lf 1008918479804039244) (lf 130303739125925) (lf 130303739125925)) (node (lf 11953868503918561476612) (lf 864790092957876276) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709958062288) (lf 1130534359494672422) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 117110136283269) (lf 3342661) (lf 8560118002699601379364) (lf 117110136283269)) (node (lf 7583703057) (lf 954868679756480528) (lf 7583703057) (lf 7583703057)) (node (lf 59928820162629) (lf 1130485978969063432) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 972891879123910736) (lf 15503777959) (lf 15503777959))) (node (node (lf 119307280490633) (lf 3252619) (lf 119307280490633) (lf 119307280490633)) (node (lf 65424633159703) (lf 963853891597418520) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 738675560569667598) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211025) (lf 8707601867903835865096) (lf 7584211025) (lf 7584211025))))) (node (node (node (node (lf 286727) (lf 132507057660081) (lf 7969885227341442498568) (lf 286727)) (node (lf 85837127663780156267462668) (lf 107213926793232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076626847213796245654) (lf 810733703289798684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587159) (lf 10403086356) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 10268778629) (lf 8523800687) (lf 6789077440436839301140) (lf 10268778629)) (node (lf 3825524745) (lf 1008913530458210348) (lf 3825524745) (lf 3825524745)) (node (lf 12685058205) (lf 8855355984270085161004) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 15570526312) (lf 2056395) (lf 2056395))) (node (node (lf 44533509398541) (lf 3375401) (lf 135251742343216) (lf 44533509398541)) (node (lf 61026184060967) (lf 1080987068958376032) (lf 61026184060967) (lf 61026184060967)) (node (lf 1630343) (lf 8265105215404137693238) (lf 1630343) (lf 1630343)) (node (lf 1925283) (lf 1130534360165761072) (lf 1925283) (lf 1925283))) (node (node (lf 100615582834835) (lf 3539285) (lf 8560226090190170095654) (lf 100615582834835)) (node (lf 16308953267) (lf 6346382606463792283672) (lf 16308953267) (lf 16308953267)) (node (lf 16040730767) (lf 1062934733338279944) (lf 16040730767) (lf 16040730767)) (node (lf 7315742797) (lf 1130537662861443182) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 7158066364012550996100) (lf 16309182643) (lf 118756651761676) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 1008889885857701912) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12416639157) (lf 963856090620674076) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 1071941933398343700) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 42333143932939) (lf 3285391) (lf 9076536755975767752724) (lf 42333143932939)) (node (lf 10920940896786848202760) (lf 1008905279020490804) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 12953575583) (lf 8264961095818015064110) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 882795697320525860) (lf 15101304989) (lf 15101304989))) (node (node (lf 1220629) (lf 3375413) (lf 118761215164496) (lf 1220629)) (node (lf 105015240155279) (lf 1008892084880637968) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027366537) (lf 1008911878103760960) (lf 14027366537) (lf 14027366537)) (node (lf 15638241477) (lf 1071957876786708536) (lf 15638241477) (lf 15638241477))) (node (node (lf 7895918115861830975622) (lf 3375457) (lf 8707908145663846449220) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 7895990173451506008088) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513262256791060496) (lf 747682759690207244) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1080994218402152620) (lf 6493893499862860808200) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 10000375941) (lf 69826975260759) (lf 9002839847275296391180) (lf 10000375941)) (node (lf 3557072901) (lf 1008892084880695324) (lf 3557072901) (lf 3557072901)) (node (lf 11584834534455200006170) (lf 8855301933377975222302) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101272279) (lf 891797948437413910) (lf 15101272279) (lf 15101272279))) (node (node (lf 112710479093893) (lf 3162383) (lf 7969822184643240591382) (lf 112710479093893)) (node (lf 59926672416805) (lf 1008913531800387648) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115624272048) (lf 8265105211006091182126) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967038111) (lf 882796796832153638) (lf 14967038111) (lf 14967038111))) (node (node (lf 117108257235091) (lf 3350935) (lf 7231871364596804927524) (lf 117108257235091)) (node (lf 35737416622125) (lf 963865983540641808) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679563) (lf 1080980467258097748) (lf 1679563) (lf 1679563)) (node (lf 7986798663) (lf 1130534361507938372) (lf 7986798663) (lf 7986798663))) (node (node (lf 10330428896601853558792) (lf 3195245) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9002857885867424759972) (lf 7896071238244798824472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933395) (lf 1130533258238197772) (lf 5704933395) (lf 5704933395)) (node (lf 16175194287) (lf 118756383326216) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4765048839) (lf 16577798329) (lf 114358739402766) (lf 4765048839)) (node (lf 56628540203047) (lf 89620801896478) (lf 56628540203047) (lf 56628540203047)) (node (lf 9224227824150015983770) (lf 7527055302971760164908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778315) (lf 16845684774) (lf 778315) (lf 778315))) (node (node (lf 96217938911371) (lf 3522841) (lf 107763280150566) (lf 96217938911371)) (node (lf 103915728511117) (lf 112163273293900) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295867589) (lf 8265096207105371308084) (lf 14295867589) (lf 14295867589)) (node (lf 827427) (lf 1130538757541249062) (lf 827427) (lf 827427))) (node (node (lf 7822230218758660702340) (lf 3260743) (lf 9076626836764408348708) (lf 7822230218758660702340)) (node (lf 132504104607917) (lf 105561572507664) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827939109294114947140) (lf 747672307484549128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145191) (lf 1044953871208480856) (lf 16175145191) (lf 16175145191))) (node (node (lf 972861642219094152) (lf 3187075) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104703966975552176150) (lf 6346391615862070296604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 1130500273023090702) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 7231871349203642138632) (lf 62129722695761) (lf 62129722695761))))) (node (node (node (node (lf 1138821) (lf 8892402629997261095088) (lf 78074720927756) (lf 1138821)) (node (lf 990878240020267148) (lf 123151745048592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953558581) (lf 7527136358968959959068) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 792718756500865044) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 5033287691) (lf 1040481) (lf 96766955749396) (lf 5033287691)) (node (lf 3288637449) (lf 94566456254508) (lf 3288637449) (lf 3288637449)) (node (lf 4362592311) (lf 954857687458938924) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 15973179502) (lf 6510321749) (lf 6510321749))) (node (node (lf 82209907429028706310520840) (lf 3506473) (lf 127555697705016) (lf 82209907429028706310520840)) (node (lf 61026049810447) (lf 131952335110256) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430036103) (lf 1008906380545622070) (lf 14430036103) (lf 14430036103)) (node (lf 1876069) (lf 1107982275759226928) (lf 1876069) (lf 1876069))) (node (node (lf 118208171548823) (lf 3490135) (lf 8707908129171172032550) (lf 118208171548823)) (node (lf 31339638579237) (lf 702645113209454616) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065159878) (lf 1098963530357309448) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315693645) (lf 6051162634893771505672) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 2483101701) (lf 7852679221) (lf 135249326424076) (lf 2483101701)) (node (lf 303139) (lf 83571339976728) (lf 303139) (lf 303139)) (node (lf 106115288703129) (lf 7527046288075924013086) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603545) (lf 1107970730417373204) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 24740957921293) (lf 3350935) (lf 90170020102166) (lf 24740957921293)) (node (lf 3154468875) (lf 864791188510081078) (lf 3154468875) (lf 3154468875)) (node (lf 864796144030826654) (lf 7896071250339426730030) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008927826794610844) (lf 1130522264732368932) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 46731190509587) (lf 3522869) (lf 135253889826896) (lf 46731190509587)) (node (lf 105015105872015) (lf 1008893184392282128) (lf 105015105872015) (lf 105015105872015)) (node (lf 15638143185) (lf 954875279644983372) (lf 15638143185) (lf 15638143185)) (node (lf 15906676901) (lf 1130538758749208632) (lf 15906676901) (lf 15906676901))) (node (node (lf 7896026205551422750854) (lf 3514795) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 6715425574329711493144) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712333) (lf 828747552983023628) (lf 1712333) (lf 1712333)) (node (lf 1080994217999302828) (lf 5534689829625983565832) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 13221666949) (lf 13798700558169410289718) (lf 8707836057283482812428) (lf 13221666949)) (node (lf 125906229502117) (lf 85770363232284) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548443) (lf 918821193858514974) (lf 1548443) (lf 1548443)) (node (lf 14564384921) (lf 1044920335768289302) (lf 14564384921) (lf 14564384921))) (node (node (lf 918820095354028164) (lf 3440913) (lf 101166076067876) (lf 918820095354028164)) (node (lf 90673421238059478307651620) (lf 105561572532288) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 614467) (lf 1008901982499110958) (lf 614467) (lf 614467)) (node (lf 6510338137) (lf 936839992360697894) (lf 6510338137) (lf 6510338137))) (node (node (lf 99516339658901) (lf 3473729) (lf 9002758795676143108132) (lf 99516339658901)) (node (lf 7583703087) (lf 963869282075574288) (lf 7583703087) (lf 7583703087)) (node (lf 1663115) (lf 1080987064327864416) (lf 1663115) (lf 1663115)) (node (lf 16577798375) (lf 1130538759554515012) (lf 16577798375) (lf 16577798375))) (node (node (lf 10330573028832560971784) (lf 3162479) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9002857885867424645268) (lf 8265060162915189489688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 1130537656284774412) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 134149546344456) (lf 1974385) (lf 1974385)))) (node (node (node (lf 13355786375) (lf 16443449529) (lf 135249460641806) (lf 13355786375)) (node (lf 819750800901554310) (lf 878297596391964716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362575901) (lf 7822230229749414133804) (lf 4362575901) (lf 4362575901)) (node (lf 1827037) (lf 16845832248) (lf 1827037) (lf 1827037))) (node (node (lf 10671480967) (lf 3473693) (lf 129753513033766) (lf 10671480967)) (node (lf 130303739076749) (lf 1008922877850550356) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295801989) (lf 8855401024664405458996) (lf 14295801989) (lf 14295801989)) (node (lf 106994141370981130044981282) (lf 882802294390292528) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 30238247673875) (lf 3375437) (lf 8781695104366632828964) (lf 30238247673875)) (node (lf 131954281685164) (lf 1080976068271767568) (lf 131954281685164) (lf 131954281685164)) (node (lf 100344827939107644646129676) (lf 1130500272620437512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908965) (lf 1130534362850115672) (lf 1908965) (lf 1908965))) (node (node (lf 972878684850651272) (lf 3416479) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015777091751) (lf 711654511487467548) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400518164) (lf 1130512367651176462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584161873) (lf 9002758780282980319240) (lf 7584161873) (lf 7584161873))))) (node (node (node (node (lf 1138823) (lf 1990771) (lf 7674521151578461880332) (lf 1138823)) (node (lf 1302559) (lf 131954482479120) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 8265060165114212745244) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038389123694614) (lf 882790749048438804) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 11476787339) (lf 925761) (lf 118757188632596) (lf 11476787339)) (node (lf 7046733833) (lf 1008913530592428078) (lf 7046733833) (lf 7046733833)) (node (lf 4228309039) (lf 8855446056262632734764) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 16510050422) (lf 6241820749) (lf 6241820749))) (node (node (lf 1204243) (lf 3457325) (lf 108864805060676) (lf 1204243)) (node (lf 91277957880799342247591950) (lf 774702701744422928) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564335815) (lf 7896161332227578953792) (lf 14564335815) (lf 14564335815)) (node (lf 7047258149) (lf 891813891691561016) (lf 7047258149) (lf 7047258149))) (node (node (lf 100615985488019) (lf 3293529) (lf 9002839867066505691184) (lf 100615985488019)) (node (lf 64324987412517) (lf 711652312464211992) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065127054) (lf 698136016963354636) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057873101) (lf 7674476113383164837896) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 4630618117) (lf 16443662549) (lf 6789149493632830849036) (lf 4630618117)) (node (lf 1351843) (lf 774708756574732316) (lf 1351843) (lf 1351843)) (node (lf 864792845495992472) (lf 8264925058224903012382) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12691792317210438565912) (lf 747682760361295894) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 42333143932933) (lf 3547567) (lf 108861718052886) (lf 42333143932933)) (node (lf 15772000427) (lf 1008906378532118582) (lf 15772000427) (lf 15772000427)) (node (lf 4362543153) (lf 7822338317239982850094) (lf 4362543153) (lf 4362543153)) (node (lf 6510338079) (lf 1098968479434702884) (lf 6510338079) (lf 6510338079))) (node (node (lf 29139004465157) (lf 3473719) (lf 135254426697816) (lf 29139004465157)) (node (lf 7010555477762724118670) (lf 864785690750451728) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044953874766020804) (lf 8855446073854818779212) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9003074085041038983332) (lf 1130517868833275972) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 48929945346069) (lf 3309923) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973625493) (lf 8855247886883911794712) (lf 101716973625493) (lf 101716973625493)) (node (lf 1974481) (lf 891797947766325260) (lf 1974481) (lf 1974481)) (node (lf 69826438291503) (lf 7969669054559328321544) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1543577607) (lf 16577781975) (lf 6789077437138304417806) (lf 1543577607)) (node (lf 1026915284114751620) (lf 810734798842003486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564827) (lf 954849990877544478) (lf 1564827) (lf 1564827)) (node (lf 14564368537) (lf 1130534358420930582) (lf 14564368537) (lf 14564368537))) (node (node (lf 1171471) (lf 3277077) (lf 118758262374436) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 954875276826345539) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663171) (lf 8855256909476329340980) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 1130531060959739942) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117110136316053) (lf 3195205) (lf 8707655926492527198244) (lf 117110136316053)) (node (lf 3288702993) (lf 963870381587218448) (lf 3288702993) (lf 3288702993)) (node (lf 44535388921869) (lf 1130481580922486792) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 1130533262130511942) (lf 16040911047) (lf 16040911047))) (node (node (lf 101715094462601) (lf 3195253) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772698647) (lf 8265096191712208519192) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369477) (lf 698140415144149006) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946225) (lf 6789140484234552836104) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 11208417415) (lf 135256306548920) (lf 7969741115451901263886) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 918828887084204067) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 499765) (lf 8855256905078282829868) (lf 499765) (lf 499765)) (node (lf 1810587) (lf 13288128539) (lf 1810587) (lf 1810587))) (node (node (lf 9346855575561) (lf 3408159) (lf 101166881374256) (lf 9346855575561)) (node (lf 8707709976289488486540) (lf 1008923970718318659) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8412670172895966150788) (lf 1080962875072053300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 936845489918836784) (lf 1876163) (lf 1876163))) (node (node (lf 47832447000599) (lf 3490125) (lf 7231952430489609371686) (lf 47832447000599)) (node (lf 7717953587) (lf 1080980466318344208) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132676) (lf 1130511267736879112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960523) (lf 1062977065811017832) (lf 7449960523) (lf 7449960523))) (node (node (lf 1286299) (lf 3539325) (lf 1286299) (lf 1286299)) (node (lf 135801968418983) (lf 8855211860285916020764) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 1130531059349127182) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 8707655911099364409352) (lf 132507192107241) (lf 132507192107241)))))) (node (node (node (node (node (lf 286725) (lf 132507191877809) (lf 8707691939896383438856) (lf 286725)) (node (lf 10478020865789331144716) (lf 3473791) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7010591510958326464662) (lf 783712105525526556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 1130537656418992142) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1677860873) (lf 2056427) (lf 8560117990604973473806) (lf 1677860873)) (node (lf 3825606695) (lf 963877534184423468) (lf 3825606695) (lf 3825606695)) (node (lf 12953559213) (lf 7822338316140471222316) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 14496235547) (lf 1728715) (lf 1728715))) (node (node (lf 44533509398543) (lf 3309861) (lf 127555160834096) (lf 44533509398543)) (node (lf 26941189349391) (lf 1080987063388209187) (lf 26941189349391) (lf 26941189349391)) (node (lf 12027736550504384708614) (lf 918834387998048310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892515) (lf 1062946279485440048) (lf 1892515) (lf 1892515))) (node (node (lf 47832447049751) (lf 3391829) (lf 9002839861568947552294) (lf 47832447049751)) (node (lf 12148170899) (lf 1080987063388209168) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1130522262853320712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 1108013062084804712) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1335435) (lf 16443662515) (lf 107761535320076) (lf 1335435)) (node (lf 10551960982613777399822) (lf 774708756306296856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362543129) (lf 954848891365916700) (lf 4362543129) (lf 4362543129)) (node (lf 8191327264458147414166) (lf 1044920335634071572) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 24740152582155) (lf 3219847) (lf 6789140490831622602772) (lf 24740152582155)) (node (lf 10920724719606016802824) (lf 864790088998453300) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 8523341855) (lf 810743598894448686) (lf 8523341855) (lf 8523341855)) (node (lf 761885) (lf 792723704772952100) (lf 761885) (lf 761885))) (node (node (lf 12013723795) (lf 3457327) (lf 135253084520516) (lf 12013723795)) (node (lf 105015240155303) (lf 1080947480969019408) (lf 105015240155303) (lf 105015240155303)) (node (lf 15637995657) (lf 8855401031261475225664) (lf 15637995657) (lf 15637995657)) (node (lf 6778560549) (lf 1044936279022436408) (lf 6778560549) (lf 6778560549))) (node (node (lf 118209782210711) (lf 3490139) (lf 7969885260326791331908) (lf 118209782210711)) (node (lf 64324987297813) (lf 8855211858086892765208) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 10403020812) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 5534662808028219293704) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 10000343173) (lf 134705544077493) (lf 7674638245168773726220) (lf 10000343173)) (node (lf 3557138469) (lf 819740898585133084) (lf 3557138469) (lf 3557138469)) (node (lf 516139) (lf 8264961087021922041886) (lf 516139) (lf 516139)) (node (lf 14564384981) (lf 1130504671606538262) (lf 14564384981) (lf 14564384981))) (node (node (lf 112710479093899) (lf 3326217) (lf 6789149499130388987926) (lf 112710479093899)) (node (lf 26941055131661) (lf 1008911876090232867) (lf 26941055131661) (lf 26941055131661)) (node (lf 869299194305118384) (lf 8265096203806836424750) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843423) (lf 828753594659684379) (lf 1843423) (lf 1843423))) (node (node (lf 83418980840616371656237060) (lf 3440955) (lf 135256305746036) (lf 83418980840616371656237060)) (node (lf 8781505959233624260750) (lf 94566456066064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044953874766004360) (lf 963886876946251860) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7047274535) (lf 1062957274601717828) (lf 7047274535) (lf 7047274535))) (node (node (lf 48929945329673) (lf 3260777) (lf 48929945329673) (lf 48929945329673)) (node (lf 134702859460757) (lf 8264961083723387158552) (lf 134702859460757) (lf 134702859460757)) (node (lf 16175079633) (lf 1044920335097200652) (lf 16175079633) (lf 16175079633)) (node (lf 132507192090799) (lf 107761266884616) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 4764852231) (lf 16577896665) (lf 101164599672846) (lf 4764852231)) (node (lf 3154436103) (lf 1008895937332641822) (lf 3154436103) (lf 3154436103)) (node (lf 1400987) (lf 1008893186406088734) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 11007123492) (lf 778333) (lf 778333))) (node (node (lf 25840603766799) (lf 3408153) (lf 135250937036836) (lf 25840603766799)) (node (lf 103915728511141) (lf 1080976068271767587) (lf 103915728511141) (lf 103915728511141)) (node (lf 11953940561512599404548) (lf 8265060178308352278580) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709823844560) (lf 1098969578946330662) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 6641530511650192507012) (lf 3162439) (lf 8707691955289546227748) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 963875879145439248) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 10402988040) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1044949473161969744) (lf 1908841) (lf 1908841))) (node (node (lf 119309428007061) (lf 3277175) (lf 119309428007061) (lf 119309428007061)) (node (lf 93694038668630720082395158) (lf 8855446045267516456984) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610133) (lf 747682759824424974) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584210993) (lf 9002749773083725561864) (lf 7584210993) (lf 7584210993))))) (node (node (node (node (lf 155659) (lf 132506789224625) (lf 8560262102494514708488) (lf 155659)) (node (lf 103914386137229) (lf 112163272884240) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653869361651826838) (lf 8264961085922410414108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 738675560972320788) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 83572078723204) (lf 8523800671) (lf 7969669061156398088212) (lf 83572078723204)) (node (lf 7046897703) (lf 1080958479508570156) (lf 7046897703) (lf 7046897703)) (node (lf 12684992669) (lf 918828890439909420) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 16846225512) (lf 1663131) (lf 1663131))) (node (node (lf 44533509398537) (lf 3408169) (lf 107764488110136) (lf 44533509398537)) (node (lf 61026184060943) (lf 123156242088032) (lf 61026184060943) (lf 61026184060943)) (node (lf 15503909063) (lf 8855401025763917086774) (lf 15503909063) (lf 15503909063)) (node (lf 1990851) (lf 1098975076504469552) (lf 1990851) (lf 1990851))) (node (node (lf 118207768879251) (lf 3359063) (lf 9002947947960004640806) (lf 118207768879251)) (node (lf 16308920467) (lf 7895909108658213191704) (lf 16308920467) (lf 16308920467)) (node (lf 13624729743) (lf 1130533257969762312) (lf 13624729743) (lf 13624729743)) (node (lf 7315742765) (lf 1108016360619688046) (lf 7315742765) (lf 7315742765)))) (node (node (node (lf 1089541) (lf 9224480056519836713138) (lf 127552744914956) (lf 1089541)) (node (lf 999903581552459926) (lf 1008913529116033048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288719513) (lf 8855446047466539712540) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 1130534358286712852) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 15944059559941) (lf 3293443) (lf 6494001592850987663380) (lf 15944059559941)) (node (lf 10920940896786848186376) (lf 1008913530995081268) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 12819292335) (lf 819750798149206062) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 891802896575283236) (lf 14832804045) (lf 14832804045))) (node (node (lf 15944596496403) (lf 3391797) (lf 127557308317776) (lf 15944596496403)) (node (lf 131403519221903) (lf 1080949679992307728) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638143173) (lf 1080969472141819968) (lf 15638143173) (lf 15638143173)) (node (lf 15638241445) (lf 1130534360702631992) (lf 15638241445) (lf 15638241445))) (node (node (lf 7896026205551489900690) (lf 3408225) (lf 8707836094666878156880) (lf 7896026205551489900690)) (node (lf 93091568025196665124454420) (lf 8264925054926368129048) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1513271052884082704) (lf 1130494775330652172) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 8855504637150434525356) (lf 6789041405042750504968) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 11074117765) (lf 69826975260727) (lf 7969876222341210996748) (lf 11074117765)) (node (lf 55528894341157) (lf 1008892084880957468) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564861) (lf 864777998329970718) (lf 1564861) (lf 1564861)) (node (lf 15101272279) (lf 936833944711200790) (lf 15101272279) (lf 15101272279))) (node (node (lf 112711552835717) (lf 3244303) (lf 9002983967960930648086) (lf 112711552835717)) (node (lf 59926672416781) (lf 1080969471201927232) (lf 59926672416781) (lf 59926672416781)) (node (lf 106115490054320) (lf 8855401021365870575662) (lf 106115490054320) (lf 106115490054320)) (node (lf 1826975) (lf 1130511269750145062) (lf 1826975) (lf 1826975))) (node (node (lf 99516339626131) (lf 3375425) (lf 7969741127546529169444) (lf 99516339626131)) (node (lf 26941189365777) (lf 1008901980485435408) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772262603) (lf 8855446079352376918102) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 1098986071620747332) (lf 7986798631) (lf 7986798631))) (node (node (lf 10330573011789929414664) (lf 3244397) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9002857885867424759956) (lf 8265006119719660945432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 1071941932861472780) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 127552476479496) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 9597689991) (lf 16577667257) (lf 118756785979406) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 86869874860062) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548349) (lf 7895990184446622285868) (lf 1548349) (lf 1548349)) (node (lf 679963) (lf 11812429872) (lf 679963) (lf 679963))) (node (node (lf 10671480971) (lf 3375389) (lf 114360350015526) (lf 10671480971)) (node (lf 130304007577741) (lf 963886874261880867) (lf 130304007577741) (lf 130304007577741)) (node (lf 15369609413) (lf 8855392017465150701620) (lf 15369609413) (lf 15369609413)) (node (lf 876647) (lf 828759092217905179) (lf 876647) (lf 876647))) (node (node (lf 7822230220957683957892) (lf 3293511) (lf 8560181053094384680996) (lf 7822230220957683957892)) (node (lf 105564995961004) (lf 954875276826345488) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344237589254090412032012) (lf 747682759421771784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908967) (lf 1130531064315183192) (lf 1908967) (lf 1908967))) (node (node (lf 972878684850667668) (lf 3219847) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 93696104730989123407757334) (lf 7526983236581629083676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 828747553117241358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 7969741112153366380552) (lf 62129722695729) (lf 62129722695729))))) (node (node (node (node (lf 1204357) (lf 1085498367919390896) (lf 6493893502061884063756) (lf 1204357)) (node (lf 990895282651873428) (lf 123156241842192) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 3825655861) (lf 8265006121918684200988) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 1130500273425743892) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 9597722763) (lf 1040449) (lf 101165002326036) (lf 9597722763)) (node (lf 7046832165) (lf 107213927465004) (lf 7046832165) (lf 7046832165)) (node (lf 4362592303) (lf 8265105209906579554348) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 16846274670) (lf 6510321741) (lf 6510321741))) (node (node (lf 10035389090457605750796) (lf 3375405) (lf 129754720993336) (lf 10035389090457605750796)) (node (lf 61026049777679) (lf 131949851967555) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564253893) (lf 1080963974583681078) (lf 14564253893) (lf 14564253893)) (node (lf 7315726437) (lf 1130538758212337712) (lf 7315726437) (lf 7315726437))) (node (node (lf 100615582834823) (lf 3178841) (lf 7969822198936891752496) (lf 100615582834823)) (node (lf 31339638579221) (lf 7895918115857467949080) (lf 31339638579221) (lf 31339638579221)) (node (lf 999913480043151502) (lf 1130537656016338952) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315693613) (lf 6124949611188743929864) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 4630585349) (lf 7852564533) (lf 6789140486433576091660) (lf 4630585349)) (node (lf 319523) (lf 107212585287704) (lf 319523) (lf 319523)) (node (lf 12953526453) (lf 8264916051025648255006) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348761) (lf 10403102742) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 42333143965709) (lf 3449251) (lf 96767089967126) (lf 42333143965709)) (node (lf 7181033515) (lf 954863182198366262) (lf 7181033515) (lf 7181033515)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1044925283906158628) (lf 1826911) (lf 1826911))) (node (node (lf 29139004497941) (lf 3359031) (lf 127557845188696) (lf 29139004497941)) (node (lf 131404458746023) (lf 1080950779503951888) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564335753) (lf 8265105227498765598796) (lf 14564335753) (lf 14564335753)) (node (lf 16443547845) (lf 891820488761327684) (lf 16443547845) (lf 16443547845))) (node (node (lf 1253401) (lf 3162467) (lf 1253401) (lf 1253401)) (node (lf 134702322573477) (lf 7084360455804573614104) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206733) (lf 1130504670935449612) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 81372987424776) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13221798021) (lf 113039213249465437307715638) (lf 9076842996352382992396) (lf 13221798021)) (node (lf 125906229436549) (lf 107212853723164) (lf 125906229436549) (lf 125906229436549)) (node (lf 2056381) (lf 7896161313535881281566) (lf 2056381) (lf 2056381)) (node (lf 14564384921) (lf 1130531059885998102) (lf 14564384921) (lf 14564384921))) (node (node (lf 918828891447050372) (lf 3457297) (lf 107763145932836) (lf 918828891447050372)) (node (lf 90673421184014633310388236) (lf 107215269642304) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 680003) (lf 1080959576537169966) (lf 680003) (lf 680003)) (node (lf 6510338129) (lf 972868789379727398) (lf 6510338129) (lf 6510338129))) (node (node (lf 117108525703317) (lf 3522881) (lf 6789194542823244169252) (lf 117108525703317)) (node (lf 35737416622097) (lf 1008905279020367888) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679437) (lf 698134917183275016) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 1130522267014070342) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122774184073) (lf 3244399) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 8855355973274968883224) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1107970729880502284) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 135249057988616) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 10134610055) (lf 15638143161) (lf 6789140487533087719438) (lf 10134610055)) (node (lf 1035927981531652258) (lf 810742501865848876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 532541) (lf 8264952087519248678956) (lf 532541) (lf 532541)) (node (lf 1810643) (lf 13153894427) (lf 1810643) (lf 1810643))) (node (node (lf 11745222791) (lf 3490077) (lf 130853024677926) (lf 11745222791)) (node (lf 6936768500368374268044) (lf 116556688949315) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15369543813) (lf 963869284760207412) (lf 15369543813) (lf 15369543813)) (node (lf 1892581) (lf 1130511270421233712) (lf 1892581) (lf 1892581))) (node (node (lf 30238650343447) (lf 3391821) (lf 9003074047650059616292) (lf 30238650343447)) (node (lf 1466419) (lf 112158642372624) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 828747552714588168) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974505) (lf 1098997066737025112) (lf 1974505) (lf 1974505))) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 7527046286976412385308) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 972862741193359374) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584161841) (lf 6789194527430081380360) (lf 7584161841) (lf 7584161841))))) (node (node (node (node (lf 1204359) (lf 7986913395) (lf 90169349013516) (lf 1204359)) (node (lf 34636696838159) (lf 10939777040) (lf 34636696838159) (lf 34636696838159)) (node (lf 3825655833) (lf 8855355975473992138780) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 891797948303196180) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 13624270987) (lf 794689) (lf 130851816718356) (lf 13624270987)) (node (lf 3825606665) (lf 95668451393582) (lf 3825606665) (lf 3825606665)) (node (lf 4228309023) (lf 1008900882987483180) (lf 4228309023) (lf 4228309023)) (node (lf 761941) (lf 16846340214) (lf 761941) (lf 761941))) (node (node (lf 1543675923) (lf 3506477) (lf 114362363281476) (lf 1543675923)) (node (lf 91277957943850287122169870) (lf 819738698689216528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638077639) (lf 8265096213702441074752) (lf 15638077639) (lf 15638077639)) (node (lf 7852630117) (lf 1130512370469748792) (lf 7852630117) (lf 7852630117))) (node (node (lf 118208171532435) (lf 3342681) (lf 8707746009480191049784) (lf 118208171532435)) (node (lf 64324987412501) (lf 7527046284777389129752) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071978770662473870) (lf 1130481581190922252) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057873069) (lf 7969624018563054534664) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 2483200005) (lf 16443662517) (lf 7231871351402665394188) (lf 2483200005)) (node (lf 1368227) (lf 878296495806578716) (lf 1368227) (lf 1368227)) (node (lf 499763) (lf 783713205037154334) (lf 499763) (lf 499763)) (node (lf 1549287205854937112) (lf 1130494776001740822) (lf 1549287205854937112) (lf 1549287205854937112))) (node (node (lf 42334217805837) (lf 3178761) (lf 114359276273686) (lf 42334217805837)) (node (lf 11745452171) (lf 1008913531129298998) (lf 11745452171) (lf 11745452171)) (node (lf 11806208975238779568176) (lf 8265060175009817395246) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523604055) (lf 1107975678689460260) (lf 8523604055) (lf 8523604055))) (node (node (lf 46732801187861) (lf 3506487) (lf 129757942218856) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 918828887084204048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 972891882010476680) (lf 1008918475173527628) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1892455) (lf 972885282054144068) (lf 1892455) (lf 1892455))) (node (node (lf 31337759301641) (lf 3342691) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702591025317) (lf 810731504266543128) (lf 134702591025317) (lf 134702591025317)) (node (lf 16175079633) (lf 1130512367516958732) (lf 16175079633) (lf 16175079633)) (node (lf 110621361578709332567834670) (lf 90169080578056) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 2617319431) (lf 16577781943) (lf 8559964868217642598414) (lf 2617319431)) (node (lf 1026919682161262724) (lf 819744752982736926) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 2056383) (lf 8265105202209998159902) (lf 2056383) (lf 2056383)) (node (lf 14564368537) (lf 1098963531296833558) (lf 14564368537) (lf 14564368537))) (node (node (lf 17043571204107) (lf 3162391) (lf 127554355527716) (lf 17043571204107)) (node (lf 97318390292645) (lf 954875284275494988) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 819754096684089396) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764496) (lf 1062940781927301158) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 99516339626117) (lf 3227973) (lf 9002803831672416895012) (lf 99516339626117)) (node (lf 7583703085) (lf 1008906378532012048) (lf 7583703085) (lf 7583703085)) (node (lf 59928551710789) (lf 698139315229851656) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 1071965573368102982) (lf 16040911015) (lf 16040911015))) (node (node (lf 119307280507017) (lf 3277173) (lf 119307280507017) (lf 119307280507017)) (node (lf 65424767508519) (lf 8855392002071987912728) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972369429) (lf 1130485979371716622) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584211049) (lf 7231862342004387381256) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 13355901063) (lf 1108019664322756792) (lf 9002758783581515202574) (lf 13355901063)) (node (lf 3288653861) (lf 918828892922937388) (lf 3288653861) (lf 3288653861)) (node (lf 4094009373) (lf 819749698637578284) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 13288824902) (lf 1827027) (lf 1827027))) (node (node (lf 26939175854093) (lf 3440927) (lf 107763951239216) (lf 26939175854093)) (node (lf 8707709974640019669132) (lf 1080981571400237142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 972874286937866288) (lf 1876131) (lf 1876131))) (node (node (lf 30238650327059) (lf 3178833) (lf 7674674288259443916838) (lf 30238650327059)) (node (lf 3691405331) (lf 116556688949264) (lf 3691405331) (lf 3691405331)) (node (lf 8117504253868195217548) (lf 891797947497889800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 1130533264412213352) (lf 16040960235) (lf 16040960235))) (node (node (lf 1302683) (lf 3359103) (lf 1302683) (lf 1302683)) (node (lf 135801968418967) (lf 774704906270769180) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 1130533258372415502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 9002803816279254106120) (lf 132507192107217) (lf 132507192107217)))))))
set_option maxRecDepth 524288 in
private def p41377 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c2e07588cf12d54c263588214a60f1a1c3408624a5e725744f7806d25e54c1602085e5023e13a40c4895b11bf27b446f530386061f02980c54d0b354bfe3bd879a845f08bc94f52fd8652492297dc7050e0e00b297cc74b0f814bde3a58504a5eb0184282440380c24b8a1fec3fd080611b24dcc9ef13721bd242bc74d09a6103c30a896f10ae26ac4f44963847e09ea458c8b112c549de93b8088a5e725a494252e5a5ca0222978c3f904f54bbe268803709d14bb646c88fca5d70b042365277a4ee2572974c0370c594b9e3ac85faa5cb231c4a6897125094b8e269874d0c1e141a970c32b24910bb617682e108d94b7e9098968a5b725bc96d87689147228c4ad52dd85de15ec06b52db9356272296cc2ed041e4ac2316c4d10e46178c274462b8c5619fc31652d78c964b562e78628a5a7208c39b8712a5a31794274440f8e9a1854283440d881a116420748cf93ca233a1eac017002606aa1e8c3d508a20f42967c6cb0a121892908c08124214b360ca86cd0c514b2e0ab86b10c05278e2df86c70dc5214e37a8853137227bc4f152c9808a023c00e80d6a58f06cc84b81c7222506ce0e281cb213906be0d9801f035d4b1696292c721be0a6488a52c7853a0a9486a52c59f9e3f1414d8fbea58708f402782589783109420b842117814b062a6859683774b0484e911303764302960d2c1212e070c84552c1839206f485c52bf8b8e476633086e48f6b009406391d88f631ed437c87b0a57b1b8429b86e2a5770b6495cc9f9123b276c48e52b78b3a165404f80faa56b0acc18f52b38e760982958c09701a54abe077802ca55b12bc20352ab824206b2954c6f70df21f4a953c7330af61ed2952c6830b2d4a8e45189c0a54304840b6529f812e03ea94ec6cb0d214a6e04b80d6825307fc0948690a5330544948427d8ec609f22bbc4ab0aed1b9e33a86790b2908be367822e8dcb1b9c33a86e4a52f0fac94aca05127727ac49d529389b21cdc27e86b10bfa46ea948c6b1237508c62598230843307f410c528f812e0352946c5d1105d4a2e4b489dd93de2772944c241057600b24b3c4ab0989228e45189670a094a1e0108712a50b1d44282c4d30a094a0e269806d0a0d277e4ec89dea5030e14236527f847e1d7c389527d8d8e165a93dc75f00e609e293cc06f013949de4f788c0a4eb259c4f688bea4e727dc4c4c9eb131120a6389888510521a42483c235120e0942273c4d109cd14062698500a4e327b44b3526fa4de49c4879827f21bd49c614b828b21a149be8699107050a43a2936c67d0d1e15fa935c06f24d301d42cb52678102165a412c88510494996268871b09cd498e2a6857ea4c31b1c36f4825904a1a4204ec2b9013a03ea06dc12102d1036606c801501b5497e2d28116a3af12c48eb525d8d5e13b42bf525b83f6127c0bb8224a4b31ddc2e1881a8cd707fc117457785720d9c1a145718ae219ac2bb461b8c3622dc47f525798ce224c632525597ce224c5f4525382e2229e69688931a5505c644e88971aa905ae0b5801702e1133e11e80490e720efc12f44cd899e113c26648a58022229c45251f386ce47ca928c9b111d327ac474524fa4662312926c23f04f117ee11f85faa49708fc3b282788bf70fdc13d45f78bee17ec3485249847e1d6413c5247813a0cc407d5245871a11b2921c6af0b054906422887ea47f0e14204499b80aa05b2456c8ad133618fa13ac23f04e9380e26c8e02a47b136411e80570059380e2da84fc93c31abc34849d593da2752458c8b113c138067018e010d2148ee4d58962a473203c1b952378c1618fa484c12308d922d645a89088143080c0505235864e0c8c236523393b2266a2e0c6ab0a9a1702913c58b0b120d0a47dd22711f548c63b1827aa45f08fc13e522d824206aa8e2c6ad238948ae07c8342a453123c10b5227940226b2912c16102a200b2911c14d02b600b2910cefd0b163be290fc2b90685085e3588216a43b1abc30042318d9e07fc07c8230a41707f4905521b847e1d9413e52198912132a906c7a72419485e35585c18b8215fa90ac95f11972794465520983fa48224e7c96111bb276446e493593ca273a45ec8bd1269484e4f7895ca4231d9413d520f939e27944af498f9402263a906c5c30b01264e46c89ae923327d448c48b7916e264a4cac995136a24fa905c6b32413122410c490792c626ac4835207890e47b2902c63f240725744f78998a38f1acc8e35201926227ac47951ff92ba27bc4e151fd926227ac4fb51fb85720cfa8fcc24721a947de8e189faa3eb021c7e151f3890e13128f8c0cd043147be120824308d947b615c82fca3d7114c19f51e9850a439a45cc8b911ae045a478c95111b327d447848bb91762362094c129045d479e1d68951125f27d449751e58b96186a8f1c79305b147861c291df8572122c23651dd83f21a9c10451db891a05548dd51d984320854246816ca3af07fc0c9822e92af22f44ab49b7914626dc37a51d5832e07ca493c9db124d24865008920a3a7048401651d183fe08c28e7c5cf0c0527ce4fa89f2a39b253c8e5ca0111f547265048903936a240a4ffca0113fd471e0fe80d1238b123c10c51c3917623da8e0c1f9016a082c8dfc117237b23c44fa88d2842f07f40ab8216a37707f410b51b98a9e15f28dbc78908ce1a428dac5530b29) (ReplayFast.packedGroup 6 0x1b6432186410bc6179430790ab10ca42b28bbc53321ad45be03280958a4e4362032c065012a436c8bb90d121b2437c9429271138245bc86b871b0fea1da28bbc53121b901960329060a1534b8c307938080cb434404a86310a7a45bc9b390df2722436c032804b26be023c86c801d250a4b7493890e113821832032d0db272201940258631023a4364942896b12da260c91985b30b5a1fb42ab936921c24e6431d411d8db2436a032c07113564d7c86c84d3250a25a44b588cf00c903a62ed84fd0e661cdc85485e722ed01960328237203e024c074821d035a4aac08e92d321214e6639985db09f94e460ee9390a72f1c643b45391836e18c486d90d926d24a144b692330da71b64320460d8e2e1fb43b44095a1a24184292936721ba01d486d86d3012a26ac9af90df203e4c942b3895f13061b642d64141878217fa04ac1dd03c6437c0328237036e134486d860d014642d4732909100824b442f2811f12b6258445088dd246602540a0460da1b642d480f860d21211b4e28d90d68c1b010404985672721050699181410c8618fc23d869b04161b4c3069395929623ba9c9c4ab09914e46268811f0bca22844ad84e4a71f49c4942538da12243540e490dca64b00f4992538b8e4613a29c4c10721a54e1e34086e2a2df1d1c3a8916ea70b12248dd5383895a08aa9c0c96d246619029bfc4b104554df61c3812aa6f72d840c38b82a36f0e2c0955157a36e45948a5828b22ad4de63598214a6ef18049bac6870afd228e3a288a2a6e70cac93d53719306257a9b7c9050ce54db6364822ca6d727043b45369a1b2437430890b4a6cf435414790dea6cb15440504eb19d5e3ac434853638d9e08b29b0c56709cd4c6698c84e6a6bf4184080901ea6bb15542cd51758ff21fa48ba535b880a4342992c56724c94c16441882311014b4e01c88a493cf04844f351f18cfe1a1c2cb51e38d9247428f0c4b123a147063568214a36f46dc8ad828722a146de14782a12291280693086c726a927d62cc89ef865627b63af924c93d71b1c960401191ba00424f3c1ad0362279625889db8d9e47424ecd2610d8e47824dfc1bd2609238e0de88e2937b11fc8e0485780d6215a4ddc887236d26d624091e29357011404749a980de023a4d3c7dd2649262e26c92d2881f134c207420983f20822110c1fb0441089e0fd822692b31acc8f84251846a0942105c1f9041508360fc820c840f07e410344e389a2138a272c4d109c913ae26884ea845307ec114422583f60892111c1fb044509be11b826e8a0f134c283494192b22502482c959120923e64ac88f891db25644764949936a25224bec9b5131525364da897c91d726d447548b3929a22ca463c94d118d22be4d588ae92df26ac4b7497b93b625ea489c9db1225235e4ed88d6926327ac498491193d624424a3c9f5128d22ae4fa88aa92ef27d44bb494b9402252a49bca01126d26964ec89e68a9727942a5498393ca260a464c9ef119122864f688a08deb26fc37a49a3937a1bd24d0c9bb0de919ce4d4867292e72694339494b934219ca4a4c9a70ce5251e4d186728a9725cc2a5444d929611324a2c947089924ae4a4844c91572514226438392560e0a008c8ab002122a645480109143228400848af915e0042459c8b300214c260fe9308a5ef019c97b52b3847a4aca93dc23f24f54a36442928ca50b01b494251f3895647ca2fdc07d0bf5491e03c9246a38b07f48e2412b840204aa417c885105d0b0e12082c284ef08fc13b421383fa084a10ac1fd0429086e0fe821a84c308f4130425f847a097a12dc23d04b5097611e825c89fb136427e4789910e1e221c8c2430721096611e8258845b07fc116423383fe08ca115c1ff0455101603e8404a5cf01f497352fd80f24bf290dc08124354d66230845b081109e6016870504f14d5e0c5802c860301cc11f832904f10bee17d845306014d5633c859aa6a71f3440a53518c5a480c321534f8fae1da2968c04125a14d360b3802501a54d2e33a91e18cf2165a47bc4af23c10cce47b844d136a252a13dc073047e49ec3af8333066e09ea9a4c07325e1242e4a6890a84f709ec1f9c3f308d94a8e2a68582a4631d149514405847e10149185347914a25a29a2c6870c5d4d0e3658628a6830c0c075533f847e0fe43b18276a67b1b3c99dc54d0b294ce611f827b04f20fcc91a47b58d661ed2978c23f25e1261e4fa8986a5a3134438d92d0a66f23c425f532f89a64cba953c2ef254d4cd6177837489d31344274427d80fa08fc202827ca6671d14282532d847e4cb2998c0f100594cbe3088506a42308fc1fc9210a65b0fdc908532b81361a42978c76325e14ca63c08690939b1dfc3d545918b221a42007c00f01d516764f789cc8b331664340859ca64f1c8c2f4883a919b27b446649d793ca275a992c2cf0e4215ac97f49439402250c2265323823e06f4990c5e50082051298fc1c70bce18fa98ed30b25ed4c5e98b8088a6371ca43bf87fd0f5d4c663748504a62f231c4a689710a07134c28146eb89a20724375531589a21baa4f4c23f24212676430840c92bb225431d4609808e023a302c6050cee1822375c5e5008218fc4cc899d13de26ac4ae89e909d21bac42a531390b61c4a4cfc8b11075238e08f85e5031218fc471894d133d4c46430862aa61f4b7c316530d8a0a)) (q (ReplayFast.packedGroup 6 0x50ce4c485eaa8631b1432786e0a85f12ac265542d89560d0aa15c6ad270950a630085ff025a20c41069201075d2fce0fc81fb17e5509e1bc894285b70e7416d541f8d8a507aa12c4790d3a02fca11c13f0419508632c86a90dc1507e32286e0a83b098c19f541b8eb209daa0cc1cd282f2364473541580a60962a09c72f04b550463569208a81f096c12c86f700264932a06c6ad0431502e254842f0991497e05c80e7069e089c92f940991ae2402a03c1d7255548160e485e50082481427454058e5e500e024825ca3a701dc8e95401824a00b29ffc12307214ff618f892712554e2e2f4938a867301e419c53fb9286245c16c53f980664eca9fbc04f04b94fd639c825aa7bf014c9ef53f38d9a4742413c82707214fc639d8057274d4fbe02987390792097a9f6c73b00ae13f29f5c2c308d94fa61948370a7cf04841de816ca7cb0efc12f53e3a3fe139a2c8c0572751163e2c78590a7c3260c46153df8e5e4f761de825ea7b71c9c27353d993fa222a9b0c72726c1153e2a78788a7af0e14205538fa71e22fa9eac80f06e94f4e03e93a8a7a30b9c99c86f704be09741d982df246a11b41fa827485cf0b9c1dc8258a4730b7c236432d865a130491c53cf8e960184018810b279614129e6c05b25ee4f2e93a8088a7570ee49d553c9931225ca9e3c73904bd4f161c284af08154f0e33a8628a7831bdc12e53bf891647b29dec18f02554eee0c69288a773012403993a8a76f1cbc12e529d8b9e4a729a1c5cf26854ed635792a2a767179427453b180e2023a9d7c8450c094eb60eb808ea7570bc412c53a98eb21cbc9d3c963249a097c47b825ca74b1cec12f53a388b60bf29d0c73b04b94e7e174825ca73b06f49cdc9a50c2222b6456896ca68f047c0498039268d4e6603881dd011d4d1e269934713494e46024825880230104268811f00224c8a9c6c073011d4e26367866aa70305549b4c48d0d6646ea2c3c93907d516062c086790b0d4cbe3d3881493db498c2a686750b290ce619c89eca62700b40ce80faa61712c420549a580d64cba42ac81f0c5a21544d28960a5a710bc2624003800641828acc03d0ace456290ac91d1255480e4a389aea2b316bc4c0897f242649c498c50d780ce4bdc187930aa1530e141e549f58ec649322fec2c10e250c8e33f86870b3503a64e1876880070c8c03390db000601cc07485fd26924374873853b0a6207a43a690df21ae14144b49213264a26ac80f49e7a5b614124ecc6850d1e165a4e3d2df25ed17f6074832300ce436c001807321aa437429d853121be435c3a2871b0a0a0a8493890d3138227bc90187688b671994047457b80e627d21fec5fd09f903a6191806721b613fc001863101d2138429e857b07fa4d2497390e726d24b8c36c896d246618ec2f192148af70c8c27f800321b601cc4fa938887fb000c19184ff21b601cc31880e909c214f43ac8963249a019c11f86d90af60ff4873457ba1aa18c485481b703864e344f390b487fb16644ec87cf14361dd498940e981d2435c29990de81d318c4191806721b613fc00180730ece1d1429e8505009625ac4b69271130648cc4e0860d138e4d241fe935f011e4384873857b036e078c30780e90c7d0ff686d85b3000601cc86d87f907fa438e27f8598938f1d14033850524e22704306896d2466012c3188073138e4e249af808f21c215ec17780d9036e1ccc27e81570bb607bc31f84050c1e439a4e3c9c7054243524e3c74500ce14144b58983138e1f842d9c6d90b65271e03990e307fb27bc869432386460ff486c40998f0e02641614323a702436486d83230ff2041c001851b0db216cc4c189c50542435c38d87690e8643549a490e686470c8c001807307fa27d48ac43fd8a4a4372191c00300e6436c969938926be399c73490d913de26ac293851b0eca27a487181b721be435c92683d70e821f8438d830306461da44e189c1138a271c90989d5130648cc96887c121221dec0eb90e1216a0bbc03193910b5619042ab861301b2439c10783fca723169438d89c31382484c46f926509c600143198188a5a7434c9699381000601cc4d590db000601cc4f790d90a36438c86b901f0fc24b7699285670c854b4e001807313de4b4c96e8598a703436496ec52721bd4b4e001807313de4b4c96e806321b2146c87190d7216a1d0438d81d721224b449b3d1ff0ed14b7686d800300e627bc969808d00e608fc86c84db0a361d9487190d7249a1d0438d83030ed2270c4e089c5242623344c1932525a203ac2d7901f212202442ab802d02920352969d0db24071f848714095895a132a001c00320c1019642285fe8007434486d806527120254901853b0a66434c86b90dd00ce4a14185896b119e03ac0018969242618b414390d5242b21cc8725203a4060a2c86f520380ca434a8bbc721012600f416780c3242a139a04ac09500ca49ba8b7c6b327090f061e083bb237542b62b292648da74994321d3710b5d16b62f281bd0c7d0476321920309c90196868806522de14ec86e90db250a25b491991770da6149c29d811d26be01144d5801f00e242d49b486d90c8218ec0e181bd0bb6178c86a909102da0f04872411da1b64a144b5898322ee1b4c08e85ad0aae159c2b2901f21c242ae17792c88da714ec86e928512da48cc0db90ab03ae42d430886d2a157) (q (ReplayFast.packedGroup 6 0x1d2c9138eb084a31f7422a867d08c61a2c14b829304a215ac6e38da11b6a21cc29d8dd30c060f4c45ac5e9074e31d2128c7210ef607f45fb879b139627444e989d5247622d43e084eb04a21cfc3a4813f12c638641fc8e349b97119c22e8d571afe04349138d82947f28fc02b804b1ad528fe6bd80491d59283679b858b1ef9200e10081ff036e07140dc8eab1c760fdc0d54317862e200c5068a3e94eb01547074a3f9ad63da4151924d0eb23ada506c803062e3da414a8297249a1d646c448039b4e19f434782cd0096161422a846705fa0c5c75c804b10062834756480380960a5c13f88030ad63d0c9248ecc862f19f43478203040248f42c282cd0092115423382fd062e355c1448dad249a1d641518dc6862f0b3c18b8a0d8ad6200e6368353167d0c5e6bd82891d9a49343ac82a31e850b3622a846705fa5424401845508ce0bf4100845d04060c5c1668eb92a0a29d419f823f005a283451f8dcf0fba2a44a868dc7152e22344448dd710ca374a51fc4d90ad639e2506ceb903fa28fc6e580b7141929d675c8a7484f308fc13c4a7594ea363434782010d0a080c6f3823f005a136c2cf4eb99d72541c6e542cd862e200c22a846705fa1a3c100845d0cfa080c2c284d9005a08fc19f8d8d1bce29d475c82cd1b953ae616582cf1d71379e6f3830f06163b8a6f3c68f0d0a19f43458de7061a38026c6c20303fe03ea18bc80308aa119c17e868f0402117433e820303fe3c1c6d88f0b1d4e3bf4168858509b200b411f833f1d8629d418b80fb1bd5200e22a846705fa1a3c100867d0406200c7838db11b1a3a9c77e85831dbe161277ecea705a2080410195050ad215ac77e8ef51dbf1364016823f1d8614b46cec2831ae5363622a846705fa5422166cdad1b3a36ac18582cd14e9200e22a846705fa3b7ca8a845d1b1a0cf46c6868f040219f41019511059e29d41aa95091e8e545c0168a8f1006160ca8755178d1e1a1426d8a911006165aa84c20104065422a8acedf08aa119c17e8d8d0d1e19f42c685832a1e54466d6827f051636ac9db8dc6aa1f080410182cf2a0a3df42b4923d1daa09fc86d550984ba08f437e802caa0b08041018a7f150200b27becf7d0ad215946dc4f7d9b8215ac79d4f699ed209fc14a8d6e9ed33a8c1448d6a9e8f3d1c14b828b1d453d1e75b827f1db53b7e22a846705fa363410082031dbe3da4016823d1e8d3da622a846705fa363476f95051e8f09fc75c4d8d8d1e080433e8203047e00b426c86fd0b0a54246e58d8d04ba3ae26c6c4d91e8e0b2c54085671ed20a5c7be82950a723632a84c67d0d1e13642c29509059a2a04a88950f2a270a5c6e3550f8cfa1a3c26c8585059a2a04a888db90aca543c6e05511859a13642b585691e760a5c7a1950f90061e4454855098dfa1364a8482cf150215ac12e8eacaa1b1d9ca85c5bd1029542612e8daa94eb08041018a7514e600b2a83c2cd1b55541637e825c844705e411148ad8c1e22b497153f18eca02049f85503877e096aa80c0bf041553fe3ce87a30e2553f639987310bfd53ee3668861034e18a23c2c8870f0a1a4204fc6b1013e025c348845704314ebe34d943c82cb05949d754f9833e069401654f786ba021c08d54f589621b340d3866aa9e71ae435d8d28a9e312c40c9822aa9df1b340ca822ca9db1b340ca866aa9d712c40d1822aa9d31a6ca72450f8eda143c29e54e7819a086a16ec6870d0218a216bc2dd08820b5a9a2c6cb268a167a980c5b92601539623f80b50415538e35d86bd189d53863d98814a9bf1a7c41c888b24e6537236fc6c50c9e1b7aa6ec5cb0c6a17baa6dc15507a15356239834d29a90d1639c826086830d1422d8340a9b31b2c0c786570c514c260ab9308a9531234a5454d78696535615982d8a9a7055c30054d1a6b20cfaa67c19903e5533635691daa99724dc49654c98796210c9fb54c78ec609daa62c8390759530e0a494c18bae04aaa5fc4ab06e152f625594bb8876523aa5cc34928ad472636184a710a24722a5bc485086a1322a5ac07904e952ce4f48598a96305541e554af92620eaaa56c555014152ae05182d2a953055410954a78e6a0972a12c47f284a20e447c89fd2911529624284c8a393061c44891c90451528e4a1891705a95286255949f886e1322a4ec07d04e9526e39a825aa16704ec8595499915624e41f34929920624a2a4bc26506315256244943ea3fb47f41d554938cc61b92a0fc6a9283d4a462449290a92311241d5548f89121322a46c91f23860832a45c4ab06d6132a337c3ad125a24cc4a1897d0cde17baa44c7990d46222aa43c54d0af9521613892aca90722bc4d154818f4a1e7c389547f8cc651f62df86e4a5a712a4969547b870a0f3aa3cc99507d551de49d88fea8eb1d7c13b547380f20d0aa38c6c728df16fc36f546d8f9a0cfaa35c5d3025551a6141917aa8cf23e44c6546385fa518c17b546588761322a31c73504bd51860aa83cea85f121c1b3942ea8bf173c313545d8a261c4aa2dc26507d151661b6945788761332a2ac6c50ca21b82a29c15d079d514609683cea89f01e4016544d8d5a512e33194498d8e1b82a23c6ad13c5511621b84cca8871b248eb492b86f209944959441924e0c6aa1fc4a908621322a1ec137041150ee8fe83aca873116c17c54378cda15caa1ac1632375) (ReplayFast.packedGroup 6 0x13fc3f38e6f0d1e1a1433e868b0a3215fc25e932d249627a443b92f10c52372c77e930d1eca393c7b58613038210cc591530d8d0a1a2c314930d1e963cfc7a995151c914c36342868b0c524c346e1950f1ee54c369868dd71f1e398c2b387e900ba07042d793e101114c3698685671b9e3694a8ac613111a2e12986cb710c26396c3f4930c9b971a1434586290d1e19f42bf8d571b0635ec6b18dcb1b0a36642b3861316e112f63bb8e6f0fce5454291868f0cfa14642bf84550d0a117426386dd097a0a7c7908f2d1e323c8c2b387e90db234f225ec67d0d0a1b746e08dcf1b6a370c3f484bd0db234aaa8ac68f0fce19f428c857f1cde355c6c18d911af60434a87c7e90ace4c363bb8b74997b21842054b6f96de35bc3f38d831aae36343ab825109b639bc34784670402117433e868b04060a1c7b48d77047a48f49ef88770afe35ec6af86011b0a159c2f292fb067e36441868cbca5f71ca4231868b0efe1c4c439886d105d2dbe6c687e71cde1a3c100867d0d16080c77e8289053e3da46d68ed51d9248f49ef88770afe3b343008e111dae159c2f28b6e9efb1ff43d54d8d9e0e39bc6c482891db5331614f8f268fcf3c1c7468f7d1cde0944233845510124c3417b950f1aae331428f8d7f1b221d2c1018201247a35ec01e846708aa117429a8edf1b0a356c6c6833f12c60f5c97d8d99080a21b44308d63098e35dc30887e7097a349a97dc60f10aa365443993ef1aee1bac6af4cc59b22080c100923d08ce11743ac87570eaa272c6b7833f00a60c34662887725f533166af8d991afe35ec342867d0d16361431286010bca183c662550faa1e3df428f950caa2300c401b8db8aa1f080c100845508ce4c3417b923d1efa39bc73c80372a1e25a4909829f1ce621cc43b93df2a0e3a62a87ce950b1639fc3a592f4915b1794456550d8d1e1a142cf5507a7164ba47115505852a0a7c755530d84a220242da87b0a5f735dc22a845d098e1f9c25e8cb8a5f3115423194132a12014c1e75177885a0f3a7bec2510efe1ffc7be91770e521eb291dc035006236aa8bbcf071d19435e049930c9efb09443bf87ff08aa119c17b8f3b8e6a16d43d54f079cde0a8c6b34efd821e04246e04ee78d1e1a142ca4edf812603fc86b450780c2141a0b4c20103fa014c0b44eb98efe49fa6f3c2851d4d321e1fb81b5265a18920a0c20103fa19f434581690282059a63ac25305ed31b6030805f00ba3be4761932d1c8129f6152829d1de24f747534a0d8bc622b24e6ceff09b63be426c8ef50d0a19f4345887310da3c3c2ff8f150c4a178c3078af09397080410192fa920f1ff44e6425184a239ba45ac4e113961cb648384e6859b04342b38b3e84a33a44166845508ce0bf4347867d04a21cb445a82cf14fa012c2c28c6d147e31d479d8f7d141931d629c82971e8531b6167856b167e0d4c1b28c6d0f9a32325fbc09301fe030a53ec2cd0e5a115423382fd116a29f4347867d18ea13842b5858517ed31d651f8d7b0a560a5c6c44bf7859a0944396845508ce0bf445a8a7d059e16346ad80ff167d29f6167845508ce0bf4347867d0b06360c2b48a0d821a2cfa45ac68f0cfa355c0258049008e161475c8dab052e371c45a85391efa21c46d08db90cfa1a2c6e186010bca321a45acda11b5636e422a867d08c61a2c6e983d30c0e22d2396cda704a20b343968a0d14fa0a8c2c68dfa94fb0a8c53e8f4300ae2e7e14a8eb694fb04243ee4a0d8d1e19f42c1872d02120b3c22a846705fa2cfc2b482a31ecd1cb614a872c93a7320c4e8c8971941272e0fe8bf70cfa1a2c09f8137190e2e7c32e86008e5b1cb40428f69059e0b3422a846705fa1a3c100867d0d16080c91e80530e5e161414f89cb2a06181c1448ecd1c223b9c2b585e9190d272e1448ec88e5b0a7c128875302120b3c22a846705fa0804101833912c61cb491e9413085a37bc78c87dd8ad645da396c75312c6115423382fd0d0a1a2c75592e725e238ec75f88771d6618a430981c108662e8a18bc83f079d094616680190036115423382fd0d1e1a1422e867d08c61a2c4dd8317067e094414a82a3053e272c3968ebb1f021f7479649cb88c61a2c6d58dc71b6a1f76397875925e2274a396c67d0d1e0b34342868b1376119c22e8317067e094414a82a3053e1cb42c28343005e006400d845505fa04243ee89cb0ad628324e5c2cf167d1f763ee8f430e42269c2b5881d93a248ec27347dd8e96134c167877b0eb21f747558f190e5e1c844d3856b0e26272c53e881d136d1f763ac84630d164b9c97887dd0e5e274e3899503105d1f7634284ff0d1618bc7568e3b1d7e15ac30a8c888e5b006400d84630d16015c75b872d1d550946233845d062e0cfc33e86850d1e1a2c4dd82cd0032006c23182510fba138451f8297052636246bb872d8eb21cb4978871310e620ba3eec2511aae0b3c22a846705fa0c5c74a87dd0ef60c0c347867d0b0a35ec4d3856b1396275459f92f91b95094616680491d7219f4347804b0b0a115423382fd08ba0c5c19f8e9503fa1a143458251147e36e414b82931e863c649a492e70a763d4c7248f3f0c52184c5fc8c89016e2d02128c46708ba0c5c16680491d7219f4347804b0b0a011c3ee877b067e0c0c017845505fa1a1434582511b56269c2b589cb167e275408687c121b6)))) (q (q (ReplayFast.packedGroup 6 0x3a341488e6a950f139445a8a8695bf3c2c1448ee2950f030c03d868f0d0a1654061807900de359c40486d289cb16f42724a758102492a272c4e5116b22d43fe87ff1002030c347868514ea359c93386d294eb1a3c342926893b339bc746828b1cd522d640087fd018601e40378d8c8da71b4c76182a31db51b4e14482911e05139634786850b3512f614f8ec8859b0084011875325f509463bf875f08ba118c3948b6f24fe216c205412f818639bc6d380ff021237840378d66818704bc73780c3047a08fc7a340c381860b34024825113b239ba166c251018639bc1008203005a0a8414b828b011e1bf44e58e671cd639cc12f842b12c50946746812f825e14e4061412f84a212f409784e5059a25fc7b342cd818612f4272812f0ebe39bc1288963059a1cd4024825f054210b479042cd89ca0b3473744e594ea22d425e812f0ebe49341818e6f09ca04343db80c3047e200c13186d31e6e30543a2806721ad1b4e1018201097a08fc369802d1cde1394086868f0cfa030c401857f0ace283a369ce6f116a1fe412884bd018608fc401812f12fe139408692dd0da529d673788b5097a030c11f82010406136c016804913b30a5c73346d380921b4a45ac251097a1a3c33e80c3047e200c2bf812f12fe0ce473784e508ce080422a82031e86159c01e89d909b600b4024804705ee3adc71382cb0e4e22d24bfc3390d1e1a144bf44e5897a04bc128868f0d0a0ce42728dc712ff372c2cb44e59cde12f40978339018608fc34782010d0a080c2728049005a136c2cb44e5852e36aa097ca87018612f411f8e6f0402080c0978f671dce136c0168049059b0a5c86d412f818612f411f868f04021a14101812f00921392097ce6f018612f4543812f0d1e19f411f88030afe119c22a82f715be0b34369cf43052e3ab2272c02d09b61652097c2c506be29d411f880309ca0804101812f12fe136c016802f15be043416585671d6e45d43694adfaa2636aa543c68f01861a14293859494eb370416590da89cb13946dc49078866066c65e40098ace00223f3c13b29bd1d2e73382931ce512f60618e6f097a1d2c77385271e8d1d2e3f3874b120d25fe34786850cfa1a2c6de82cb1d61241e2c98e7e8fcf39bc2338455097a0bdc128868f0d0a1f9c37f870d0b362b9c7a347e781861f9c401c20104061364025802c8fcf39bc2338455097a0bdc128868f0d0a19f42bf8f472636166a3a5c4ff097a39bc7738f4704a21dfc22a8467097a0bdc3948ae68dd31c343d944e585963ab225ece830406080491e868f0cfa15fc0618e6f1b4e080c100823d009200b491e8e790cfa1a2c2b38e6b05160a1c7468e730a764f7c3008e891c1a179456f435f80925422097c4ff1dcd030e3f380c31b0612f4737868f0d0a16542cb828906723b52061c2511cde3c1c3f384bd1c9e1a3c233820108aa1a1410180c30aae04bc77e84e50b2a165c98d82f7247a0ce41af856705123b321afcdbd1b5a1d441af44e58402080c91d923d2a210d7e030850505120a5414f89711b5a36ac6da88c727be4b9c0448da103723692097c0c30aae39bc78387e7097a393c128868f08ce080422a86850406355c2b38d7b247a0bdc1af40c384a239bc78387e7097a393c394868f040219f4101812f09ca35ac91e857f120e3b9a004c03d0b5e45644c080091192030a272c4bd0fce1a3c342859508aa119c12282f71cde094478387e7097a393c3948c02825f39bc3f38f07097a393c1008203025e0a5414f8dab0e9636d2097ce6f052a04bc0188e6f0fce3bf478384bd1c9e1a3c233820108aa1a1433e868b0406139417b8eb100c20a7c7b4950512fe08fc97392f112e238ec3178ebf118e18540448a871912200c0168a7524d9139673787e71e0e12f472784e50406080491e829f0dd23c72272c7e71cde3bf4272896b1306307a60acf4b182a37c260fc7fb0b5d13963f3812f1cde3bf478384bd1c9e0a7c2724c1586723b32272c4e5040608043a5d23d0dd321dc29f44e580c2080c100923d00623c641448ec90e9623044c0808909ca257c4658bf71bde0ce460f8f2c89cb06dc1018201247a3c640ff84e709ca1ba42ed850702d2182c70c81ad037239123a5d213263104be73787e704a23c1c25e8e4f059604bc45f9271182a1d2c4bf4c1f8fd216ba4bfc68f0d0a19f43458eb11d5601844bf92e725e238ec2078ebe982b0a7c7374c038efe2b9e3fe87ac92ff4a14751474b858a1a3c10086850cfa080c91e857f06bf4c6c2ca412f9cde1f9c78384bd1c9e04bc030805f00ba3b4472692e7053e3c72097ce6f059600c43f38efd1e0e12f4727808905120a7c0978ed11d5e3c7497393df1c9a06e470f412f9cde0d7c1ad834b053e0a2416587e71dfa3c1c25e8e4f04a2080410184d30b5e25fc93885050e7e1d2c09784d9247a3a8c75d8b6f1d5504be73782cb058a3c1c3f384bd1c9e0944347867d0afe4c6c7a5812f1d763cb49ef8e2c825f00c4233845503fa11740dc853f025e300c60a8c1f0ffa131c19f8ad9a5ce396a097c1b7040207fc0558139025e13944ad88a115b22b9c32387fd035a396a09ad213114a04d42724e4f9b12080410182951d6e48f42a044bd9e0e3a343f38251097a372e394877f0ffa1a3c33e85190afe1eaa5b7c23f25f512f6101820109b62dbc11f802d005e) (q (ReplayFast.packedGroup 6 0x1a143458629005e28fc6c28d5f1aae358c6ad8d9909a24c8c2f2811f0126018c30988db15de2282007c00f1c6d100e03c874a801f0d7c55d88b5001e004c03c8de5080603f43968dc68807148c435835f1576238c73988b51eda003c0408f590c223adc01a81c100ba4c5a007c52310d60d7c55d88e31ce622d475b80351eda070402e92f11f0e2f6c00788bf0111003e30981c100ba49c446688df08063d6453a89e906060ca41eb8de5001e06225edc35f157622d40fe874b1bca03f40828dc71ece0bbc2bc80d891c70804342868b03fe01f42028c86916b0a74733486b86be22d4471886b1bcd238e6bb88e31b1122d61af89cb0a463b341758053009e004c017805713de22d440693e91ace0d7c4e58def1cfe016c5ed8f6d1e4e371c0e5809301fa02249e688bf1eb223349a08a7497b7016c1528e191b6a3c6479181c725a203f493b48b59396004c4f78bde8a470d7c22a846317b639e429187351d9a0bac029825b079e21c44e588b51b95272e4e58d891ade0a3c6bb4dcb8d1e2f6c2918ecd00261a146e54e7f9e5a0a947c04def9bf60a946f745239cf22f6c1af868f0d0a383445a8e7f1aee238c2918d889cff2f6c1af8e791c1a22d434786851cfe148c6f34e7f97b60d7c73c8e0d116a1a3c342886b0a47148c2cb4e0d9c1a35ac6b782811aed39e65ed835f1cf221dc73f4e798d1e19f476682eb009e015c2bf8e789cff1a3c3428abb116a372c342868f24ce2aea396c1fd04061cb273cc4e50f612f7e342868f116a166a55dcbdf15763622458c8b1264d37966fd829d1bc939ce72a829d1c7538de1af8d669bd70bac3d64bdb86be359c4068deb0e6a3b34175805304b60dd421b845508c60f3c4388e73054a3a324e5c9cb17b537ae29a8dea9c1b383414c828d1d45383676482831d5537ae733829d1d19379e793829d1d5521ae152886a97bf2f7c76d82831d6d2f7e148829d1d452f6e79382911d912aee6b782851ad5272e152828d1db5238e14d82a51ad521ae6c482991d6d200e0cd81ee8e97080c0ff832901f51cb617780d28e131cd417a825c86bf0d7c4e5870900e208040ff88e3047e10143ac937310063a744b18e951cf21d241eb853b0a4e1cb47448e7f035a501c30781b7262a3832384c9cb06be1d2c384886b11c7238c735486b9642011c100845503fa117433e84630d1608fc03987591006258c205886510d60f342ff816e8e971c2422e8463139638dc4718e6b047e01cc3ac880312c6102c435852703de2f6a1afc8e31cd601cc3848e6f01860d7c3a548e38e1239cc143828111c52ae670a85e51de92766100820315722aec01649cb8e1239cc746829b0542238e7338b211cdd1c263848bdf13b208fc40181dd03d2078c1008203011a272c016896309b60f5c71b8e7f1c1a01ac73c8e890c22238a4eccde70a4e27626f3c9d90e1221b40ee81e903c606dc2998e371cd639fc7448e0d1cf23a7403488ac97bf01bc039807517be27664ec8e0f1642399a5efc6850d1e37aa384c68f0d0a1c245ef8de700de01cc03a80711c7a39041458e829bcf2f7c384820103fe030c02289cb06be379c71b81ad03560fec3964de79bce17ec71d8e41052e39521afc2f506bd3a0e72a8deb859a167a6e0d3730d1e1a1492583290a42166a5efcb210e1208040ff8e3700e206b40d583fb07ee399c3968e0e96430124766472d8d0a1a2c293853b0c491c266f5802f00960124022804716421c2437c8bdf058a369c7338e790e4e3abc74185670e5a383433e868b07260e9c74c884910ea18025efcdeb008a2f7a590cdeb008a2c845efc4e50d1e012c33e8045008e3abc2bf87b0964337ac00980450186011c024804b0d0a19f47688bdf06da50bc95e924d1cce2c8429d8e0e97bf004c02280c3008e012402584e506e60c0c6d38ed71642149429d85371cfe3a346e08e8300d61d146f0810121ad2c867068e790cfa1a2c3008bdb1d1214842f281bd1d062c845ef85a917b93b5e7068e791cce139434784550cfa118c34592170f561cc41e986071d320e9c2f48661177206f47444ed19bd6011427286f71bd60114023804b0f5649b4757c5370a422f6e342868b02e6189c33e86011cfe2f6c7444e0f9cd60a147464deb9bd6023c347868524d5379e7a38f031bce3b0a5edce0d17b639e26f5c52d02e61a1433e868b011e14dc29c852100b201bc0398627028218047088e0f0e6a3b3412e82f51bd63d0c7138f5917b63db26f5c2370e8e0a2c6f58db11dfe3be49a38e149c1f1a2c33e86010d0a05cc3138e0f1da23abc5ed8eb3050a3db2757cf59050a3aba768cead050a3d0a707ce27050a383a766c2eb294d3846345867d0c021a140b986271dae3b447668e1117b718442f281bd17b53b8e39c93e49483290405a8a729dab119c22a81fd0406035406c804f05f1393e347868525fa4b842cf4e1f8402080c11f80810059372e4f7859a9b831a3c342820303fe03ec19785949b7b1a3c0fe867d0406036406980510af936b632d8544916b0ca403c89ef116936ae9f2825f077a180a6c6c7cd068530563618226950f080c0ff806f01f522d634786851b1913963478685116a1394543880d182a0ca46c6ca750b29307e3b491ff264930562728a871016080c0ff8ae71d1a39ac6b3806f01f60da41af82851ccd300e14290da95cf) (ReplayFast.packedGroup 6 0x359c0b481f700f20204a86416990da0f9401781410186004c394825f06be359c0b48f15053e0a247998eeb059a1d6421683de87cb0d7c01781411ace030c03e81f7059a030c03f868f0d0a01dc2cf4251885a10e40d7416986be00bc0a08d67018605a47208da5053e0a247228e3d059a020403c8e5b1c9a3b7c6ee41698ede00bc0a080c300264edc394825f00460d7c6b3823d0d0a19f4231868b02d218a412893df059a0efc301882f0e261e849f6842d08720f7c56f888d07f601ec708828907ca3be430a8d1087f7030c286808287bf119c22e8079068609da128c729005e0504061801304be008c1af8d67047a119c22e84630d16102c0fb807904ee0d0c3bf8713107e20ba0fbc1f7097a3b0a0fbc289051a3bc20b4c02f0282030c009872904be21dc22a846310e20f3c32d866502d105060278708805f0d7c01781411ae635ac1498d7725ce0d7c1498d771ac61a1433e868b10ee21cc43686291b0a36546cc861303ee20243fe8d830dba364436c888d1aa107de1af8d850c261a1433e825103ee360a128c51f0a5635fc6bd806b081e010c987414186be00bc34786850cfa1a2c0a08ea72a0a4b9c71d805d10ee21cc43686291d663af475f81c10c261ddc128851f0a563ac45068eac84a33acc342867d21b607de36e87fb0db2353a0a0c299052a3bc4128814108ce117499f947325e1050634282511e164b9c72082350eb208fc39484630d163c540a088730e92223477c862f1e1e20bc2698615103e1c940fb42518eb208fc97d8877139907de4298b050ef21c4a0a0c45d0d0a21cc78a92e71c821d64233867d0d1613fc26d808114ea21dc70f8b6f01860d0c77f8629244e014402692211572184c36c86dd0bfe350a017cf691d863674753400f9d22003c017814103ee399c1418e6a83ef0bac766821f009e202c3d885b524d905063478685080609440a081f707bd050612883fb005e212c436886502823b34175801325f10f7e1fd82511ebe0d7c29183df1ee61a3c201867d0d0a1a2c700802f0af248ec75d86eb0532070456c8f2c84a31d644f7832b004601f412882768dd7016c6e78f8f01fa4f2c97145798e521d64201868f0d0a19f43458ecd05d6014c10f801304b64b844b1842d1c023dcc7af8f8f1c5a3d2c796805b039622b21fdc6850f6e100c34781f708061a3c34287b70b3d0f7e0fe82ef0e5a036402885790a7d050675d8f8f053221b4796402f8e520d7c231868b005e08fc20187591ab6050443692e710e636646b1882f00c60f7c1eb89e912c609dc6bf8023059a0c0c3a6840f0e2636444b58779111a275c3e143df86be05044368d99005e21cc6ca881f25ce358c20183df01020b346bf8d91111a215a0a0c02f06be100c0a08d6300fa0f7e9708e4f0d1e1a140fbc51f0b350506017875908061a3c342814107ae0f7a0a0c02f0eb20d7c20185230d1e1a140a081f707bf27a413b832b0b3d07de1af81ad1ad605cc6bb880b0a463614100845503fa1174231840b10ca36541e683a303ee05bc02a8d7b0bc60f7a0fbc02f0a46202c34786850cfa1a2c2ff85190a564a9c4bf8594828335dc6c281c302e6115422e867d08c61a2c6af81f10282102c4328d950c060f3c2f383a5177105060b98d850d0a1a2c4f48d7f0c4e18445e2402f86be148c6c2845d0cfa118c3458d6f0282358c0178d5f037a07dc6bb8e0d080e07c414083dd1d9a087c51f86010bca2f0a0fbcd631abe36140de8d6f0d0a1174231868b10da18a42088d9907ca184c0f68bc4805f0d7c0a08d631ade148c6c2880b08ce1a1422e84630d1606b4706886d0c5210446cc874f07ca184c687802f13b20b346c88d110f7232ac07b8346805f0d7c4368d990a46361401780550e9635ea0a0c35f1ade07dc0a08e0d035b014c766414186be148c6c2820103fe21b49ef81d91b3235ac3a783fb07ae1bac6bd81410086004c0d6860b0e9721cc42a8d948dd708040fe8055085a059a1fdc6850d1607fc91681af00fe18920fbc35f0a46361440584550cfa118c3458d5f03ee087c7068d6b10e60f4c6ca86030bce0e9c1efccef112633c210fc0571d9907de1af8d5f0a4636146bd81f710e63834766801310ca35dc6b7820108ba118c0ff84091b3206d41ef874f0c161baa0fbc35f0a4636146af804109a235bc11b880b0e523654391862d12b625844ef81f710da36643a7881f264e26dc1d387791bd635aa0fbc35f08aa118c70683cf00230baca09400f9d22148c1af820103fe21ac00782450e6a3b3417580532a06004c017825b072600445738a3f1b1236146af8d950e364ecc2f2896111ba48cc4ef9323264e358c40f8d9907f606ac0da81b7246d0046748800f0e6a0bac12d839310d6540c2918ecd00ae014c302802f0026013c122834906be1a1434588e308064bc4314874b043e00446fb8ddb1c0a37c40fb92e8843f39547248e091ca2398c72f871b27f2179440f899e8023016c0088f3f1b86388c7bb80fd037249dca8340118022184c7c38f531c6a1c6c9fc81f7939e4c8a008c1f703fa07fc008823904762a145258a6508fe087ca514011916a38d40088dd6916b016c30281ff116a389c7188e1d1b421d0c97485e310aa1344049896518ae05fc45948b58022374c6dc92e9103e22c2008c1c100b603f404980111e9e4c7c92780888e97))) (q (ReplayFast.packedGroup 6 0x5544618be9083a34526b5c777084e35ac5f44d5f8eee2c4c587848b0f3e1e9c3898d3f0ec221743698d511862172c6af85ef0bd6335409684e106ae086c29e8543014636462d08085023536163bb8d2d1b0a125c6ce8cd49b0b34b423b877717860f046c288830cca2fa43298d511b1236446cec7cd18ad366616a88ab048a0ddc1e64d95825a0ddc1e74d919a5a327c1b0836f010e109c40d85371fed36262458363010e109c25f895311d207540e9812d02fa0f3c1c28d149b0b0f046c2877716262c3c421883f0b7a35de6bb88109b0b1ddc43d8843107e2c4c58785bd102235fe3e287c90e25356e1c2930a9aaf2c4c5878bc518ad0f063bb8d2d08ee2c4c5878413087210b45f48d1506c6021c24a8bb912a225544a9891913e6235c47481d302fa354432983c10f161f1c64f8d6f10f2216442e94ff1a7e356c05c8d5729aa33526b7c831108a222c34f8d4a8f8f1e2c5898b0f0f3e1e943d38d3f0d46222c418887910b2217438943c18ca634b423b842d1a2a12545dc895511ae253c49b892106c610e42098777078221e4425885910ba1f1a1e0cd2d08ee10b468a84951772254446c843917d221141e08d4b119a30c25e1c7771a5a11dc5898b0f0c622f0c22384970976125466a8d15085a220c4408831108a210c41f885f1a962f14389869f18ae1e7c3ce878b193e34fc44580b925752f0e31887771a5a11dc5e18439110622044188845108620fc6a5869f06c635bc66a8d7f0f16222c4fc89fb13fa24748e18957097e360c64f82b305b222b40518c3102aa123410d4d8396262c3c3cf871310be106c68a4d7f8eee10e43188883107e210c440877718ae35ee5898b0f1aef1d6c3e287129ae7028c0884d6f8eee10e43188883108a352c34f883f108620c423b8b13161e2f1462b878b111627ec8e18d6b9abe327c45691db1861358e24691ba9abf2c3c5898bc506d231b62de8818978718c43bb8d2d08ee2c4c5878be91786220c43c8413085a2ee44258d15129e25444aa895306c6021c8e58921126e246446b88e918da354442c885d0f8e1e2ca7f8d3f1ab61c4c6ab879f19aa327c05c94d69ab71ccc3d28c9f0172046c2d085090a79355e5898b0f29fe34fc5e287130f3e1e0464f80b90222046c06e85a11a1f1b2c2cd47c78eee1f1c66a826507d21124662c31b0f6e315a3e3cbe90eee2c4c58787c70e26331464f8c878916321a662cbe90eee1f3440885a10b8653dc05c8d3e99571ddc92c881b1a7e16845ef4c8786d2095415c82f898db18c43e1817d0c6a319c1f583ed039a352c0ff837704ca04b43018cd50c0a1a2425984ed09ea13cc8ef8d3f04ba327c4cf83d3091a30c25e1cbe90c621ddc696847716262c3c4188845108620fc6a586350d3e35445e1895111b227cc466888b18621e2c1e0888110ba1c4c3e28c578b7a20423e3c7c70582204c408854f06d2168469f8c9f17bf02e4a7b4bdb8a1218aa5e2c7c70f961c4a5e1cb13161e2ee4440885d10c21c4c68a841d097e22d41a48357193e33543cf87c710252ee62098b9f86c612fa3fdc4a324bd1efe36387fa8a4712ac3df403f807e148a04fc1fd013d2dbe033931c8f6b00543da48df908a237a3bcc6b90ef112f63a084bc8fcf11f43f34aef8bae5362111c6c104451f7607f87dc95cf1234a304adf88f650f201dc03b26c10e0e02093b2847708ec1c1454b89aa152a4e6c47f1399214e36388528e93120c3a4472d8d561cb256cc04327b52aee020938a957301c4a034a858902522253ec6b12869299602793aa9497013496c440f80d6103a51fc4ad23c525660fe8958941b122410b486b8d9e21aa1fec73707f9277e02b93a093b3015c95949d7895a53b24e7d49105a527363529500933f1a9499b950092ff46ec10c80972449238e0b0821a91bf0e140b19176919b1a7c09c84830411230e42d885f29fd1b7635585c50db922d62398361097d22b635094e48da71a94369486b896603e411948579b8a370c3484855834e4dfa429c6ab0b6e1b7230dc61b04492026113940902311fee2df859b0cf21b723e1c6c102f208923dfc36b23d6131a3bcc63323c91d3e0c984b1080d1d2e19f8343012e513a3a4c6a704151cb62a685b70b051c9608b88d111a6472c4bb9437044d1c262db86e28d0b1a142cd46eb8b724a8a369c0b704151a1694f807b0b290fbe1ec831887db0fbc22283ec8af31dec3df45238bce0e9c0a242f38e6a0bcc12e43fd80aa0ff225ec717269d118e357854d25390fee038812103ae06c21f2c353094a0c7a017c201040600ba1efc65311010d7e2768546859b16d496041f780ee06d20b4c8090f5500c60119286805f08f4027802c801f3a44007802f1c6e1b4c0b48141018602040178e3702d2050406186d300f200c20b4c1691e060a74753416985462e7a018ce370d1e1a142cf877f005e118c34586d30ebe05a42fd81f705460a547ac8dfb1caa3adc03081030e6a05040618dc70046004c018809324fe097c1de83bf1c4e20bc0dc933f060603ac46788c3011107de01781691c823be47818c6d053a1d1475385050e6a05044b880c3025e36c446380130062022453e81b91c2905a60b482a505463bc20b4ccc51e0500be1af868f0d0a1ca401781410186359c0b481f7010201e4166877f0ffa1eac2da8596859b00bc0a080c306be) (q (ReplayFast.packedGroup 6 0x383610c91bb009a4a6a704d021295202dc60b4e05996e0d4c8328e01996e33fca5a8dfb84ca0d4c8744df784ca418a6f8d06120e20a741428fa91b0a418a6f7c777103137ae08590229bcf136426d853c9bcb039c1134ddd830e08826edc9c124e24bda6e7d1cd097d300e8c78c03236536c624583b32471368601281b09b2b18d48604d899f8643a46c2c07304e9360e276857c9af70ecc2364d6f81464a8a6b5c163043525fe358897e9abf1e646b54d57857a153a662c65b1abd32ae32e94d297871b041134bb98932089a4fdc8d90da525562da925c906716d495147c7891e034417e43d981ce05dc11043c199f60eee1e0867d0cf634b4929877707760f643e38c9f1066220c43d86310cb619943298d4b17d235444aa8d9492af12c423649558eee220c32d887b16262c3c24a8d15070a230c35a848d079e0f340af94a6906719ec33e87c7193e0d843c584771ade27e44fd89fd123a470c4ab8db918621acc2468d3f01720b6416b8447048a22d4213841b17d2373c68a47c78f161ddc23b8b13161e1e7c3d287c71066220c43d86310cca194c6da8be91aa234546d0841d19aa0d5c6d848338f4a1e2c3bb8477107e35bc4fe895706c612fc2138be90cca360c44043d98782494c69683bb0eee1a4c33a88331862255464f8db911e626241ec88830cb619943298d4b17d2354409c94dd1112109c88b43d99862327c6dc88d912a223bc49081f91a5a0d8c3bb8477108620fc2de8d57102233543db8497056612fc18d8943063e0f6406e80e71a2a478463349558782494c69683bb0eee19f433d84770f8e25544418d7b0cca2fa24aacd2d08ee0f0433d867d0f8e0d8c92983bb106630c44aa84bf0eee19e4421883f084e106c5f48d150cca2f0c44049558eee1a4c33c8b0f12a2236410586d3014634fc90686af0b86352c40888cd17d2199444188810eb61f144c548338eee1acc2468d3f1066327c3cc80b912aa220c3328be9222e107468a8385079e084481849558eee11dc421883f1ade355c4fc8cd5123a5352419c3630eee19f433d867908ee1f1c5dc84bf129e25444aa8953126e244c4748cab17d235ec421883f1aae33544f986b31a7e35bc4198cc51a2a12340438265054e09146ed83ca9af71ddc44186310ca636246a84833870a1acc69f848d0cf235bc66283cb048a021c153826310662204206863102e6074a419c84316262c3c4194cc58d660ff410890250ad6443a655c7770cca05544418881108620fc4258d5719aa2f0c68a826507da05cc0f74bc396262c3c6da8d7b057a1e225dcc7770cf22c4c587842717d2199444188811086106c68a88339b6a0af43e287888f8f125c24a8cd511ee34521ddcd2d08ee104c21c842d17d234541b18087092a2ee44a8895512a6236448c89f311ae23a41dd878b1ade20cc3c586790cea11dc35886b31a9634fc3e38c9f0172535408d811119aa168406e87cd0b351f1e3bb8bc303a605f46a886530f8d2f0e31886350f8e35421ddcd2d08ee10b468a84951772254c47489551226235c4a889f311b2253c49b892106c610e45f4841307762f0c419cc311b0a23344194bc39a5a125404383630eee1acc69f8bc3193e32ac05c836f023616843e688109787123404386751786335413282a7048a376c1e9812d0422073417f817302ee116c6624ddb8cea0ddc22c83e702e605dc662c66b18cd0eee21c8be9010e10b468a8777108a210c41f83bf077621d46b78d4b1aae233466a8c3104ca1acc69f8799193e376c17f82b11989376e35980a30196046c94985a10aca151c408927b21d9375e027939e94fb123453e4dd3830e1b041124dcf870a52c26e5c15d0c09371e153824507a20f34096837703aa0fa4318884b10fd36e635394e49b4b277c12e80490a8d3676277873c9b0b1a9c46686d30412352c69f812d1abf13b43024bc386d24efc051811b0b424d4a419c65b1a9512ee3898db504e6102225cc83313710f06696847716262c3c929877717860f046c2878b1abe196c3328d4b17d236742238493097612e424a8d15070a369443d885b10be230c69f80872902327c05c82d91236247c47491c303aa23340968c31091a0f3a6d2c3850cca2fa43c588671ade102c4fb817311d236926cec65b1a96194c6a885cb0cca2fa43c587771b3a327c1b08db910f63656213884b06c211dc25f894f12a2254c49b88d9123223a44668c31091a371c68a817d03a236541f54dc78f162c4c587838511860f3469f824501720b5a6dcc69f08ee20c46b789f713f227ec4fe8989123a470c4ab85ef119a12fc0968c31083a123468a821b070a028c1e5824505ad36763c5847716262c3c3cf87a51b3a21ec6d08cd506ae36d468a841d1b6312fc4a988e91b6136d642d885f0e2536c60be8da5810e074a6d0c369001e0d8c2138087097e3bcc4a988f711d234540be81d29b3b122c2e5869f0f1611dc4188d6f13ee27ec4fe89892386255c2f788cd025a30c410d82f507960e1468a841d173d357e3c5877708ee2c4c5878883110235bc4fc891d1abe111c24b84bb0972125466a91971a2a0da44618c9f1a7e35ae05c82d89abf11dc3c58777110635bc4fe895713f6470c4fc891d11ae27dc4c488451a961a7c41f8843106222045898b0f1abe327c45a88ad186212346b58cd529aa028c05c821b1a7e) (ReplayFast.packedGroup 6 0x3b6a72fc49d1cc6397c6aa8d4f18ca240447f8851030e249c49d8edaa69f334c4498cd4a68f344c4498d14a68b4d1414c828d21a14d167e082811f7d417e82f828f051a3f3a82fd0f3054a3f0282ec48328324772764c3b508d93b0e49b88ee8f3f1e7c24584c88f3f0d24986848b159a2b2465b8ec31896128c0738ec90f3e098c82e838508063d2c6968de51202249c18c8321056222347a38db51d3e11b282eccb701ce33fc13b8d8504ea52d43ac807d1c12061c6928fa78cae497a704cfa720ba0a9482f479fa61a3b0c7648cb71896039c251837315922b347048cff070a1024203884b02e6066c1108d2512061b0450483bb11221edc7a38db50f3e0af43c44e09a61a0dcc65b82651c1243ac997cfc1054a491e3bb90f29c134c3465b82651d863b2462580e706e6122c8318e6b1cda49e403780fb253e11b400a8e091a3216cc3bb87a705fe0edc4414ec9996e312c073848b179e021c764826308064d141c2932f1ad2491c7d4534599fe4d0620f8ebe9d932f3c2458ec9070a101c9158d691f52359c2368077057603ea915c48b00e248ac0474ec9996e33fc7648df69d873b0c9a083852663064c998874ea6834c3c9868cb719fe099476181ff06e6122c9a082df05d639b487a846d11120edc87c5341a61a34b467f8265091653b487590d11a4a0a6c42890f321f61dac432886307120f327c7c6cf0cd63e3c8e8523985364342761d30d179e021c761930f070a48e4998c40b0ec6493403c822aa4730e1499781ff0916068c9248d6924724b12997c48b271a48ae129922a9d874c340ff8ac9159a122c761838508123d2c7a38db49d874c3465b8bcf1d8633fa993c265083e3faa201c4031bc14c8e03c807d20b54c7e32b81f29dab01c40d8412f91ee3b9c101800f025e00b43c580cf1da9491e923846ca63b01f44f74f21891611b4790815925114c6e4c388e6a633005c0d8531580e6258a987c275296a01f4115530d896e3cda985c93711c94bee1ea9398a5f30da415c91e0990f1e9464351e1896647828f2c63523c94b763d392a2a5b3248449b831b111a0fa2744d2d908920c6418d80dd111a3a2411952d987ce0fa40b9888d0466037419052bd90c2069c20552bb82ee0faa959c1730cd535ae3588d6aa49f51d492752af8d86496a953c9b726d54a4e15b87bb06354a1e99f9475243609d4a5a927b80fa4d12936c01304e949ae06886b32545371e1328dc6a4d31b343bb86530b7a14242a2853d0096023c03880f524cf47c4313525fa98e486c13a807d0c55493e90d94b50b31466e1c28f4711ee22148cd524b82fa21441f6523b926e24848e8866b01ba05cc91bc31908920f9a915c04707954886213841b178d485e0438fc4a41f03741318340a41b247448051ff986e379463851eb8cae220a8f0c7cd2455473661b88ad18b146ce22c83871e0647428cec0a3040d466e1c288f7095e221c25d5197908a05741e851778eb6218a8bac6c3010a20242d085810a621ddc440881121af212c3db8890a0e31ddc2a24f8f83163c0a7c3c5cb030e186a160c2c10f1136f66de86268e4b169c34e87249f03142429f4f77848a0f327b9ccc704ca34226f8cdf12836418a7b6c0e71c613dae23a86d29adf1e9c2dc86af1add051e037807703d9050e4fc8a84800b051c00281429ed3091441894da9ebf1b3c3e68f5e9ecf19dc34385849ecb09141e84f5f81f24c027acc07924993d4e44b8cd49e9f195c2068a7526213d2e44382bd08d93d1e245825510860f32718c1fb2396248471889429e871b2c9804de58d86379279fcc9f1b7230c279bc393112e0f02799c19126ad3cb63c982b305a93c9e64e8db9185d398e7318cd29c2303447084f2397e2039c6024ef181463bc2790c48b08da0f2c1299288917322e44804f1d822e3c6645d891e9e2b0dbc40b4f0f986e36e45f84f0b98e236e46024eb19d6231ea783c18b28d53c0e07a92ae9dff192c2e792ca9dfb0ddc4a14ef988920c4c1f44ef58946089a778c48d02aa3842775c0f726613b9e100838723bd3b6e18c844907e139360798e4c9daf1acc68c4ed182be539a764ccb719fe52d4761c41f1d792f0e07384a3178525064a089fc9d7f419ca5a90ea9d7b09948754ebb816a36e4a6a8eb7923a23d2759c5c30f4e2042758cdb9181d3abe2e1932e9d5b094c9474eaba53e004c94d4ea7903e22c2751ca890e260acc54e4e998e721cd41b7919b1112467274ac48b0f4a095417f4e91a41e1e6a746c14f02be00b2744c17307d93a0e0c9886a9cff1abc6c14d9582f2365273cc497093230f2739d4f90cd5398e0738c6497b7194c5ed4e5f99a631946898d4f01ce377272dc41b097d395605187489ca301f49264d9d8f523672230c46108a6119c2fe4e4f97c6061c5cc4e4d81da00b2724c6ff0dfa118422982bf079e0f34029814b005939165e38d0d02f2311a720c389105d22c64588aba9c7b0f341e7805304b92a265448a8d0e252c365848b0d0e2538ee24581630d62086c17a83d08f13154c3c44e37870e00b271ac84310f538c618c83e3044138b63bb88109c4f1a7c4f9888a9c231acc10d4dbd8d0e1652347c33f1c220d0a33ec67d0d1e36f42c14e23a25e436c14290ee9c3f01442a345fda3de17f42364e1d893212546234e1986ae0d846384e15809e4eda708c07912c5))))) (q (q (q (ReplayFast.packedGroup 6 0x122c9298c870676305c8e38a7d2716347c27e85e521764e647e3433b8e9235dc0518d190f4e47b219bc43905eb04bc01c84ab261a12bc67f84b31896116417a8bcf010e05dc20f90b924563f1217ac12f00720bd419a84af13d20cdc255833b24a51a0634088eb818a028219dc5bd0b310bd6097803909564f6c986812f007212ac2598c4b1a5a124c22c848b24a623ac06e833b182a23f446c8f8707961ddc7578d191aee305ca5482f52a1535de24186d291d71f341a0440d853e0a8c1449182880321147014039825e00e4206840107ea31d425a4401881a098c98680391a5a32dc097849314ea0d4c6bb8c4b096a039c44986c31bca1004695890111d6249c5e78321010e1edc40485a10b3201e407d92b7002a1b2c0478d2502f23ee26bbc4b118eb52d413a807d26c523ae206930d007234b465b812f0926312c25a80e71bca100447e89011206236446b8a091f0e39040f5440d881a31d498680391a5a32dc09783731aee12c467f826508722f3c7d5930d08722f3c09784b119fe09941a484591f663a5460b938b273223aa7d9c047273226a49b14e958916424c09c8d1f108a43e41e9888905d643d26bbc42d0969103601c930d025e10342588cff18ea32dc1b9826521d64cbc986812f096233fc13290eb083e2f3c6bb8ac9159a011c0a581d71cbf3c0c9b14d77a61a04bc2588cff04ca43ac20f8bcf08b23d1c22d848b07960f3c1758d76881b31d41a4930d007234b465b812f0926116c22c8c4b096a039c4498de51a5623f4480890311ae282472f8bcf010e04440518e951f6610349158fc51fae417c402888d1fa53ece3618ac9159a212c44887b710b6217c2014e5f91b24c347208e5f1f0f04b40aa8c171cdf120c8ee4e5f8cca07d2720c8d9025e124c98680850222028ca548c1709061b4c68c87a722e923ae09784b1261a2f3c0438cff04ca11642458e5f1c82104c428817d2496432c49f886911d60f4c09681cc9cbf2f3c043826508260914153890d126e492c720d2691a4935de41f866515922b3472085bd1aee2202720c8050ed6100a63ad30d007232dc9d8930d007234b4097848b196e124c1a98dfb21fa43a467f828d051e12c47e191071896039c44986c31bca20248328d2b120201bc46b91890a6604443d38fb321fd2fce3b58880807310dc01c4b078b72205a3f2c5d510b220fc7204403a9021e243894039899a04bc25684a906da4d1c01c826304ee531ca5a82751b0a1d6403e8b0724ae039c9a74039825e12a4256836d268e100c3f293470692163401c8cd51aaa099487787f10fea43d4879877f0ede1f4a201c36d025e12b420187e5a4ae4d3c2f0c0e71bed100e1b6812f095a12a41a480dd007233546aa82651d7e43dc3ef87e50fb243cc87790f505d614e49a2403981ba4d3c44982651cbe3afc9a9841f02e62f9c01c81550bc104be097842d08062fcc3e6940697e739bc986812f27c24f9420182b9068601e421c8bcf0d1e31d40438759277504be9f093e5261a39bc5648acd08062fcc1388273025e321c9294bf38806501c3e693e508064f849868e6f19fe34b49e58c4b0d86129c15c83430d1e01e43b1875917e6220431886570cbe349468f88511f0d50662e5861a97e72f3c63a8bf2a80f39bc92953e980fa10144b1875911014f96737840327c2494c3e691faa7c3100c73793db86d2494a9ddcd6727754f2e1188402a7773f0c6b48fcf23be0a5c1d98fbe98eb122c4d58c74825f04bc44288870e254e7e32b862a9cdf10dc7374c7598ea023a737d1f3080513161c2840688074c3420184c5086e39bc262939f085a4c3a9d9c8e903a539be65b83531896039c2458e711c0a39bc8328385085611b45e7927923e94e7e986939f196e131420193b1885a37ec67f4fff85ca11b27fecfff11123ff29d5c6cf274319ac03b91d0a73f10dc262538b8916057c0658212a103023c4d580470425405e781822a9f5b3eb480b810b21014dfe7fc8d790542362a9b5c6750cf2167a7fccd751de60a947824f999f5a3e640808ff8a6c301c40d553579de63b141468d74a313027494f82fc9f5f1424790c6cb0b2937c646c87488f3f099420f9178898b4c34201879f0916131465b8acd06a639c487e8e6f1be20e142368f2108161d8c926807929d641940738c4a9e4343f46f8838500fa49343ac910705360a948698fc304a64eec9154df184c609dc6c48759054a441a3cfc48b098a32dc24584c5159a0d4c6fd8e7121fa39bc8748cff051a0e142038fc300e248ac0c68f2088071e7c7d7930d086e10b465b826304ea52d403e822b1896039c6f184031b6237c27d7c79f085a3eba7d9c5671a3136f63658dbc9f5f1e7c9868437196e33fc132837308722f3c0438fc11f5e312c2ef80e720c53ebe9c4939900e2005c93481b09f57021c7e04f599f563ebc14d8fb29c131d8c7ac4bf3810e107c7e24b079c123afc46dc3e120e9177e03785df011d178632a81ee8bbf005407d422f80de08ba0c1d0b91f8a05fe1ea93b0828b1d248de8110807305cc24e8657036e0e4c4498b0b160e398c6178c6517e6305424186a70d8605fc0c188fd1202241446c89270e92477436992930072029409688a9114207c4365854b11b619cc0a285c90bc2177c313851b23114d4e24e88931cc6319460a890111fe249c49d8321111a) (q (ReplayFast.packedGroup 6 0x50f42568f2284db121472080e123d6417c60240e184da3d4c24b80391c3211d40fc80e127b202d41598db91d763c2c4a188f5112e22241bb891d221640cc77e82d3089e09141e88a4b20e6039c4ed8c66a7b309b401c94b0a76b1e2c3cfc5b9276909b60fc80e100720e4c3cf8cb71902120c05a834f056636e478595031dfa113c13680dd01ce276c625426da9be0f02135c26d04d6520a7b2c07703553c2e23f88ef122e081c7b282d29dfb11fc1e683cf048a04b49ec479faa0a3c2c24280e100724f6c3cf8385079a0f3c122812d280e120c8ee88f5123a505c05a89b585660b4a3cfd5051e164f6c24280e10f3e0acc05a847f0072501c0fc8db911de23d448e82d3136a091468983cd093a3bf23cfc0392a0a3c2c9ed879f28694c3e32491ce8f3f12b463d8ba5280e0dc4987879ea7b73c2c24280e10072417c25684c706924f6c1c283cd079e38f4122812d0ee2220c318950d08fe02d415993d9a7b2081aa86c039174a120c8ee808711e623a40e7817320e208aa9edc4851e16417c25684c7069203840fc848327b602d41598db911de23d448e82d3048a0f341bb946912854f6e01c8ba518f6021c20f826527b64eec64f53db890623bc48691dd054e3d960968f64a777127449089370d9e3a2282fc48501c200e4264943f08b24f6c1e683cf1c7a099412280530dee1dc49dd827720be26a483152b180a24ac2785c48506763c2aa85c6cd04653c2e01c8f0b11e623a45d7848501c20f3c09684c9287e12b46568c3d02ee542620f9507810e0732a82c1f901c200e48f58cb7190212046dc80b5069e0acc47788f5123a0b4c12283d102b2540c1e6844f1b7223bc5648acd2a0a3e3c6255505a396128c6f28d2caa070ddc1c28943093a33faa80c665294f1ddc44151eb890a038401c940b099211641e68e3d0df61bdc3978e3523d6218a070d4a701c2539e60b88971861537e25282b3069e23bc47a892111ae247418c811105060b4aa53c0e1294d536e62594d9912e319aa6acf53196d534e64094b1912e327aa53c0391e6e32dc64084811b720d3c15980b511ea24744da82d91a561e2c4188c81196e0d3c159837f1a322b245668843107e35fca52c5b91e293c3e7818f0ea923159456c5489895a4742a39c6af0af94a4e47988e9039d3c8e1b884c69e1f1b3c98083ef908620fc6bf437f89022a1495c8d5e846b29d42cc40e58d9e4c02070c0e1095a5292070c235007250d424284c90952039442280e081cb00e411a84a927b611640728fd906fe0acc1a78485172230c45f88f23090207ec0bb83ef2172419c42183d500ee48b412e83ca81c308d40728fd906fe02d423f81f900724f6c159834f1e1e099407081111d7e021c5cc83ef17d1038606e80e086ff00e45d28bfb193e47fc47e88d9119a21146484235890a20c401c9293099212a41bf80dd046951a624e84a51a29518636791d6a89f03744ed4f6da3963db46f28d14a87b00e4a1ad4171fb2501c92b94351862224c6175435856602d46dc88ef11ea472c48e8de5136a3552a0bcc9f11263272a03c359069e32721f7c3ef1bc94f6675b82d287df23f448088ab124e0fba9ddc0e727760d3c61b5323853645ea949cc0518e2334c78586a709061e4c923c8f927b1039601c80e506e21332072c4851c8203928e6c0b5028941c61c284c51c12102a1bfccd5187a129c1bf4fd98946129463340e5890a039425484c881cb121407284c89bef16f483848db8e621cac40843c9986202d464f4381901a46d2124cfeb1fb20a6c7f84235995a3354250884501c103961e4803901ca0374a5a838127b6099475f90d102bb0a6c92340e58792121422c83cb02ba124c01c80e107024f6c6fb8275298e419c46d932281c300e49868f2303f209249dd93db01ce03940708234849320c401c8a99153a31c461e8f0b01be23e44fe8a85197e15341244f3f8b72166c3e4871329fe1cdc2be4f0f91a6236446891cb1e1e379479f4381995a3354250837f99aa30f478592ed1829092601c930d1e4607e42dc940727764f6c07380e5046b08d41328c3714d2319c8e684830566092412588ef128624841bf838125260c6c45987bd0de9501e01c8cad19aa30f478586c311de472c1128187199a210c41f8d7f1a1d4cbe47783db12850f2601c84850e7209741e480170026012499784c8a0bf417c88a8ebf05223f129f2c6890cf618029f1c8f5123a0b5a9f0c56b27c54f6e7588d15188e4f2e47784a5239637929ddcf2301ce3c3c61b848311ea02d49a9c2b3123a0b4a997c4a9095a4cba9a7d05f1f8a43ac1489114a65f07d40f5865703694c361a9835d18e148ae1188c64a3131d8c43d51758b961b0430d5133a266178c88f515ba37a046a883d41703a942ee35090ba9c034a7c009928e9bf733fc65b8e011c0a37ec0738275189606460c893629d5f3abc8ad94691ff53abe7578291053a452287bc2311895432e49a89c4a17704e41045093850a43aa7ffc2e907953f6e3e8896306793ece0cb94849f570d8c1a98cb69f0f122c1d98ffe9d5f3f6c1428fe89d2b04e4a6e4e41895a1322643c75f0fa50cee22c84c8866f099475f42f5803a09d2097c35306ca334a01cc12f007212ac9ed812f007212ac98684af19fe12cc6258337179e05dc17a8413010e34b495788ff11d2074c0e688fd11b2) (ReplayFast.packedGroup 6 0x4422070c1ad077635ac6cc8897035a2b2456680e11e1e00e44ed848d1e7e0f3470c8e991c793cfe36791b29e1f12340af83d1009e084a70cc6cf15922b342468ae7079a0f3c5e78053029e3c0c8e884b1083e33fa6ccce191ad600e40d689db01c2123441894d30566494c79f8b0f16263c3c6cc4f3f9c32038401c81ad13b635aca69883105660dfc44b848d159a2b2468c8f0f8d66256478791ba9e4715342dc859b0f8a3cfa787c14f1e1d3c5624082d91dfb4ae44454957870a255a6b5c1ad29b6494c01c81ad1c323f6407094d301ce123477e8ea3014602e410c86b31ad53bf66f283ba9d8f218443d4ea38566276c47e89011232235c4938117063e16843db8f150f16120416c4e2787ca379270cc1ad29a9371e418884b10f5276e70c89db196d36661bf8d3e9ad7346444b8d3e9a632f3c44b8be89a1f472c1114a2b879a11b412282b105a91cc63608635283111360b1930e88831a8c3c8888a835b133401c81ad06e10f96481844c835b06b407083e5091a39042208731187a319c1a782b31fb21204070848d1c820fbc5cc8c3d0072315c043837708b20e142638c471016099420f92d911ca243443d8dc7298e24e476388aa8e6303842468e4107ca0fbc0d684410f16417c39881fb0072315c1bb8459070a131c4058a2b05663f641ec88fd090222aa515ccd5195a021c5158177083e220c47f86312765315e1e687351c791cc60fd80e1091a2ebc5f4848105663f646f288fd12323662220c1ad01c20f941f7848d1c8200e498684410e6203842468e410072132461e8459095238f462386f704ca107c13b90ea8e63038424684c90e62039c070848d1c823f640d682b307ca0fbc01c930d0882116425483cd07b2091447e890111fe120448c8927127629ac16991eb0146482a398c0e1091a39041f283ef035a00e4986844119aa1b0c070848d010e1cc42644a6b81721e6416b4a2b894e1b0c95782250f8632b40b98ccd070a32f2398c45909520f3c656812d02ee496c20f866791fe23a40e6444181c212345d78be9173212041598fd91bca07ec47e89191156357c1bb8bd5079a1acc12294ab0dd506b601c80e107ca0fbc5d28c71091a390461b84a301ce327c8ff890111fe249c49d844120be128c91b8c7b070a12a41e683cf035a131a220c03901c2123472083e507de2e94986803918e230dc2518c9f23fe23fc49d8901124e1b0c07380e1091a442c0518087246e202463d85a1070a0f3471e89df0e5e16044088c8b0f6e15a42b38321233e0a3c8d643ef95ce1164a5b43e587ca1e2c01c80e11d46315c418848d1c8211041a782b31456199c5338a6b09020dfc62886b30e6227dc4fc8989123a0b6405185b90a9a35ac10d8c59025a1a7ca6e8c5f07de3eba398c83111161a7c4228c588ccf03842468e411062315c1f2878b088200e47518a2b0cce028c6b580b901ce0acc1a78fd90e62389c1c284a9098e20044068d0f120223fc49388b70632098c20484c51096208c0b9886110be34c4359879d043600c49554d319a7e34c469b86c323c9343e0738de51786088469f8d5102e615348388d0e9c4f039c159834f1fb20f6447e8901090227cc493888b06321a7c7b9466781ce0acc1a78fd909020b6448b891d239627e41138667111528ae7ec883117d22e642408de5108a23f47138bdc8883315c070848d1c823f641f2878b00723a8c4188c37193e2e9407391ff0d8623f448088ff13e6249c45b8a2b014635ac648869f111611049868319063e098c4468efd04ca31ea77ec38509521024262886102e6479464b4a2b98ae03842468e4100723a8c5d2905f22150f96070848d1dfa028c72083e5017228ac7918c5094573bf41f280b918ae0acc82f80e11456039c2468e411fb24d041c284a927b2240446b892706320c7c13187b70812219440885a1010e04629eccde527b234fa9a0c0e707b2240447f892712760c7c3db8ebb23d748dc68143d99bca0f6468a43e5a0be038462b8a2b091a39047ec8efd0072327c01c80e1091a39048ff88ff1276240449388d711fa27cc0518d6b19221a7c61b80e7106207f404381190b4247ac91b8c7b070a4d0418c83e504c61edc204886510214d062d080a305621104236888b0cf61a342b48583191548de0bb8265083e48da8f5c4a918f609949a0505f80724c32515c0391d4628aa77ec4cd069200e40708ea318ae1234720883100723f64515910b05660dfc8f5905f14ce29ac77e505f81ce417c9ec53db8f6e38b29eccde5161e2c4c77e51eb9fb234fc6288de501ce417a885cfd9186e327c07391ff20bf021c7854a2b906200e45178a2b1dfa2e945ea834f20670acc1bf4ea3891a0554a5494b708b2532262bc0e1007231c462b90331d46028c05c920b197d40ce2468155295252dc22c814107953a8e62b87310f1600e4638848101c212347208baf20660d24400880d010e00e46388481187a2a64418883f108a331c34f888b13e227e48e588d7123a044416c80dd088e16643e18ccd1a1e144c2a98ea2a0672ebc61e8831098e33542548cad108a4abc6638e2711f93c8e35986ea9e1750240884efd87de3aee2dc8e2c98af2a7454c877707de315a525c2d927f6247c338894d0ae5276e1ab834f19011c96073872484db3adc16c40e184da0384a73426d81c209b42428c050072))) (q (ReplayFast.packedGroup 6 0x54ce418930eaa63127c49b91cb07ce0884131952f81ba0cf282fd05f11e5536e41594daaa5b105468a534d809a4d32a0ec7b7283954ae47788f5128624741cac449072a0b4aa94c65b1105148e1f4889104c61edc291552784e20cf2a14c2b923da505e17c928d809e2386397825e91530e3411cc83d2519062648888d481c7038ca9382992a52505a071c3d701ba038c06f94171b7223cc49888f5123a235c47791cb016a120c35381fb036e00e4a92824727c629ac16987930f1e222469e8239088e11245858d55075e1b0c0968133027e04f411288a5115235240b988e10a96197c3578189129607c430585c9010a50a408d89d90b42000aa94cdb927c623bc3c991cb01c23552a93d1cd282d549667c889319f5548e024825e8643021c09b905c863b0c84223831c9e9f21840cd8f4ea0f30a6483c5521a6e21a1c92e51ad894646b296bc19b0d964b5aa8fc7a70f3d531609f94c4960f1f34583551d91120eaaa8dc8411105546623d86a1027e0822478c8f11b71545e02381669ba7127c6e9551599c2544e44b8cfa8eab1d5443153e3816a4f8c6dc551180ae4e92a81c8f312620ea2a3bc1870d820faca3b8224a9b7005c1c854d386d6259aa42d48519b6108467f5485882e106c6705451a4020eb2a1ac017003e023a9c9c8410e25491e3538483248e1d2298cc2fd05f247fe02793c6a127424c88a4f6d89be13642ff4f69809e01341e54f37a5da273276bcbe7255e3552758cdc12632035a71ac5090b3d1e063c0859e9c3b0f3c02983cc9b83007400980d69ac700a400d80d2982b1b0c253822481c3129c60a403981c208c401c43c789660f1a65ec6af0b0a1a1c3034ac9891a0f0235bc7770c3719942a343c7a10203cc038822a877747fc02483ca83072114a28403980721adc9294039830610b41e386b701c2060c257838500720eec5648f6901c20e14257848d03fa3eb453e83bb0072129c36184af070a34c45879341112e3f3c68f83cd1c7a1cbc71a888310962184318861b1a492b267b494d31a62225c36184a7182e36e447791cb0f860894692817319790f1e35b81831e6e312c79b8ac9159a03842578385078e305c0fe848d15ce3eb47e743c79e6e34b425386c315922b3401c8c8101c212bc1c28db911de472c60a822501ba05cc3e692ad08165214a1a827310b6358c2de85991b821994a8083c703dd37062578385290a4ab4332950103e63f3c6e08fac9ac739c41a184611086392235bc0e1030612bc242842909910f060aa8e992951060e0c1951124a5060ea8895030306544435b8e1d1d62536c2098393093e358c45a894f239634c495783c09ac729f45e78f6d1a3e34b40bb92af11fa23fc4f988e92a12074c09685e71ac62a1476b4eb18072534a70ec43903051adea888183082600e435b8c7b19fe3ac470e88f191e222d235bc1832a2210e42098039286a038401c94d329b634c4240849f272605dc957925b044230c469686b701ba267c3e693011a7d544621b8182a5f705dc04390b725f63f0a9c9c8fd239623644a78db91722305c20e88b483074e4c0c194da9ed3225c6254183a7263da40c195039a2a225c67f4183a44234c40bb8087030548869108cff083e2f3a9c9c0e1090a4e4a7b4d5032a223cdc6968c4b0d8633fc24f93811e6e346401c8c8102aa50d4a868173044a23f448c89f314d63da4542551181c2543e25594b6aa1b19940f755038072543479b8c8119fe312c6968c17093e540aa86d4b701c200e424984ab1e6e320467f8c4b1a5a305ca81c6c3016a36e447788f52396235c60a822501ba05cc0c38d250cae540c0f955058f9a4c02a81c085286a046c2d0943ca9cf365c4448d8ea9bf0afc0639364a993125425f54078146501aa59c8d729ed52ae06e950aa907021c92a5409a81234f2a2ec4e10ae950f628492678d96499aa1ac36306ba3202a0cc17d02ee317aa04c6b3280f04b410d53f78222502411053d9a9660d029d9c8e911fd4ec632385cf26e313b490e425782be095c1e851898ed646229a0cacd112e2c4a587cac9112e2c3a986c2bf29594bae120823f067d4af62a9929ca57351dc1f351ff879635ac12e50478e6a1eb27edc85111213f3e1c28843107e12ea7d6c88725d53a8e2e786470d5e13b42ff486b8346067401640f981f221ac1e4807d067938161ae836519390f267ed834281c3038421683c898eb3f3c7e082851f7d0f2601c80e1261a3eb42429253091a0ee41b78c7520460f247028ea29f5b00e49868c751f5a0dbc81192530726534c05a904700720dbc070930d07263a8c1de83c10426225c60b50478782381607e88971c0936669b885aa98eb028c6cc8fad007203841c9836f29aa0f0444b8c7527613db60438bce9d473f0c6c28e798eee49ba6fdc9ab008a00740694d998072038498684131f5a494c6fd8ea31cf2534c23988b5129e472c6cc82b31eda5362751ccb7190234b462594691bca039c7514dfb80723cdc1b78dfa9f5b10dc0704f999f323eb407e8105208d3b46359848d1da147ae13290aea367175c34851ada3962484110919f863205cc885c263080d186e2e581790c35442647f905f91d207427bbc59b0b32154ca2e4f7389624af2226c8450d62113274ccd6b27ee0f2a70cc8311eed366661e8cd5175e4abc6564d6b87961ce41e741ad8f62) (q (ReplayFast.packedGroup 6 0x11f419b8a0d238e50bca058d4b1a7e335468a958910721e443928379082e110405189f7042624c4ac043378072038c67d8be9084a021c0c48321091204bc6338d5506ca34ac122833719aa0ae41b384ab075e34541bc81772a62234448682af054e1fd4131952f02310cde01c8cfb084a021c2448c671fb2039c19b83d901460ebc21882eb1a7a384410d8d3f0d621e448598d4a9a7b33ec212812d27de014c488825f02f21cbc7638d509a5700e467d8be9084a021c2448c6706ca34ac15c836709560ebc17b8d15014603441bc81771a7e54c42d395469a572fa46338cd51fb20f642188d2a87b300e467d84251a2a0f641bc817704ca4ae2695ccd501ce2fa4043803919f611f424483651a5634fc2d381191012234c36089f31aa2110441888392aee352a695ccfb17d21094708812d122205cc0bc8d51133a29d43299310922307349d98220866f039c01c8cfb084a021c1b2811127ee234446a817302f205dc49089111aa23454218899d04c60ab43ef831c83130c8419b84ab297600e40718cfb193e35545f4818901c6327c19080a30172482c69f433781c600e467d8d55193e091c23c8321091204bc633836519aa0dc41598fd91e5a039c1d789171c623452190c0e3186204bc6338d55007233ec6958c9f064210ec243803919f650bca058cd51a2a039c20b83368643038c01c8cfb1aaa30c46958c9f090e04bc6338be9084a0c840bb943f1a2934ae1b282471a5504be9298d3d01c6121c6f28e41238e50bc69f8d550b4e335420984ad06ca10ec2188be929063454a9a82651c0a028c10c82130cea04b4335923b025d381608d8ed711a1379607184ad1a7a121c2648413186200e467d84ad087610c45f48d152aca0c8269ed2531a7a3526ac2823106e134f601c80e319f6327c1238d5506ca34ac6184189848e0d940438425031134ae3c993e281c700e4071952491c71ac424780cb11c5334e256946482e312b49c440e382e2224c0714c6589423f6a617c4a51bc92f9e09b954c825f05cc472950881c734ac61780e3090e11f45f39585075e495c9a384a706f2105c74488fd11fe24bc49d8c65025e12aca5d9255290638140bb92bb025a04ec1f388511a9209fc6a786b12a660eaa632cbe701c6121c6324be788fa30bc071848706920d9c66984a51d7e495c73186c31bca23f448089f311ae47744048111014648ac5f38a0d238e0864aa88d3d0d2620e42b4888aa457038c1b38cd3094a379448083491cc623fc49d8927090e48dca1f8d12a3bb0214a41843b287e19949a381f327d23af620b8ebc9d7f038c1b38cd30692121c72084ad287e104c21d934724aa520c13293bb11a2239475f80a30d9e084c335812d02e6542276bc6cf24753afea2781109d13128407184871dae379421d896719a530be0718c2f285e04ba617c0e3090e30bc632c3af268e1334265843b095a495497d9256985f30bc071848706ce334c252943f268e105c1328ebf0876130492a948323ba04dc19088ef1c0a05f4490893718ca353c3668e889d7f132475f84ad1cc532f69fa949b25862764a0a8cbc81c705c40714f27a97e1322071c0392a4a224c0714e0589421b0c0bb86678cce08920c4c18905ae246c48f891111760abc3fa94f683131fac3f882af031253da1d7c4a92a91038e0718d2b292a344c1bc83af292a344c20b8379193a11e412384891c0a48ac47e8919125e3c9c53583a901465022915c4ab291e10ec76b922a9e4f11e448c892f2a3a0b5a1d7c3712b0a55e2071c8931c0a00e46178cf91a56327423d824701c63c9c9a393e311e60de420b8889295d038e218803919f232741238c2f016a11ec7028f2727c623d44798889123a24c416989cf089210941d78be7025a04fc6a4865f03de064c0718c64ab37033410a559988e211cc63b40838a2a020aa1dd43b2b05564642c9590ab2f21642ea8624ab2b20c443c559390b22174a40559190ba53fa182c30507cd06467818191005920a63b08828ab1f04eca6e558d8b7215f2ac5c8ff12764aeaac4c49f094e3452ac3c2b308f222aaac2c48901291f1e3d387c6a5770de420c92baab0711f444543e586f20f92ac0c12d075938d63658e34aaff23f449783acaafb10641d6557b802a00940b65579807232746698e6319f2319423c82b31fb203840fd83e4873b2464455839d05a9292e1bc8a4aaaef2184324887caaeb10546e752a38b1a4a8aab9c7350f55514623d94512a3155c6013802101f5442e224837722160c62ab7c487287d55b620c83eaa84f1274a13553788f607e4a9b556baa6e0ea2ab4c47b026e540c56f5567809a059a900c47b2a324804a62556582e605f433586cd1aa120b641685d70721558e1c68408aac30de41d5555f8f9a204a9aac67526a955762508fdb10a205f494b555ba04a444408690fcaab3009400b80d4aaaf009406a51dd88f647745f3555588320ea21afc65b06bd3f6e35f8fdaaaa71e2c418888aaaa3224c6a4554f8a121512aa6c13b1845552e32b88611101552621884c6aa8f234408d5451827e5142aa2c6f70fa5477609b91dcaa8712b424384caaa83125424d8d14aa7f05e40e8553da95e2512a9dc0d9204554e690082068eaf1d5c389521588a2102a1d0c3a1072e4854169552b88f254aaa9bc931128954d6a348cad094233521cdc39b05a5) (ReplayFast.packedGroup 6 0x5a64438168abbb576c346867b208e38542c255db8d1a19ec2bf81410af95766ae3823d0e76575ea0c95d59dba0a2478255d38d1a19ec10f95810b053ca61468f28aba31dec3eb879aab9f3d24ae6d0471ded572e1478d78ab9335c41458d7492173c041458ed884df242c13755c7847a1cbc3ab55c5806e42b2a0cc887110a136ca0c55c38c1e1402ae0c03d24c956fe3c6800713714f9e02993e6ab7b1c6c9774757910e221426d8756ab77013c174929aa08f203482355b989b620a2adbc28f1dc156d62b584e6a08f221c1759046ab67217431255b1839218faad7c1d7254156b64438885047a136439d87128e3f1c7c2f1856509c556ae38d87191ea13666a4885651b3156a621b94d2ab4f1e4c3cc8b748a0b122410940018aca1c84282800109cd4dd635793750c0d56961de92c2ab4731d414e829121a1477624c847106f212fc8ee894eab4304e482f90baab3f1aac4f1559d890e0db4265559b8d9212b4335558b82ee496c20c910893c315344f05589809e0ba412e86f71ca147fe1df91fe93334e6c30886f10c7e20ec4ee8998ab030ba44ef52838382184431f4e1585d238524d3c751250520762b5803d103a269aabcd0d521d60a0c7e2557785a23f428b0d16b22c2178c8b15571912e354a804c89719f9400680085e3201155963cc8d40aaa3122483b554d9c8213342438370aa9333f441c8d4caa8f22546a6500799f23fce44a8cfc9fcb551c7f2900705023fcaaa3d54705320a348a95547a2ce0a0c8c255359136038aa99c6af0bfd4d462f19350a32722248c95531890a4f8c2645013a0222224809552f93261b6a1ecc4ad07b1473e3548645239d54ae21d9500a65353f43d58887265154767379509a5da0892a29cadf25da1f0aa00c3850856514a9d7c47b04113afe03c92489d333afc74c531384b2096c00986f712c50fbe21a83ee99571ac465547b583fa1ed26eec49f1bb94c362448e409e0f053478348df891a237a975c47b275d119e078930c85831f3c160445588ce003c3c5845505f904d6268813492571274495474ba5d61d2a4e7c479139d3db603b9312937f13444df499f88fe267a654c4a11951059624f84a7195d01964228f6d02ca0194a008604a32f11fc10543878872465a0a5c14b070d536e35d86bd0d72318aa5fc73709f952ce35d86bd167152be24c87c2a55701f49554ef581ce3bd2a41cd7717fd51de7cc810301fe041c7ce545b8d061a342cd544f8d96189a7c8c10f021a3e422cfc67f0b3d508e00e801301a550663b28712a81310143124ddb9bb612f239ec84304aa1cf2201c713057a100a9fbc23106dd414e3cc9052a7d30d3c64253e388b2113c1e653bda8ea53ac926537f804a005c06b4ff98ad640aa756c48b05f23ab417e4d7b9d5e35ec7828d7505223b1271bce371ff14016341868d0b29259e242896692af07fc4ab4e37a6fe0a7c1518f28881b103471b4ff18e6a1eca7f5c6e7043534763c5800e870f175c1c34bcd9832346c05b8b6c97972f345e586371a392f3631c863317993fa62518cae86b711fc1ad899e9bd73fa46f5440d881a3fc414582a11fd53fc62068ff1050e40129ddc6b30af909f613e8624a72729fc05a8a4897db02dc5f64d0f9a1e26b2374c6ff0dd1464639a9402870f0e1c9de5093a12643528bdc015002603ea8b8c799248d459646c89cca2a344dc3a29128a297011c1e9506da0ce444408090249fc73f8c836902b01fa3f2a836c101020a3e4a807c8fb04493f8e836901502163ea25f7c0b9016a2fba6bdc3b91af509267f1914b201e0a1414e8248a2973f8c152828f0491403e7ee829122953f8e7f1900f05020a64124500fa3060a0c8024fe3a2ca45441468fe29ff705640a58f029fef3fdc7fd8285053a3fba7fdcfe10522453a7fbd171201e0a0c8c84fe99fd240ac0848fca9fd304340878f929bd7440c6f58fc29c6f38dc8bc917b054a3fa271bce371ff60a3c7fb4e3785220a348cc44c580ee01e42624b3d8502434a59dcb3b167931ae24681fd169347bc71b846c967b2cf4635835d16912cee1b18b3aa4d71e9c2dc926aa68f1274a2d459f8d0e167a59dc35106b62cea842d085200603f48254da1803a368259ec35306962cf297dd51925da374a0b7c01f002605ba8eec4a303f6477295dc83d272545a68b4888d22d94ace24d849918cd4a5625187c2a4770d2c91d525792320b5291dc2b3063548de4ef949b25861602915c431099947768e589371286088418883e6a167038c843cb8911262e1a727d2c3282a084a722ce4f1c8941e624f958aa0ef1ac410c4fdb8a9a16d42be4ec7aae23b1c38941f79dae07da7b2ced71ec9393ea0c8e4e9fb310f487e4e638196054c10943ff87fe398a7accf4b29b6097a796c049011d3b5e012801f01f53b1e018802901f53afe7ac82a520f13a6683b9087053a3d62744c5930b1a14f2739c49f082e0de4a3b4e63824e20ae41583909c63127ca3b4e11a96623d2702c4a110a23f6c94a945a9bcb11ec350942283d709d46c2807d03d534f60fc81fb17e134ae35981532b351fd636792b28e4b2114a294441833201bc0f943d98d9a39ca1d0c43502aa52a4a5b84591d310cde02281ea864307e4a9583a10419038e07192528313123c708412f82ee54c2071c18906421224071812f18ce35541b2803919f6)))) (q (q (ReplayFast.packedGroup 6 0x56ac2fd806510f1075ead5804908ae119425e87d725ee1dec4e1859d0c0e075c1e7825f04b21bdc16282e906021e6c6cf856b1be5181e22f84650816377c1948d848bf71d1400693490ec610142fd89a51c8e0a8472193730602397497b8dde8bf71a2427f8683001a18c4202862726921d144b6896f246627243b485790c0e18542f185fa8c2b3c6c7a482a12b99181e3a287d70fde181c2f18f4d26e63bda303c40f1ce915e620293491c8e0a842bc8e430fae4dcc72e45fb8c22351c44c863a8af3390c8238e58881f070c9cd400d801a103c30a85791e4a3dec152828f0542361c76c8f010ec6411c9b983011ee23dd46ed8df88af3185420789e71ce9103e0068e9f10de00340328f6f1ef61d142074507a5e62aea207c8691ef23d047b7871b081e389455d921313861da43f587f71ee2411c780440f936e1cd44448f7083cf01241de81e303c350d40b6400d80ca13fc00687d50af207847b788570a8507862bc800d0faa1d3403284d310ea14dc50981e11b16365c38d87691386270490992711576103c6b08d65136e079c9f385db0bf50786006857914261d3403281e1136e079c38a8e8f1416270c4e0921324e24bbc20785db27ce38e20f0c00d0af2284c43a874d00ca28c47c28e29103e2aec4ad9271081e141c72b860b03c222c41c988891efe1cd4303825f1dba005c00983f7036128c6030874d0e3648c45054a1390ea01947a285371afa3d444448f49208e0a8c77b4a0b8faa1da22fdc6f70e6a17ec4dc8a0b1b2d26e638d881f0ed2270c90995bd09d2138cadf8d8e90e3270c25e45799d161854438800d0faa1d34032871b1372279c3b489c31382484c93889d5081e391c29b8d791c6e00dc1489047100e49947658f2b1e5e15ac2bc8db7060656224f3c2a50a6e35a24dcc9b9054a14dc71b8807240926e64468f2f100e14dc71b487180ca3d147a08f1b054a14dc6be485780923d0438d874d0cf61a2426785ff1ef21da44e189c1242649c455d840f1c4a394c1de95ae801b003430a47df9e523b72303d0471e0a0a2429b8d8a801b00343a688870c0e3dd47a6871b0fbe3e240a08735208e1eac6e88f0d0aae00f43fb89988fbf1c6c3a687eb0ed22704938853725ea364a303c74d0b1a284c4b789c91372181c3fb87690e2e279a303c58d142626e44b789c90e9a181c438876905221fac3ef88571e11284e999806100ce37e429b8d5c93cf37fc7a480670e36279a4dcc8871e7521c6443860710e23bdc6f68067266625a44b7921313921da43f58f0902821cd43d58db30aae5702438d04710e237a477080670fd6279a438c8870656321a42bd0470a6e3dc23efcd8f208e35d2303c71b0e2e573a006c6150fbe13fc032800d0dee215c425867b0d1221c443d89b70c0e22346a686650cc22fac6aa889f1a5e10dc67e9549027638ca4dbc05327b921c627f806510ae21d422b845f111a19846aa889f099234ba42bc84b0a8621e43ecc4cf110118560328e8e801b01944438885047a215c00687130fb221d443886151efe14dc4dc48718e9a134c4db871710e126de43a80650a6e38dc5099047054a3caa3ecc23d110a221c389801b04be1d3403284d31d1e56ac43887d9136e14dc509cd8f1373411c71b49b789a61d34ad58871072626da3ecc4d30e9a56ac43883930fb226de1de89b71d261f8c8238e171dee3a9c78849b7911a2c62438c65310e11f6603280851c6e076e8238e92801b1cd400687d91d25003603288570e721cd437e87150e9a115c33d823d001a3dfc7a48f8b0ed2270c4e0921324e22aec20792f71c5639646ff805303b6048403b802d012e373401e84e90bb6086406d400d8e721c5442b8065001a21364448f84801b1dec3a684d30ed2270493889d5081e4bdc00689b7103e39847038077137221342bc85370606365c9268a0b85223ba24dcc5070a6e365a006c74d0ed22704938800d2665215e3a6884b00ca13fc26986830d123dbc7a086250e36215c39a87391ee23de43eb877b103e1da44e189c1137249c411b840f1db221fc2fd8e5290af1c6c443868d110a1a0c33d8689047a1c4c4388f710282411c3d588571e02155c01e87e313334d9c27348718fae1dec5058b1915fe21349534615911a1f6458c40658a6a21c451889990d0613fc344884b0c4a1cbc44388850cf608f43bb876f0e2600c4014801b11c2019430a8ef71e02183c57885e50bc6385c9f78f108c2b1a0c27f868910961894509860f0c2a394c144829f1db24b9c7924a1395fe0d945094999946214d4438872f110e221411e876f0e2600c400d88e113323bdc7aa886d053e3c6a4ccc393010a294c432886d133210149ab829f05123b2a4cccaf9053e3c047888e4303961c8c2f1899895f33cc47928e470e46178c0e0899894a73c5c5298963085a0a7c79a4a539e2e0a247764a31abba203c823853510e21cbc44388850cf608f43b78713006200a400d825d11c20ba40328a3111262bb457c87911e923dc42f285e31c564fbc7c54a3189fe1a34341867b0d12287457480871462294c3128aff1bb2183c7b88f410ad6215a6eccf55228615ac6ec4a53887211944328ae714a602dc6e688891ba921c6397887102d316d40b448718a72363c6be872110e2539a902c88d1b2521c66be93ef10e235846c3887310ca35e46cd860f2409) (q (ReplayFast.packedGroup 6 0xb40a491ba81d30d243c5846908ae0bf46dd8569059e3232003ce7b007a1684aed88570e721bc401887410a4a03a401e80070ffe1a2433d85ff0aca1c5c02487db0b42576c232859d24264bfc99292d1058a375471982590b5a079c57380d88fff1ffc38f4007807a15943a087171ef2001c27184b9a42603a2003c4d10e821c5c3bd84bd1386484c25c800721591bc63ed87b70f16168433d86891dee205478885650a4a1bc4780485789b6221c442823d0a161c4a426c04904ba0b1438b803d109a36ec2b484bd21965742426c04904ba0b143a08717007a1594ae8859d01d3270c3064031809200f43ed877b0f163d14390856501d23c14426825d1bae0b140188dc8909b1ce442640e99e8a1edc01e85a12bb619ec3448349102a14947b780e90e723e14378c5ff0a3b178c69940e9807a1684aed83490f6e117c11e94191b4a3b748fd830d198100f60058e8501d200f428e86f11eb51476ae385391b0100f60748e85007a002c28e8f5b10e2075c42b48718ede002c78f803d047a2214443872f0e26002c79c829f051a3bec76995dd25fa375c6fa8dbf0ad603f4507451dab8e3a3c074c0e90a3a3a122c4c071275914760058e810b123a5a074ce850ece147443888751c6e3a1428e887510e21d0401e87d701d20a9473a48b19e363c9479892d127de386a074c03d0e2e03a46be803d0e2e1e2c90984051ab2375c39c94e690eb05a44388741007a1f5c3bd871710ea270c4e0921313aa39c40eb8a13141635f46cb8405157635644588d6094274c0c53a4a0b83ae484c01e871705223b3c7748405157636bc70988b185d256920ebc8850e724fbc0eb4875807a1c5c3b44871807a002c2908f390a6e3d5c25e89c324264b4471093ef10af22247b147ffa42621c228ece8502d2148428e82a31af914767428169007a1f5c38b878b103a1ffc1518d5923fe365c26887410a3a178c4dc8d9b051648446b8451d8a3a361a3ffc34906031d9c71b41db86060c3453a8d7082d3002c740403d8016076c79c8f5d0e6a411c77d81691eb6215c6c0804904be0e4c01e8f610fc60a8478f84cf077a3d8c1808e20807b215c6c09191058a05046df803d02d23d6c8238efb0ffe1d342ab926512be232c5fb8df506720a2c769485782d23d6c823876385463bea0b4c73502d1076e11e95c703b63dfc39a904728323c1476e82890de314846c541db83b611a422f86f11ce20a2c73646f1a44e29d20ebc87503ad15e64438ff086031c6c55d88b124261bc407440319d221012005c5790602002caed84ff110e1a344428683047a215c3b1872f0ea600c4389801b04be282c3bb87d30b2e0ce41978a131e123b8414482871b1e3cac21c808e942715943f88ae89417221c7be4763801613fc29e854100921d8c03785b293cf36cc1458dae92bb019c08091588fef37f46f6828b1bd11d3644395728603002caed84ff110e1d347a2872f0fee0c047a447f78e9a3d140058f3d09fe221c34686830fee1f543ed87f31e9a3bdc451c7530fa60cbc2cb47f78fee215e27f800b20091fde3b1878b0e9a3d14397800b1e7a576c4438469110a115c11e87530e26006c12e87f71b760bf42b4880515d11fde3a68f450e5e08f444288870ea61c4c00d825f04ba0ce476780310016576c234867b1bae3bdc1448d7d1e5a476c7564763801613fc34692a48e9b002c79e95db0e8a1d346f9863b12de27243b18ef70fd618347a447eb910e1cd417587b28ec70a8415187f91e3635f426795ab0ed11d3600584ff0e9a3c6c14787628e9b1d9c00584ff0e9a35f414887639d9e0ce4802474d809226a40f4853c8c77019c99946278672165a30ac753200917ee93f90048b5b0ba4964457980163a12202c03d2b690c063d587fd200900064e189c1242649c400040658b964f24a6e400d8eee379a005c00d0c62019427f800b0a85075e1df93e51091002e032804903ae1ce49f784cf04ba3a3c180871b0016386c14782a11c26385c823937305d238ac7178da3097a00f49f0430180ca00340eb84cf1d1e1d1478d8615051e0a847678ef726e63d3425e89c124e2269472584052b863d52005c065001a075c2678e8f0e8a1c6c968895b242649c44e189a50ed2002c18085791d960a2c3f587631de50c06ae18f3480170194006804903ae4f1c1c98e8f25a2256c938896111ba0724990800b2665075e0328e8f001a18c4344867b0bfe01243a295ab06023d442d689a51cc24e64180800d0e8a18c4344867b0bfe56ac7a885ad134a39840248f31051e0a847748f11080a411c9b98f8b271a075c7c645ad92d225bc90989c9070638cc0f38f31051e0a847748f11208e4dcc7c584bd1f190c06ad58745001a18c4344867b0bfe13fc34183010bf618ec0b98611134a189c4b6896f246627243b4874d0b5a1fdc77b85e312ba351a2d6d5ab0e8a00344d2896f13921da44b692330c2218c4344867b0bfe411c0f387eb1e9216b4715474d801a1d144d2896f13921a2427f86830c6205cc313888508be119420388630eb61d34147828b1e5e3bcc25e8763a08e3caa3a6cecb1d9e178c207463b8602003431886890cf617fc31d8e6d051e39d231dc049001a18ec3a68e3f00da079c70588a325a11d3602493988c774e6472546078c1e3bb22fdc00d00ca18c443c4301801a18c4344867b0bfe) (ReplayFast.packedGroup 6 0xc4005803d1eba087c3b1403d81d21684003803d2ba6145c0eb93ec807b001ca8881db047a1ceca0c87670079076e003803100161cec11e8d8f1b02087c0f340e98062001c39d823d01d2076c6c081e7ab8e0fe20edc0e90062001c0ed95d91df60a7c78f41db860203a6018800b000e1cec11e821f1eba3cacae394192b6e3dfa018c1db09fe1684443800709b2221439d85fb0016001cad6803103ce03a47848f0502821d4c6d98f0d279e4d5c9ef8e17038e14bc78040e9800e56b401881e7061e1d4c074430f8016001c1448edd1dc23b940a0829f1b5e3b2c9e793df1c26071c2978ed883cf13fc2d086151b1500c63b380072a2200f4ae4400b8b42001cad6873b0d1a1a0c11e803103b60c3c0058d8b1aea0fe42ca875f03cd0fe66ba8d8b2832079a005c00713be1e2c234845703b60bf42d0800b07f2001cad6951100ae1364346868308ca1a2411e85970fa201bc04b80fb011e48f47fd8f330255002e00583f98a36001a187c0070b420c3cad641db8b42001cad681db061f571c30a41db83b6001ca8885a12ba64fb402b845708ca196c0eb85450e4a4e3473a8e8f051e39b2186c75b2009076e00385a12ba64fb4a88873b09b2221c346846b0d0619ec11e88290a2e075c9204031806202142d080072b5a076c18695d9061e1512186c031000e1684ae993ed03ae076cad6873b047a0c34ae3830f8ea6002a186c0850a8a50643ef41db8ece00c404285a1000e56b4285854483af001c39d80570cf61a246d54169936e180a018c0850b42001c29785170062574c6d693ec8063001cad680310ebe14bca88803d000e56b4018875f0a5e575201ec08508d211ac22f8e37054635ea018c0070a2e002e2d09004800f00f42d08169006229d404084e3047a05a401894190e2a002cae38007007a075c7a28f05006e1594273810f0fe6190a0ebc23d02d200c4a0c871513d2002cae38007010a00f43f68e7b2b8a484c4e182a31c6e0fe478b87430ed100c600381692b8e00c4aea82911cd900c600581692b8e001c01e80311e8a00dc390856509ce257c4c181d70fe216ba0ebc1692b8e001c01e85a12bb604140858dfd2b763722018c00b000e0a441528ecb03ae076a005c1692b8e001c0188f7f00160a44770400b806205a41868f89010227bc005430d801600c401e8169061a3b8453a87b70b4212e2186c03102d2571c7bf8291000d00c601881692b8e00f42d095db047a050439a87eb28320c342b389e71b910c3611e81690e6a506401e85a12bb61facae3830d1e8900c601e85a12bb600c47a487eb001500c60b495c7000e00f42d095db047a00c47bf87350fd6575a074c2891db900c60038037010a05a4ae3803d0b42151c38d92652426270c0b48007007a1684aed800b054a0a443f58f2b1dc221bc04089ef22863e243a187e10ed1002e00581692b8e001c11e8f051e120a4439a94191d89002e0b495c709b6001c01e85a12bb6221411e82a305123dfc76e874d0af21d94a404007807a1684aed800b047a001c39795c71e7200c40748f5d0aca401444388850ea61c4c3bb8ae881d300f42d095db0eee1d32018c00b000e571c0188efb007a1684aed87d50fe61d347ae4031800e002cae38d81280a0b1479c872f007a1684aed88870d1a1a0c11e87eb1bae3d746df87210aca10144af893500621f543ed88a31ec100c6443888525fe3d843a9880515d21c4a003c00b1d02001c074803083cf0a2c6b840e981d23a4c26d803d0b42576c4438885047a1cd43f594190e261d740f340e9807a1684aed823d01d23d2439a87eb28320c363788ef681d31d0401e87e10e361da44e19213264a1684aed823d1d26050439a87eb2832279a018c00709b600f42d095db110e11a4442845f047a3dfc7a281410e6a1fac6e494190e263c142b38edd0eba04347c1833f061a2d2a003c00700623a3c73d803d00ea16840748a750a4a0c3c271c9ef09730ca4a2d430f81d20c3c11e94190e723a6a187c23d01d2506439c86890cf617fc01e85650fda1e2c2d095db061e205428e8f74861f0c3c2f18e8a861f29d43e68d32859f12e438f41e79dca0a2c78640e99d2e00f42b287ed0e2e03a473641db91123ba2074c747051e08f4442888709b61d74389873913320104292936709c6176c07485e31c66079c45840e99e4a079c7124031800e136c01e8887110a08f46c58d931afa1fb43ae85650e261ce46cb80311ab203a430689c3138a484c4c18abb1ac2076c6b8828b1aea0ba496183bd2b95076e04089ef067235d46ae81070b5d03a66c587470e8635c46cd808113de4bc471b40318aca1fb438b932512be484c49a89c30ed21bbc3a3879b1ae20b3c04089ef1ae9001e01e80071b1635f43a080311aea03a46ac84b9264903a601e87b70b42576cadd945a806300f40038d7d0aca13446c587410e2e1f6c3db878b09b61684aed846908be1194344834903b6207440a8cc11ab20c3c19f804f1c6e01ec99692f10e96075c0958d9b1b2e0ef44dc883919d1001e01e87db0f6e1e2c26d85a12bb6115c33d823d009201d40188717000e0d2440a80e90aca2074292830f0b5a21346e287390ffe3752187c3490f6e11a422f834314ea330418787f681d30d2403a87db0f6e136c234845708be19ec07485ad068629d4378c28b1d9d16b604b928f011e))) (q (ReplayFast.packedGroup 6 0x35401544d9896e136c26c8a571146122435e83af28ae2b0c51b925b239626b436d86310a7900ae2fd800d10fe23ec40086070ffa2bb451185a50e161bf426d802b0046136429e87b3090e0ebc3328653158628dc0d88b0502fa407247dc6070bf6003443f8aed1446169400d80290e3e0db454b80d70172414a458c4350999228e56b8a572b0a29c243fc5bd0bf516ce44a8a2306a62a8a006c5fb0b7217ec26d8023003613643bb800d0b66150243ac5670aca40c2377c6ef2261213688f8ff9226120ee38586fd09ba1364426883a90af236472a45fb90ae19842fd426f84de25c2438c8b9044d215e38c85fa909b1eb49dd483b8e161bf426c8d630f5a16022bcc579143a16945744829838a423a2bcc5a30af11f6634d87d8903f127c0c39174902b26c436d47ffa4061b6a3fbd0bb0272441a3f9c69b13791fc614190da8fd704ecac547d98db6264c97547d191f61b6a3cdc4a328a51e0e20f824706f255a2275c007274d137e422865f1b950d56a8c8279a8ce17ba0f2c1e5268109864a888b483cb1c2c38286fd0e1e13ac0f284df04c22a2413c878314360d54528848903fa1c14011801b145e023c0438fc31ad209fc1a98fc1153a1f644b142798dfa006c275825f06aa2944011879b141a28bc13c8a1a8f372abc37e870f15ea2124271c83921c9098627581e509be2abc37e801b058a098412390d306ba286a26fcaaf06aa294424481fd09c61c2c37e802b0046006c387802906d60db42608a1b05862a3413082471cd211b41c8940b145e09e604780871f7d07962758aaf09c61e6c37e802b0046006c01484cd06d60db413c8a8d04c2091c86a9091084a4d1451781e509bd16163c5858486ab08143cd870b0e0a1bf4015802300361c3c27587d1153a1fc43f587f3161a10ec2188167249a2afc1aa91ea8fe71fc427582050056006c3f9843b02cd1fce3f884eb155e10c455f83790fd61fc420987d1153a13ac557847b0f361c1401187f3075210c49268abf04ca42bc14b877721611fce3f887d1153a13ac55786fd003624cc8e1843104be2afc3f9849d056254da3f9c7f3090e1fac2758aaf08f61e6c8ce82f68fe71fac3f887d109d6081437e801b04c22a3454e8aaf0f361c140158023249a091c1a59149214a09940b3842f157d1fc626687eb8fd60db427147eb951a1fac05a8a1a8fd71f4454e82b306921a9c2758aaf08f61e6c10687df91ea24743edc24705a51f4627586fd00361f44a1784cd151a098421d84eb155e08143cd802b0036059c12390908fb30ae41f947d186d6138a275c39309d51e6e3c187d10f3629423e8c783145e1f443588af5027613aa3e8c12d270a4d0201ec4c708b200f23cdca2f026e13aa3b1c4850ec51e0e33284de8ec70e1421483ce8ebb0e1421484a9080d1cfe256949e8e3f1ddc40d45798b52283a26fc75d0e7e137c2bc871909c7038c50d44df89be225421d871914ae17ec26687772a560db42718a2310622a5c57680b522e1137e38f86fd07261c3c26f84d91956212438c952b0bf51d869a295788e3f1c6426d84d909d6225444d871f16311d7638c875d0726227c275475d8e321d7444f8aae8ebb1c6438587050dfa136c38784d909be1d74655889f113a212457a8b0d2a0220e43bb854303c6075c89d475d8e321c2c38286fd09b61c3c26c889f113a294458687770a8614f42718a1b010a16845728d7706c602dc8ad474d8b424eea39fc57915a21c6444d8acc8e3f1ddc2de853c8e3316ec37246f386ce481a378c84911051bbe3778ae90f322a42377c7910f262a02321c4ad27e5185636486138d5a1b82307c6752375181e44a889f15ad17ee38587050dfa1c3c2fd8b0d11262c4a2fdc89b112a2c622d7c657259916b624295a88af31ddc2de8de68a3b121426544eb943600e455744e98ad2448a271c5c31bcd12e62f484ea87eb011470f43f387ea0fca202c77f0f060d0a200c9c30b3a27743cd86f310750fe6244948a861f1b24370430d891225fa180c7210809079e86086d9217d076e0ed90bd0c2644aa0edc6110c1e43120ebc1d72132178c85041d78bce179489241698cbe1812074d2f3292100c63bf95450f55002e02184e8800f002c74280072a2200c439d8057080100c6003803101d21cec4db867b0d12180c02b8e0281d3001c2958883006300c40058e84806314a4003400b800e00c429880072b5a002c3b085a10619002e0b4800b01d21d9c00392412a2105a60058031000e1cec33d8689099e05a2005c0310b42001c39d84d9110e221428d85fb0b42001c018851b200a168400393ed2ba600c429880e91216001c39d80310a6256b43ad85a127da574c07487670016079c18093ef136e21fa005c683000e1cec018851b0a621a24ad6875b0c4a16849f695d301d2002c39f95110726277c26c8885047a076c267830f1afe075a0f3c007006214c42d093ed2ba603a43b385e70fb2079a187cef3051e3b12180ce170516384a0f3cf1105163ba20edc1db1f163c443d381d683b71c640ed87f903ae1da43d389c11eba3b848a1927100da4b8a0edcefb1d8a3c5c036881f25c64a2c41d41d78ff2351414586071da503a601880070a663a3a01ec845079d00c600580070062076c01e80e92b8e576410f8f7e81d3001cad68f5d1eb6087c3ac8efb05123b4a01ec1db000e) (q (ReplayFast.packedGroup 6 0x2a0c210883914f63a6c168c4a9091247ba0ebcb3d06ba29ca07dc3d701f60d740eb80691af9075e07d870d0dfe08fc11e81d721aa424c168911710161eb20ebc0b50172028c11f823d0e9e10ac217836f06ea12bc0eb861102161244407880d2b4644fc16890de892308fc11e87f121dd075e1208243047a078c0f481d70b864de42488a43048e1394734846c89cb139433e41d78dfe0064388823d14922aa4984824710922b6c27e81d721b912469bc84908e9f02e400c8021011e1d3c25484c3144a021c6b48d6723dd28960518a25241628a23a7c0190042023c05c823f047a0dd4308810b010e28a42e187771c45184611f823d18ea3efc405957681f7006401086110e9e296407d8347011e289c0438d691ace2a4c6c0c4a91aff130c8f74a93847e08f400c8021011e31d41ba880510da3f4c549888d1fad0d1e1a4823f048210ac2178a7706de0dd453d84af093211c425f894f23961f341a380dd01c22a4a07dc0a30dfe08fc00c80210e2208f4abc80fb011e52a49848a7710922a0c41c91188e9f08fc00c8021048608f454795790e9e023a547c4b1086607fc00c8021011e289c0438d6923de130c9fb461187ae35f45398069847e43a411e90d3047e49bc00c802105063f0c9cc853b011e149c29990b7220a078c88090ff00d2184484a8727137d29ce11f824106c60d4c1b28a7b14e62a3c255946c9afb08fc11e90d521d609fc87e49ed847e08f49a289ed147a02dc53f872924de2cf429c810d050e43ba394c23d047e4d140518d7d047a08fc9a280a305020a6c39490f293db0d7405c80b5167a27b45244b3d847e08f459e90e893db08f411f9345014627b46bed0d1051e437c394c5270a6614e4394858093db08f411f934501460a0414d82d121e643d429385330a721ca6405872913d903ee051823f004208f401390d521d6424cabc827f0a4e14cc87e910f0a7241b488880fb0ace0cbc4f69392944b289405a8a269af70de4ab64d799f3251dc7c88fb1021240626bac0b9016e2ffa59fd5a7167e1e445a243c98792035600e801301a90b363658509059935c682f8e6e9acb0e1421583ce9ac71a7c4a34bc589662f12384c6c70e11344e68b88951a26358635686c71abb19843704d59912a345a699c4890d5a503469991ba9aab1b3c4bfd1d1274225fa6a2c5d7033e18a2699d59b15da28fa1cec39d2b05321e05a826d29d12c66a6e8b190f850cf6284944e81870ae419e91ed01860bda635c2b9018a03c4a564bcb887207ba5e2c6c923c600343354b6fa21208925a5c6ad28612d26362861284f309e410443558d4204fc1aa473182f21cc258cc98911fd2c4e1fb8d84960b24a418e47298a661d4c39485390a4e1dfc3e98b05065e4d2a586c08d011600b2582c7ab0f5a0bbc9314aff8db2437257cc86103364e7a57ac7450e361da2578c28f26b52bb604b804d00192ba68e8844f043112ee380842d070a1c0c37b84ba80171c9c2f2800a95cb20942fb884895af44d483a81051fad2b4608891bd041515fe27880cd0afd2b362e586b90c310f162328457000e0f2c42443458d7a403c36d42f1809e0bc41e2834495871d7c19583f304ed003600691d2861b003418643d9801a0f62201c00d08052afe0068b48955f00346354aa3801a3a3254ec00d257521ae006886a832300340c84a97801a3cca548c00d2b212a3600695929513003472f4a81801a3f3a538c00d1e45295e0068f7694a700346bf4a51801a405a51bc00d1f1d28c60068f3e945f00347754a23801a3c0a50ec00d1c9917f600685fc88c300342304a1b801a466a4bfc00d12fd1d2e006874a918700344614a13801a520225dc00d0975283e0068bc4941700346da49e7801a53e24eec00d2445271600694fe937300349124999801a3db24b8c00d25111c4e0068712805b0034016496390164cd249ac42d247d23de02993a887473c941d18f78898b561c4a84129800e39a2092c1250252113c8dd4455801a12bc15c838511ee3b9c10184551ed200b426295269217015c4ef93bf274923ee0498b6e90ff091c16b47fda1723f140dc90968d1f2f2c34740c3801a1cd475c402f801a00bc06147059046558a37ec6fd0e0a41442b2904e8e0b15a42b591a88dfb46bc82a856723551a3e68f8d250c6a2f3a303c42b278917ee0ee8880801b136400641e590961de2006c1e50c0e00342fd45b389521ff2014c429247d008e0428808803712b4ace400d801a5164014400d80361bf4347843704be008c04787050052121c1b683af001a48bc26c81e50eee16cc757468f80520db4266400d8052121c1d7800d0e0a12ac15c868e907702d4708481d88fe42ea3fec42927ad1ece21b816c8f5f129c3e1470fa2ae1c3c149829704fe460a387c8fb05024c8a385c777110100a643f802889bb3c9c26644db83f6129c7134029801a136c26e8599267a008c01480fb0e160dac0068dee8e1720ec26e46ef89124b4a26ec70b0dfa1c3c3d784dd0ddd1c3e006870b0dfa1ecc71645798e42207226ec4db001a166426e85950d9e13640f2870b0e0a1bf438785791d8e0dac3bb800d0e161bf4a70400d801a1ff247dd179050a4662451c6630e311ff60f284d98cc21c62006c895001900ae6e794ae801b17ec0068aed0d2e21fc00d80291446169447d88010ffa181c26c8205016e) (ReplayFast.packedGroup 6 0x974162806722821c5c85187450a5a44d43f6859d2236133c8a385e708024e5a2cec7ed0e8a1c5c3b489c31382167493892ff0c76451483a8339051e43ea2b4c5690b2314b489a432d865a14c46c3832d0b22439c02b80670a5a44d48a087f9225644f43a28da3218a26944b789c9272e451c2678d9e9b4745049cc8d9f8542446a6c3c51b065b0cb47eb459180ce0a5c8a0432d80ce0a8c8a040679b26019c295913480cf0cb483a80671b0e443485181070b2122fe14f911a8b2313fc74e85330a5e3f5c89e80330512071c87d8089117e49c428181db00fa4b9c2c8911b0526439a6c3c52f1b0d366e9e691449b2f0a3487d4d879b0e14cc7eb4d87a27a0cb48518033038e361c2959075010a2b5c6c78d938a3244aa6c7c05b011222fc9389285279a43ec97091449b0f428c89e81c700660cb483a805b010a361c862807f00fa44ac87d852b15ae4b926c3d0a3227a071c019832d010a05cc0f6913d14ee439c6c0828321f5360683a805b010a0204295912b03b631d656b931694ef44f483a8e15206a03f428c862b03b62c8a196d0a314ee004c03b806f00f601e48628fd7225643ec0dc803318ea439c144910d276e2384297913d1b020cb493a89a694ef29dc297913c94ef3a746c390e70a3244ac2c890fb00ae428c2998fd70066071c6c7910d276e23849c7832d9c2a40d402f8e9d051a022488d810b14ee0cb489a4d8f9b0e439c2998fd71d3a16446c5c28921f5361e63a90fb25fa443429982951fad360e19c914495eb2bd488d4c758a660a0c7eb4af590ee44f24eac2a51fad12f69b991450e82446c14d90e71642450c3eb84bd0a62149429b9127225644d4000c00115e912f614d90e71642450c9b991450f8214b4ac089df097a44d481a82c5138615a42ce8c748f8344f489387c122561d144ea90fb26e645146c1911b0536439c5909143097a270c4e0921324e24b444d290a315e243126c1d373228a1d146c1804721464b444ad9271134a4bdc862907506522c4a6c1d38d273206dc0f190c52736179485149d58e8a0a1414790e72236012459084cf2732450c8a390c50bc626949cd8969037a484c8518301077a40d417493908f83148489a87c121f61d1c142828f21ce446c59084cf22860b3c8a347c180ea1c6c9b98a75228a0c0c3f08741183e1da481a89c3138226ac90989d525a21f04851877b03c6450c88d81410536439a6c0c07700f6076a6bec85b071a102a4f0c5d113c1359e3ba951a9abf0da48f64d57802e004c0d84d4585f654442c04acd90c24b5a53fc42d14fd1ca63578728878b22141e2457f8c662b321d1c6b30afd0c861d183209a27001c9f848f7800e23da39fc4850e7d12e602084b898eb1c5cae8475f86721d7a3fdc6bd0ff5164600385909823001c9e94b3d800e4ea2578c0470b112b6e3668d44805312a40144aaf83b24f9a230c45b08c12aa600393b8954b344c608472f8e5e548a54cc7a11aad0c860038eb484d711fc1904237846e09aa549c4a125b12a3e222910a9507127476d4135808204d2540cda11d6129fe2578a8094af1b2c52b475f8ebe4ef2201ca53080510fe24194c481f312cc07c4395887e0e5253dc0071f0d29e62408d5e94ef001c6d84a1b885a286a539c49d1df128c600393d08e4b10e439244698866552a121c24314611186234846094931b2ca8247c785721f1a45cc34f11710e1e1c389df09bd291624c95751ba5290e52280b514f1289623d86d283af28940eb4a3d8982419a45cc74f01ce22e2514c4331e9d289e09b8d708deb20dc41a86f4944b02d405b8a7e93db172c1aa48f1892a23c2326c64d0dc9258e35e925a901b0d3425f47f1816a081a3d6c89515311d3e35e8ef48e53170c6c147098d561c22308c7990fcd17f6331885289cb568c63a90f30506437a271c6c7284112464288e30868f171c6f742d190a235ea120c3792401075e51e80b91491057613290c681f7444c36c911080d303ec0ae81d708260f5c2188a7b06c601a45478a59068e289c0438a9283af08fc00c823d004e10ac06980d70d66075c73a90932af235f412093d50a66258ca4341d78032009c06980d7047e008411e934503ae26ac53d9381084229da120c1fd05a1075e254948e82bb075c07d823f0032090c11e802706ba10ac06980d703fa1acc120815d095212249c2840723de16249a28e7484832cf46be415d8032009c06980d70d6608fc121823d06de0dd425792ad0812057486a934515e2437c2e185331016521a0aec3750032009c069823f048e0904140815c848308fc00c8241004208f40138e75212655e455793d51356077c88886e522261b64555442b847e08f480f9021050240920ebc0fb047e08f41eb81d71b52407c8108da706ba01a414282831b020dd48178f930a4e14cc29c880b2052409c81580e92061075e2188021047a0f5c1ae806906ea075c21584911f7d10ae11e823f21a20a4486f880b10e6438444490e483af006401380d30862075c24682470855124621989aa88572a9444b8ab083af006401380d30862035c35981fd0e0e1bfc11f80210e22090c11e83d723760d74034836f095e17f47348e6d050635a40f189aa81f7028c37f823f00320084388823d01f64d144f6808f29524c2442481d70e5210ac05c8aa915b6091c271442b8dfe1c4442481fd14ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c20790c507f62ae49ac89568023446c004828121f500160088005221900460048d8a800b002487d8043223600149ef828321cd001600490fb00b600cc893800522861c8485193f912b649c402f828321ce385481a8037038e2594463808901fa41d4085803f2269001602d86310086446c00490fb00be00cc893803705060a24873910d27be0504405801105d6428c81a8393077e17940e391470c0a2aec4b0896511ba231c0028089016a2e8421a837480b72bd4021c0091b2d00fe2c58035a50a44aa004c0091fae016c873806700b6439c02180091fae00d485192e701d621dc43990c512c244f48a3811f11ba00fa02dc05b00123f5c74e805d221a0424081903520ea013c03c8b3c80bb016c0048fd725fa385483a80fd2069016e02e804300123f5c0199127006a428c020806125fa41d402d8089118a48cc29a851f227a44ac2f29283279a431498e914480cf0a6488d4061808600247eb8033224e00d48518041221a018483a805b24ee019c886406180ba010c0048fd70066449c01a90a30082162c895806101122304909806780123f5c07588be80bb00247eb806700ba446c14a8035214600cc89380091fae44d4033805d22360a64873804300824bf470a9075206a016c04985670112230490988c909ce0304376813480cf44d47eb810f15ae4bf4886405d80123f5c97390c500ba00cc8938043006a428c02080891182484c55d81c2808700247eb8035214607140dc911b25ce4312004c033224e00d485180411d3a2aa403990e724920c0c0219035001241d429c91350202019c8869373228a149c47d912a80cf41d481a91350066449c2b382cb17ee232c4af803a8013010c81a8e9d1552439c97e8339221a45140048539226900261658033224e04343f4800903b5010e01991271d3a2aa4873872700e649243ac9315095e0f5c01a90a3008a010c97e833906621d2c293808f225614ec0c6913d218a01ac0334043a0ea010c0df81db8a4e44aa0dfd0c500c600cc8938e9d1552439c3938759262a0f5c01a90a309fe019c048c53b2279019e0ed89be808700cc8938e9d1552439c3938073006a428c973911b0a4e44ac4d581df227a0e0c4ad829324e2443497b9373228900d601a80431fae14ec293913d15e2076a021c091226a00cc8938e9d010a00dc02190c500ba019c87393df11ee4fbc88d8079228e06fc56b87230112230490984e70aca159c8a181412069019e04891350532019c88d40438eb2010a048c0350eb214e47eb85350a3e44f40ed8043a5ce02447284035806a010c10f85391fad087e019912725ce43140758961246621dc439913d228e07042f1863e81d700cc893887710e644f49749146808700cc893803527be439c02192e7218a03ac7eb853b227a149c895806b0a0625a4909862d038721cc8a340eb806a4f7c873913500cf00cc893804325ce431443b8873227a1b648a381c126a100d601a8fd7223603ac895806714e903ae0199127006a3f5c01b911b0eb213fc03080eb1d7e4924728827720ea4314a7581bf18ea14d40f9862b175a2e5c0738b2281d700d47eb8091a236019e74e8e9f05320a7c873910d00a64edc4708327076a477a01acaf100e649241818759262a12bc74e8aa921ce14ec89e8047223608fc862840b03860e2c01680910a72149c89a912b00d600d483a92fd0526443201ac033224e140c4b4896b12da484c467923315b203ac2d28640806700d47eb80330a664502019c0351fae14b40338033043e439c14b910d065a15ec87d432d843e47a2019c21f21ce00d47eb8297221a00cc02a806f050a43ec04781e30979087e019821f27de451a10fc06722561d1401a8fd70a6244f419690c5134a25bc4e4852d226a4e5c30687f92286087c886432d806a3f5c01980550b11019e01a851b1fad00d60198067228200d487393df22363a7402a832d218a30446cb432d8066019c8a0852f227a00d487393df2236072c0428e9d02e607cc14690fb11ee01e453b8295853e443201ac0672282364c01a8067228214bc89e8085052a0a0c14c910d21f6446c97e92e720ea14ac8628ad7038236046c7406780ce00cc2b485910a5244f414890fb065a44ac3a2873b080226dc9f6807d2236176c20790c48b2315a414890fb065a1d9c04280330a8a0a742fc93ed21cd15a601984ef053a439c4db859088031004151910c880300cc02a8e9d054a0a7488d8a3121cd0cb674e8d1300cf0a7487340338066446c2008067228214c44ea40578e8a1674895403388020cb488690a31d3a3a7c2b490fb0a623f5c3a3803321ce015c39d82e71a2628c46eb825d225601e403e903505be41d48628ac301fa06e46cd4747880214c47eb8067053a45022b4c40100ce450414885311fad100603391411d3a10047eb856922561d1c8738d13052243ea3a3c0672282100438ec29d1fad16763a3874121f6451404089ee8ad310047eb8067228215a42c8c2a5223515a603391410e8a428c89e84011fae0cb48868e9d053a439c02b8ee3228e179c9ce8291218a43ec03e8a30880344f420090e70a3644ac03391410e8a1c74196910d0536446c2b4896f13921da414290fb26e645143f085908ad3019c8a08745009626949cc90c4880344f4200851b22551006196910d1642450c39d8dd7206a15a4025825f0726) (ReplayFast.packedGroup 6 0x198c187426f8d8e16dc99d406d80da09bc94243358efe1e0200cc0191aa90cc600c8aec865b0064586432780322f12186c01909750bce00c897e85cf006469942e580321152006c01900190b3e00c830c859700641ec42c380321d5a160c01908050a8e00c8aa28543006454e429f803256e214ec01910d5064600c8190852b006454b429380322a42144c01915190a1e00c8a8884ff006453f427b803229c212ec01914a508fe00c8a50847b006451b421f803228ba0efc0191445076e00c8a1c83af006450d41c58032230a0e1c019142506fe00c8a0e826b006450541298032279a08fc01913b9047600c89c4821b00644dc40eb80322662074c0191315034e00c8712805b006401640c18e521a1c9b840938426085422780678cea19aa00cc019047e08f4937877700cd0226356946e80e714ec372406b88e22912034c875204d018e6f8895080af213443a84e8804f1b1432786dc804304b4301401980ce015c1b6836b00c61c3438386ff047e0064388802700423b1c034806b01a602240398a430bc22902039cda700e61304215408980d208fc52c8a5b1472022452f406b80c6019c02b80210e221bfc386836b0e0e3b1c244806b288e024c0738a6d112a299a049c7ad153d01ae11f823d20c64184035828114790086049806300ce015c1b68069095a07fc1b5823f0032008411e80270182034c0398a4303ae29041328e6d23de130c242876121d6023c20b85c329262aaa060c4ad03fe08fc00c80c08127015c25681ff047e006404980c189124c348f78683025239b43358283273235a2049c06300ae019c1b5836d095a006401380d3112a01a40ff80731482290c13280930986121411f90eb082e2ac2049c23f23de2a7c1328e6c811302d4132902080af015c0448b0e8123472c3a74089a57e019e033808909b22c22044c067112a2c52039cda91afe10aa035cde11bc647ba033c063113613640714063943e225426c8a1680c31b242e286e280bb173c322862880af227c44a8ad2806b1ddc2e78649259e1b2c02b9505006e0da432487cd10b216f402e80351021017e43488610b9e192422692cb0879015e01b83690f9a0ca402b805f0eee04a473682851d1d017e3bb823d00be383c733405f88c616f402ec6e91021015e284805680b7277c029860480af03dc07880370c9208c402185cf0d96565c312945f10c2015c02d8a9d0e2613cc302405b8f9a0e04160405793ba48b2021c5cf0c921b2c28995b2808300cc5b4403f8d5251c201dc7cd1bdd00de3e685bd1bdd00d62e7935529fa295a019c897171100564f49408802320643bf881a801708f401682bf12e24f049264009823e018c45040058c1e19aa000c005228200cc0009143001245140058fd7002a1f8c3f0910d226a14dc3e0400b801643ec00291411d3a3a7c15182a5053a443488d801121cd00560009143001643ec00291410066449c039801521ce0a5c14d910d22361f04292853703d244ac89a89ab206a00ec4ae895b20ea49c41949333162601ac86240158002450c00590fb00e600248a2800522823a7474f8b2102821cd40249191221a40d412f84eb05e60b941508765223644ac53d83f31dbe361419a9074801700148a08291050a0a2c7eb90e716424432004c00522820024886800b21f60a441428fd71642439a005c009221a00148a08e9d1d3e00d400893730e3a439a004c00522823a7474f82a305160a5c1508fd721f6439c88d804905e609ea000c005228200cc893800b221a0a8c145829705421fbc7eb90fb21ce446c00090350fba15e46c190748003133c8a38073000a450401991271d3a3a7c532827b228a1d04000912b0a4214940049134800300148a087410066449c00091350a6e26ac89e81b703ba178c9cd90c4800300148a0874100660004893400b8066449c00291410e36002c87d8291050a0a3c7eb90e722361f0402484cf03d2149429b89a9228e44ac89a90750fda159431d895d12d240d490982e9258612e41de90a2801700cc893800522821c6c01a80150016439c14e8fd70f8201cc9b981e9135614dc8a29035226a1f5c60f4015806a00cc893800522821c6c74e801513de45143a087d71462013c81a9367060100d60029141223612f44ea4015800a450401991271d3a3a7c00e801300f201cc04090751fae44ac152911b05ce005417482df206a2b0c01f8300802b0b9c12c825d07661bdc37c923504ee0b0c1f940118e6a0bac766825b002a004c1dc83b3267248d438082c307e609d2005c00500ae4502004c2cf2279001600490fb006e439c13f910d000a3f5c00590a30022078c01991270a72149c89a912b250a25a4074921322862b6401d8557215640d2008c0370022439a005c00921f600dc873800b0502446a005c00921f600dc87380051fae00cc8938877227a002c4ad92710a4e00d201fc9c7228900de0028fd7012200147eb85272256002487d8033224e00dc9ef84cf0082428a01bc631000a3f5c293912b001243ec0199127223600dc305862b134e25b4919803f15e2428a01fc5e52b6100de0028fd70a7200dc01f90a28083141c8a3403fa236072489a800921f600fc143910c807f00cc89385e5008200147eb8e15164221d436c811c806f446c00490fb000a3f5c293912b0ea25014397848b0066449c74f93ef228e)) (q (ReplayFast.packedGroup 6 0x144890861f22390cc6198866a86774e2c0ef42cf80ca084458182cf15d613645888a210b4a1a6426884d709aa112c051856f12f2262444f8ad509120f6457b85ed0bd604b44188839156610dc19d83ce88971364588844b025a14141f7444b89b22c4451085a50d32134426b84d50c1e15b44bc89890bda112c57b460f89b22c4434c84d109ae1e2c3c88799162e2a5424783811abe1ac45508af70bda26148e5874f14de0fbc306c36d2b090b3e0328b030422288416784d91622112e1ec83ef913e2b521ecc489141a28d41ec8a6f0d9a0bca1ecc4d916221a6426b84d503f61af4339890511361d3c92d8b1715422b0421894d2859f2bdc1ec88391566112c56a84d916221a641f782cf162d16762eb819f029e4df2225c4d9113e2c421f7c4d91622135c26a84370b5a28849868aa114de07ec1f0c6bd26de1d3a1eccaf709b22c4434c84d109ae17ac4c28989239627dc44f8ad5091228841678b17238e2a54240888b0f1649641b58aa10e9e29bc4eb87b512b20b2a167c4d911362c42032c065042313643348a4e80cb01941ec82110d0e084426c85688423084430b84d909a2135428280a3059e286457183e10ade15d42d3879916162a2c06580c506da2c4429686ef0d7e29a455e81fb030e16721f0c4d9141a2bcc26884d712f226242f5883110720fbc55642cf842214145068617059e112c30b83e10dfd17e621d86650e150f8635c85050146134426b84d309aa16942b7897512f2263c4a589890afe07ec2f58173106220e427383ef14b90b3e35c80a309a2135c26984d514222b742d2856f12ea263c4a5861903f605cc2fc4211825a054c0ab81550dc6183410883e10c3a0f8435c84b7059e07ec30743e189b21aec1f046e389b21a1c2b4460d89b21b8c3068ae30dff225457546e389b2112c50c460d891205540ab812d0c2e136426884d70dc62bcc55685ed107226244fb80e3150a560c545878b0c191b8e30b84d709aa1ae42d286f90dc607ec3ff46f982a61be230bc4d90d321912296c29509cd110e26c8af308862ab21ecc0650c2e1ae429686ff03f6135426b8699128e26bc506889f0db6226c2d083d9159d1bfe2968a0d0c2e1bb444f8a608ddb055c10b8d2b0dd914b630b852d0dfe298c695889f0df22b1237fc6170a5a1ae49c08d2b113e183e26884d30dfe183c22146ff954e297437cc4ad047914b630b81fb0d721acc34c852d030e4e0444f86f90912502c9c28ab7025a0b3a37ccac508862a9a376d30908a2031c7838295005a113c32f814704551ba625981db0455185e26c86170d771afc588461789b21acc1f085699596130e44b8b10897b0d84035444389a2135c26a869f1072130a1f0c4d909a2135c2698489141a476ca0591bb15e62ab455e812d08fa20e41bc842b130a26344c788bd0c32185c1f083ac859f134426b84d50d2a15a2032c06509b228b444a8a3480cb110c0bc8065147605f452384b10fe9019625e844300ca05e40be82cf113e05cc5308ab509624e222fcc4e714c50b3e0b9817909a2134c37184ad045619ac33a93850c3a0b3c03d911d0bf244a230ec89515ed112e44a8a20888712f403286bb0cd21874371930d082612b444a84d309ae1ae430c8991125e2bdc34c889b0d6229f42968b17270a2acc221844b2b3a04b41d4824715291b8e44a8a6e8d7712f4343c89f112a2b52334c89514a9187635c81fb0d3214b225ec06509b2293c5798b110d7e136430e84bd14d119163518ae28c831afc250885102fa141c20c837928f118b6159840e8c3b1b3c26c863f05e7122425682f280cb1364032862d0c3a286231fc8971595187634f84d909a2135c30e80390be22ab44c2813b0bd90fee14e83fa8c7700e4556462d912a019230ec4d109a6183e7438e7d0a2e39da273c4ad00ce4e12032c4e714aa136426a869f162229bc35c889b113e2c5c56a8489095a1cfcace8ab3152a393c123813b1072399403243ed84ca0fb2306c36d274656722fac173242917c626b84d50d7e252a2f0c69f0bd91676351852c897b129c25e87c28b23134426a80b70d4a15ba2c4ce6f0d4e4e522bdc9d714dd14b626b84d30a590176362805c8407153494e85cf040608042bd81990a2a517a2bdc11f005a13ec3004327891e471406291bb01960c9a2bcc6c3129515a69e485ec8acf05240c8453b88ea108c99b8ade8a6f134426985090aaa12ec8d384f5025114d642880008a631e2c408452d8802264430c452993ae28d2293c8d91aed147e36486ad0dc5139e36081fb09ae135431a8d6309cd141e26b84d310a21872275c1fb09ae13543398905044913a69838fae897b23fc45b84bc89cf264425e44cf8aa2047a261d43312e512f626b84d302f2186225dc6cd28bd12e6043842503a911562429280885717c433485f4809f0ae4228838b05f2357c027802c881f127413283530631100e56f8ec31af5100626a84d7128d0fce2db89ea87b313b432e86af02ae32ac06093770ba6174408e80c7065a1db42a340698eee170c2a3405780ae01a21dfc6c9077b0a7433543b98d761af462e41258d9e153435981df024a117c22b866b001a46ea092c1fd024a1a421dac7a70de50ece05c82b3069e3c7453c43838706400c141916287070a041468fe082cf00b40b3816d018a41da029c05311c10e062478218861f) (q (ReplayFast.packedGroup 6 0x110c256844b152a121c1b684c688870194061869b14de1af41ec8443025a04dc55984d5908a1d8a225c2031442080c061889b162e074430e80650d3607e426b84d51b7223bc47a894b12f61ae436a86d7160616442e786490a6e4b3c57585bd052639fa1f0c06501861a6c0fc84d709aa10ec51083e1152a36e4477894b0d721af42bd8b0287c30194061869b03f2135c26a801b23e629bc1f08aa08407225406141d181862254371806501861a6c0fc84d709aa07444c2898d129623e435c86bd119a2c0c2948a6e83a3030c44d8b170bb61b8c032869b03f2135c26a81d11566121421b85ad1542080c33989051c8228843a78a6e8407030c35e8e4114dd074657b806501861a6c0e88203089613ae418952a89a30a8443d87711152034a0e8c0c300ca546409f88f313120742261c85d10b2034a061c4d91622030c31f440190c216ca1ecc06503f2135c26a8588845b4e5473740c389b2019450c86a709b208b457e84d509ae01940fc83d9129623bc2618a2d0802264406184d114d1030e26c8b11094e030a268c4d9162212b4367866b23ae05cc2838abc8187135426b84d9162201940fc83d9129623bc01c8aad08f6082c05194e51516121c1168afd098628b43398905185e13ac0708dd3153605cc06e8abd09560d9c2bb80c3085e35f2116c4d909aa135c588806503f20f644a588ef098628b43398905129228241168af30b9e275c3258a69094e30bc27580e129ca2a6c0b980dd151615dc36590d70c51130e03284d90072130a1ecc4d916221b0c53486bf15fa275c516806500722ab456f88ef126e136458886c314d21afc57e89d7145a00e4556822d15e6173c32494fb157a0de420c90b3006a2a6c4479346845b136403284d109ae1a841168a2d0272286401c8aad2a3223cc4c483d8845b019435084d9045a23bca8c856e845b1364588806503f208b453485f113ae2bf2288c54d12a90586325816089872b7c556420380ca134426b813f0be505863578202813714242a685b51e41019626c809b098628b458884d9013618fc26a84d709b2026c0328a6903f6058457986c31ac6248c52784892976515ca0584ab157a2a6c4498b0b06da286454584d381ce18b2261c09b09b20194534816115e6130c5568b11112e2b2c26a84d709b2026c0328a6903f6058457986c31ac623f4527848d255e50fc55e44c38d3e136426884d7027620e42f98985162208b60fd84d709aa15e2032c4d9013615a404d84d9149e08b40b08af300ca18c426884ad0a0a482433a866b0242130c516863515fa53d45888abd11261cfcac2930d16162ab44cd8aaf0c1a0dac92f8a8b15360994123914c8987136404d8a4f045a1be4282422d89b2026c0b08af3149e019411684c3159612b41988afd0c6a52ec5164331895a1b341988642845b136404d8a4f045a2b8c35993850ad108b604d84d901460584579822d1516134c2618aca89a7136404d8a4f018a032c03282cb0a5a2bf431a8a2c845b1a7c26c84d109aa1e642ba897b13f22a1441c8aad0e7e15a20b0c1610136136452786b1098608b2231c197097508b69c28aca82c3136404d8a4f0ada083c0b18aad02ae28b40b0815108c629a40ef8019045a12c4588851115f9118e26c809b149e15b40b18aad02ae28b40a881fd09a6183c55e8177093e2c44361864109d62bf430b846309761454740460f8136136458884d90136293c2b6820f112e50fc56545e18f9a038a2b6c4d90136293c35884c324122b2a288c641157913be36681290465130e26c809b098508462da8e7e8137026c10844bb818e033401643ef8a2a513a04dc065112a0fbc04d844b946a18e457b409b8d32227c36a8ad5091250fc51a86310c6e026c221c4d709aa29bc56081fb26de496a04dc09b16050fbe44a844307de2bda221c895113e110c56a952b11362c5a221c065112a176c44f84430c62112c34c8ad513ae10ec53781ef10061af40b98ac1093e13aa225c8310896155c34c84d109ae135409683fd0be639dc4c286d51295115e93985f288970fbc44f84430c622bac56a86b31a56482c9c280c702920cb421d94cf0059110e581863315ed0fbe50683ee87b320e42f941478a16047204fc09703da051c022802c81371b3453e85cf0d6207f404f930f2376180410a8841089e115c27a8ae50cd6026c094409f8d9a173c0a88161045a027c094802d0a2212ea116c6cd0b9e1ac40fe822d23a22ba4094845f26550b3eacb853d09de0972092c0ef02490196167889500c9074626884d70d2a17b2032c2cf0422019426c8afd03a20f642258a6903f61b0c2218a2d09b22864212863a88871364506856d0885112e209930c87b3136431f41d189b218fc26c81d114d21b0c0fd83d9145a283422184350cae444a1ecc4d903a229a42258af307b204ec2b7caad0adb00e450c444ba52213640e88a690d8607f409683d915e6058c556958b157a15b450c81fb0d86100447e80e109aa135c4a588e503aa25d426c84d1089603f4082856f15c515b626c812d03a229a436183d915e6058c556958b157a07f4322844b8c9210c4792846287b31b0c0fd84d709aa1a7c9e4844a83a3136436683d9025a225c56589d7095a0bcc516866b15e605cc225931b03a1112e26884d70bc10f6626c863f0d9a13442698643095a141404b866b0596) (ReplayFast.packedGroup 6 0x34442498cf703f61d3c24082b307c909de13b87030dee21248c446198876112c00d930d0c31135e3678d2b0d6604949b184d715d11da677a8765a5da53a23a5c63b087655321e0c63b0e760f043a147478cea38321e0c44b0e8e0f04225874b199a34dc6148c5f1aa21d669e58d768e971d2c3abc8951a751d2e2d2889518c630b466880b701ce18fa1e0c43b141a1224a5d945708b20db41e0874b199a34dc6798c971a8620e4819474b912a318c6688d3b0ff6326a3a3c43b089612b400d873f1c824c3422880d926621d14812861919e6105c68646198e7e18623a2c745017202dc5fc4745991202d460d47438ada349239dc73b1a9e22546a9473baa6a112a393c15503dd1c8e3c8879319111c860a980cb0a091c7e2978810864f221492240658d5a0c9a004c065001108de03282368e3b0194459471b80ca268a389c065115d1c4603288a48e1b0aec14e4707891e0efa37fc89d2ae11be605b81168deb1e9c58346ef90ae23f22bbc36d0aed1b8e33094a68407121c10146d786e2147202bc0571099149e617889311fa149c69c46bb8d3e20e4ac143b58b5a0dac24387a705720ed4a0b881a8d0f1f341a3467385660d3c16c46698b8e1c7a325c34f056629e2322c83f10860972320c1392a3918fe8df87488c7713640ba462d8cb21eca30fc4e10855187619185d3043d035e1fa80d725364d7208bc0e7022e234446991cb12ee50dc77a450d8a1a4b022d5cd27112634a22c8c4ed0cb601a2127c6a715bd05d612781750b55006624780188aab0da43e3453783b6537a156c55511d5093e0ba856c82f70de49a3417582ea35440bd81750896038c1278175199a0ab45f1844b0c1a325c159834f09121cfc679930d287e104c6868087048e0de413282a715262432156c44b01c6112c5f18c29007233cc3538adf11e624c447488f5123a244c4778937026e120c15a8c97090e0db41d784cd1a1a104c0438353097209941bc9347055a18c41d6884b0ece565215ac483049b02d41a782b30fb505d60ba817b8462093a0bac24f0b2215e430e8487089614dc256836d0c1a131c1d78413112a019434c8b0119a230b467b8d1103f2120c9758137010e0d4c24e826506f223bc47a88f320ba55a44a18937122624c40bd8175049a0ad415b83e9055a0eb445987430de9187622585370c3a1224a1f8e4f112a334464d8cf71a22021c12382651f7e3614868461d889614dc30cc89519a230b464d8cf7069e120c30bcdb90c1f02d415987de8a6f12b430c860f086e12b498685368a631edc29845378a6e16942d088950db233446168c9b1a760acc2418db9016a021c367854d190e23cc0a2878b11d2037473f82331a8e05cc09c81ce8c1f10dc98684ad0c1e185c30cc57b0af1185e44a8c9b107636e2307c895185917c676193468af70db428e424f849e15ec2d5cd250b13225c6a8457b849e15b22bac353196915b644a889f1a51093e2258575049e3544071836b0ada0fe4614456d98be1b0c2538be3007233cc09b951d24563912127c44b199a354462f84a3007233cc4498c2f1a9e093c64b848706da15b2127c065185e240449388d711fa246446c88930946039c01c8cf308fa07ec57d834f0566561c6dc8a79063e0df46148d370f7a1eec90580a3022e0b4c12785ab130626822bac44b0aea15ec2bc859107f250bc1b586bd112a326c6168db911de472c92d922b1a2115d62ba8579912a15e22bac591089615ec2c4857506920db444a8cd119361d3c07387fb010e240469d88d71ae6482a2bac44b0af6162444a85748b1316241b6857b0be22e3c5d68be517464f2c6dc45f18b120db42bd8349112a33446168c9b01ce021c8e645898b12164644a8be48b1315ec34c889519a230b43a788fd11b22b7ca228cf68af7225463145799136354a2bbc7a724b115d65f28cd1089615d435e926b1a7616942b7457589123344225874f1202249c07383af193618b4688456f81ce128c0438353101115b647f893b17c60ebc6868e4508320de42b4c26507cd14de1a9835d18dd14b6a5a827500fa4e0a014c5b3255600a21dfc6ad281a46ec02684b1077e025c8f1404f8386013a033d38b23b652a40aa8677018a0a54033845902560642294c0bf20610c1647e88ff115624ec182444b970a225c4498b67170614a45a0848706da0ebca2b8b5d164614b459585371cde23bc8e592af089514de096813702722d545bc803d886e00f2294c8931706225c5b3853716561a9c2948b33094e1b0c2b48b4d06d616b4255945716aa2c8c09b8adf2a3a23bc0b98177239627fc5ae80e108620ebc06e845108a6102c86b83428a5314a4364806128421cfc5b88b79284a2d522b4c2b3094a14dc59581f90902224c5c1889716ce14a4361803f0b7e2de4a498b23119a04e4477951d239627fc4a1817302ee03841bb8b5d01ba10c4254840b109622443db86610f7d14de4498b830a5b511c294cb81112a2e12283d07924b50186355806089af031c14a444b80362cca12cc9df290d016e12c93f500b5110ea14881282a305449b843e188a60eba1ecc367086e259a101c36d075d00fe32c803e83a3211475140c38ee6206a032c06501861a6c371820311362c5c1f08a3503a210dc5598adf026e23cc1ec88e90daa12e451041d18dc6030c0e8861d0406226c58b83e1146a)))) (q (q (ReplayFast.packedGroup 6 0x1ea4289887d0ee2209416040e9913e0e3c691883900fe195c24786cb034a1a5c02f85a512f234041bc80e918d60da43e684170856032c0c788a1088510ae1b482b908fa357c17b878b048a059e8fe958281d3195c36589790b7a14243bb87c71bee14f43e487c528ea17ec9f680e9180501fe44f805f189e123c1c786cb29c606942d2897917a610ac94c86490d62238c8dd816700fe212c43085071a0117c61bc81372af9017e44f81a50b4a017c44a89790b5e1f9444f81a50b3a348c021895d09e61cf22d7c4390cae21da2cec5a517a608e631c87ac80bf22544bc889f00be08e432485cf29f60e3c97c8d1b11ee2f3460c8d0111ea23cc4bd89310b3a2f4c2d7884b0be116761bc847d0c92173c09b8419075a20c4444857109c218142de85090a7e0cf211cc23925f21b3444a838f183210ac5148d231a020de420b92008857348c41c873708562f4a1c7c89519c9057e09d86390e521b6a02fc89f12f2057c02f859d047316940d2c8951a35017e471805f12ba216411c838f08b2069202fc6490ee2210443c805f110516763a586cd0b3a225439bcd2319ca2f4c41c86390b7a14243299597109246c22cec8951a46339441c842b0e962f4a215c7710c7216f4284865323621cdc29e433b8856263447684b882bf16743f2848b0196057c10d8983130a144c19d936a930b1cf427b82c093071f2412e84f70e7925fe28486531bed25e644f8895113634ba4bacc19179a1d224b7c53d0096151237ac3690de925b640c88170ed6070a4b5c8cf043d036e1c28861095e10b430393d7079e387406d495f84ba144c2ca487792c21f944af887692c3210c3b8888292bf2174160487790fa2204421876b0581211e2848dbc8c4b211c43b407f8b9e189403f92d492bb010c160495b98a6226462a425584aa210c3ba8d9c92ab33c485d8bbe9293173c32494fa920b13ec067858091f71c0c37b885d109221e22cac54d0b72165247bcd1b19ca289460c47c78caa1f1a2fdc6570bf64e7a167c653059d23ae01a86490d9614242de87770f8e565c29e84f304b917c668d8ce51832340465d8a2506f2105c2f842cf8b721b2c2848777059e026a46ec0cf1a89180e08f8602919f08048d94241882a0902465d02d20de03f47e648c3a0d640a407e8fc8915f4a7c951487590ea0324016462fa3e218ba29fcaf10a7d08feacb88af0722230a0d2c1a5047d1f1e2de85090f8d23260d481a10059231e2848af8918b2ca431c8b7e8f5319dc9e147a18f521e84069487590ea00b2461cf4b114904362a8810c91832384a888542917f0d8c1a98cba917b001c76448578fa600c442b48b3893612946544873818a21ca457c99b008e150a452c76f0eea034a315c51310ba18aa450c7a5051218a42ea81c310921dac43c488f800e0bfa43bc4f92a6521d64b8936490e7032c094486b8cf2028242bc2bd05fd101e1c58406905f1754417484d8a1237da41dc59f289d181e0cd8606831f06640c745d3818a174a39ec1c305821dc439e45d7891e19dc2eb83812376032c0b648038a2a4e7a3ffc7e300591eb632985bd22591676366859d06760a1c3d6845b274225c23fcc895189d1fd628a862a831f063c01647ef912a2e723f6c8950fd3226c63447e3831e05240f747e186da51123dfd38b0f7d1f5e32a87d68fbb25c423647d7805a0cb4a6747c7a56e06646de47c190da150a3dfc155029652a4062802d0332195c5e547bd912a226c5c547b3912a226c5f541a583be0694094897105591eb615681288677167419d4781913e22545b6474b8ee606423a2c6570ee653bc0ca939f15b64b3403d8677005a025c1c04191a9da1164a77819501de06442b394c0803f007c009816c83c31d3c0738f0a8247011c0f04025804a048c9f54729a4a212e2391d04101fa41f237fc1bf102d1be695894868d03097440845fda41a30ba13dc54d104a09ea267c79f0e520304a1184ce87372464238849705660e6cac345d3819600b20a8c5d302a116ae21693c48aeb021c293c42503a50f061e083490c76515c1e083490aea149c34385aa8aeb18ec1e094b90782112c1b1874283b712cc15c848f0ee6001437481db052a1a048e840058316052400245278782112c1b1844b0aea0f021f2c4ad2975082e23d820a878318ec37f85270e360f042fe86ff0a4e1e04102863b089610ec8f980d90e8a1ec4818872307c9149e29383c10bfb17f431d4527878218ec331947d0dfe0f0431d94930b421e04225874b0a4e224c37c4527999e31842938d528df31a9c6688d3b18c61e4437c4781878218ec331944d185a224ca3e8c2a8dff16ac1e0947f0c7516ae37f85aa822f169c08b477f82b607ba2c4c6e90cfe05248db43c18efe16241e0477f913e0f023b9c48f1cc51db625d920a8e77031433b8191052a04aa1e0c63b07821d0c39d871b86d6515a389c4890ddf10eca6946178e261c6a1f2cd390f3232621e0c3c10e761d0c31d844b08760f9401c8ccd19e611f430b8c5f0dde325c159876d185236e447791cb185e35423b6c03919e61224a058d511a1a0de426d46ef890e1e9c1b691c7098e30a422d8d5105fa1bbc6174617807233cc23e801b261a325c30b8c288c3302d43ef43e58c76112c30c88950aee0f946688c6319361d943a743e599a215dc6168489297650fc9c08c631936) (q (ReplayFast.packedGroup 6 0x218492f807706da4c1431181bb033e05fc04684870992124c0c780850d3205cc15e88451062212c1a490930bfe1b6436a82df01ba380408c880905fe234c44a878b13e6560c62242dfa95a38d405187b7023623448e589ff044a22443f441bb8a86272c2fb40fb85762204430925f033e06ec2da80fb0e421b642ff41bb8a12220442e8861260a220c365805f06da01dc36886b50de6001c17582df05d21ce49f793ed01a6150c2a98789119e3a24a56832d26c206ec3d946f3a1261bcc14792388de7437c14090f28c87012ca5f46238b6a1e8473f44f7a1b613dc14d8281231913de8d1828522fd0aee365819f00be10c421b843b24be142415d945f07aa4e6431184e485771b2c02f85092b2e10ec21b819f11f60aec04d85b5059a1e84394854500de22ba15dc05f0862497c284843b098210dc0cf836d00ee121c215943526c20cf434582bb05be49e4379442b8a12150c9f684e48723226caa340519f5e3e0401884fd27da014417f419f80be12b424384c900be1b34256866b0c860e442e7819f15e24e64025860510d24b3a0cfc6cd0cd6067c2e7850903be4b3c27a87c0872301dc02f84310d321b34256866b033e05cc32180dd086e104c4eb81ff06da0d2424384f7010a4e6402585092b2e0e447a588a50a7a168408c88d311aa236447487b303a618e42158adf1136309227bc05f086e10c436684ad0cd6067c321848709ed188e77188c10c4621e227bc6cd03fe14240ef959707223d2c45288fb0a8613dc069473d88fa302a39bcc691a2e335c3a7826516091c868979111051e43ba382d2c71f6e3f140e48fcc8de71c1406a80710de51c16a1a89ab03561bcea27862b10ae167a378c68b057519568888fcb051a43ba2ffd137051e43c2202c4ab0572121c3798705080a1eaa2fdc2011211146628c85fe8baf4b7c4d3407780be01dc2e4c36d0b5f1b2c32987770b7a142440c881b2b2e1f240e1445fa43652d4a3a8275298e49ea226c895187d110e35e87d10e9d110698286f08773225466542ef912a2f22165c895176501de8e3807700be10dc266805f00ee10dc986844d07b2121c3df938b287e132422c845b1e8e194c27e82cb1eca2f6c19e84c30cee482417482ef2a62117c3c442cb80be121c03b84370992116429f812d07b250fc3df87b30ca6497c1a4844d0d324c340fe820505e6168416580a305d254c42208831010a2bc408d833d11a2234c46b85c92396261c4d984430bde0ee436d42cba4be017c1028487043219dc19e8af1059618e4465453f9ffe084a22fc8651d11110e36a863911362a9492d8c5a88831ecc1658639010e0bde1c18fee8597021c44d8aa5264e332203bd1c700ed08fe24382f680ef07f402f84870d9601dca2b83af09961334a17845b0ca6142411f82ed01960b2c2e786b12652517c17c939911810b2e02f807728ae50bc2668487075e08fc36584cb08b6142417680cb0bae0b2a179c5090ca647c439e42ed8e0a0bf419a87aa85974a1c28486530f664b3c19e886d2732230416586391fed0b2e22183531d5d01de02f848706920d9c03b85a10ca61424a1f925f05da037411f874b08761c843f694bb0d7a124c404808511821d8211fc5090ca61b2c11f8f65289e517c2eb423f8a12194c36581fd090e12b4077866b05e60b2c439819f047e1412176c05f0ca60ab4176843b0e421eb2176c05f0d9652241b38653090e50fc92f850903fa0bb422f84c10882173c358929d0caa4b3a220c6cb2b2e175ca2783d52542084c8dd82e926d64aa4424888307ff14e43b042ed8d96522428486532b2e0d9c0fe848707fe173c35880432532482439b839105d90ffe28486530d9607f42eb8441289e56cc96782e107fe11b47a5868d0fa638d2176ce350d1a0bb2220c6cb0a12194cacb81fd0882086c00f93ff245a3d2ca27862b0fa6167a220c5090ca61b2c33b936b2b6617ec967407780be0d9c243853f01960314170943f059616bc94f865300ee145436581fd090e513ca2f82bb0bae130422045af8ca607f429f82e100be031406582cb0f0a16bc3d6c7e30fad16be02f853f018a032c165836703fa16bc39e478580be0d9c243943f098210ec15d86530e7b1b2c28487290b3256cc39bc7850fa514fe02f8367090e1cdc10c85050cee19e4358873d261a05b432b92cf10ba14247d7807f0a7e4fb442b473d80be0d9c21d816d024603bc16580550ca63e0239bc05f090e08642828fe3055a1ac49a58123008e145432b843b0ffd1cd694f80770fe91ca633b8509067a4b3c9a588611ec90bde15c836723e60bdc38289b68e072184381416d9dae45ec0b6470585fa1cd417b470390fa220439588490e061c147288d7c8cab359c2a984c28bf7215c9548f590fa516be2e785d6835309c40d4899c85771a24416846c814300b42e980a0855b0aec156459d8baa20b47a580d288d316a42d28cc08887226c664442b99de2264678405f80be1e0203fc6550679017e4bc82cf113e017c0d286970b4a25e403f85af085622544ba8c4f0b3a23bc69191cb006a1d3c65d442b83fa113444a94e3189e2f4c69186390db626b48e5874f24b632ec0eb8d0080ff227c02f897900fe225447b8c4f11de472c3a78cbb01d30da401b407f912a07f402f897900fe10ac47580e88857195c365886115f2066c219846905ba) (ReplayFast.packedGroup 6 0xdac37e803107f248ac255851d01b2132c266845308262254281902306ba31e463f812f29051c0e3cc8094825f0de409788ee8dfb1e043de804b09560dac28e922b009600d40b246d5912a2d6a1d5c4791af60de4123884b2b2a0eaa337c89516c519b62579280805f001c0174655806a348a317c89f0ff118ae44a8c1885cb10b41724543935a26bc8e588d924b6150a311cadf139a31e2310c9ad135e472c46c925b15be337a2ffc4ab2b3917de24e82652475173644a8b308097012c2e685d7912a14ae44d8cd6812b02e41ae8bdf1e3221fa025c895009617342ce404b8062225402586d10b9a02543de85d70fd21b3429585e28be30acc3cc838c8bc7117465045d78ff6226c650452b8a560eca2e6c0fb0095165e31885968b932ffc3fd8b308b3b226c6a0403da5d623347378ceb1a6a04b401e42db89021e644e680bf11de23d49238943123a0b6a0c1c8cd1cde060c62e43cf8ca6165a17ec4832a3a1d2409680a3079e554c17e433383f20ccca7240fb8ca6165c93485090ca616f46fb817f01f50fb620f83ec8b2f2184218870a8b1b16f4815457381722fb22b3c4830e79154e90d883a866b29d419a4545954a273463e45439826273463f40958b4a0252295c0dd2911140e6ba8b31017e2d1a050c971014114060a9856685ff192417f44ef88f617c21e1c3c31179137e21a872680db1d44036445589521152261c88513c10b4625082d088d325e4929445d8faa54d2215c03107810f7603789aa861b12bc18643b7882a4772168c17d05a10e3623f8c8685cb122c17242998d361b6a025c50905321684305865312f21f543bb8df705fe14f402587150db244a48a8913725b614021c1c1372a390cd6365862e85ff173c36585090b7a1ddc96795970a7a13cc261825d23690bde44a8d2285eb2254680429985321e02179cadf12a90bb644a8cba825304a433542df912a2f4a15ec83908320de409d866e8577173411b42ab8d2e234c46b8977136615cc33686da8533227c0188299112a09f214cc89f12f20a6444a8cbb1a3602e415588d31232192a155c11b010a25fa14cc031112a3212146c791194109f69f48cba8377474422d886b15d106ae0848fc481f7177ca1e402f857200ba02fd21b01f6513a018c0310b92017a0b2d4b302ca22540cfcb2916722dfc5ad87eb16c5059644a88c480af52d402b416194523e9a018c0310f79012e02584fc80af215417a805681fb20ac3ee40fba43609f206ac887257902565c585a316ed01fe2218165068901de4748814809f063c03f402f84e2013c017846c809f0e34139804e80b30d4c0f0405790aa49b427740538d960582018c05f285e194c02980310b5d014e02f803100a61332028c0511105014e02b805f087610dc2438031075e01dc36580530996116c28485b5012a0bb402c80d528be0f54aab81aa812b38048bd946280b31b2c02f8077086e10ec02b84870062132c28495970b6a116c1d7925f05da03544d5842b114a4a3419a82f880af017c21d8437090e00c41d786cb00ae142404d82cd2b2e4aa4aa184cb22f63d9422d825f0c561e8417c405780be10ec0188077090e014c265845d05e645ec94789a91bd5014e02f848700620252028c53d0c861512018c19f00be0db430580fb037601442e792cf10c221943ba84c324be0af4284833d006214e4295860502421d8417582e900a61e2426f858d03561ecc4618059010e140c7e38fd11f2625a490983008063017c03b836d01f6067c0dd80510b9e4b3c4328ea3067a14243ba84c30aa6218492f80430d96121c7d78597006245ec9478f6510ae238426f853301fa0a32028c19f01f606ec365805f0a121dbcacb82bb00a216d416687a105be015c43282990b6a03f214cc29905d20a3680982ab051a462c085904085574684085904a85333f941c1919281fb1b6432a4057859a4b3c39a86771065014607d87750d961424acb876f01a6154c4438767033e017c1b6834900ee121c36886b50722014404285390a663ebc2cb803101ba45ec947806f150e215c0478691048a28a402b88650c4203f415782ab05321bf417b888922710bde8d890cf0b520f7468242998db244ca07ec90d122a472c45d81190b521694234874f18a5015e02f8051033e03ec3ba86cb0a12565c3b780d30aa614e42cb917b00de023c514836d1f5e121c03b928f10ae1cbc0188a8701ba1edc2998085057a221c0dd834910fa0edc23680570926256c35e88090b52225439b405180be0db41c880fb0eea1b2c28495970ede034c2a982bd03760aec243860b00a214ac17f886505320bac17487890b1a0bdc07e85431f3e402c80690111fde175c18045439f8e178c7ea40fd851a150c07e85e30e4503f682180fd20fd150e83d80fd207d0bde842900105ee178c84480fd20990bde82480fd21050a662a1829905ee16741408fed0bc63fd22cecfe70bc63f7a14cc299051a45548a785e32299150e8b0854307060a0c8004543a30e46042f1917c85ff017c1b6887d0ec24fbc0fa87050f650b7e299806f253e160215dc45f1ca2218425485b30e0506ee02f8487086210dc260886d0eea1dbc967868b0b3903ee365819f05762204441886110ba497c28480fb108a0a84a2f88870aa606ec0bf808d278e142436580fb0576220c440885d0542154c443945f00be))) (q (ReplayFast.packedGroup 6 0x1a5cab7825707b218443f6807f0f79095e3f681790c6e1a5c12b86118b4a1ef22ffc895186515ee44d8c3284af0d1425382568abb01dc6bb43ab86f215a20c1d43f0862485204ac34b26a500ee1a589b480431a5c0258021007602541d594f30305100e0be885123c90f2e159837908f2091c2b4834b24ae24e21d5c04b09121cfca1f83c1033e0eaa1e2c99523c90eae44a83ab0b4a2d6c5a3861116fd0eae31b86b90d2e1b6c4d789b3130e235c1d583c507862f7c5ad43c599e21d445bf43ab98f21d2c5a34343848e0aae13290d0833f122425686b12aa23834540822a812b008401d80950096536c34b818387821e0431b85450b4a1b6c4d988d717bd05964288730812b012c1e086370912536c0b285ad086e025444a8183033e169432a866f05561ddc3b38179093e23f45bf89f322ea371c542415d883e057204ac5ad0912237c1d78349112a02542d28b39168e2dfc1558b5303f612043cc85cb11fa0acc6b189190aba0b620b2c04b07821224a6d88950686060c0cf85a5167219bc0b28b5b0eee05e424f84191ba6196c47e88ff125e24ec1d5419f8c6e1a5c36d8095033e104ca6941838c6e1a5c61d8b47030631fa1a1c48908620ebca698349012a16945ad8b53168e0aac23c824705661e6492b88fc812b18dc34b86db135a26cc8e588d7012a2f7c155cb39252a2d4a04acc3b168e31cc073822280770084025809529e600ea128c425214d025602583c10d7218dc44a850306860aac12880948687140c2188343055716b41e287490b9a2ffc3cc85a505550f1634b88f511b224744d786db0b4a2d1c5a984810f32535a1a1c503068602562e68bff181a1e642d2809486871a5c31188d9135e1b6c2d28b4716b61ddc3cc9247284a20c4a948b7e80771a5c2a2862b0ada273431b88d9135e00ec36d40778b4a54ba010c0210d2e012c03b94f30ada18dc44a8343079633943c085a50db626c4474800b07890f2e31b86970f02169436d89af1362261c47483c305ee00641e2c6211a010f0e41c958e86872254025802100ee15b431b94f30c5625d43c088d90b4a26bc14c42fd891607fc258842d070a51ec70e83cd1e963d1c1e18135078901de34b860d040612b41e0857b0d7218dc44a82510b9a304c2d280770c41094631b82510b4a19bc5ad82f382fa0bf2128c6370d721a5c36d87d9135e120c4fd8b5a83cb05f4201418382f2127c2d283448043012ca6d86970da222540c181750c6e008431781e50926128c65d82b906d21f345b6870d068507960bc86370d2e0d1401dc5a50f01008631b848f0096536c34b836d04060084a698413033e1b6c2d0803a833f18dc4d888e904a226c447489ad239605e492d81d3010e2d8a010c04b04060db431b94db0d2e0bcc2d085a50cde2ce43bb817d1ba6004440c881b11fe1f243d288b70582008421b883f1c7621ec0f28b7e80432ce45ad819f2b161ac432d82a10ba20082179c2030c6e1b6c4d689b1239623a43c182519892188432a4183912a536c34b876f0c6e060c1b487cd0bfe18ac31781790796079e2d08dee8307536c44a876f0c6e1a5c0c1862b0c5e32ec0bc84a30f3654741a28ce5027216843bb82f7108a196c0f382511105060e31b889529b61a5c1018183035e1b6c2d282f30ca90bf620c8a2685e7169410181790f0623f446c89f3166216841b684870d2e120c179857b086e116422d849305f90bce179865b03cd0f2e1a287d9093e33940d48d0084af1b6c1a28257093e304a0c1c203090e26b44d791cb11b21e0c5fa83cb0af610dc22c81828f07496c7f487c28edf536c6948c2d18c6080c688849f02ee547409b81390eee33dc6a384370ecf2114a94470d81ba169468786da8ad312742b443cb97ea2b7c62243c58e1a356a129c449075100662588018801712c421683851e8e122c0ff8f4b026a4f5c0ce81a302e648fc04381cf025a51ec1e58845078a094c00589568ea3169434b8bdf0e97057c64a473d82f2074a293c0870c42149c0ea842519bd149e04386211892337c0bc85268ad3107c2b4462182fa1cda2d5c4ad0af511ae132924a83ab07540e9812d02e6139a172c6372a7d095e4d788d915be188462241d79a2e374c63441a983ae11ac172404b913e04bc02581a48343218425781fd091a10b418683850fca16ac0d48fad01a6068413f8d6b04ae00b41e682bf07851cde043841f03a5012e025812f0b2f22542ce404b8096165c2d0836b0075165e09785970e4322545ec459780960dac255812f112a48642d68ceb06d61a64610859718aa1c840188d070f06323a2cbd2eb11de472c35e925b0fb2165c68342ab85562f7a397c41f1a011ca644a8b288e4f0dacac2412f809608c4097472188620ebc2288f72825f1c8409787ee8e47010c1504721825e1ecc09788950e0604bc44a8b2900622ea405c85a50d7a012c1b5922b17920d7424f887101ba1f342de93d88e07227c5e946fd86ba21fa097c12f0c5e04bc3f6804b025e00c42d682390caa169444a87031889195644a8b388473225461d412f8da204bc234812f0dfa012c44a889f0b4a08e432a4715913e18aa2a2c895113e3212097c12f0dfa169401885e30e2a2f7c35e88d111a6472c46c925b1136151238ac0310bc61694430843117be234c4f9865310fa20c454245e38da222542f1412f8096) (q (ReplayFast.packedGroup 6 0x16e42a686cf03fe0a7a17ec54d001616e431b86cf03fe16ac24180870eee0a7c7598d230c8a1fdc17e872e898f1cfc2a2400b8c6e1ae434d8979086e12b424284c70692002c2f182b329d20e3447988d90f1626244d786db0b4216a44448e7f1d2a3532005c6370d721a6c368848308ba002c47388e911b226c43a490bb0db6028c6a685a124b9002e310800b1a2d1f1642282fc8f8318dc3198be08f7f225465347ad80421eae44a8bbe8617122c18547a18f921534261825d023a13e4a3947918c6654ba121cae71e1e090a3c4c2b307191d5642d88a8861710e432f88450e4a5004441887d07121d52183c4390cbe2114392940110fa220c1c4876b10c50a7e3bb865b108a1abc2768e7f10f214f43ce87a3053d0c160fd8177060a08841858307293100ae24c802a8b0f0de424e95870b0d14ee353853a8f0b0de424e956a8e833bf416a4711830e4ae46ee458586f209946e9818725710e7623e89f307390ef60c0871086371524270858485530374547429b89620ef2134c26906361d041544143923a050a147c45102550a063c2828f05360a048ca428fa2e60a3c8a94785a34a459c14291848edf427484581c11f6d1d6e1238c368eaf30dc1238c408ea31d6c06944038d7e100a3a5c43326611cde47e83972b0d0e2e1c5814d28d50f1635f82d110a205f41e2470d894e061c428929718c918b666a82651a2909e6350838521520f34096883104f1160e20b91f88aa35104503407f99aa01fc68a439b8b02160c27d85510059081e46c839b040d184649492b48b4f108c8f381d4876f05dc1db45a3929a51722cfc37912562514446893b268d16762589330802b27a42cf86570d96005441d41d788ea075a2bdc26704d2185a2aec38515910ade1188c66846f212c0b991748267120c1bc8133106a0e9441b88ab07ce0adc11b4543aa5a33ea094c6cd025113fe2d783c089bb4bb477a44c58d925082239c2b305b510163e6896c87930d8c72d4367883610845da43598ee21e9440d435581ba103a16bc83906a9045e12e896c81f703ec95f811684c321fc210891904c10af61bc849083af5464210933681f734c40eb942f1a62045c0eb836d17aa2ebc07d84ad164a00e45dd860d040613345c88bc7082635dc24e837904ca0d4c4778921126e4d1c1f3817304562fa406e888d063903ee5d78d31022e075c1b68b9903f6128c592803901ce2eec23e8be9185e23f447f893b24562f1c1bc88ab01f62f1c5cc84a317c6391442891c906260fc20ebcd31022e075c15e85ad17750af608b8d3103ae2f541188ba50f3211e41b58b99164a02e49158bc7048e0d7416b89171236472c4988dd317c600d45ee8417107255820ebc2bd03ae2e645d28baf056634c45ea879906b22e440fc82db094a2fa21accba508f20e4c1598489292a56145e39469164a0d2472783790172091c73293fa83af2e945d781d717a90af65dd80391649075e5f48b25033f30bc906864a80ff125c20a8379098a01fa08bd255057a067c08b87b103ae2e9c3cc8b2701720d64818942b09124dfc02686c709ba18b430941d78f22224c1ac86ad09120b9c5ce9431287e2f940d781d717910d6606c903106b202e405b8b8c86b32c6c05f8b1c822f045c15ecbd711262f6208bcd61022e2c9c2438b93016e0af45cd84ad147e037426583490c7e16848ec42bd822e2c9c5c98d7711de472c2438beb185e03845d880dd09560d9c15c8405075e0f2208bc6a30f22224c15e941105ce028ca17811717390af615e942f173a2ecc5948b95147e0d642d380b701ba18fa15ec7910d4650bc08b8b29016e2e5208bcbb316520d6408b41d7830e430a0cfc19f17a622745f5419f9126225c5e84165924a24ec1f6403d82f2075c56f40218042225401e859c8123129c0b2403d8d32008444a889f1a36012c69d8637007a0244306873f292a1c9c6478ceb1a0e067c66184810566127415e8d3481232ddc24486370d7231540bc809119d616b421b8cc30886128c3a785a111fe1ddc45b87671a6a45d42bf884b09fe21ec418864516321b9c40c8599025a086c1b68eaa81232ddc2398d07075e0dac2ba8cc301222392239cb7724b623fc474873684af4c2c39b403d913e00f401082570e7e069212bc2570042149c31b889519d64bac09b88f311d212e45bb403d804214ac23982570096536c01081a5090a16b431188950f0623f446c8c21007a0db46478db916ed11ce01084730a57225462a447384ae00842398527912a3082239c1790c6e22542bd8cea84af012c3ab8021913e00820eac42308e212fa03fc473092e2032010c07f004225e203fc07f0042012c12b85790d7218dc98684130d2e18443de86db010e26c447481d484af226c01085ff009615e431b86b90d2e15743de407f804201fa0ebc13720bd01fe02594db0af218dc03f86110d2e1b6c4d988d70f7a2f7c2f1407f8c221b44234807f0fda012c2bc81790c6e536c34b86db068a26c425184a711d214ac1b383d90f7a48ac293407f8fda012c2bc81790c6e536c03f82570a86168c2ff889503ae3cdc65045438d2e1b6c1a284a70a85095e3f686d108d2095c311c485287d095e0bc863704ae168c2ff81790c6e225467e857b826e10946b842578d2e1b6c1a289af094e2364311857a80ff1fb4025857902f218dc368846929b6) (ReplayFast.packedGroup 6 0x36e197839300b216b415180db0b9e04c415f842d05cb1ddc3b342bf8ada05e40d7865b2181036e44f839300b20cbc15180db0b5a0afc0bc86990d7a1c542a282f70272207447788f3131e23a44c482e523c90afe1c980590b5a15b206dc5ad0a8a227c2d687150fca1a6435e82f7103a23bc46c91cb135e258c36d85a105ea10b4186825910c2047406d887b08a61dc406986fe854704c4197839300b216b43174271891a07f46808d23085a068412c84af079a34a415f817905461de4138884b12690cbe1c9805912f21214a50426d88fe09b48cb42118a9a084204dc2cd065e026a230c6cb0a9a25aa1c7c38f05310f361c2866d000f001c1e642df912a1c0a12cc30d108620fc13f8461023a06fc2a7423b9f5a09fa024c0492295082623f869b041104c61c9823100b30f6c235800b05be121402c943f0f661fbc17781311202249ca22836d112a2ca42698ba882bb1bec37b88628263374c3a78b1e80b30b7c242943f00160b7c010846b07b616a43f0860b035e10dc24286250b721324927845900b2211435793e318ae096202cc15d0cde225407384a30f86240449388fd03f600842ab86b918fe342c15984810f121a642e587310aa604c404380591156251c053882104761df42a5415d82f20572312c0210b52182c0d784370c4205f42dc8621249e0572310c895189117c6096951c8b531fb425187c311fe23a431b86b90f7a15bc31085a91ab117264148fbc85bf227c16f897907b611ac005889f0c5e1724251817900421ae442285f12a3a04b466245f194fa18aa2e4c62f0b92128c17b87c311fa236446687148b9318bc251802126d204b417b86990aa71f0c47f88e911fa261c39882e590960b94a6e8413106214ae3bb887a87b70f04097c6250a561eb4005846b0be200c43e0812f07b60f8e44a8b4687b700c435e8ef511fa236444a85030e921722097c5f10062155c09784350cae25843f280d909461af40fd82b30ff6173405f89cd08fe23bc8e58227044a03740b984010cde250c1ed83e304ba154c81e45f18aae04bc01885ab112a2fd459c8c3b069e17c23e0c0310aae16ac09747ad8a5611ac3d680310f7a1fec2f147ad80161fb22cac597270217fa295c5950a56189423587ad00620b3c2d587bf912a1da661086bd16ee1da464747ad8b2e00c435e93810f7a3bd42f188fd11b253a42ffc89b0bfd16562ca852a8ed71f943c3825d0ee21e8c40d46eb84ba1e1a2cac46b0b2a1daa289c54d0b721b2c2894595859e012a289c5950d0a144c08e86ea85270a4c4084789869e4ad23b5c0310096128c35e87bd1dea039c2f1890105660d3c493831f0f6e026a295c00b0a55034e3b588051016153c069452b8a560b3c3f64787902e20643b5811c8f0704748dc46258ada1894235800b0ebe18bc01887810ff615123afc89f034918962b682cf12f1173e2a686cb0fca173c32486af0086189408e80d304ba26ea36bc2b30696525a368c11d102106b659f81ac88d711ac3df46818b7a50f21a2c187068911ae23582ed0d0251642eb46818d021a4644a8c728d0322542eb869116a636e447c89fd2a561a044188a8519851a0624186992a561ddc2e18831108620fc445878b0d011a462d585d9912a301a2d5c485074111ae3df82cb05da002c22688950b563344242943f16a618dc35e878311fe23a423545ab8bae0b3c010450d89da1e7caa9937488d71884657438f932653a2005c00b071e1cfc3df438f80160bb644f82ec8017002c286846b113e0e3c2ec85aa871f006c1c745d9890e334a286c00b0a1a1b522d5cce311323392286c46b0a1a227c005838f095a10eca2b8e41028e09f41a4845108de0acca7480b50d364cc447a852d0d9e24748e882d301ba091456880850ec1143623583e50016131e44f838e88d711ac005845d8da21ef422e8ff287f71b3c2448959024a5222117c3fb095a07fc117938288d7227c005838f0036227c005838f095a1b3c23584310cd614b43d685b9246e1ddc2729435059e3b52235c00b0f5a16e491b838d08ab1ddc379438d8d9e29d43af859480f301e4a75427d912a30320a3c89518f101de3c384548017002c2358979113e002c1c6869b040a22545b6827d0062122c21594f3060e348c3198147034a01dc4ba41478872051a13ec38d16da10e4642827d0f121e640d28147828e54021c6c38d08d712b4a5b438d8c5610e49c080670f0206942a2824385660d3c1bf814f9062090a005c73f113e0b7c44f800b0f0225e431580210b7215343678ed10d6607fc1c687c9029e11ac08e88850d2217640ef850d097511ae935836f24b1053e2dc86cf1da21acc246821b0dd6498c0a7880103be4b0428d8d78871b3b4409280e48663100c5be42fd882611aa14fc6b3270a0cc410c400b913e002c010872900421ecc44a802117b22f4c25685ab0a3a2ea41a485f082eb0d3c3c4400b912a002a0a3c7770b7220fc322933d028e2042005c00b0e7e2db2005c6d100162f4c3d984ad090a10dc24185ab0a3a2ea41a482b329d202d41c688f50f1624741698245053e0b3c0ba429fa9d223bc49084830f6616e414f87c117c2172c13c8bc927b617da005c6d1001610ac0ba82cf12f212b436b400b8a9a1a6c00582fd098e0acca74834f071a23cc4c4829f0f8e1cfc17b47c782721cbe44494dc853f))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffa057c8952b0e2ffa052c0a50bb202942bb80af077213ac38840af814a113421d8043112a197c63994e911de472c6e984d1195d029602180a5015e1c0c5e188fd0aee27cc44a8bff184e1aec1a786110eee170c29840af8aee2254057828d0c3a3172057c61d192902960528703015e080c2c286e8815f010c0528703178623f425181fb112a2ffc34c834f056608d41ce40a58aee225423d869b03f2010c12e8c3b1786128c47e88ff11b227cc49d820b275e028c05780a5100a31fc0c3813304f74ed4445425d82ea08d63c582f6826b10cc09a88808087010c3fa8729004208d43ff41a7834e10c41c6899c846b1ca43c0802107f61734179866f040610c42dc83930eee48dc1c686f280871f5c3c094b30caa128c02187e90e52008428786b30b7208d434c87d90fd604ec33787830aa612a42188173078235f44ce88610a260ce419a423580861fa439480210d6607f411a83c10d96130c3fc423580861fa439487d70caa128c0bc87c311fe23a42878021084a074c029c0850b21010e3eb8655094652cc0298043046a0f04215865704f6472c112822702e6037434042358f021f5c029843b07260a8431886d90c661f642fc87770b7a359c982825d10320db402d84f71c1208d2150c7d70caa20243eb805300861e0434c85cd0caa128ca59820305421b6c13d91cb044a089c0b980dd0bf254ac19088310e221f62190c65f0f0212a421d8d7d0b4211ec6b3825d064616649aa8321025a4ebc47c89fd0a06219428c45038b421e0421d88832aa62042190c1f10a36180213dc6990b9a23bc13d42a18b9a1a644d788d904f71f7410540538d32173432a84a329661e04394879b0a1e4bac09b83c12b1623bc33791cb09522184218943f0bea0892021c5cd0fae195425194b30f0210ec3c886d9101a0f0451486570d9619bc02187d92a32140c4778173239624dc11380dd00a621f43d486290d1609ea029c84b02f5010e32b80530086221c1508320901b1734406861d0fb120363c087d70caa2014404c5850cdd201632f843b0406134617b879d038a2fcc26847918f221ffe16783c08ff3174428947918f0210ec2a685b90d3217341c987910fb2164492e85770bf21ddc17b808b2586071413a84f68a1f008431c850f0d5e1f623fac781095a1f5c21d8e4108a21d2c2968ebd0cdd1e0e2128b6e8a1f18c431c86370fb20f042e18ea309da143c41e878305411fa63eb8781072652ec21d8a0d095219bc13b8ebc8fbb225415f47d9912a2dfa3ebc89516a51f4e31b92eb026e1f4647988e909711f26319838e8c231d3c07384a30c210cce15983328f231ae43c8951884af0de40be82568ad3222437e425784ae15a23e3c36923f51f062388421173d1b462dc86d082f7105c0bd47ad88e253223d0d2c3282a08523c4c89b1ab11df644a8cdf12c631123b8c89518fd0ec623c8247084a0ec23b3c18f298600b23b2d503275d1d361238aff21b511ce1bc82b3048e105ca9e43cd83f211ca1a2c49f068900f6212803c84a305ac5ca8c27079a04ec12842f38c6e0bca39bc34b0e6d15ce2b990d48e6f091c159849d06f2105ca5188892a791c4631989ec8b0b105c2c24703912a2fd237fc4a303f2089439b951c8dd3225460946d7912a311234ac2ef0fde1eac20b82bd0b0a2eca336c8951751161625185848cbb0d2c13291488c5722541e64625912a2e5230ec63305af172c16b46078cea08621e6c3cd17fd17b64598cbb093a34021a0c379082e17b200ac0150681024e1bc809281a71dc406945ed893e1c422e8c5b90f410e6e357839a8b9f12bca6845a9893a1b5a2c4c6a11d290e367af838c87871a7c1e1442d893210b2097c60b025d0a7e244829e8a7f11ac6524059872601621edc39307b500860db802082bf1a540af4201891e14fa012c201004915ce4ec941527ea05a22b6c32d23aa00b22aec35d21a5153e695920b018e1f5a2a5c2b309b514dea0a939103e914ae9c89413269d140e35e95092a3113ee21d931e89f316f486d44cf88f2091c267425384a60b4a26fc5091075134e2e884f9037e16e430e44cf882e5582216c4a7094632ea1c5c18d07150f361238c0c866f02140f9432f9ece4872186cf5f00150bde32e84ce857f140c5bb42958cd608ac33f80f301da047c9b8428f8dd205340f7409f82b613ec0b44093882e381200bc01702a6027c049418ba3ae064c21982bf0cea054c19b8214800b34ac002818b0a6e0a52002c4b30dd219ac0a480050cfe0a3a15fd1d703261622003c007145509fe1c28fb31f5a09fc71e8e4907990a8e118800a851b1d945e140d78eee1f3436582cf0b7a142406b8fea8477055424681fd070a12bc11d8d64836b10e40aa8505270237049bf855d036a199426f4271851a323a12cc8610c0d0236046832d08ce087c16680d883a315cc5f78c3483430d744de40db8342036c1c98059285e0b7a0d0c02101b60e4c02c86f5065d036e19780db00420e4c02c85ad05bd036e197839300b216b416f832f0726016406d86370c7206840e883c0834316b4098c89f05ed036e19780db113e0e4c02c81310b5a29f49b4812d0c5e068435e81fb05ee15b434c85cb0aa6129c24f82711a02264445b8d63085a09644c389b10a9214ac2f686db038a13843a641a18342227c35e85ad05ea127c0bb841f16dd) (q (ReplayFast.packedGroup 6 0x239447391cb12321ddc02b809b1d6620441a483c10a8a1e2c43f81010445097608d86650eee00f41c987cd0b7a015c408836929361d342a2424d9ba6054210dc7cd0b72086c2ea8786834b22546134151913e0bd2074c24d01d20b7c0a881a481d300f4074824d0a8a091c1c9865f00b606943c0810d0ebe169427c4251848e3efa126c03d07f2069644f81a501d200f20d2c03d02361e0438a854529d223cc47481a505be04dc0e882a10f01069608d87150f021514a7488f5123a02d401e8777049a069402b8349048e29aa126c2f7046b1e2c37e421b94921f3458385b90a9a20643c587a31e42003c161858e83a300d41e0411b807a0dac01b40578f9a31b2021cb77057e2d1c3cc84eb248d00f601e82ed0236015c01e82df00420744098813b008649ac38a404380ae10ac31b82350085074601e811b05be0744010411b913e046c01e805708561ae40218699238e06942d29229026220e431985cb0db626bc4c389f30bd61aec2af8d630cca3a1a08dc03d00ae10ac35c80430e2a1a6423e821b034a169451288ef11b2472c4d7874f0db618bc31886330262225445f8777144a23d44bd88d711de02dc0fc863f0236037404285bd29e237dc30d8d010a16486c27084f3284e0b042b88311107a22248c7421b80ae00f438a842b0c3a04c40e8c057034f1e9c1084057807a015c1764191882a1eb204ac6b90f91015e01e854500ae00f404a82df00421acc1598043069e1a640a881310c7204ec41c85b903221e2c35d8f1513ee028c4c4861f24c50646010854d0b7204ec31c80432776138419d4151804204363bb85c30b2213b432d81510a7a01d425d925d021a548204ac89f01290296a8088db0881025644a8094802f53bc0c88195002d02561598043069e11e401e8699012a346c2d280b90ff60ecc3cc8c4f01ba53c42f68a4b1a01025601e8057012a135c62740958d320acc021834f007a07ec216874f0c2223f43db839d0f163aea02bc03d0a8a00f438a82b300860d3c23c805681170aa4a7840578d361864a72404b812a23d201ec04b007a0084165843b0726015c244945706da50fc72786910b06029202bc04b007a0084165804300ae11342ec808b0856080c0528dd3082e23f415e88d9144a330a045c04b0bb200f406c808a814b2254657408b80961a44123804306ba00f401082cb0d320e4ca7280b511ea23cc46b891d12621ddca95866510624fd44e7903b20720a9436c811a809700f401080430726012c05284890036393c0d387210cda02e41239495203e14b4964808a834f02941f2804a814b012c00d803d0096008402180570e4218945128eb70499015e4eb80a50781012e01e80210726012c1b6842b0406515c34a404b807a00841c9804b00ae19b421d94bb141a12a413b8ebd0ee1015e01e80210086015c39087fb0fdd015e0258489008600f41c9843b297628342548e4f04ee015c1a1862080af07ec3fd889508f21cdc683404b807a010c0d3834f00ae0f040258043007a069c1a780570782036421d8a2902c2086c31081d1045f099420b903c84371fec3df41a7847204ce44a874f11fa2364a41876880af1a6423c82b300ae1c0c0e887df29c9015e14687fb0a4d00f60d380570d2200f4359848900860e4c057824702660a7c9c283e52416256416580c7010e08bc7df4133834e015c1c9803d09121acc057804304360b2c16781328437069c1238393007a122435980af08762834a0593852416435413b8149018e0cb49a241a7a38e00f202bc03d07f6015a045c24706863efc04382ee80af1ffc44a8043007a0e4c24486b3015e015c0458637034e097461d41a78086182c099c247010e3efc2ef85c3000502be96194150435022e3f7866d146607ec5e184a301ce11e41a782b3048e1a6447e89010c222464455839d124e00ec1bd837d0ef61e5c18c80a7016215ea02bc6b309120e4c21d8a0d270a482ca1f8e4f04ee052425d808b0ec100f609985d9007a09441e081330856010c4eb8625095a0e4c315842506a6021c0d380570dd20de424e8265054e0ad4057890e856b35b49c88ea0826700f412883c113ae10ac021813305e5095e25c86d929ed04ce4eb813311ea2474256824d026e23cc47488f511ae10941a980870972073436c817329560462126c47b049a19b2128c2b50bb200f405282b50c4a18dc02182510406095a128c03d014a0ad402188950c4a18dc1c9862b084a16e491b82510862095e12b86e884a30e4c8b1865b04a10ad62bb82b5007a029419042b5807a02940218577026623cc47488f5123a0ad43368137054318dc25c40a580860e4c21d801b1c821334228846f0692167429680a50c561ba420b852b21a902960528895072631cc657861d082e091c2b983b8814b22540528ebd18fd029630794e8807b010c052803d078210ac15085d90643010c179c13311ea23cc48e8931112a2ecc6398137016a15a41d842a187260a8431287030c561af42b785a10db248dc32990dc854304cc47788f511e6472c46b88e90e9e1fbc09b808706a612e436c811b016a08e2099c69b29ca4bac336403d826611342ec88950d362ecc31b803c8267010c09986250e0618dc12ec17917864ecc2ba413380860e4c34d825d0f3604cc101869484bb1f4c3f742358fa24baa099c69b051a1e6c33640a5814a) (ReplayFast.packedGroup 6 0x1f1c139802f03860be2011c7a724850086332805080170084005803d054618ba010c00b12f2008c01085a50062036c21c86d900161d7c3bb82cf05ca1994a808881078204c4982864510961b4442f881f02a100c6005803d098d008e005803d098e036c02c8031078210ac32b8023091a055406b40238016008401180310ebe10ac2a280b901b21632018c0590016008c3af8697007a131c06d84390d7a010c01886db0a8a26b41b491cb0352093202cc00b00461d7c34b803d098e008406d843908d60f6c02184428047002c010802300b21bd42a240598042008c005803d098e036c21c803107821f9432b8961037e1ddc2e18293110100c6005803d098e036c21c80310087002c01e84c70c660b9409840318042002c01e84c701b61af41c787150476054434c83448047002c01e84c701b61af423583db025e1d3c8e589ad006215148e3830b0e2a008c0984031801600f426383db08d6036c14688b91de21c52010c7810017008400580310e7e1fb2018c0210086002c3de80db00620c2c34c803d07b211ac21583910c66110c2d2859704aa19942d0874f1202249c073848506a6020402c83ae81031ef401e846b01ce08743c4924f030e099486481f720f9016625183d90102098c53a831d0f6e2a642cc92fd0269010e010800b0f7a036c35e8437090a178c02184ab070e1474a5d83910bfe22b447791cb0cca01641e0814b04b21e2424f8227044a03740b9809b0a12023419e81f101b220ec344868b02b2119c195832501062afa02cc02100161ef406d85e300860e1c1c884ab297617fc456866511de472c05a847f086e121431985cb012a374c2d085a50f12165c13f82791b86050433e40438042002c3de80db007a0f6c235828d0ff61652011c63305310086005803d08b9002e01085ad00b2516401e80210b5a002c02c812f004606d411c8043007a00842d6800b00461c0c02c812f086a11ac1a782b329d205d405a847f11ea1e2c46b891d05a6091407485f90eee54aca63883f22ee20446c8824881d3188c01040238042036c0118077a8b216aa011c0770042010c06d8485086a534c101836d01d217e43bb803d08d6039c25186bd298e0d4c011840c81d30db41018021007a121406d843529a604bc0f385f92a5620fc8bb4077808600f4010848501b610d4a69846b0e9e0f6c097830701d223fc45b85f9109601dc3b881870ef2225464a40778042010c06d803d090a10d4a69846b01d254ac42186650eee17e409a81330b86221c0e288110cfa01da074c043007a008424280db086a534c235874f1202249c07384a3025e0f6c10e82c5069e0acc146831904c606d418381a50c66020420786e8810312a43ae82371269010e01085ad00b2010ca2c83e2808700842d68059058a16ac2e68081112a010a040c03d004216b4005865500b20b142d585cd08fe0f6c242812f060e1f642e5863308d6128c35c84370b7215340748dd3044e089433780dd02e609e43ae85b313be27d404081c5269615f2074c5b90fb2172c31988fd120223fc46c8927116e082409680e90cde061c2d485f70afe03743db90e281d311fc162838504f20eec4ef86b6804300f40af87ab004203a4186818881d300f40af87ab004203a42bb814681d30874074803d02be1eac010810108d60dac915877d11fa23fc46c88e929d209f424486b329a6104c04381a104360f020d0c6370e79040601e815f0f560084074834f0e9e23f446c94e904fa122435980870ffe05e431b874f11fe23a4080415f807a057c0c4871b0015062601e86d682bf00f40af9459028d057e01e843b058a057c13e84892976283437784a904ee393c22a415f81d200f4a7488ef23961d3c235836b0dde114c3e6942d01ba0d740f387f281d31b5401ec03d01d225e2080c1e1280e073a074c101091200f43de80e90f6600841c9808702be1fb4ac291c706e20f1c72782510bc5057e074803d0f66109408087bd00421af40af85e308560624068863702f204b411f8b6f0946175a0afc0e9007a1ecc3de808700420404359848907260b1412380af02be16842a683a31f7e26a4166800282bf0e4c080848901d200f43d980210d660b1405782470b6a436a080c03d01d21ecc2ff81010fda12b497588f311d204dc34d803d0f7a021c21284b9039a1b6431b8173078210aca8585e301ba0682080c0e9007a1ecc2ff92eb11e623a447a88d711de472c09b87bd0e9e175ca1785e3016a095a036c17700d903a601e87bd087603a424494bb28ae4c34a0584ab0fda1e242eb81010bc616142154101858a0dc2074c0e90462040208dc53721a9040601e87bd01d250bc2f182470bfe02d421d83930fda040435e859701b2169480f838f0c6214da074c03d0bfe10ecaa680e8820300f43de843b01d247cc2f194e911de472c3f686bd02021e246e9849f0782089c06e82cc820300f407481010722231c30e8578820300f43de843b23e6178ca7488f5123a02d411a821081d300f43f686bd0d361ef42eb8ef511fa2364512820b2a32165c05185110721007608081490a0203a400e85d282031dcc11e8459091e084c39d91ba81d31b3c0a981490a02077c0dd4057856611e41c9836f04ca105c123859f1d4a503c760403d823600f412e82df00423d7c31786bd0b721f3407481310c7204ec3c0815f0972))) (q (ReplayFast.packedGroup 6 0x1dcc6358aef031e200c016401d803a0102027c6c50111010600283c10082218425a80a505121dcc247865703fa013c0358199020101ae76b809d01f9013e00283c1008221843b9848f055a063c04f933f00d646ec33b804e80d701ac0f18082813f1dcc00283c1055a063c02080a510b22174160877510c2123c32b81ef03e601ac03a8d8507de027c33b86f104320b8c38740a5800a0f04234807b8d5a5152020c0050782195c24781fd0e8a010476b873500f60e04109809d0cf61ea40cd81d9096a0292020c00507821dcc32b848f055a063c9cf82dd0f5246ec28a804081fb4a7c44780fc82030cf42848df724f21bc2052c46d104e21f203dc19900f64e7a050c00b01ce3d4a04fc83b100e499a035c48f03fa054c0a480410d1a03f2020c15302920282002c057000a543c01cc00b000a533401c800b000a53340204005a89a002c02b800500d61c4ca8a406b80165494002c057297a002c02b8005013e225c052806b056e002c68a84bd193d01ae00580a5000a225c04f805703b6319c68a836300d5029600580330009027e005800500ae182c0c58433112e023407192b318ce1b0404f8555193e108412387c1129e472c5dc80dd0b7248dc86d8003020a3f7204fc00b00ae001444b808d0316038c9598d3f0062327c1b0879901720982046c00b17110016005805716d20404640808d014a051c68c809f0016029402b8b69020232040a38d19000a312c0058cff093e061c1bc8c811a5a2144a428114828f002c67f83790f3202e469688510942521437e891d127a0fac0c390f6826727dc49884ce813f20c441c8d1f02ae197c04f92cb09a605a2052c00b0202320402b808d16d204cc68c84330f9a16e408686650eee02920a0c00b0b72347c35d878b1c5904ce219813313f22a144189500826702e43cc891d0df904060058057091e076c625808d0aaa34b468c86a3026633fc3e68141107204020a0c00b030e21441bc84a706d20504a1494850f160fac4a095828283061c1bc88130f16560c4f891cb126e377490783f08267015c018808c826311f4351879906fe11240b3406784b64e44a0992c3262605747d290450522415a02bd44d0016015c033853f169e03ce005803880cf015c098806708764c3400580f300ee00e407640f380162d5c66d8c4119f6039c6ee91c912021ee44938cf928b216a463b406781e6050421c938100ce035c0a3814f0265051e00593811a32090c64041418016015ca8a40f3801604c402b80f300162d5c6208ce108ee52140744131a92a002c02b808101e700e406bc00b00810206005951480af020402b86ad061d026e2278e0c80af002c02b94d507ca020202bc00b0102015c09880f301ae050404d86ed112e352a04dc357092e225c005847d1a2a34fc6a58c9f06f2055c04d414181ae015c09880811072135c099c357112e002c69f9033193d04c6005803300af002c04083e516d234b425280f319fe0074640834f00ad03cea30808081af0074040c0d7288e020204dc2b30d461e6405c837f0c964fec418891f0ce2168c0b440818016026ca6c808081af026c040889d112e31a2054c8971715026ea26800b01023d4c040809b08fa1084074409ba89a002c0198081a89a002c079847d072602a42448a0d28b2515ca5d843b287e0d242498e4f0102026c61e8c59186e311c3ad8839082e3aa4239409b83f6026c00580d71072331c684812f81ce04c206bc00b025e039c06b81311a1104be0058cad18e2061c1bc8851082e045626794cb07d5035e005869f0b9607ec35f847d01ce04c463d80b305661d041bf878b1a061acc9059385014604b401d89171236252c4c485490be61384ac6409b80162d3c5bd8839013502ce00580d68153002c6258b69196e07ec36080e7094634b40548c81069e0acc0988cff086602cc9848d1f0b9620e41bf8d190d664de410c812d08a2113c08a869f1072261c1ce8d63063617ca059c00b01e6312c65b8b6901ce34b40548c81069e04c467f8433016604bc68f81570cbe0e2c23181ee825f002c0518cb716d2039c0548c81069e0acc251847d10721a7c78a878b025e248c95a87b7294904be48c87da822b23f4491919f045102ce00580a3196e32041598b69069e312c25180e703f611f468c8eab0f320dfc9fd883907320e7c68f815720b102a60058d2d196e3eac005848f042e347c34f88390b96471c68c84a301ce1b040fd8ac7026233fc0978213025a04cc46988fd045205cc0c08185028e045405980a90e3a25940a08973129626244f885f306021aea0a0c69f107215842b18140822b10cc33283370229051e34f8839028e25cc4a5898913e217cc2b286ba828f1a7c41c855b0ab2050622b86ba82671a7c41c898713e6358c2f9855f0d7504c625181fb08fa061c1bc88511bba472447e890111fe22ac493893b06262a0a097c12f031a065c2e9412f886603143b9950d029219942b64101a452347a079d44d012903b6005908681d30d5c24b8dcf1785036e00580e281af091c63d409b80162d0c5af847908e5025600590b2811b002c453408180162e246338cd50c5a3454073834080b312cc115866b01da03cc33f86750c05014632f84330326010e3bf828e807b021c7ee4031891e07f4018402f857212bc19381bf005d00c663587cd005f0da415c84af064e) (q (ReplayFast.packedGroup 6 0x12b4a44800d0cd5049e06284ad019604a41e08005270a139c33a829d274206c409382e12b09049e256848903fa0864a44866b024e0034236867b2709086625684890cea1a0c2fd938481d712b49d585d281a3080c02a8743019208f4121825102f203cc10f80d1036a123c0188181252a039c47e8987078609dc358929911c60e042e980c5043203ac03780871f71086682d8071010e3ea2068c6a528a6129c0ba40558406032411e94f502ea094402a81b5016e1d2447791cb185e03840c080dd0501015610194f501e6087c1288175019208f42478031030230bc07388fd13e6034406588e322f6084c13b901500aa1aec2b5906881a303cc247886101a203144648bda81a3084c10c86b125422f6a064c2030636034406480cf036a0bd419083c110c2192446493428643080c12180f3043e0c6c06881b5049e23bc8e580cf019205d43d78251063b12c414e93888637080ca8f82f5238e06d217ac20301e6087c121824f11e6262447791cb026e081413b816b07860f0443094f5062205d40008c2f111a06043e6909e8073080c0ba82a9159a1d0c01c82f528c206d4241825101c223f446c86d3062f1d246b7823c85eb0374a78825101ce0604140c2b9095e0da46c640698e86172c10f88390f4e1f542f985ef09c218c492c85c30eee01a4759858126e63a24174828109ee0bd4001431181ee0942186c379026e5552185c89703ed0c0602a84fc83670604132828882af0e2421c8316829f06d40a5c89703550506803814100ba1314621414199fa0174621900702820b9c0a7414199de055c5de814119ea18d48038c0b02d604e4330909c8283401c18085db02ae2ef40a58c0b0ace05ac09c900919c6401c02e8c43147e03740ab8bbd0c9e50c418581b30d56104c5ac8ce9099a0d240a0430ba00e0174621959b02e6055c5de8b59010e41720abc157200d0c1e36081790c810c06a0f8cee80bb01745ac400b80162f9a17cc00b0eb503ee00580fa85eb002c6cc42f380163912177c00b29090bb600592b285cb002c69e42e38016550216fc00b24410b760058faa85a7002c5cc42cd80162e92165c00b14290b0e0058b5e8583002c5a742bf801631c215ec00b18790ade0058bae855b002c5c342a980162da2152c00b15c10a8e0058b728543002c31e4299801632b2149c00b181d0a3e0058cda851b002c6814289801633fa13fc00b1a2909f60058b7a84f3002c5ee42778016347a139c00b1a9509860058c9684bb002c614425b80162fc212cc00b18a1095e0058c4684ab002c62042518016312a126c00b1669090e0058bce847f002c563423d8016346211dc00b18ed08e60058ce6846f002c5ab423580162eea113c00b19d9088e0058cf2843f002c670421b801633ea105c00b17c508260058bc683ef002c5f441f180162e420f3c00b168507860058c7a83bf002c61b41db8016322a0e7c00b190107160058c9c837f002c64841bb80162fea0dac00b182d06ae0058c308353002c52641a5801630720d0c00b1811067e0058c228337002c5964199801616c20cbc00b164906360058cbe8317002c6024189801633320c0c00b196d05d60058d2c82df002c6334169801634fa0afc00b19a905660058c9e80bb33f40058cf900ba2ef40abc66300161c6467c405d80f6302c02e8cef027239bc47791cb0f5e30549578cf502e633740a9c86117b501760058cf900f6302c32c885319d235dc47791cb0f5e30549578cf502e63374430805c82a311fc3f8407b801633e4356943100f5035606a930e80f733f403d814f912e338a03dc00b00f62ef467e84a719ea1f0c47f88b719f21224a1f8cdd0806138c677414b80162d2c67c407b80f6001467a407b801601ec67c402f8c6a1fda007c78b0f4a003c0174147a3b600720a0c6a5016e2b4209ad0fd0356409208ac00b1862345467d82411a9503c632f816e81c7002c63d8851192d0226005951280ff1c04219813510be09cc3a985ce8067002c0198017800a0f0432b804f00fe214c00b407f82ae4ec200bc00b008201fc0278c810902338469580050782195c00b8c4b03f6036c078806b196e10b407382b3145233fc1bc808927fa1edc0a040898016338468f883902663202027c005078207f402786b101aa3bfa027c00b00fe00141e086570112038c02780171895038e00580e3000a2d241e0409b800a0f04a77809b29d9022603f80050782195c0208089009e002c32b8c8119c2346468f8d2d0f32067c35d8cb713e21f348e58c1501c205cc06e84de8113002c00283c10cae2d24071407fa89a00141e08657002e002c0718041000a0f040448d2b01fa03c4514807f01ef002ca6c407f801607ec44b807f19f503c63598a4901ee03c423084650ecd022600580e3000a0f0417f8041000a0f0400580fd06c24acc04488c7014a12fc4a889f3112e041206ac0d50e4504160058cfb1a7e352c41c8a84820335f442440fd801652c2052c00b112e150a04fc00b1902091c670406b80d6002c4ed409d80161d5a044c00b2b31020e0058c8106ba2da2035c00b16d22d0c1a68b4e808300141e0807b00160074a2c90b2803b00141e086571692002c00e80050782010406b80e306d20a243b9865718d601ac436955e80d7002c00283c1031e1f8c0f9821f005a01d406b85e11075010600283c1003a) (ReplayFast.packedGroup 6 0x2dd459f83eb07ce1e343ca856b017a02b4a17884f0be60aec5a8405f80521cfc59b405d80522cdc256805d296e050202ec029166e003459784ad055a5194262830f090e2df43558b45284a2dd2014c0a9164e0ab403d8101165e00a4a18941f0d562df45ba805f00ba2d82014c2ad01522c9c03d8101165e00a422581290d561aa45ba8b7d00ba4bec5b04129855a02a4a258b2682031ab400281fc815301ec5c580a9089600a42538101165e1a9ca2941018152112c01482ad091250fc5b083c509c62df2054c2ad01522cbc3569431055902a60548b6102ee127c01481372a3a1b0c5c540a981522dac15686c500520e4c2548b8b0d86129c32788610862184c440887d165e1cac09b951d02e64b540804029828200a403dc0a916d500a609982ad11462c9c0b98437043a04a403d8b8b089606bc60a84a900521d8c26a88fd291e20c45be89870b122cba099cb8b094e1b0c21b82ad02ba2c9c0c68c1500f623fc22588b702662cbca47942b0952058c1988b6082670ab4a8e812d02722df442286590c0a220c2998132831b05dc0bc8b610802112a0aecb8b094e1b0c1568437090a52dca0594cd0cc611645b08b2f03de1c940968b7d2a3a4deca18805f0d562dd2094c84b055a228c0b9821d1716129c3618437164e01ec22581af0e6212a45be948f09aa17c4597407b9716305447e88d9094e1b0c15686c50c9e184c597951d119a04b45be8845239d0176a0584a90c461144243890700ba509403d405f8d8a155c32889d70c262cdc5978b8b0d86017c5a8942f168a03643d88b3f0a51017ea2b843b03f6194436286e10cee1b942ab83d70bb60c0c132805f06e243c409490f5111243e40ae90ed0c860ff40fa415d8d3a17942ee855f045904a6175815c8123198c441407b80f630e404881c528862e9c4e9800d0e7e06340a0409180f630e413081c5012218540c44091838a01ec61c86c904c208140488c83147e1b8437280dd0e7e2d1435585a10282323410b80b7174e52e431f409180f630e41308c9918fa071436486e128421aac6498241028202445d3843908361ec488b88970251024623a817d083a0794ad0407b93a6071403d88a3174d01ee129807b042e050421b8c9902f206dc0c482610d820874a8e8307025a324c26a8845035e0f444419405026501ee64c86c113a2320c2448271287e32845d38c7d01222144649850714fa01ea138c0051931098633081c481231224a1f8ca1012231f2129c4a71941085e0c48137031a094c95f8c39042e328425386c3283e09c464c42178312094c0c692bf1872085c09b8393036e05ac649909d2a3218d447788f31932472c498828104c231f2140c861194230540b993110ede1ea429086de842f18c43278659042e3262138c1792a3909861bc8419087d094e0c68189038a077c0ac81371cde23bc8e587af112e4abc13081cf079e07820c6c18d04a607140c4824f02b20a040df863107261ddc13881e1037610c402d84cd0e161bcc1b5807913e909c64778937036e0b441384281836e18d4138d26904c1094e364818d031250840f283c129ea4afc6498c7d10720de420c945083cb18d495f8c92831b0794330818c842f0b5c64941e5831204dc1c981b7213a05ac262818c837703f40e7418d831204dc21281e7010e441c737418997fe06244498bfc83134afc0dd415d87fe1bca033c15d00cd059e23f948d05b105761b5809480db23d4479891d1262094a033c2c101b60db4033848900da0e84033848900da502c14c82c101b60db415f853f048e105c2448e4f08764352036c067001a0af416080db06da0afc10b8489056e021c079853f1c9e091c212901f21aa3efc4d5812727324e3403a90b521a201b486c411ba81610bc228859c80cf0b0406d836d01e6019c15f853f048e0b040c580b508fe057414c841702ce0adc21d86570235059e09b953906190576514843104e1019e0af82c101b60db415f80f30a7e091c0c5834900ce12a4a1f843108a2114c138859d0d4e0af4a7288ef11ea472c48e8c1501c229ac0b980dd031a16e46be923701a6000c9624067853214fc1bc84170312057c42884a10582036c1b682bf048e062c05a847f0d4e079415b8067087640dc8b680d90502059c8b5886702ba21943c582f708810a0616084eb01b509c60c582c1056e021c079853f026e1094114d0971f8a0866a1a9516842f028c05c920b031907f6a18844a839316dc35586f90e5905c62128236826704cc2e481cb03923ed2099cfbb219a071c846412984e21e4cab24121801a0934161849f03f608dc244847d0242065c020821703ce09f441c81330d761e4c156948b08e60b02090c00d049a0234361809509120b0c11b841902ee11f41bc849f03f6522c16087370756079c49c893f06da22ac4818229062a1c3427f400d85ce12b400689d729ea1b3414f866b01f605cc090812902e20b0c15181e70f321c9c39f82c1079608da0d8c41906f220e4a1d41719a9204a609082e70c1a03b2093c047008a1412090c00d13ae0b9c075d26901b500361e08005292a05c46d080eb025212241fd86cf1502003410940eba92a0f0400284ad091203ac6ab80cb0c0e19aa075c3c1000a52540b88da10912049c090800d01d6181a093c1270a0904a6a4a83c1000a12b42448d5712b24e0c3a3866a801b)))) (q (q (ReplayFast.packedGroup 6 0xa8c0f786a500d9011e072838d0b7203d407792370eee050c85380470491001e1a584a5056612b411681ff083e099405587b70042112c0be82412496058c2c3827d1272037411b8845123222ac0728485086e0ddc1518799000d02ee05d871b01ad02ee0cd81e708fe00a40fc82c101ae12b421d84c90e7e114411b874b032902ae2528551112100a605d80d7011a066c05582a30d4a224c014818306920db40f380bf05661e64136418381ae515c0c140bb8306035c21d824d011a1b0c25380ab0546066c0fc82c100ce224c01486ef0b5a47cc11b81e705b6509405f89cd0f32112413e924711de236432f8831017621f4161884b082e0a020c2c0670999055ea8c91f70d75030e06185b90dd502ee229845109561b0c25391cb13fe0894070817301ba102c86b942c8157060c0cd808d01560a6403394568157120c353824d011a1b0c253855703f20b2c18188930052035ca2b843b28b20d240f382b30b72055c11b9237048e435486d87370dfe09ac0cc82c3017602ac4c08a29089606141de4157912600a4a2b945903ce16e4159843b0606120c36184a703f252dc242862308b2116c161924f04ca43ac0ab812d1cde4cbca8e415782ae0eec069934e830709340cd819705c2023414c8183046e10dc17382c100ce259a173c4370606188c1618265083e05dc875949d2171060e36186a70706514c0b9817707820b0c254886103050b8612684a701190b668ae888922bd0b16149826503150aee14482ad912e09fa14fc4770902073a14cc89705510a5614a821f08ea068214ac47108f606d2034c15f00d20562140ca031272148a116c6bf045909c601083c084c30d8c041425381b2408c125c1b903de076a120c403132a492a116c021089508660ef800d0311085e12a800d034102e60f780b9001a0962103c2170475067e4f989190902222c70c82d4828b1204125879705a901a60fc847100d1050e14e84070059047e7e18219212901a605a820680b30da490f4043896653b43a181750cbe014402c8043051221a429a40638cbe12cc14a405580d21ac413b82a901e6087c41c8017048604ec349805505120de423e8419075a24cc4be94dd0e861acc11e81b10f32073c23480210b5e0da40314055855203cc10f80690d6209dc00b8243027620e4359823d08d2047c3a18055039e2a144fb89310761047e079821f0d6209dc121810187862634476811e80d30aa433a8101051203cc10f81b508d21a4c0a1823d0d5e09dc09f951911de23cc47c91cb11d226244fe86bb0f1605143a1811f04861ddc2e19259086601a440887cd06dd05160ba82a9004209440708c2f01ba54140c041438cea040414484690cf2155c35a81b509060aa436988ef239605d40a182510eb203840c080dd0f9a16f42cd4143855203cc10f81b50962050c1218137084a021c335817320b9050e15480f300b600e40e74101820206d4154814304ee0f5c079821f01a30de406841438d5e08f40a180210e85050e0da82a909061b4c47780b7126e24844ff80f3043e120c0fc8231030205d4a13885105a2319418a824314e60c4c1848a830cbe104c0a28173066d04061eb81b508d20aa412880f3043e0de40cf87431ba6050c47e86af11b204020cfc0f3043e0de41eb81b502ea050c357823d0eb200d40c0414381e6087c0da827701a30bbc90040638552090c079821f04ee04ec0c0825101ce128c1b98087084a24440bb80d105110176046827f035611dc031805c8263095421282d2823f04ec31a84b880b7050c00b805b043e06841ad849b0435016e08f822d048e0d845358017028608b4120824708f2246c48c805b126225440cf81310752111445a4131848e155c16280d90172094a08fc143045a091c1b0813080b724644a8891f2386005c0a1822d048e11e42ab82c501b202e432f805b206e10cc02e811e84a717a42f386652072277c827424186c23dac4cf88f5088e247453c422d802e06d4352822d123e470ca72422d858a020c04f8a6a80db11e4036820c828702e416280f3002e07f423c822d013e020c0da86a50286083447a891d14d5050e1d2814314d508b621081fd81e602020f7c1ef054602fc0cd41ef817202d40d241e58b7e1b9c4f141c7912e09ca0e2c1c5030212940ba41c58936125c0af415d912e05a2075c7a312be0472010c02101d605720dec139044d06e605b80b90311063644b811482bb035c0ae823708fa00340cd81f9031a079c11894f50582065639b82c2831b006c04a4165912e057a0aec73f02b9058e0b285a8825304a42fb415d81e6035a0a0c1ab1ed605a208fc11f052504ce16e82a906a20b0208fcf6b0519008632b819529de0084a2a86e50cee162ca27402193ae11a432b819529de53b40778459026653bc07a80ef023e195c3bb85090b7a0b3c01081e31bed04ce0f694c1065904a644683ec822f0d6408b41019aee08f205ec421046902b61b38bc1176d02a69f683d30e660c0203dc76f00f606e40e390c080f73f340de8fb880bf19e49c3405d892a0f22014c07b00be050402e8b2700522cdc15684c516fa02a45b0943f29ea121c2258b450fce1c24ad340a980be05041568029166e13145be8839001a2cbc02e8b27026e120c353959b02e610640d8837909de24b4499893712fa470c1e18de5089650c45c586ab0942) (q (ReplayFast.packedGroup 6 0x18a036d44701ae019c025836b069206dc03680e70172021c06ac00d0222046405185a10a0a5544091816d1fc502e6033836d11a2234c8e58919185e192c0ac406d836e511c06b8067001a08141b683490432525405c8131042e027412b808708f209940a5406389d640ca025d2bf01aa03ec036836d0692076c15282b3010e05a4252804b001a09640fd80e7185e035c47e890104722464ac388d71226249c212824708f20b541bd837d022209a415782a7256a1c5c05880a704ce018a025c1db0496069423f8023026e091c025815081ab01b41b692bf01e6076c11c82b3048e11e40b480d50496069401d81f9122e509c1469461020a096206ac23906da076c1b5848900ae393c1e088c7051a117c1a14083a8fe03ea036d2bf00cd018e3dd861680bb09cc44b827680b71d84a0d92c4808f208c3a8404383d21c64004403399660d4c5b24009886601dc019805d0876010c0e780091b0a06041b78439013e4e4432e400981e610ec0198043039e020c02e81dd03d2104c0428017043e027c9c8805b047a06d405a823f036e1a9c036813d027e09dc0318251239a437485a80df0012061c4cb82a08087010c023836901b5011e21c8033087601540a381b5036606046c2805d03c6104c10f83791cd6480413b804704a2161406a83c0808f060402381748087020c21d8033010a010c0d98d888087020c21d805d006607740f180f3002e087c0da9095216e04fc13b804304a2061c1e080fd806a036a041c43b00ba00cc0ee84130266020c04a8055028e06d4079821f06f205d490082770086094424881d080bb00cc21d828880670ab403b8413012a225c21c8033035623c408a805d01fa028c05b951f02d101fe37b807e82f711ec3b24171884e541a0b1c369080903ae36580ea806712dc01940578606015a0aac5c30a19054e24e8304825311c42d340d781e601da069c5410b26206205ec36306ca0d4c65c40a583ea1c1407d402381e6008c0fe80db0436129c25084a504aa0a3c29f806707c24782011c0db03fa03cc05e823b06da086c052853f004609540db80210446034c47789370406133417e828e81a7120c07982050e9239bc36980a30016547c11c40bd81e6029429f86a70046095410281b7016a36e41a782b311e609b44c4878b0f3208e401082230422002c3978226814b02540fe830300ce00da011c1fd01e608140db80db0436008c29f8067285e08ec6dc88ef23961f0c070822301ba29241ae825280471b0c10e80f3040a029477a854d0b7223f446c87491cde36e4051800b004608ea05dc30b0485023601880bd048501de046829900ee12a405d8429000e12342644077800e023444b82a9001a093416180bb012a01dc0cb81770b5a0b0421b84cd06da079c0698923127204a2069c2c3011a02ec44b82a9012a16b4160800700ee065c006824d02ee10dc266836d03ce054c53e827d083e099412083c10fca0acc34f848d0992116c22c834901ae12840cf879905461acc069815511221edc289415590960f7a0a9ca05140e24ec493812881af1b0c0a940bb8176035a0a9c22d049902ee00394950175052e153803b1232243a0a1c1df09020acc2448393292a095c04e8e4f049a050c01d89171cca509a0a1c0a3241602e209cc1a1048e11e418180851b0a0b1414982b50e6d04860f0817b04750476aac9566820b17f401d406586e601941ba40f58e1203ea076c63502724a4c85d40e5883e3362050c16b001603ec84b8031884e109410f400b801607c411a813f04f1002e00581bd034100ae0798089014212dc0db80f30932108c1b1853b029600ac1b480311fb100ae050842308e20d8c01583c1006a12640ea895113e603cc07e8897059e0412050c4b705ba039424c81d5129e472c076815f01420382076c42308e200ac1e0849903aa253c8e580e7076e30bc110827f02e6054a072c0f301110076a66801c817f023c03a853c8177048400340ab81e6001a020c0bb017e01040558155086a52dc22c8200817f001c05dd45901b502ae00388b10081029612a87590471011e07980db112e087c1bc82ef240209dc01083c110a205ec49c88d9144a0c5a014c00701b603cc0d581f7005205d405282e3022a23c432f8159008e057c1b4805d0f82028c05b895102d223643d38e6f05f604b4485832e808f06ac003817511e2056406d83570322254446c87491ade0502014c43b0e3614b475e815e800f03b400380290036035a003c095011a0a6405d808d032e00a425680071096011c311823703ce05c41238431287e1334228836b0812102ca07807d13de45a2023c0290e7e00a40f380bb011a001c161885108961b34250819b032e1a9c42584ad08fe07e411b813706f21064123830d125a24cc498866b126e250c8e189f702e60f9c15882b3041a098c160806703de0b1c164833f291606c444587cb08a209f4418882f197a047416c4007805212b40f380bb011a08b40cb819b000e0b0403385ad046e48ac161841906f2128423f8247061a24b4a4589ff126e114c448941d07d1001e0f380bb011a12941598029045a065c0cd847f03f20d2c00382c3008e2244501892f0d4e188c11b8137073a22241d84047833607e401481e708fe02ec0cb808d000e0b0c218834b095a1edc31180290176065c0f3819b046e05c409b8247008e) (ReplayFast.packedGroup 6 0x2cec0d380bc80272cec05e87a705ba17140298047002205cc0d1819d01da00cc482839b053a025c43a4011802216ec048803b013a0b7c00989a91f8a00442da808701f5004e06b803b04c2027416f80110692004c024804b026a14e47969115052e4352025c2df07ba033c02680a501f602843fe86471aad0126009848f0196420409a403b8122027416f801120ce040c07f8fc5204a14e40229115271a0a2c8754011813a0d2400882df0122444404c80828023004404e83490d8e1984343804b057203e401d87cf00921424acb88a52a9e25bc0bf89a92879012604e83c1035e012201dc09d06920044343804b057203e433093d900fa26a405383c1035e00eca2440a78cc21b1c28480a709d101f604e83d5108e0f04024d261007701f435486ab0076365407d4011813a0d2416e80bd16761b1c3308777002200fc36e8669022e10f441f848b071202a42a38049017d029e42c85092a9e22943e791b4813b228c00a4091802a0242023c36306a62eaa008c777068e1b8c44083590022011a04cd55b020e0f74833409181ae10f2041d111021e3f1203fc0ad1782039203ec36306ca3132039c35306ba0afa01ec35d03110056a5c82dd002a10cc3328349012a01fc1308777260a070caaf401581ae014c00a83c106c6094410f8289007a39ca00ac015012a00d406b806d802e063200ac05301ae005c1a48251036a087c0ba80fd04ee546447791cb01c2037406d87cd0029018600283c080bf03cc00b405b86a6300202bd0bf020e416a019c3630065014e02b947f00a5015ea5c82310179014e1a4945704620b72025c36306ca0d74641403d82ea2144144403b86c60d946904025804a01dc2df86e5004a198403b402d804a01dc2df86c7288e0db41b580610dba1534016880104de1a1428b85c0805b1aac0e48fdb0a2e0fca012c01f2b3e012a00fc04b06da0d24033802d0726007c01e803b08920acc012821d13ae518410c805f03c2048420b8265127224f44978913087e0a9c02981be804b019c01d82b3005a012c1b681df01ce015c1b6818903be056407088fd11b227cc737812d0049015e0258057003d00ee00f804b00ae0db4025802d0726007c02d946100da10bc254803d08fa019c1a490d5007606240ef80e7287e056422884db235a0e5c4778e6e807700b400f805b28c200f423e8067069200ec0d4825b0356039c251847d020a136c07080b1014e0df41bd88fd12022464493814505aa0c643c7857a80b7007c016839300960db402b805b00db16e491b405b86da019c016801f007a11f41c9836b087601cc036805b007604e2039cd8504ea01f40f580f103e501b615581e080af019c02b83c10d664e140a4843b0a9d00f600f802d00ce0db41b5803d087651842968ebd0165017e0718158807b0914016806706da0dac01e84a9098202cc02d8d851d7900f61b6802d05f2091c00f847d00ce012c0ac8c2f11fa23644f994bb03121a9c3a493af2a32028c1d3827b037d009601280a30e9245bc0c4402588fa14140c486a72a3205540df401f8096017c359938506da017c244802d0726012c35980af001a019c1b5812d003e0b3416980e7004a1ddc086812302da3a62012c00d05a607ec1238067056611f420987850862082200fc05f001a00b41c9836b00da05b400f812306da122402586b3015e019c039803d0982482c4ac876d2542050c2e180e71f52378c82d80250bf607043ce809920de1c7c8dc4073884a00b201ec03d01ce419a036c05f021a012a01ec09d0079018e9a6879f02d5017e02f802d0726091c1b682cd0faa081a02fc02d08fa0e4c033804b06da017c91b90db00c63efc6fd94352a2e4244288800a807702d401d40638216021c16681f1007700ec75b8db880bf170c025402d81ae00b4033836b069208d4043802301060684073821b185e240446b80d4805b017c03380570782012c695920b018e063c8b78149005a16e43658515258201bc27d405f80ce0db405581a1047636e415988ef2396248410d8c2f04aa12b4367946123a20d54147404b80be1cfc3ea836b06da018c06c804b0372017c95f806700da08741a49033106254ac07d80730107008c10b40738372091c039406d840e08ec07d843b023614b411781e080bf02e41b6804b00c606e406c80831f260db403680b9280a500c08a873900be010c048405f9e5a171c03a805e80db02e4041806d06da012c03181b901b23e5406f811586d651fc2ef40df80da0db403180d901724d7c2df90da817301b41b6804b00c606e406c836b015601ce80f940f28264e44810902f05223e4a036c04b06d60db403180d9037201b404180b900e6171c06f81150bbe046429286e48233171c02fc05f24f904563638fa1050a3e5c02f8a750c4d037e2e3836b01be3e841428f9714ea079206fc5df0b321494500407381060db4025806303720364407880b00e63e747d185651f3614bc37240b9a8fe01b2041c087010501b61b6804b00c60d2403380f3013a128c073806d050602e40c4823b144a23bc8e58c2f02b102e61598247063206848b2892280db0db4079809d00c6019c073804b03720d2408888d1239630bc0d591cd02b1018ea23806706d601b407d8057078228a4025944700ce035c03680fb00ae0f041b6836b08760584031823b1d7a0782031c0670692))) (q (ReplayFast.packedGroup 6 0x1411a801d0059003e0138005001e000400e8277000e53d41e0868f05ad009e01381c6805f00740034027801e00140008077112e009c0fb400f800200140078231055a0b8c03b8379005e225c139804d107204ec094400f800a000413b81750512090c1e28270800b035c04080d700ee005c0028007001e09dc0688288801f001406b806d00ed001606b805d0102001406b8077002e001ca8c88f3131223bc09f86a1038a07e403b801514520f040eb85cb02ea015435f883902ae252c2f9878b0a9213842af85bd0afa08f2002ce830003035c03b800507820004188805d0102001ca8c88d912a2003c17687c0801f001ca8c88ef239605d461780e102ae060406e878b0d961f34980823d284a073c1b480591026113ca144001807a09dc10f8077002e090c09d8055107200048dd90a1042a123c178809f2121000601e821f04ee20e423e8077002e090c09d817504a202340008289255e0de4abf4001807a00040c08077002e55ec10f82771072090c09180871faa4fbc7df809f091e0da415c800f2631000603b8017007a087c13b883908fa090c09d817504a2129c18180e7185e05b447e8901125e249c04690730606419c1d68869089200044468133063d00f603b80170081001601e8005007e010607b80770056225c026403f843e09dc128817504861ebc47e8987078500f600382e5007a087c13b82510b961a8409f95190d8223bc479894b00aa262441c81570be61e2c270855f1fb608f201ec08905da001c03b889702de09cc015804d002a075a00ec06301ae0072018c235048e0b3200ec01d0b6a00f400e8063007e00c4006843d09620104359804706be1ed4022937923760334228829d053601ec33f886f0256104403c84ba808b0074031803f0062003421e84b10082011c1af8077008a08ac7f180cd2541011600e804509e20492022c01d00c600fc018800d087a12c402080470d66471c3d0809501a60dbc19484e48083018c03b801d01064de402f806f0c1100c600e86b3238e1e840068063007a00c486a8041013d00f600e91c7001a018c03b8013007900fe006801700ed00760068045007e0074356809a807f0114006803f00ed0116022806301ad011e3bb8094808b03ec006804700ce004c022804f009210f495f805b21fa072c330910480b70034032404981f6019c0228049001a004c383805a809f0124364800d0026028c02784b1077e478c335820f0c2a03740b986310222235447481d3082601f2027c43d009e3f12022c00d00ce004c02380fb006201fc21e90fd010e3f149648045271a0ba437982310eee0dca03fc0fb001a00c4033804700fe485c1ee94eb135501fe023807f0121024e961809f1f7d01fe006809300fe4fda049c00d01964fda048c04700ce12c4041800d002647d407d408387ba01149cc822a80ff031418e407d8cc21c12033c07700c71ab43648d5c809f109c03f4047801a011c8e2804f00ce011c8e2800d0106018c03e408386ea06b203ec07d0b7e440a03ed1c5001a4fda033c047238a012407d800d0026016e95f805a80c7168428f405b86ea47d2023c095001a01dc00980fb0062016c2478381042619d402a812d046200841e081c5008e254c474817102e605f433584b10575016e00693f700b5017e8e8822b0cea08545788fe280b7003403b801301f600c487e843d09621b3c33583f7010e3f0c9c88e78809f08c459d4049809201c457889ab23810126364936d0cd601bc22790808083225c0ac8247043500f6006807700be03ec35982cd0f4208d412393f721a5008e0118006806f113ca1c4023826e008a019c65b00c60302003c14f000e01da012c0eb0185001e003942f000e0c0c03380f3006610ec01281f08067001c1818184804b06240d0803d010e091c02490d2800f00dc12d8007006e096c00d8025006e096c0c58053052603cc0d08379031200cc02081f1083206ac02780210b7209740be88512aba161c78987b71dde21b440c4041804a515a01bc0530526062c07981a106f20254012847d006e01040c482b309b606aa01bc18b01ce087414980f303420de40f880370832054c85b8f6520c9014e04a80252455013e01281ef2a7500de149817704b500b601181a0801703ec07a820b0016121c04a87a7005a16e4583881703ee0adc3db83af0fc208240498234801703d404a800b01ea01dc07d801f0b72014c01b82d30d9e130c2e88786806f01dc00f82cd043a48ac17981af06ba42da005c0f500ee0b34105800b001a1224169805b003e0ebc1049445009a01dc11a8037056e0d3c097400b81ea082c02686bf04f207c43508077016a03ec06d801f006e496415b878b05660d3c027816705a61cfc005405b81ea0252029cd1d0cf9001e00680db000d013e26e94e4809b03d40fb404ba13604748154049a9364fd49c88ffc808f11dc25f403f81e6013a01dc353057900ce006821d03160d3c10c402f86ae0592013d4f502020f02009c23106c60b740088b3b0e0e016c0298047017a1b241a98087002632c405b8d7711ea235c01383c1005e00fc019402f890612c40768173005e08ca013c85501ba044c2d0864c80270b7405e8013004e0f02009cb3b05ba0044383805b06a6120c0298047010e1b242588013046600bc01d8032805f120c31a802f05ae104c8388ca28077) (q (ReplayFast.packedGroup 5 0xc005808701e6023406d8175094e1b0c10f8055000235dc00382ff078205e41688667051204b400882152376123c04940158006002c007817501b6000461787af03a20602001c00f02ea03cc06d8001002e001c00a823d1aee1d644778181239600d4001401581e6005c003800f02ea036c00a88ef2396038461780dd03021f347a18003801e05d460a817301c2037407980db0002197c2de83c11ba60a24219803903e614dc04f8002802b036c2de800f00aa1d246dc80a325ba073a008c4a70d86196c0868011025a1824578866700ea05e498883c0802308548dd848f2591003e06d80f3001e005400882ef08ee12fc4a888d9003200ac005801701b6001c3a480a31b72000444b81bb2a3e050200cc1fd002a004400780f3112e03dc15d801d004e00a200ac0db002a00641e080f3002e0a5400380010eaa001400780f70b7a225c04084210f8203a44a8815f11b2058c6dc81ba802b001406d800b005603da007c2ed000a0b8a005c00b05a6003c05d400b81f6036c0fb88970486007c00585bd2456082400a82b70ed6009411a86fb08fa0de4017854b059900be06d801f0f4e567446e825f006d005606d801f01f60ed42d682cd246e0052010c02100c2021c00540218ca6136404a80851099006603b80db159a000200ac0310ab9003e010800a800b014c00c80050462003c0dd834d02c9003e03b8005002a003c07d8231038a03cc00e8027800e14ec016400f812a3d7c00c81bb00ee0714002801501ae003c45a895100d6225c013802e801f225c0074005803a001406b821e800b006404a8005002a090c003824f11ea247401e82310302001c1c9829f039e01dc05a86730f1600ca01ec0070032073c11e8231038a0f340c0401980ee025400284b100321e9c36789e50b7219ac07789050539006601e80050f8a005404a80fb000a12c436792f9003207140038023005a19ac737842302e623cc46c88e912a207340ea85bd0212043c025403d800a1f1400a80950962090c064823d0d9e00644f28007004603bc05b866b053606742de87770cb613d41fa85472a2e406a00ace83007a00144a48061000e01dc04a8015014602dc01c951f02b900560e2803d000a035c4a48061052a025401c800512920184003874911b2254403b801501ae225c25f8421043500f601e800501ae25240308295000e01dc219803f016a06ea01fc1c5002a064c25886a70e9223bc490803f112e06040e7808b066500fe3a488d912a223d448e86a7038a086c0ba815f02b212fc1ca8332807b0144002402780d2086a007c04d0846086a002c09500ee000400f922a8003000403b80d7001e) (ReplayFast.packedGroup 4 0x136403b80db0002000c00d8005000608c4039400581b6000400f94570011000e06d8001003e515c079800301b6000400f800b00460034243948b000e00ec002400781b6000c00380010016003400f848701e6132c249802d049e23bc8e587c30b5e18ea006c00301e6002c06d87d500120d7410340098006002c01180f301b6000400f8005810e047a001c0db0002007ca2b80010006001400681270011003600180db00020fe400f80211f8616bc0394009811e01bc0388653287900162de80da8007036c000801f001a48ac01082f3035e3ee485b8127011e01bc2de80568003004400580f3001e000c128800501b6000400480850b7a1ddc30d8dad2a2227a4272400981b60004008800b0cbe003c0018251000a03cc17780130012010c00a8537013e4352004c009025a036c00080110016197c007800304a200140f68231036652747e040098022002c007800304a2001414480f3043e0de417780db003a001c3538013000205ec04f801500123edc0a6815b03b20a1a00ad0fd1f8a0da46c281b321d50046007800304a2001407982ef003a06dc0438023087a08a2001c00f01b60004079821f0006002c00a88fd11b20044127823d021a001a008c01511fe24ec47e88d9001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41377 : (runProg 6 (evenMask 217) (s41377,get4 s41377 0) p41377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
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
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h20 h62 h64 h72 h80 h84 h100 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41377 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2870,Z6829,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z3881,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1403,Z5104,Z1403,Z1403⟩,⟨Z2184,Z6154,Z2184,Z2184⟩⟩,⟨⟨(R u65 Z130 65),(R (R u124 Z3103 124) u128 128),Z7110,(R u65 Z130 65)⟩,⟨(R u20 Z991 20),Z4336,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5459,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2319 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z357,Z3464,(R (R Z7425 u16 16) u80 80),Z357⟩,⟨Z1147,(R Z4689 u127 127),Z1147,Z1147⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z5662 u127 127),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2511 113),Z6468,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z525,Z3690,Z7581,Z525⟩,⟨(R u29 Z1267 29),(R Z4889 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1973,Z5996,Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z6658,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u49 Z2908 49),(R (R Z6933 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),(R (R Z4047 u72 72) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u20 Z1424 20),(R Z5164 u127 127),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2231,Z6200,Z2231,Z2231⟩⟩,⟨⟨Z244,Z3317,(R (R Z7199 u16 16) u80 80),Z244⟩,⟨(R u20 Z1007 20),(R Z4419 u127 127),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u29 Z1566 29),(R Z5505 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2336 45),Z6349,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3536,(R (R Z7446 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1173,(R Z4744 u72 72),Z1173,Z1173⟩,⟨(R u100 Z1851 100),Z5734,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2528 49),Z6502,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z554,Z3733,Z7705,Z554⟩,⟨Z1321,Z4959,Z1321,Z1321⟩,⟨Z2030,Z6034,Z2030,Z2030⟩,⟨Z2770,Z6725,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z2986 124),Z6964,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4134,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1470 29),Z5242,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2267 u36 36) u60 60),Z6246,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩⟩,⟨⟨Z269,Z3352,(R (R Z7300 u16 16) u80 80),Z269⟩,⟨(R u93 Z1083 93),(R Z4511 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1637,Z5555,Z1637,Z1637⟩,⟨(R u45 Z2395 45),Z6401,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z481,Z3579,(R (R Z7477 u16 16) u80 80),Z481⟩,⟨Z1197,(R Z4807 u72 72),Z1197,Z1197⟩,⟨(R u100 Z1867 100),(R Z5813 u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2576 49),Z6544,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z574,Z3793,Z574,Z574⟩,⟨Z1349,Z4991,Z1349,Z1349⟩,⟨(R u100 Z2067 100),Z6070,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2810 u39 39),(R (R Z6780 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3035 124),(R (R Z7068 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z934,Z4211,Z934,Z934⟩,⟨(R u93 Z1493 93),Z5299,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6284,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩⟩,⟨⟨Z303,Z3424,(R (R Z7406 u16 16) u80 80),Z303⟩,⟨Z1124,Z4601,Z1124,Z1124⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R (R Z2484 u80 80) u128 128),Z6432,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z503,Z3637,Z7512,Z503⟩,⟨Z1215,(R Z4845 u72 72),Z1215,Z1215⟩,⟨Z1931,Z5964,Z1931,Z1931⟩,⟨(R u113 Z2615 113),Z6588,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z601,Z3848,Z601,Z601⟩,⟨Z1370,(R Z5041 u127 127),Z1370,Z1370⟩,⟨Z2145,(R (R Z6110 u16 16) u80 80),Z2145,Z2145⟩,⟨Z2846,Z6799,Z2846,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2878,Z6836,(R u1 Z8 1)⟩,⟨(R Z694 u16 16),Z3885,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1408,Z5122,Z1408,Z1408⟩,⟨Z2188,Z6170,Z2188,Z2188⟩⟩,⟨⟨(R Z163 u36 36),(R u64 (R u62 Z3169 62) 64),Z7125,(R Z163 u36 36)⟩,⟨(R u20 Z995 20),Z4350,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1529 93),Z5475,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2323 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z365,Z3496,(R (R Z7429 u16 16) u80 80),Z365⟩,⟨Z1152,Z4694,Z1152,Z1152⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5688,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2515 113),Z6476,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z536,Z3710,Z7590,Z536⟩,⟨(R u93 Z1287 93),(R (R Z4897 u72 72) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2009 103),Z6006,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2731,Z6676,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2933 113),(R (R Z6937 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z750,Z4086,Z750,Z750⟩,⟨Z1440,Z5178,Z1440,Z1440⟩,⟨Z2238,Z6212,Z2238,Z2238⟩⟩,⟨⟨Z251,Z3321,Z7210,Z251⟩,⟨(R u20 Z1011 20),Z4434,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u93 Z1580 93),Z5521,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),Z6357,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3542,(R (R Z7454 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1180,(R (R Z4750 u72 72) u127 127),Z1180,Z1180⟩,⟨(R u100 Z1855 100),(R Z5742 u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2549 113),Z6512,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z558,Z3741,Z7741,Z558⟩,⟨Z1328,(R Z4965 u127 127),Z1328,Z1328⟩,⟨Z2050,(R (R Z6044 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2779,(R (R Z6733 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2997 u126 126),Z6982,(R u65 Z64 65)⟩,⟨(R u20 Z895 20),Z4154,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u29 Z1477 29),(R Z5257 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2271 124),Z6254,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z283,Z3373,Z7325,Z283⟩,⟨Z1105,Z4534,Z1105,Z1105⟩,⟨(R (R Z1655 u80 80) u128 128),Z5568,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2412 109),Z6406,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z486,Z3594,Z7489,Z486⟩,⟨Z1201,(R Z4815 u72 72),Z1201,Z1201⟩,⟨Z1871,Z5843,Z1871,Z1871⟩,⟨(R u49 Z2586 49),Z6552,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z581,Z3799,Z581,Z581⟩,⟨Z1353,(R Z5001 u127 127),Z1353,Z1353⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u103 Z2819 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3082 124),(R (R Z7072 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u20 Z943 20),Z4235,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u93 Z1497 93),(R Z5309 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3434,(R (R Z7411 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1133,Z4608,Z1133,Z1133⟩,⟨(R Z1736 u36 36),Z5621,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2490 49),Z6440,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z507,Z3644,Z7518,Z507⟩,⟨Z1231,(R Z4854 u72 72),Z1231,Z1231⟩,⟨Z1940,(R (R Z5972 u16 16) u80 80),Z1940,Z1940⟩,⟨(R (R Z2649 u36 36) u60 60),Z6610,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z611,Z3856,Z611,Z611⟩,⟨Z1382,(R Z5050 u127 127),Z1382,Z1382⟩,⟨Z2156,Z6120,Z2156,Z2156⟩,⟨Z2850,Z6806,Z2850,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2887 u128 128),Z6864,(R u1 Z18 1)⟩,⟨Z715,(R Z4023 u72 72),Z715,Z715⟩,⟨Z1412,Z5134,Z1412,Z1412⟩,⟨Z2198,Z6182,Z2198,Z2198⟩⟩,⟨⟨Z194,(R Z3237 u61 61),(R (R Z7188 u16 16) u80 80),Z194⟩,⟨(R u20 Z999 20),Z4356,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1552 u126 126),Z5489,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2328 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3510,(R (R Z7436 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1160,(R Z4707 u127 127),Z1160,Z1160⟩,⟨(R u100 Z1800 100),(R Z5697 u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2519 113),Z6484,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z543,Z3718,Z7612,Z543⟩,⟨Z1304,Z4916,Z1304,Z1304⟩,⟨(R u103 Z2021 103),Z6014,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2748 62),Z6713,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2946,(R (R Z6941 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z4108,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u124 Z1446 124),(R Z5186 u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2242,Z6222,Z2242,Z2242⟩⟩,⟨⟨Z259,Z3326,Z7221,Z259⟩,⟨Z1042,(R Z4466 u127 127),Z1042,Z1042⟩,⟨(R u93 Z1591 93),Z5533,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),Z6368,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z463,Z3566,(R (R Z7463 u16 16) u80 80),Z463⟩,⟨Z1186,(R (R Z4767 u72 72) u127 127),Z1186,Z1186⟩,⟨(R u100 Z1859 100),Z5797,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2553 113),Z6524,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z562,Z3760,Z7800,Z562⟩,⟨Z1333,Z4975,Z1333,Z1333⟩,⟨(R Z2054 u39 39),Z6054,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2784 u126 126),Z6740,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3018,Z7009,(R u65 Z68 65)⟩,⟨Z908,Z4172,Z908,Z908⟩,⟨(R u93 Z1485 93),Z5280,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,Z6266,Z2275,Z2275⟩⟩,⟨⟨Z293,Z3392,(R (R Z7398 u16 16) u80 80),Z293⟩,⟨Z1114,Z4540,Z1114,Z1114⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5576 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6414,Z2435,Z2435⟩⟩,⟨⟨Z492,Z3615,Z7495,Z492⟩,⟨(R u20 Z1206 20),(R Z4822 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z1906 109),(R Z5856 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z6560,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3816,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1357,Z5008,Z1357,Z1357⟩,⟨(R u109 Z2115 109),Z6088,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2832 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3092 124),(R (R Z7076 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z979,(R Z4252 u127 127),Z979,Z979⟩,⟨(R u29 Z1501 29),Z5426,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2310 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u103 Z342 103),Z3452,(R (R Z7416 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1138,Z4652,Z1138,Z1138⟩,⟨(R u100 Z1751 100),(R Z5637 u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2496 49),Z6450,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z511,Z3651,Z7546,Z511⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4870 u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1947,Z5980,Z1947,Z1947⟩,⟨(R u124 Z2665 124),Z6636,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z615,Z3873,Z615,Z615⟩,⟨Z1386,Z5068,Z1386,Z1386⟩,⟨Z2160,Z6130,Z2160,Z2160⟩,⟨(R u64 Z2854 64),Z6812,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2891 u128 128),Z6893,(R u65 Z22 65)⟩,⟨(R Z721 u80 80),(R Z4031 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1416,(R Z5147 u127 127),Z1416,Z1416⟩,⟨Z2211,Z6190,Z2211,Z2211⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3272 64),(R (R Z7192 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u20 Z1003 20),Z4402,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u29 Z1556 29),Z5495,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6338 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z378 u16 16),Z3528,(R (R Z7441 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1169,(R Z4720 u127 127),Z1169,Z1169⟩,⟨(R u100 Z1847 100),Z5720,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2524 49),Z6494,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z547,Z3726,Z7637,Z547⟩,⟨Z1311,Z4932,Z1311,Z1311⟩,⟨(R u103 Z2026 103),Z6022,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 Z2754 62),Z6719,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u62 Z2965 62),Z6952,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4122,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u124 Z1455 124),Z5218,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2255,(R (R Z6236 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z263,Z3335,(R (R Z7296 u16 16) u80 80),Z263⟩,⟨(R u93 Z1070 93),Z4490,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u64 Z1613 64),Z5538,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u45 Z2383 45),Z6382,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z472,Z3574,(R (R Z7469 u16 16) u80 80),Z472⟩,⟨Z1193,(R (R Z4783 u72 72) u127 127),Z1193,Z1193⟩,⟨(R u100 Z1863 100),Z5803,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2557 113),Z6536,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z567,Z3767,Z567,Z567⟩,⟨Z1344,Z4984,Z1344,Z1344⟩,⟨(R u103 Z2059 103),Z6062,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2796,(R (R Z6764 u16 16) u80 80),Z2796,Z2796⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3028 124),Z7042,Z88⟩,⟨(R Z930 u84 84),Z4194,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1489 93),Z5293,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2280 124),Z6276,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R Z297 u72 72),Z3397,(R (R Z7402 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1119,Z4593,Z1119,Z1119⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5587,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u64 Z2452 64),Z6424,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z499,Z3620,Z7503,Z499⟩,⟨Z1211,(R Z4834 u72 72),Z1211,Z1211⟩,⟨Z1925,Z5956,Z1925,Z1925⟩,⟨(R u113 Z2605 113),Z6578,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z594,Z3823,Z594,Z594⟩,⟨Z1362,(R Z5028 u127 127),Z1362,Z1362⟩,⟨(R u109 Z2128 109),Z6096,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2842 64),Z6793,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u124 Z3099 124) u128 128),Z7089,(R u65 Z126 65)⟩,⟨(R Z985 u84 84),Z4322,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1505 29),(R Z5442 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3458,(R (R Z7420 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1143,(R Z4672 u127 127),Z1143,Z1143⟩,⟨Z1755,Z5643,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6458,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z519,Z3674,Z7567,Z519⟩,⟨(R u29 Z1255 29),(R Z4883 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1966,Z5988,Z1966,Z1966⟩,⟨Z2681,Z6644,Z2681,Z2681⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3877,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1395,Z5096,Z1395,Z1395⟩,⟨Z2177,Z6144,Z2177,Z2177⟩,⟨Z2859,Z6821,Z2859,Z2859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2872,Z6832,(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z3882,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1404,Z5106,Z1404,Z1404⟩,⟨Z2185,Z6156,Z2185,Z2185⟩⟩,⟨⟨Z139,(R (R u124 Z3104 124) u128 128),Z7118,Z139⟩,⟨(R u20 Z992 20),Z4342,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5460,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2320 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z359,Z3465,(R (R Z7426 u16 16) u80 80),Z359⟩,⟨Z1148,(R Z4691 u127 127),Z1148,Z1148⟩,⟨(R (R Z1787 u36 36) u39 39),Z5675,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2512 113),Z6470,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z529,Z3691,Z7582,Z529⟩,⟨Z1278,(R Z4890 u72 72),Z1278,Z1278⟩,⟨Z1974,Z5998,Z1974,Z1974⟩,⟨(R u113 Z2714 113),Z6660,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u113 Z2921 113),(R (R Z6934 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R (R Z4048 u72 72) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1425,Z5173,Z1425,Z1425⟩,⟨Z2235,Z6206,Z2235,Z2235⟩⟩,⟨⟨Z247,Z3318,(R (R Z7200 u16 16) u80 80),Z247⟩,⟨(R u20 Z1008 20),(R Z4420 u127 127),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u29 Z1567 29),Z5510,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6350,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z440 65),Z3538,(R (R Z7448 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1175,(R Z4745 u72 72),Z1175,Z1175⟩,⟨(R u100 Z1852 100),(R Z5737 u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2530 49),Z6506,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z555,Z3735,Z7706,Z555⟩,⟨Z1322,Z4960,Z1322,Z1322⟩,⟨Z2044,Z6036,Z2044,Z2044⟩,⟨Z2772,Z6726,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z2987 124),Z6968,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4138,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1471 29),Z5243,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2268 u36 36) u60 60),Z6248,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩⟩,⟨⟨Z270,Z3353,(R (R Z7302 u16 16) u80 80),Z270⟩,⟨Z1091,(R Z4512 u127 127),Z1091,Z1091⟩,⟨Z1643,(R Z5558 u127 127),Z1643,Z1643⟩,⟨(R u45 Z2398 45),Z6402,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z482,Z3589,(R (R Z7481 u16 16) u80 80),Z482⟩,⟨Z1198,(R Z4808 u72 72),Z1198,Z1198⟩,⟨(R u100 Z1868 100),Z5838,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2577 49),Z6546,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z575,Z3794,Z575,Z575⟩,⟨Z1350,Z4995,Z1350,Z1350⟩,⟨(R u100 Z2068 100),Z6074,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2813 u39 39),(R (R Z6781 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3051 u127 127),(R (R Z7069 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z936,Z4227,Z936,Z936⟩,⟨(R u93 Z1494 93),(R Z5302 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2287 124),Z6286,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z305,Z3430,(R (R Z7407 u16 16) u80 80),Z305⟩,⟨Z1127,Z4603,Z1127,Z1127⟩,⟨(R Z1733 u36 36),Z5604,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6434,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z504,Z3639,Z7515,Z504⟩,⟨(R u20 Z1218 20),(R (R Z4848 u72 72) u127 127),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1934,Z5966,Z1934,Z1934⟩,⟨(R u113 Z2616 113),Z6592,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z605,Z3852,Z605,Z605⟩,⟨Z1374,Z5042,Z1374,Z1374⟩,⟨Z2150,(R (R Z6112 u16 16) u80 80),Z2150,Z2150⟩,⟨Z2847,Z6800,Z2847,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2879,Z6841,(R u1 Z9 1)⟩,⟨(R Z695 u16 16),Z3958,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1409,Z5123,Z1409,Z1409⟩,⟨Z2189,Z6172,Z2189,Z2189⟩⟩,⟨⟨(R u100 Z176 100),(R u62 (R Z3183 u61 61) 62),(R (R Z7173 u16 16) u80 80),(R u100 Z176 100)⟩,⟨(R u20 Z996 20),Z4351,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1531 93),Z5476,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z366,Z3506,(R (R Z7431 u16 16) u80 80),Z366⟩,⟨Z1154,Z4695,Z1154,Z1154⟩,⟨(R u103 (R u100 Z1797 100) 103),(R Z5692 u127 127),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2516 113),Z6478,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z539,Z3713,Z7605,Z539⟩,⟨(R u93 Z1292 93),(R (R Z4900 u72 72) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2010 103),Z6008,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2734,Z6680,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2934 113),(R (R Z6938 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),Z4102,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1442,Z5179,Z1442,Z1442⟩,⟨Z2239,Z6216,Z2239,Z2239⟩⟩,⟨⟨Z255,Z3323,Z7212,Z255⟩,⟨(R u20 Z1012 20),Z4450,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨(R u93 Z1581 93),Z5526,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),Z6358,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z455,Z3557,(R (R Z7459 u16 16) u80 80),Z455⟩,⟨Z1181,(R Z4762 u72 72),Z1181,Z1181⟩,⟨(R u100 Z1856 100),Z5743,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2550 113),Z6516,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z559,Z3756,Z7749,Z559⟩,⟨Z1329,Z4968,Z1329,Z1329⟩,⟨(R (R Z2051 u36 36) u39 39),Z6046,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R Z2781 u126 126),Z6734,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2999,Z6985,(R u65 Z65 65)⟩,⟨(R u20 Z896 20),Z4165,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u29 Z1478 29),Z5263,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2272,Z6256,Z2272,Z2272⟩⟩,⟨⟨Z290,Z3375,Z7330,Z290⟩,⟨Z1107,Z4535,Z1107,Z1107⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5571 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6408,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z488,Z3595,Z7490,Z488⟩,⟨(R u20 Z1202 20),(R Z4817 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z1894 u39 39),(R Z5846 u127 127),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2587 49),Z6554,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z585,Z3810,Z585,Z585⟩,⟨Z1354,Z5005,Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z6082,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2820,(R (R Z6785 u16 16) u80 80),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3086 124),(R (R Z7073 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z953,Z4236,Z953,Z953⟩,⟨(R u93 Z1498 93),Z5420,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3437,(R (R Z7412 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1134,(R Z4619 u127 127),Z1134,Z1134⟩,⟨Z1737,(R Z5624 u127 127),Z1737,Z1737⟩,⟨(R u49 Z2492 49),Z6442,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z508,Z3645,Z7519,Z508⟩,⟨Z1236,(R Z4855 u72 72),Z1236,Z1236⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨(R u124 Z2659 124),Z6622,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z612 u80 80),Z3861,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1383,(R Z5053 u127 127),Z1383,Z1383⟩,⟨Z2157,Z6122,Z2157,Z2157⟩,⟨(R u64 Z2851 64),Z6807,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2888 u128 128),Z6866,(R u65 Z19 65)⟩,⟨(R Z718 u80 80),(R Z4028 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1413,(R Z5137 u127 127),Z1413,Z1413⟩,⟨Z2199,Z6184,Z2199,Z2199⟩⟩,⟨⟨(R u1 Z195 1),(R u64 (R u62 Z3266 62) 64),(R (R Z7189 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u20 Z1000 20),(R Z4366 u127 127),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1553,Z5490,Z1553,Z1553⟩,⟨Z2329,(R (R Z6332 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R Z375 u16 16),Z3512,(R (R Z7437 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1161,(R Z4708 u127 127),Z1161,Z1161⟩,⟨(R u103 Z1808 103),Z5698,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2521 113),Z6485,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z544,Z3719,Z7615,Z544⟩,⟨Z1307,Z4917,Z1307,Z1307⟩,⟨(R u103 Z2022 103),Z6016,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 Z2749 62),(R (R Z6716 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u62 Z2952 62),(R (R Z6943 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z776,(R Z4117 u127 127),Z776,Z776⟩,⟨(R u124 Z1449 124),(R Z5189 u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2243,Z6224,Z2243,Z2243⟩⟩,⟨⟨Z260,Z3327,Z7243,Z260⟩,⟨(R u29 Z1044 29),(R Z4467 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u93 Z1593 93),Z5535,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),Z6374,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z465,Z3569,(R (R Z7465 u16 16) u80 80),Z465⟩,⟨Z1187,(R Z4778 u72 72),Z1187,Z1187⟩,⟨(R u100 Z1860 100),Z5798,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2554 113),Z6526,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z563,Z3761,Z7805,Z563⟩,⟨Z1335,(R Z4978 u127 127),Z1335,Z1335⟩,⟨(R (R Z2055 u36 36) u39 39),Z6056,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R Z2785 u126 126),Z6742,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3020 u60 60),Z7011,(R u65 Z69 65)⟩,⟨Z926,Z4176,Z926,Z926⟩,⟨(R u93 Z1486 93),Z5281,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6268,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩⟩,⟨⟨(R Z294 u72 72),Z3393,(R (R Z7399 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1116,(R Z4550 u127 127),Z1116,Z1116⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5577,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2440,Z6416,Z2440,Z2440⟩⟩,⟨⟨Z496,Z3616,Z7496,Z496⟩,⟨(R u20 Z1207 20),(R (R Z4825 u72 72) u127 127),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5859 u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2602 113),Z6562,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3817,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1358,(R Z5011 u127 127),Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z6090,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2835 u127 127),(R (R Z6789 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3093 124),(R (R Z7079 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z980,Z4314,Z980,Z980⟩,⟨(R u29 Z1502 29),(R Z5430 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6306 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z343,Z3454,(R (R Z7417 u16 16) u80 80),Z343⟩,⟨Z1139,Z4655,Z1139,Z1139⟩,⟨(R u100 Z1752 100),Z5638,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2499 49),Z6452,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z512,Z3665,Z7552,Z512⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4871 u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1948,Z5982,Z1948,Z1948⟩,⟨(R u100 Z2666 100),Z6638,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R Z616 u80 80),Z3874,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1388,Z5069,Z1388,Z1388⟩,⟨Z2161,Z6132,Z2161,Z2161⟩,⟨Z2856,Z6813,Z2856,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2892 u128 128),(R (R Z6902 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z722,(R Z4032 u72 72),Z722,Z722⟩,⟨(R u20 Z1418 20),Z5159,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2212,Z6192,Z2212,Z2212⟩⟩,⟨⟨(R u65 Z227 65),(R u64 (R u62 Z3278 62) 64),(R (R Z7194 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u20 Z1004 20),Z4403,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u29 Z1557 29),(R Z5498 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2333 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3530,(R (R Z7442 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1170,(R Z4733 u72 72),Z1170,Z1170⟩,⟨(R u100 Z1848 100),(R Z5724 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2525 49),Z6496,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z548,Z3729,Z7638,Z548⟩,⟨Z1315,Z4933,Z1315,Z1315⟩,⟨(R u103 Z2027 103),Z6024,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2757,Z6721,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2970 u60 60),Z6953,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4123,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u124 Z1458 124),(R Z5221 u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6238,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩⟩,⟨⟨Z264,Z3337,(R (R Z7297 u16 16) u80 80),Z264⟩,⟨(R u93 Z1076 93),Z4492,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u64 Z1615 64),(R Z5541 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u45 Z2385 45),Z6386,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z475,Z3575,(R (R Z7471 u16 16) u80 80),Z475⟩,⟨Z1194,(R Z4799 u72 72),Z1194,Z1194⟩,⟨(R u100 Z1864 100),(R Z5806 u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2558 113),Z6538,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z568,Z3769,Z568,Z568⟩,⟨Z1346,Z4986,Z1346,Z1346⟩,⟨(R u103 (R u100 Z2061 100) 103),Z6064,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨Z2802,Z6768,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3029 124),(R (R Z7053 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z931 u84 84),Z4198,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1490 93),Z5294,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6278,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩⟩,⟨⟨(R Z299 u72 72),Z3412,(R (R Z7403 u16 16) u80 80),(R Z299 u72 72)⟩,⟨Z1120,Z4594,Z1120,Z1120⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5593,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2457 u16 16),Z6426,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z500,Z3632,Z7506,Z500⟩,⟨(R u20 Z1212 20),(R (R Z4837 u72 72) u127 127),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1927,Z5958,Z1927,Z1927⟩,⟨(R u113 Z2612 113),Z6580,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z595,Z3830,Z595,Z595⟩,⟨Z1363,Z5036,Z1363,Z1363⟩,⟨Z2136,Z6102,Z2136,Z2136⟩,⟨Z2843,Z6794,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u124 Z3100 124) u128 128),Z7097,(R u65 Z127 65)⟩,⟨(R Z986 u84 84),Z4326,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1506 29),Z5449,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3460,(R (R Z7421 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1144,Z4673,Z1144,Z1144⟩,⟨Z1756,(R Z5646 u127 127),Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6460,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z520,Z3675,Z7572,Z520⟩,⟨(R u29 Z1260 29),(R Z4884 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,Z5990,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6648,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3878,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1396,Z5097,Z1396,Z1396⟩,⟨Z2179,Z6146,Z2179,Z2179⟩,⟨(R u64 Z2860 64),Z6823,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2873,Z6833,(R u1 Z5 1)⟩,⟨Z671,Z3883,Z671,Z671⟩,⟨Z1406,Z5110,Z1406,Z1406⟩,⟨Z2186,Z6158,Z2186,Z2186⟩⟩,⟨⟨Z141,(R u109 (R u93 Z3150 93) 109),Z7121,Z141⟩,⟨(R u20 Z993 20),Z4345,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1527 93),(R Z5463 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z360,Z3467,(R (R Z7427 u16 16) u80 80),Z360⟩,⟨Z1149,(R Z4692 u127 127),Z1149,Z1149⟩,⟨(R (R Z1788 u36 36) u39 39),Z5676,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2513 113),Z6472,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z530,Z3707,Z7583,Z530⟩,⟨(R u93 Z1281 93),(R (R Z4893 u72 72) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6002,Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6664,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u113 Z2927 113),(R (R Z6935 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z4050,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u20 Z1427 20),Z5174,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2236,Z6208,Z2236,Z2236⟩⟩,⟨⟨Z249,Z3319,Z7203,Z249⟩,⟨(R u20 Z1009 20),Z4426,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u29 Z1568 29),Z5516,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),Z6353,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3539,(R (R Z7450 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1178,(R Z4746 u72 72),Z1178,Z1178⟩,⟨(R u100 Z1853 100),Z5738,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2531 49),Z6508,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z556,Z3737,Z7718,Z556⟩,⟨Z1323,Z4961,Z1323,Z1323⟩,⟨Z2045,Z6038,Z2045,Z2045⟩,⟨Z2773,Z6729,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z2988 124),Z6969,(R u65 Z62 65)⟩,⟨Z883,Z4142,Z883,Z883⟩,⟨(R u29 Z1473 29),(R Z5246 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2269,Z6250,Z2269,Z2269⟩⟩,⟨⟨Z281,Z3355,(R (R Z7305 u16 16) u80 80),Z281⟩,⟨Z1095,Z4527,Z1095,Z1095⟩,⟨(R Z1653 u80 80),Z5566,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2409 109),Z6404,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z483,Z3591,(R (R Z7484 u16 16) u80 80),Z483⟩,⟨Z1199,(R Z4809 u72 72),Z1199,Z1199⟩,⟨(R u100 Z1869 100),Z5839,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u49 Z2578 49),Z6548,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z579,Z3795,Z579,Z579⟩,⟨Z1351,Z4996,Z1351,Z1351⟩,⟨Z2070,Z6076,Z2070,Z2070⟩,⟨(R u103 Z2816 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3080 124),(R (R Z7070 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u20 Z941 20),Z4229,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1495 93),Z5303,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 (R u100 Z2288 100) 124),(R (R Z6293 u16 16) u80 80),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩⟩,⟨⟨Z306,Z3432,(R (R Z7408 u16 16) u80 80),Z306⟩,⟨Z1128,Z4604,Z1128,Z1128⟩,⟨(R Z1734 u36 36),(R Z5607 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6436,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z505,Z3641,Z7516,Z505⟩,⟨(R u20 Z1220 20),(R Z4852 u72 72),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1936,Z5968,Z1936,Z1936⟩,⟨(R u113 Z2617 113),Z6602,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z606,Z3854,Z606,Z606⟩,⟨Z1380,(R Z5046 u127 127),Z1380,Z1380⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u64 Z2848 64),Z6801,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2882,Z6849,(R u1 Z10 1)⟩,⟨Z696,(R Z3992 u72 72),Z696,Z696⟩,⟨Z1410,(R Z5126 u127 127),Z1410,Z1410⟩,⟨Z2193,(R (R Z6174 u16 16) u80 80),Z2193,Z2193⟩⟩,⟨⟨(R u100 Z182 100),(R u64 Z3216 64),Z7177,(R u100 Z182 100)⟩,⟨(R u20 Z997 20),Z4352,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1532 93),Z5477,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z369,Z3508,(R (R Z7432 u16 16) u80 80),Z369⟩,⟨Z1155,Z4696,Z1155,Z1155⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5693,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2517 113),Z6480,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z541,Z3715,Z7606,Z541⟩,⟨(R u93 Z1293 93),Z4906,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2013 103),Z6010,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2742 62),Z6692,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2939 113),(R (R Z6939 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),Z4103,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u124 Z1443 124),(R Z5182 u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2240,Z6218,Z2240,Z2240⟩⟩,⟨⟨Z256,Z3324,Z7213,Z256⟩,⟨(R u20 Z1014 20),Z4451,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u93 Z1582 93),Z5527,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z6362,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z459,Z3563,(R (R Z7461 u16 16) u80 80),Z459⟩,⟨Z1182,(R Z4763 u72 72),Z1182,Z1182⟩,⟨(R u100 Z1857 100),(R Z5746 u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2551 113),Z6518,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z560,Z3758,Z7754,Z560⟩,⟨Z1330,Z4973,Z1330,Z1330⟩,⟨(R (R Z2052 u36 36) u39 39),Z6050,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R Z2782 u126 126),Z6736,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3011,Z6989,(R u65 Z66 65)⟩,⟨(R u20 Z897 20),Z4169,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5264,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u100 Z2273 100),Z6258,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨Z291,Z3382,Z7346,Z291⟩,⟨Z1108,Z4536,Z1108,Z1108⟩,⟨(R (R Z1657 u80 80) u128 128),Z5572,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u109 Z2421 109),Z6410,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z489,Z3613,Z7491,Z489⟩,⟨Z1203,(R Z4820 u72 72),Z1203,Z1203⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5849 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2589 49),Z6556,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3811,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1355,Z5006,Z1355,Z1355⟩,⟨(R u45 Z2090 45),Z6084,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u103 Z2823 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3087 124),(R (R Z7074 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z954,(R Z4250 u127 127),Z954,Z954⟩,⟨(R u93 Z1499 93),Z5422,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2303 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z340,Z3439,(R (R Z7413 u16 16) u80 80),Z340⟩,⟨Z1135,(R Z4620 u127 127),Z1135,Z1135⟩,⟨(R u100 Z1749 100),Z5633,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2494 49),Z6444,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z509,Z3647,Z7520,Z509⟩,⟨Z1242,(R (R Z4858 u72 72) u127 127),Z1242,Z1242⟩,⟨Z1945,Z5977,Z1945,Z1945⟩,⟨(R u100 Z2660 100),Z6630,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R Z613 u80 80),Z3866,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1384,Z5058,Z1384,Z1384⟩,⟨Z2158,Z6124,Z2158,Z2158⟩,⟨Z2852,Z6808,Z2852,Z2852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2889,(R (R Z6886 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R Z4029 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1414,Z5139,Z1414,Z1414⟩,⟨Z2209,Z6186,Z2209,Z2209⟩⟩,⟨⟨(R u1 Z207 1),(R u64 (R u62 Z3267 62) 64),(R (R Z7190 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u20 Z1001 20),(R Z4367 u127 127),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u29 Z1554 29),(R Z5493 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z376,Z3514,(R (R Z7438 u16 16) u80 80),Z376⟩,⟨Z1164,(R Z4718 u127 127),Z1164,Z1164⟩,⟨(R u103 Z1809 103),(R Z5701 u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2522,Z6486,Z2522,Z2522⟩⟩,⟨⟨Z545,Z3722,Z7618,Z545⟩,⟨Z1309,(R Z4920 u127 127),Z1309,Z1309⟩,⟨(R u103 Z2024 103),Z6018,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 Z2751 62),Z6717,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 Z2953 62),(R (R Z6944 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4119 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1451,Z5213,Z1451,Z1451⟩,⟨Z2246,Z6226,Z2246,Z2246⟩⟩,⟨⟨Z261,Z3328,(R (R Z7293 u16 16) u80 80),Z261⟩,⟨(R u29 Z1056 29),Z4471,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1604 u127 127),Z5536,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2381 u126 126),Z6376,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z466,Z3570,(R (R Z7466 u16 16) u80 80),Z466⟩,⟨Z1191,(R Z4779 u72 72),Z1191,Z1191⟩,⟨(R u100 Z1861 100),(R Z5801 u127 127),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2555 113),Z6528,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z564,Z3763,Z564,Z564⟩,⟨Z1341,Z4979,Z1341,Z1341⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6058,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨(R Z2786 u126 126),Z6748,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3023 u60 60),Z7017,(R u65 Z70 65)⟩,⟨Z927,(R Z4187 u127 127),Z927,Z927⟩,⟨(R u93 Z1487 93),(R Z5284 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u100 Z2277 100),Z6270,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R Z295 u72 72),Z3394,(R (R Z7400 u16 16) u80 80),(R Z295 u72 72)⟩,⟨Z1117,(R Z4551 u127 127),Z1117,Z1117⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5580 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2441 64),Z6418,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z497,Z3617,Z7498,Z497⟩,⟨(R u20 Z1208 20),(R Z4832 u72 72),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5865 u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2603 113),Z6564,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3818,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1359,Z5024,Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z6092,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,(R (R Z6790 u16 16) u80 80),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3094 124),(R (R Z7080 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z983 u84 84),Z4316,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1503 29),Z5436,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2313 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3455,(R (R Z7418 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1140,Z4656,Z1140,Z1140⟩,⟨(R u100 Z1753 100),Z5639,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2505 49),Z6454,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z515,Z3671,Z7553,Z515⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4872 u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1949,Z5984,Z1949,Z1949⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6640,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨(R Z617 u80 80),Z3875,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1391,(R Z5072 u127 127),Z1391,Z1391⟩,⟨Z2162,Z6136,Z2162,Z2162⟩,⟨(R u64 Z2857 64),Z6815,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2893,Z6924,(R u65 Z24 65)⟩,⟨Z724,(R Z4036 u72 72),Z724,Z724⟩,⟨Z1419,Z5160,Z1419,Z1419⟩,⟨Z2215,Z6194,Z2215,Z2215⟩⟩,⟨⟨(R u65 Z232 65),(R u64 (R u62 Z3279 62) 64),(R (R Z7195 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u20 Z1005 20),Z4404,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u29 Z1564 29),Z5499,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z406,Z3531,(R (R Z7444 u16 16) u80 80),Z406⟩,⟨Z1171,(R Z4736 u72 72),Z1171,Z1171⟩,⟨(R u100 Z1849 100),Z5732,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2526 49),Z6498,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z550,Z3730,Z7640,Z550⟩,⟨Z1316,(R Z4936 u127 127),Z1316,Z1316⟩,⟨(R u103 Z2028 103),Z6030,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2763,Z6723,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z2975 124),Z6960,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4130,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1460 u84 84),Z5230,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2265 u60 60),Z6242,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z265,Z3339,(R (R Z7298 u16 16) u80 80),Z265⟩,⟨(R u93 Z1077 93),Z4495,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u64 Z1624 64),Z5552,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2386 45),Z6390,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z476,Z3577,(R (R Z7472 u16 16) u80 80),Z476⟩,⟨Z1195,(R Z4802 u72 72),Z1195,Z1195⟩,⟨(R u100 Z1865 100),Z5807,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2574,Z6540,Z2574,Z2574⟩⟩,⟨⟨Z569,Z3773,Z569,Z569⟩,⟨Z1347,Z4987,Z1347,Z1347⟩,⟨(R u103 (R u100 Z2062 100) 103),Z6066,(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,⟨Z2805,Z6772,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3033 124),Z7057,(R u1 Z90 1)⟩,⟨(R Z932 u84 84),Z4203,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1491 93),(R Z5297 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u100 Z2283 100),Z6280,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z300,Z3417,(R (R Z7404 u16 16) u80 80),Z300⟩,⟨Z1121,Z4595,Z1121,Z1121⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5594,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2482 u128 128),Z6428,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z501,Z3633,Z7507,Z501⟩,⟨(R u20 Z1213 20),(R Z4843 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1928,Z5960,Z1928,Z1928⟩,⟨(R u113 Z2613 113),Z6584,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z599,Z3843,Z599,Z599⟩,⟨Z1368,Z5037,Z1368,Z1368⟩,⟨Z2138,Z6106,Z2138,Z2138⟩,⟨Z2844,Z6795,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u124 Z3101 124) u128 128),Z7100,(R u65 Z128 65)⟩,⟨Z988,Z4333,Z988,Z988⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5450,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2317 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z354,Z3462,(R (R Z7423 u16 16) u80 80),Z354⟩,⟨Z1145,Z4675,Z1145,Z1145⟩,⟨Z1763,(R Z5649 u127 127),Z1763,Z1763⟩,⟨(R u113 Z2509 113),Z6462,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z522,Z3677,Z7578,Z522⟩,⟨(R u29 Z1261 29),(R Z4885 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1971,Z5992,Z1971,Z1971⟩,⟨(R u49 Z2693 49),Z6654,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3879,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1401,Z5098,Z1401,Z1401⟩,⟨Z2182,Z6148,Z2182,Z2182⟩,⟨Z2867,Z6824,Z2867,Z2867⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2876,Z6834,(R u1 Z6 1)⟩,⟨(R Z692 u16 16),Z3884,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1407,(R Z5114 u127 127),Z1407,Z1407⟩,⟨Z2187,Z6160,Z2187,Z2187⟩⟩,⟨⟨(R u20 Z158 20),(R u109 (R u93 Z3151 93) 109),Z7122,(R u20 Z158 20)⟩,⟨(R u20 Z994 20),Z4348,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1528 93),Z5474,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z363,Z3495,(R (R Z7428 u16 16) u80 80),Z363⟩,⟨Z1151,Z4693,Z1151,Z1151⟩,⟨(R Z1789 u36 36),(R Z5679 u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2514 113),Z6474,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z531,Z3708,Z7585,Z531⟩,⟨(R u93 Z1286 93),(R Z4894 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6004,Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z6666,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u113 Z2928 113),(R (R Z6936 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z4062,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u20 Z1430 20),(R Z5177 u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2237,Z6210,Z2237,Z2237⟩⟩,⟨⟨Z250,Z3320,Z7204,Z250⟩,⟨(R u20 Z1010 20),Z4427,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u29 Z1569 29),(R Z5520 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6354,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z446 65),Z3540,(R (R Z7451 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1179,(R Z4747 u72 72),Z1179,Z1179⟩,⟨(R u100 Z1854 100),Z5739,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2532 49),Z6510,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z557,Z3739,Z7734,Z557⟩,⟨Z1327,Z4962,Z1327,Z1327⟩,⟨Z2046,(R (R Z6042 u16 16) u80 80),Z2046,Z2046⟩,⟨Z2776,Z6732,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2992,Z6974,(R u65 Z63 65)⟩,⟨(R u20 Z894 20),Z4143,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1474 29),Z5253,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u100 Z2270 100),Z6252,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨Z282,Z3359,Z7321,Z282⟩,⟨Z1098,Z4533,Z1098,Z1098⟩,⟨(R Z1654 u128 128),Z5567,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6405,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z485,Z3593,(R (R Z7486 u16 16) u80 80),Z485⟩,⟨Z1200,(R (R Z4812 u72 72) u127 127),Z1200,Z1200⟩,⟨(R u100 Z1870 100),(R Z5842 u127 127),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u49 Z2579 49),Z6550,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z580,Z3797,Z580,Z580⟩,⟨Z1352,Z4997,Z1352,Z1352⟩,⟨(R u100 Z2073 100),Z6078,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2817,(R (R Z6783 u16 16) u80 80),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3081 124),(R (R Z7071 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u20 Z942 20),Z4234,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u93 Z1496 93),(R Z5306 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z308,Z3433,(R (R Z7409 u16 16) u80 80),Z308⟩,⟨Z1132,Z4605,Z1132,Z1132⟩,⟨(R Z1735 u36 36),Z5620,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6438,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z506,Z3642,Z7517,Z506⟩,⟨Z1229,(R Z4853 u72 72),Z1229,Z1229⟩,⟨Z1937,(R (R Z5970 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2628,Z6606,Z2628,Z2628⟩⟩,⟨⟨Z607,Z3855,Z607,Z607⟩,⟨Z1381,Z5047,Z1381,Z1381⟩,⟨Z2152,Z6118,Z2152,Z2152⟩,⟨(R u64 Z2849 64),Z6803,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2885,Z6863,(R u1 Z12 1)⟩,⟨Z714,(R Z4016 u72 72),Z714,Z714⟩,⟨Z1411,Z5133,Z1411,Z1411⟩,⟨Z2197,Z6178,Z2197,Z2197⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R u64 Z3217 64),Z7181,(R (R Z188 u72 72) u84 84)⟩,⟨(R u20 Z998 20),Z4354,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1534 93),(R Z5480 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z372,Z3509,(R (R Z7434 u16 16) u80 80),Z372⟩,⟨Z1158,(R Z4706 u127 127),Z1158,Z1158⟩,⟨(R u100 Z1799 100),Z5694,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2518 113),Z6482,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z542,Z3716,Z7609,Z542⟩,⟨(R u93 Z1299 93),Z4915,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2016 103),Z6012,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 Z2743 62),Z6694,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩⟩,⟨⟨⟨Z35,Z2942,(R (R Z6940 u16 16) u80 80),Z35⟩,⟨(R Z773 u80 80),Z4104,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1445,Z5183,Z1445,Z1445⟩,⟨Z2241,Z6220,Z2241,Z2241⟩⟩,⟨⟨Z258,Z3325,Z7215,Z258⟩,⟨(R u20 Z1015 20),Z4452,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u93 Z1590 93),(R Z5531 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z6366,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z460,Z3564,(R (R Z7462 u16 16) u80 80),Z460⟩,⟨Z1184,(R Z4764 u72 72),Z1184,Z1184⟩,⟨(R u100 Z1858 100),(R Z5749 u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2552 113),Z6520,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z561,Z3759,Z7798,Z561⟩,⟨Z1332,Z4974,Z1332,Z1332⟩,⟨(R (R Z2053 u36 36) u39 39),Z6052,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2783,Z6737,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3012,Z6994,(R u65 Z67 65)⟩,⟨Z901,Z4171,Z901,Z901⟩,⟨(R u93 Z1484 93),(R Z5267 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2274 124),Z6262,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z292,Z3385,Z7380,Z292⟩,⟨Z1111,Z4539,Z1111,Z1111⟩,⟨(R (R Z1658 u80 80) u128 128),Z5573,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6412,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z491,Z3614,Z7494,Z491⟩,⟨Z1204,(R Z4821 u72 72),Z1204,Z1204⟩,⟨(R u109 Z1905 109),Z5853,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z6558,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3813,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1356,Z5007,Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z6086,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2829 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3088 124),(R (R Z7075 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z962,(R Z4251 u127 127),Z962,Z962⟩,⟨Z1500,Z5425,Z1500,Z1500⟩,⟨(R u45 Z2308 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u103 Z341 103),Z3451,(R (R Z7415 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1137,Z4649,Z1137,Z1137⟩,⟨(R u100 Z1750 100),Z5634,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2495 49),Z6449,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z510,Z3649,Z7533,Z510⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4869 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1946,Z5978,Z1946,Z1946⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6632,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨(R Z614 u80 80),Z3868,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1385,Z5064,Z1385,Z1385⟩,⟨Z2159,Z6126,Z2159,Z2159⟩,⟨Z2853,Z6811,Z2853,Z2853⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2890 u128 128),Z6889,(R u65 Z21 65)⟩,⟨(R Z720 u80 80),(R Z4030 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u20 Z1415 20),Z5143,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2210,Z6188,Z2210,Z2210⟩⟩,⟨⟨(R u65 Z221 65),(R u64 (R u62 Z3268 62) 64),(R (R Z7191 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u20 Z1002 20),(R Z4368 u127 127),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u29 Z1555 29),Z5494,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3527,(R (R Z7439 u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1167,(R Z4719 u127 127),Z1167,Z1167⟩,⟨(R u100 Z1846 100),(R Z5704 u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2523 49),Z6488,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z546,Z3725,Z7636,Z546⟩,⟨Z1310,Z4931,Z1310,Z1310⟩,⟨(R u103 Z2025 103),Z6020,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u62 Z2752 62),Z6718,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 Z2964 62),Z6948,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4120 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1452 124),Z5217,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2249,(R (R Z6234 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z262,Z3333,(R (R Z7295 u16 16) u80 80),Z262⟩,⟨(R u29 Z1057 29),Z4487,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1606,Z5537,Z1606,Z1606⟩,⟨Z2382,Z6378,Z2382,Z2382⟩⟩,⟨⟨Z471,Z3572,(R (R Z7468 u16 16) u80 80),Z471⟩,⟨Z1192,(R Z4780 u72 72),Z1192,Z1192⟩,⟨(R u100 Z1862 100),Z5802,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2556 113),Z6534,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z565,Z3765,Z565,Z565⟩,⟨Z1342,Z4980,Z1342,Z1342⟩,⟨(R u103 Z2058 103),Z6060,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2787,(R (R Z6749 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3025,Z7025,(R u65 Z71 65)⟩,⟨Z929,(R Z4188 u127 127),Z929,Z929⟩,⟨(R u93 Z1488 93),Z5292,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 Z2278 124),Z6272,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3395,(R (R Z7401 u16 16) u80 80),(R Z296 u72 72)⟩,⟨Z1118,(R Z4552 u127 127),Z1118,Z1118⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5583 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2443 64),Z6422,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z498,Z3619,Z7501,Z498⟩,⟨Z1209,(R Z4833 u72 72),Z1209,Z1209⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z6576,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z593,Z3821,Z593,Z593⟩,⟨Z1360,Z5025,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6094,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R (R Z6791 u16 16) u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3098 124),Z7084,(R u65 Z125 65)⟩,⟨(R Z984 u84 84),Z4318,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5438,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2314 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3456,(R (R Z7419 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1142,(R Z4671 u127 127),Z1142,Z1142⟩,⟨(R u100 Z1754 100),(R Z5642 u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2506 113),Z6456,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z518,Z3672,Z7558,Z518⟩,⟨Z1254,(R (R Z4875 u72 72) u127 127),Z1254,Z1254⟩,⟨Z1950,Z5986,Z1950,Z1950⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6642,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨Z1394,Z5093,Z1394,Z1394⟩,⟨Z2170,Z6142,Z2170,Z2170⟩,⟨(R u64 Z2858 64),Z6818,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u49 Z2895 49),(R (R Z6932 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z741,(R (R Z4046 u72 72) u127 127),Z741,Z741⟩,⟨(R u20 Z1421 20),Z5161,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2224,Z6198,Z2224,Z2224⟩⟩,⟨⟨(R u65 Z233 65),(R u64 (R u62 Z3280 62) 64),(R (R Z7198 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u20 Z1006 20),(R Z4418 u127 127),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u29 Z1565 29),(R Z5502 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6344 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u1 Z408 1),Z3533,(R (R Z7445 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1172,(R Z4739 u72 72),Z1172,Z1172⟩,⟨(R u100 Z1850 100),Z5733,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2527 49),Z6500,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z551,Z3732,Z7692,Z551⟩,⟨Z1317,Z4957,Z1317,Z1317⟩,⟨(R u103 Z2029 103),Z6032,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2764,Z6724,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z2976 124),Z6961,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4132,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1469 29),(R Z5234 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6244,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩⟩,⟨⟨Z267,Z3351,(R (R Z7299 u16 16) u80 80),Z267⟩,⟨(R u93 Z1082 93),Z4496,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1627 u16 16),Z5554,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2394 45),Z6394,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z478,Z3578,(R (R Z7474 u16 16) u80 80),Z478⟩,⟨Z1196,(R Z4804 u72 72),Z1196,Z1196⟩,⟨(R u100 Z1866 100),(R Z5810 u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2575,Z6542,Z2575,Z2575⟩⟩,⟨⟨Z573,Z3774,Z573,Z573⟩,⟨Z1348,(R Z4990 u127 127),Z1348,Z1348⟩,⟨(R u103 Z2064 103),Z6068,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2809,(R (R Z6779 u16 16) u80 80),Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3034 124),Z7062,(R u1 Z91 1)⟩,⟨(R Z933 u84 84),Z4206,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1492 93),Z5298,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 Z2284 124),Z6282,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z302,Z3422,(R (R Z7405 u16 16) u80 80),Z302⟩,⟨Z1122,Z4596,Z1122,Z1122⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5597 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2483 u80 80),Z6430,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z502,Z3635,Z7509,Z502⟩,⟨(R u20 Z1214 20),(R Z4844 u72 72),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1930,Z5962,Z1930,Z1930⟩,⟨(R u113 Z2614 113),Z6586,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z600,Z3847,Z600,Z600⟩,⟨Z1369,Z5038,Z1369,Z1369⟩,⟨Z2140,Z6108,Z2140,Z2140⟩,⟨(R u64 Z2845 64),Z6796,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u124 Z3102 124),Z7104,(R u65 Z129 65)⟩,⟨(R u20 Z990 20),Z4334,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u29 Z1508 29),(R Z5453 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z356,Z3463,(R (R Z7424 u16 16) u80 80),Z356⟩,⟨Z1146,Z4680,Z1146,Z1146⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6466,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z524,Z3689,Z7580,Z524⟩,⟨(R u29 Z1266 29),(R (R Z4888 u72 72) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1972,Z5994,Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z6656,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3880,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1402,(R Z5101 u127 127),Z1402,Z1402⟩,⟨Z2183,Z6152,Z2183,Z2183⟩,⟨Z2869,Z6826,Z2869,Z2869⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41377 ok41377)

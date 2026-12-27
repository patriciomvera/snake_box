import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s36474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 882780300735184904) (lf 57349)) (node (lf 12282355879) (lf 13423108168) (lf 7674737337554715590692) (lf 12282355879)) (node (lf 12953575609) (lf 7822338316140471222316) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 1098963530357309448) (lf 1876131) (lf 1876131))) (node (node (lf 13356032135) (lf 3408225) (lf 7305793435686459179020) (lf 13356032135)) (node (lf 26941189349415) (lf 139654621061246) (lf 8781541988576371720240) (lf 26941189349415)) (node (lf 110514274869385) (lf 9298113871936450363438) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 1062934733740933134) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5436219405) (lf 136352529350684) (lf 828740402667782158) (lf 5436219405)) (node (lf 134702322573477) (lf 116558702215196) (lf 1108015258624950360) (lf 134702322573477)) (node (lf 1744981) (lf 9298167919530025418806) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1130537658029604902) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286299) (lf 1008901984982138926) (lf 7674593214670058078230) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 9371846796239801221150) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 9371954907919625748556) (lf 1827019) (lf 1827019)) (node (lf 1148555359906676926) (lf 1062963871671484496) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597575) (lf 3326265) (lf 9076861008551869251592) (lf 1597575)) (node (lf 11879620745) (lf 963882483530252364) (lf 7305703377987562766374) (lf 11879620745)) (node (lf 97926681079912863791333380) (lf 8265105209906579554348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 792710503452598284) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3244397) (lf 1098955282677825548) (lf 11476770955)) (node (lf 105015105872015) (lf 94568469331996) (lf 9076870037741356564528) (lf 105015105872015)) (node (lf 59928820162573) (lf 8265006135112823734324) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 137998642118676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004465171) (lf 954852741804097566) (lf 78072305614862) (lf 29139004465171)) (node (lf 65424767508519) (lf 1135043456009207836) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 123158187999296) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775538359) (lf 1071953478740197424) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 121506572181645) (lf 1008905283517022260) (lf 7231952421693516349462) (lf 121506572181645)) (node (lf 9224227824150015983770) (lf 9371900839435329765406) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 16913465468) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 1071986464089030764) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 7305577262904345001996) (lf 4630814725)) (node (lf 11745452171) (lf 15033983072) (lf 891803992664358950) (lf 11745452171)) (node (lf 12027664485213765386246) (lf 100067235512366) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274567) (lf 137998105378828) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 3391869) (lf 675618016410648590) (lf 112711552835723)) (node (lf 11879702701) (lf 7896017197248293535772) (lf 1107986671322464312) (lf 11879702701)) (node (lf 114912724033677) (lf 8265096207105371308084) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973843152) (lf 137998776336406) (lf 15973843152) (lf 15973843152))) (node (node (lf 7822230220957683957892) (lf 864785697394393132) (lf 7674638249566820237332) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 7379481342685233922078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 112163608428616) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372063017957968232630) (lf 1130512371275055172) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1581213) (lf 136351656206390) (lf 8781541974282720559126) (lf 1581213)) (node (lf 12685058221) (lf 9371729710346070769708) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 9372081019704308629600) (lf 8523620447) (lf 8523620447)) (node (lf 3195157) (lf 630578720528236552) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 7231871351402665394188) (lf 4764803079)) (node (lf 95119232770189) (lf 1135023662652096579) (lf 7674674293757002055728) (lf 95119232770189)) (node (lf 57729796874311) (lf 8265042160611307880494) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919140266084) (lf 792711602964226062) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 96217938911371) (lf 810737553593761820) (lf 747675609374965774) (lf 96217938911371)) (node (lf 12282388627) (lf 1116998271173656604) (lf 936857581124190278) (lf 12282388627)) (node (lf 6510223437) (lf 9371846809433940754486) (lf 6510223437) (lf 6510223437)) (node (lf 68727329300533) (lf 792724804284579878) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 100615985488007) (lf 1135001672419401772) (lf 1062930883168501780) (lf 100615985488007)) (node (lf 1515703) (lf 8264961087021922041886) (lf 1515703) (lf 1515703)) (node (lf 53332287332425) (lf 9298167929425630068808) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056427) (lf 108862053744710) (lf 2056427) (lf 2056427))) (node (node (lf 12148121765) (lf 954870336271843392) (lf 6789194542823244169252) (lf 12148121765)) (node (lf 8523341871) (lf 7527136367765052981292) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 1130504670667014152) (lf 6510288977) (lf 6510288977)) (node (lf 3490079) (lf 8707538817509052563464) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 891787498916200456) (lf 155655)) (node (lf 15503646887) (lf 963880277192015907) (lf 9076689887159191650340) (lf 15503646887)) (node (lf 565315) (lf 9298077842039919706156) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 698136016963354636) (lf 1892515) (lf 1892515))) (node (node (lf 4899020805) (lf 3539297) (lf 8707745985290935238668) (lf 4899020805)) (node (lf 61026049810471) (lf 7084261378811794538524) (lf 936845486496284720) (lf 61026049810471)) (node (lf 936859236700815496) (lf 9371909855430677545006) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726061) (lf 1130538755930636302) (lf 15906726061) (lf 15906726061))) (node (node (lf 1225023082331226124) (lf 1144000075715338268) (lf 8781532962685419290638) (lf 1225023082331226124)) (node (lf 134702859460773) (lf 138548935098396) (lf 9076870070726705397868) (lf 134702859460773)) (node (lf 48933972254741) (lf 109964048269376) (lf 48933972254741) (lf 48933972254741)) (node (lf 9150688575524852891828) (lf 882802294390292528) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1286173) (lf 1135002771931029550) (lf 8781397859094644441110) (lf 1286173)) (node (lf 1548443) (lf 1117004868377739294) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 117661971955796) (lf 2056403) (lf 2056403)) (node (lf 8523620417) (lf 10402725976) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1335443) (lf 3506491) (lf 6124958620587021942796) (lf 1335443)) (node (lf 101166882275492) (lf 136353133387852) (lf 8781442903887011250214) (lf 101166882275492)) (node (lf 125907840344261) (lf 9298167914032467279916) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 828747552983023628) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 6124985643284297842702) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 9297933718055750565916) (lf 882806687940509752) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 112162266251316) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 1130533258775068692) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182981059645083369476) (lf 1008893184392585246) (lf 6051207677487115059220) (lf 10182981059645083369476)) (node (lf 93694038668630720082395158) (lf 6641602572536254922782) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 8265096213702441074752) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775440087) (lf 1107982275759226928) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10551960982613777399830) (lf 1144013269854871604) (lf 828744801788035094) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 1117015863494180894) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 9298122900026426048596) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 1108015261108060268) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 6051207673089068548108) (lf 13221568645)) (node (lf 1417261) (lf 16912449603) (lf 936839987864404006) (lf 1417261)) (node (lf 118210990497927) (lf 9371765740242601426990) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 1098955283147685900) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552966797) (lf 3539325) (lf 6125057700878335901710) (lf 112711552966797)) (node (lf 1450159) (lf 7527091322972686172188) (lf 891820484265033796) (lf 1450159)) (node (lf 130306960629957) (lf 1117010367412355124) (lf 130306960629957) (lf 130306960629957)) (node (lf 15839396016) (lf 1130534358420930582) (lf 15839396016) (lf 15839396016))) (node (node (lf 10256777031044682629126) (lf 900827139401121836) (lf 8781442893991406600212) (lf 10256777031044682629126)) (node (lf 1515577) (lf 1116988375703076894) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 16644636744) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775554745) (lf 107760394633284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 303139) (lf 1144014369366499382) (lf 8781587010278994346006) (lf 303139)) (node (lf 16980091053) (lf 7896017206044386557996) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 698136016694919176) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 9076428662987640897544) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3178841) (lf 8707610877302113878028) (lf 2617434119)) (node (lf 130304007577741) (lf 136353804738646) (lf 7305793455477668479024) (lf 130304007577741)) (node (lf 57729259986953) (lf 112161863598126) (lf 57729259986953) (lf 57729259986953)) (node (lf 197919140249672) (lf 828747553117241358) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 95667109314694) (lf 864776894858919964) (lf 9076545759876487626766) (lf 95667109314694)) (node (lf 1482805) (lf 109961632350236) (lf 1098987168514900038) (lf 1482805)) (node (lf 15101206733) (lf 9298077847537477845046) (lf 15101206733) (lf 15101206733)) (node (lf 136905641320661) (lf 1130511269750145062) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659209) (lf 819750794189783086) (lf 6789140491931134230550) (lf 10134659209)) (node (lf 12953526453) (lf 7527136360068471586846) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 117661435084876) (lf 761939) (lf 761939)) (node (lf 139104664527037) (lf 138001997692998) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15369412773) (lf 1008911880586788928) (lf 792723700276658212) (lf 15369412773)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 1130512367248523272) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227941) (lf 8707610875103090622472) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 936823496263729160) (lf 1106053)) (node (lf 8486322024707295297670) (lf 136352864952392) (lf 8781587017975575740452) (lf 8486322024707295297670)) (node (lf 1614019) (lf 16644407340) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 666609718919331852) (lf 1990851) (lf 1990851))) (node (node (lf 13490004103) (lf 3342691) (lf 8707754992490189996044) (lf 13490004103)) (node (lf 91277957943850287122169870) (lf 8264852999531353325596) (lf 9076734929752535203888) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 1135043457217167406) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 1130500273425743892) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 819741998096760862) (lf 891790798524825614) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 9298113862040845713436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 112163071557696) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975260727) (lf 936845489918836784) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10478164998020038606860) (lf 819754092724666420) (lf 7305703369191469744150) (lf 10478164998020038606860)) (node (lf 1564827) (lf 117658348077086) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 139652204838996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 138004682096728) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 7674485122781442850828) (lf 1409359877)) (node (lf 101166882259080) (lf 1144026466477916236) (lf 7674728331454972461094) (lf 101166882259080)) (node (lf 117111747289221) (lf 9372080991117006307372) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1130511268005314572) (lf 15906676901) (lf 15906676901))) (node (node (lf 1946263557) (lf 3309941) (lf 7674512145478718750734) (lf 1946263557)) (node (lf 8781505959783715618958) (lf 7895990175650529263644) (lf 891813887195267128) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 1117004869854134324) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 1130494776001740822) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339626131) (lf 1144003926154002462) (lf 675621314945531924) (lf 99516339626131)) (node (lf 101717107957927) (lf 94568603549726) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 8265105220901695832128) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421687) (lf 138001058037816) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14966579343) (lf 900827140072210486) (lf 882787996242837526) (lf 14966579343)) (node (lf 8389107765) (lf 1144050655398182942) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1135043459767304276) (lf 16980353237) (lf 16980353237)) (node (lf 3260681) (lf 1130538762775740532) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 6125057699778824273932) (lf 11074183301)) (node (lf 26941055082509) (lf 963886881576763476) (lf 9002947947960004640806) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 7896071250339426730030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 1130484879860072462) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707914) (lf 3506559) (lf 7674584203072756809742) (lf 918828892453707914)) (node (lf 12953460909) (lf 1116992773615435804) (lf 936856481612562500) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 105565330604086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662547) (lf 828752501791981604) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 11544059948) (lf 7305793440084505690132) (lf 14429642899)) (node (lf 171528109367350) (lf 7527082316872943042590) (lf 171528109367350) (lf 171528109367350)) (node (lf 999917328870719638) (lf 8265096218100487585864) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708437688) (lf 1062957274601717828) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1368227) (lf 918839882200670272) (lf 1098960780235833366) (lf 1368227)) (node (lf 4362592311) (lf 7527091331768779194412) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 698140414741495816) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 7674485120582419595272) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3342681) (lf 7674638245168773726220) (lf 10134560903)) (node (lf 130304812884109) (lf 1144031961552699459) (lf 8707746005082144538672) (lf 130304812884109)) (node (lf 57730333745221) (lf 9371864819434403758126) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 891797947900542990) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739465) (lf 918820090991370268) (lf 7674638246268285353998) (lf 1006739465)) (node (lf 64324987412517) (lf 9371846795140289593372) (lf 9076861042636729712710) (lf 64324987412517)) (node (lf 5704933395) (lf 16644489270) (lf 5704933395) (lf 5704933395)) (node (lf 139104933028069) (lf 1130517866820010022) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416376969) (lf 900827139535339566) (lf 738672808166719510) (lf 12416376969)) (node (lf 16711622837) (lf 1116998271307874334) (lf 16711622837) (lf 16711622837)) (node (lf 1007711) (lf 8265096220299510841420) (lf 1007711) (lf 1007711)) (node (lf 1139548160517701820) (lf 1130534361642156102) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8412526040113556504708) (lf 136352327295040) (lf 9076590807967389319204) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 74775045799944) (lf 827459) (lf 827459)) (node (lf 3162407) (lf 7674638242969750470664) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1098953083654438920) (lf 1597573)) (node (lf 12416589991) (lf 954875282128011340) (lf 1062939679261392932) (lf 12416589991)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1130485979237498892) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3260777) (lf 76972793987084) (lf 1138699)) (node (lf 105015240155279) (lf 6715389547731715719196) (lf 1098975073886994480) (lf 105015240155279)) (node (lf 1679437) (lf 7527091336166825705524) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 891797948303196180) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 900827138461597726) (lf 936826793724870670) (lf 12013723795)) (node (lf 1499191) (lf 9371909845535072895004) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 9298077853035035983936) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798700558169410289718) (lf 96767425970224) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12684861581) (lf 12080930868) (lf 8707655918795945803798) (lf 12684861581)) (node (lf 2056371) (lf 139648580960286) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 139652339056726) (lf 8389402717) (lf 8389402717)) (node (lf 3252619) (lf 130852286480488) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 9002650696090946486284) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 14362632278) (lf 8781532975879558823974) (lf 90068884478223274941366282)) (node (lf 8412670170696942895236) (lf 98967723868206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820014244) (lf 85221547114508) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 42334217805837) (lf 3342711) (lf 7231799294908138962958) (lf 42334217805837)) (node (lf 3288719405) (lf 9371729701549977747484) (lf 936849883469054008) (lf 3288719405)) (node (lf 112713566560397) (lf 123157382692916) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960209) (lf 1130511268676403222) (lf 16040960209) (lf 16040960209))) (node (node (lf 14295408773) (lf 810742501865848876) (lf 6494001592850987663380) (lf 14295408773)) (node (lf 135801968418967) (lf 9297933719155262193694) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 1117015865775882304) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310192311) (lf 1130534360702631992) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15100797085) (lf 954863187500105782) (lf 7674737329858134196246) (lf 15100797085)) (node (lf 12953559221) (lf 95669054717996) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 9371954913417183887446) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 6493884492663606050824) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3391829) (lf 738667310608580620) (lf 1105927)) (node (lf 59926403915789) (lf 136353670258772) (lf 1062940778773151782) (lf 59926403915789)) (node (lf 48933166964805) (lf 9371810776238875213870) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 738675560569667598) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080497675) (lf 774708756574732316) (lf 6494001589552452780046) (lf 2080497675)) (node (lf 3691405331) (lf 7527136358968959959068) (lf 1071964470836396100) (lf 3691405331)) (node (lf 8707854109071898083468) (lf 9371810780636921724982) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16309182643) (lf 936838892849070116) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 963864889196724268) (lf 891794095985967124) (lf 14429905047)) (node (lf 136901614297269) (lf 1116991674238009374) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798001593970114710) (lf 1117010368754532424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 1130537660042870852) (lf 1040507) (lf 1040507))) (node (node (lf 29140078338053) (lf 13087801408) (lf 6494001601647080685604) (lf 29140078338053)) (node (lf 4228309039) (lf 1116992774689177644) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1130494775062216712) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 8707529810309797806088) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 9076590794773249785868) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 1135030259721961539) (lf 7674737344151785357360) (lf 8707709976289488486540)) (node (lf 48933703852041) (lf 138550143057966) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234301610) (lf 78073580683278) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435940873) (lf 963877533110681628) (lf 9076590795872761413646) (lf 5435940873)) (node (lf 64324987297813) (lf 8265060165114212745244) (lf 1062963868517335120) (lf 64324987297813)) (node (lf 16309215443) (lf 9371900852629469298742) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 1062940781927301158) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1515657) (lf 11677491246) (lf 9076536757075279380502) (lf 1515657)) (node (lf 2039993) (lf 7822320294045380313118) (lf 2039993) (lf 2039993)) (node (lf 1810635) (lf 8265105227498765598796) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 114357464399952) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10846928735012479320070) (lf 1144019869408149568) (lf 7305793448880598712356) (lf 10846928735012479320070)) (node (lf 9371810785588483047582) (lf 1117002670293975084) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 1062934733338279944) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 7674674271766769500168) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3506477) (lf 8707745983091911983112) (lf 155653)) (node (lf 11745419399) (lf 13422362691) (lf 891802892078989348) (lf 11745419399)) (node (lf 12953575601) (lf 7896125292435443646508) (lf 12953575601) (lf 12953575601)) (node (lf 1925351) (lf 1130537656016338952) (lf 1925351) (lf 1925351))) (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7674728317161321299980) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 1144052854756982908) (lf 9002902917461288992816) (lf 26941189316623)) (node (lf 114912455614601) (lf 9371900848231422787630) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429720636300764741676) (lf 1071941932995690510) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5436219401) (lf 1134996726765027356) (lf 7305793436785970806798) (lf 5436219401)) (node (lf 101716973625493) (lf 117658213859356) (lf 1108019656671527000) (lf 101716973625493)) (node (lf 48933972369477) (lf 9371954895824997842998) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298276040563618513108) (lf 1130538757541249062) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302683) (lf 136351120121902) (lf 747680007421476886) (lf 1302683)) (node (lf 1564861) (lf 112160789856286) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1135043459230433356) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 1071971070926241872) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204363) (lf 3359035) (lf 5460875833932270125068) (lf 1204363)) (node (lf 12416491657) (lf 1008918477656555596) (lf 7674638259462424887334) (lf 12416491657)) (node (lf 97926681115941660810297348) (lf 1117010366875484204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 792718755963994124) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3309933) (lf 9076861010750892507148) (lf 13624254603)) (node (lf 131404458746023) (lf 7895981168451274506268) (lf 9076897059339120836656) (lf 131404458746023)) (node (lf 59928551661581) (lf 109963242962996) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 85222084116500) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 954849988058832926) (lf 1062927584633487374) (lf 46732801187861)) (node (lf 65424767508503) (lf 1144050655263965212) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364932) (lf 16644571200) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672231) (lf 1130534360165761072) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8117414155484147122316) (lf 136351522775092) (lf 7305739397988488773654) (lf 8117414155484147122316)) (node (lf 1548349) (lf 8265105202209998159902) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 17047683198) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 1099008061853302892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 666609717644263436) (lf 9463472261)) (node (lf 15772016811) (lf 2031779) (lf 8707755006783841157158) (lf 15772016811)) (node (lf 12027736542807803314182) (lf 7896026214343152943150) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 1062934733606715404) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049477) (lf 3416479) (lf 8707538820807587446798) (lf 95118293049477)) (node (lf 106114751783085) (lf 8264952078723155656732) (lf 1098979471933636664) (lf 106114751783085)) (node (lf 130306960662733) (lf 1117009267900710964) (lf 130306960662733) (lf 130306960662733)) (node (lf 15973843120) (lf 137998776467478) (lf 15973843120) (lf 15973843120))) (node (node (lf 1237015) (lf 864785690951942188) (lf 792714904183635988) (lf 1237015)) (node (lf 9076653869361651925142) (lf 95668115193886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 7822338331533634011208) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 936856485035114564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1843357) (lf 1135007172595253302) (lf 9002902903167637831702) (lf 1843357)) (node (lf 12685058205) (lf 6715425585324827770924) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 1144052860461236348) (lf 6510338079) (lf 6510338079)) (node (lf 3277077) (lf 630578721601978376) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 7305658327697637818380) (lf 1543626759)) (node (lf 130303739125925) (lf 1144030862041055299) (lf 828759094365454384) (lf 130303739125925)) (node (lf 44535120453641) (lf 1117002670428192814) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 792718756098211854) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96217938911367) (lf 819744752848519196) (lf 747675610448707598) (lf 96217938911367)) (node (lf 16308953267) (lf 9298023790048298139676) (lf 8781587036667273412678) (lf 16308953267)) (node (lf 6510223433) (lf 112162400469046) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 1130500274633703462) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782210711) (lf 1144008874291871788) (lf 9076861015148939018260) (lf 118209782210711)) (node (lf 16711622839) (lf 9297978755151535980574) (lf 16711622839) (lf 16711622839)) (node (lf 1549287205854937160) (lf 9371954905720602493000) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2072701) (lf 108859906261062) (lf 2072701) (lf 2072701))) (node (node (lf 11611185285) (lf 963875884313002048) (lf 7231916400593078714404) (lf 11611185285)) (node (lf 8523341855) (lf 105564659515436) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 882790748243132424) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522847) (lf 7674584199774221926408) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286727) (lf 3178801) (lf 891787499989942280) (lf 286727)) (node (lf 15503515783) (lf 963880282359513160) (lf 936838888352776228) (lf 15503515783)) (node (lf 581699) (lf 9371864818334892130348) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 639588121155059724) (lf 1990891) (lf 1990891))) (node (node (lf 1188989884648439812) (lf 3162467) (lf 7674737324360576057356) (lf 1188989884648439812)) (node (lf 61026049777679) (lf 7526983236581629083676) (lf 8707800048277673082928) (lf 61026049777679)) (node (lf 110514207752328) (lf 1117015864567922734) (lf 110514207752328) (lf 110514207752328)) (node (lf 130307900154029) (lf 698140415546802196) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023082331226120) (lf 783713201077731358) (lf 9076680867865308987406) (lf 1225023082331226120)) (node (lf 134702322458773) (lf 139648446742556) (lf 9076897092324469669996) (lf 134702322458773)) (node (lf 64327403610133) (lf 7822320312737077985344) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298262528114529304756) (lf 1130511270421233712) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478020865789331144716) (lf 1135014320159031342) (lf 9002758787979561713686) (lf 10478020865789331144716)) (node (lf 2056381) (lf 9298077834343338311710) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 123159530176596) (lf 1728667) (lf 1728667)) (node (lf 8389402689) (lf 16845176920) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 6493893502061884063756) (lf 7158066364012550996100)) (node (lf 96768164659336) (lf 136353132675139) (lf 9076590809066900946982) (lf 96768164659336)) (node (lf 112713432342661) (lf 9371954890327439704108) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 1130504670935449612) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3342703) (lf 6493920524759159963662) (lf 1155085)) (node (lf 8781505959783715651750) (lf 9371720694350722990108) (lf 882806689014251576) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 7822338320538517733428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 1130534358286712852) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312403) (lf 136350381883422) (lf 6124994653782087483412) (lf 10537312403)) (node (lf 93696104730989123407855654) (lf 7084324430306089467934) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 1117009268706017344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775440055) (lf 1130538758212337712) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10551960982613777399822) (lf 864791194952532022) (lf 9076626829067826954262) (lf 10551960982613777399822)) (node (lf 8389140541) (lf 9298167906335885885470) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1117015867118059604) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1108015258960576620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 6124994649384040972300) (lf 10000375941)) (node (lf 59926672416811) (lf 17046986878) (lf 936839988938145830) (lf 59926672416811)) (node (lf 1035945575462789314) (lf 7379562416274619760686) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 1130537656284774412) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907278172292) (lf 3359103) (lf 6789140487533087719438) (lf 774704907278172292)) (node (lf 12953460911) (lf 100066027552796) (lf 891820485338775620) (lf 12953460911)) (node (lf 121509793800333) (lf 1117015864970575924) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 1130537656955863062) (lf 1990771) (lf 1990771))) (node (node (lf 10256777044238822162438) (lf 918828892922937388) (lf 9002803822876323872788) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 9297942726354516951070) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068439) (lf 138551887888456) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712122612) (lf 138001863344196) (lf 16712122612) (lf 16712122612))) (node (node (lf 319523) (lf 900825483422752832) (lf 9002947939163911618582) (lf 319523)) (node (lf 16980091037) (lf 8264952087519248678956) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 1130481580922486792) (lf 15101321431) (lf 15101321431)) (node (lf 3326231) (lf 6124958618387998687240) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764917767) (lf 3211609) (lf 6789194529629104635916) (lf 4764917767)) (node (lf 103915460010125) (lf 1135024764781297750) (lf 7674728336952530599984) (lf 103915460010125)) (node (lf 48933703852101) (lf 8265060175009817395246) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 1130504671069667342) (lf 1925227) (lf 1925227))) (node (node (lf 95668115988618) (lf 900809546141335580) (lf 6789194530728616263694) (lf 95668115988618)) (node (lf 31339638579237) (lf 7822320292945868685340) (lf 1062958370959196230) (lf 31339638579237)) (node (lf 15101206729) (lf 9371864823832450269238) (lf 15101206729) (lf 15101206729)) (node (lf 136905641320629) (lf 891803996086911014) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12416376981) (lf 864786796906020910) (lf 7231862349700968775702) (lf 12416376981)) (node (lf 136902151184565) (lf 105563719991326) (lf 136902151184565) (lf 136902151184565)) (node (lf 761931) (lf 16644669516) (lf 761931) (lf 761931)) (node (lf 1139548161054703836) (lf 1062958374113345606) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15369281669) (lf 1008911876090257472) (lf 792723701350400036) (lf 15369281669)) (node (lf 17114341567) (lf 1116998272247398444) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 936833943771676680) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 6789194527430081380360) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 8707800026287440527368) (lf 1138821)) (node (lf 11879637157) (lf 1144024264971190339) (lf 9002947946860493013028) (lf 11879637157)) (node (lf 1630403) (lf 138550008840236) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1130484879725854732) (lf 1990819) (lf 1990819))) (node (node (lf 1122437) (lf 3178857) (lf 9002902897670079692812) (lf 1122437)) (node (lf 97318524510351) (lf 1116979579475705884) (lf 96764003287088) (lf 97318524510351)) (node (lf 13758980235) (lf 1144050656471924782) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 1130504671472320532) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 864780749256523806) (lf 8707754993589701623822) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 9371900838335818137628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 7822338327135587500096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 1130517867491098672) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663780156267462668) (lf 864790088998453300) (lf 7674638250666331865110) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 123155906297886) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 123159664394326) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 138005219033176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 639588118806249484) (lf 2483101701)) (node (lf 1400875) (lf 1144026463994478659) (lf 882796792335859750) (lf 1400875)) (node (lf 8412670172896167502018) (lf 6715425586424339398702) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 891797947766325260) (lf 16443547845) (lf 16443547845))) (node (node (lf 3020136461) (lf 3162487) (lf 6051207674188580175886) (lf 3020136461)) (node (lf 8781505959233624260750) (lf 8264925057125391384604) (lf 891813888269008952) (lf 8781505959233624260750)) (node (lf 130306155323595) (lf 9371864822732938641460) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485231) (lf 792718756635082774) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537312389) (lf 1144001175226966046) (lf 6493992585651732906004) (lf 10537312389)) (node (lf 135802102669479) (lf 7895981169550786134046) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 1117010368217661504) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805995245751) (lf 138001058168888) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140077751713934) (lf 918834390481076278) (lf 882787997316579350) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 9372080983420424912926) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1144050659022061652) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 5239505895649074839560) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 6493992581253686394892) (lf 13221666949)) (node (lf 59926672416805) (lf 1008922875703066708) (lf 9076734924254977064998) (lf 59926672416805)) (node (lf 1035945575395639430) (lf 8265006131814288850990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 698140415144149006) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 3211649) (lf 738668410120208398) (lf 7527046286980775231620)) (node (lf 1581233) (lf 9297978754052024352796) (lf 8707800059272789360708) (lf 1581233)) (node (lf 8707800064226900869260) (lf 7822284278442500816950) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 882795697320525860) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 11543273516) (lf 882786896731209748) (lf 12282224791)) (node (lf 171528109367348) (lf 98966650126366) (lf 171528109367348) (lf 171528109367348)) (node (lf 1108007568553951382) (lf 1117009269242888264) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712122552) (lf 1130533261996294212) (lf 16712122552) (lf 16712122552))) (node (node (lf 1400995) (lf 918841539252813888) (lf 1062931982680129558) (lf 1400995)) (node (lf 4362592303) (lf 100067101294636) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1130485978969063432) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 639585919782993928) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 792710506137124876) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 136354475565152) (lf 8781532981377116962864) (lf 6936768500368374268044)) (node (lf 48933166948361) (lf 117659421818926) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 1130512367651176462) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288457229) (lf 918841536836894748) (lf 792711605648752654) (lf 3288457229)) (node (lf 31339638464533) (lf 112160655638556) (lf 9076897071433748742214) (lf 31339638464533)) (node (lf 14430150867) (lf 138550679928886) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028053) (lf 137999850078246) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220745) (lf 918829992434565166) (lf 738672809240461334) (lf 1220745)) (node (lf 1581241) (lf 9298023791147809767454) (lf 1581241) (lf 1581241)) (node (lf 104576584825608356753915930) (lf 1117009269511323724) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 1130537660177088582) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368103) (lf 136352529645632) (lf 7305739405685070168100) (lf 1368103)) (node (lf 12819226783) (lf 109962706092076) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 137997836812296) (lf 843843) (lf 843843)) (node (lf 3211559) (lf 792708307113869320) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1062924286098735112) (lf 1138823)) (node (lf 11879637129) (lf 954875276826345539) (lf 1107975676206186532) (lf 11879637129)) (node (lf 46734412161093) (lf 1117009267363840044) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 738675560435449868) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3309929) (lf 1062926485121859596) (lf 1006739467)) (node (lf 131403519221903) (lf 7084324429206577840156) (lf 1107982273275953200) (lf 131403519221903)) (node (lf 59928551710789) (lf 1116992775226048564) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 1130512368053829652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161436819) (lf 918823944785068062) (lf 936826794798612494) (lf 14161436819)) (node (lf 31339772796967) (lf 1117015863359963164) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 9371864829330008408128) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086115580952630) (lf 138000521297968) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14832345229) (lf 12080144436) (lf 8781442895090918227990) (lf 14832345229)) (node (lf 1400987) (lf 8265096195010743402526) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 16644833376) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 138004682096744) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 6124985642184786214924) (lf 4630618117)) (node (lf 11745468587) (lf 14362001475) (lf 9076680881059448520742) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 8264952088618760306734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 76974069055500) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 7305586271203111387150) (lf 81000834017453136196747268)) (node (lf 4362477615) (lf 6715425576528734748700) (lf 936849884542795832) (lf 4362477615)) (node (lf 130305886871693) (lf 16644472884) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960177) (lf 1130512368188047382) (lf 16040960177) (lf 16040960177))) (node (node (lf 14295670933) (lf 810742495423397932) (lf 7674593213570546450452) (lf 14295670933)) (node (lf 135802505322663) (lf 9371720695450234617886) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 9298167925027583557696) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805189939383) (lf 1130537659237564472) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1581215) (lf 954863182198366262) (lf 891795195497594902) (lf 1581215)) (node (lf 12953559213) (lf 7895990184446622285868) (lf 12953559213) (lf 12953559213)) (node (lf 9298167940976408625308) (lf 1144050659156279382) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3408145) (lf 6789032397843495747592) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 738667311682322444) (lf 1006706695)) (node (lf 90671650296583557193433100) (lf 136353669611587) (lf 9076861025044543668262) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 7527172397661583638574) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 738668412469018638) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154239499) (lf 878296495806578716) (lf 7231871352502177021966) (lf 3154239499)) (node (lf 12282405043) (lf 105563585773596) (lf 1062957271447568452) (lf 12282405043)) (node (lf 1712209) (lf 109963377180726) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 1130517866685792292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488019) (lf 1008900885470511148) (lf 891794097059708948) (lf 100615985488019)) (node (lf 12953526455) (lf 100066161770526) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 9298122893429356281928) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 1130538759554515012) (lf 2072827) (lf 2072827))) (node (node (lf 10773132750418740527108) (lf 954868679756480547) (lf 7305658340891777351716) (lf 10773132750418740527108)) (node (lf 4228309023) (lf 9297978762848117375020) (lf 4228309023) (lf 4228309023)) (node (lf 53332690018385) (lf 792718755695558664) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408159) (lf 9002677715489687502856) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 7305739392490930634764) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 1144037459110920259) (lf 891809489148756016) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 139649654702126) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 137998239465486) (lf 1941613) (lf 1941613))) (node (node (lf 5436219407) (lf 1008895937198424092) (lf 7231952417295469838350) (lf 5436219407)) (node (lf 93091568025198314593337380) (lf 1117004868243521564) (lf 9076861048134287851600) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 8265105215404137693238) (lf 14430134419) (lf 14430134419)) (node (lf 136905641074869) (lf 1130533259983028262) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 101165137297544) (lf 13087653934) (lf 6494001593950499291158) (lf 101165137297544)) (node (lf 1007677) (lf 7896107270340352737310) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 1117010369022967884) (lf 2056413) (lf 2056413)) (node (lf 1148555360443678942) (lf 138002668650576) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10847144912193109418018) (lf 1144019866924638272) (lf 7674728330355460833316) (lf 10847144912193109418018)) (node (lf 1581121) (lf 9298059827641410191404) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1130533257969762312) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 7305793433487435923464) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 9002893888271801679880) (lf 548869)) (node (lf 15503581351) (lf 13423370312) (lf 891802893152731172) (lf 15503581351)) (node (lf 12953559225) (lf 8265060173910305767468) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 1107970729612066824) (lf 1990887) (lf 1990887))) (node (node (lf 1122313) (lf 3490145) (lf 882782498684698636) (lf 1122313)) (node (lf 61026184060967) (lf 1144052852273938499) (lf 9076689893756261417008) (lf 61026184060967)) (node (lf 114912455598217) (lf 8265105211006091182126) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484331) (lf 1130534357884059662) (lf 16980484331) (lf 16980484331))) (node (node (lf 1225005487863463944) (lf 1134992876326379548) (lf 882783598196326414) (lf 1225005487863463944)) (node (lf 134702591025317) (lf 123155772080156) (lf 1099008059235991656) (lf 134702591025317)) (node (lf 48933972369429) (lf 1135043457754038326) (lf 48933972369429) (lf 48933972369429)) (node (lf 9298276040563618513076) (lf 828759098861748272) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269907) (lf 136351119335470) (lf 747680008495218710) (lf 1269907)) (node (lf 1548467) (lf 7822338308443889827870) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1144050658485190732) (lf 1826971) (lf 1826971)) (node (lf 8523849825) (lf 1130534362313244752) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1335435) (lf 3391803) (lf 5534662810227242549260) (lf 1335435)) (node (lf 12416589961) (lf 1008918473160097859) (lf 792724799788285990) (lf 12416589961)) (node (lf 97926681115943859833552900) (lf 9371909854331165917228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 792710508485935116) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3162479) (lf 9076897039547911536652) (lf 11476787339)) (node (lf 131403384938639) (lf 8264916049926136627228) (lf 7305793459875714990136) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 8265042163909842763828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538450182190) (lf 137998642249748) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10182836931262867980292) (lf 963859941058854942) (lf 1107963581578412046) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 9372080982320913285148) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 138551351017536) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204444672215) (lf 1098975076504469552) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1302559) (lf 136351521988660) (lf 7674674279463350894614) (lf 1302559)) (node (lf 4362575925) (lf 1117010365935960094) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 139654889193596) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 1130537662727225452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 8707529812508821061644) (lf 10000343173)) (node (lf 15771984011) (lf 2031683) (lf 8781541983078813581350) (lf 15771984011)) (node (lf 98531217821732469624815622) (lf 8264961095818015064110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 1071941932861472780) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093893) (lf 3473789) (lf 8781325797102559870990) (lf 112710479093893)) (node (lf 11879702701) (lf 1116991674103791644) (lf 9076861034940148318264) (lf 11879702701)) (node (lf 121510062301325) (lf 9371900851529957670964) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857723101360) (lf 1062934734277804054) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 47832447049751) (lf 878307491996762156) (lf 792714905257377812) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 7895990176750040891422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 117661166649416) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957162926262) (lf 107758045659163) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1843393) (lf 1135007169977540662) (lf 936831192845123606) (lf 1843393)) (node (lf 16980091061) (lf 7527082324569524437036) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 698134917183275016) (lf 8523604055) (lf 8523604055)) (node (lf 3293461) (lf 8707493781512778776584) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 747674509863337996) (lf 2617368583)) (node (lf 97318390243469) (lf 1008923970718318659) (lf 828759095439196208) (lf 97318390243469)) (node (lf 57730333745223) (lf 9298059828740921819182) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059760200) (lf 792711607997562894) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 783713206178758790) (lf 878301993364799516) (lf 8707610878401625505806) (lf 783713206178758790)) (node (lf 16308920467) (lf 9371810766343270563868) (lf 108858631192646) (lf 16308920467)) (node (lf 123709085556937) (lf 7896125297933001785398) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 1130504672680280102) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026205551422750854) (lf 1144008871808360492) (lf 6125057705276382412822) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 9371765731446508404766) (lf 16711622839) (lf 16711622839)) (node (lf 1549291054346977352) (lf 1135043458961997896) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8389566573) (lf 138001997561926) (lf 8389566573) (lf 8389566573))) (node (node (lf 15369347237) (lf 963875879145463872) (lf 7305703376888051138596) (lf 15369347237)) (node (lf 12953575607) (lf 7822284272944942678060) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 1130511267736879112) (lf 15101321425) (lf 15101321425)) (node (lf 3178789) (lf 8707601867903835865096) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3211569) (lf 8707754990291166740488) (lf 548871)) (node (lf 100617059360903) (lf 963880284506996808) (lf 936838889426518052) (lf 100617059360903)) (node (lf 614467) (lf 117659287601196) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1130481581190922252) (lf 1925315) (lf 1925315))) (node (node (lf 1122439) (lf 3195235) (lf 891789697939456012) (lf 1122439)) (node (lf 91276186993368266130636814) (lf 86871887822876) (lf 8781587024572645507120) (lf 91276186993368266130636814)) (node (lf 114362699792520) (lf 9298167915131978907694) (lf 114362699792520) (lf 114362699792520)) (node (lf 16980484325) (lf 1130494775867523092) (lf 16980484325) (lf 16980484325))) (node (node (lf 1225023082331209736) (lf 810734798842003486) (lf 7674737325460087685134) (lf 1225023082331209736)) (node (lf 6936804533563976614036) (lf 8265096193911231774748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 8265042170506912530496) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 891809493645049904) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10478164980977407000588) (lf 1144009973803499566) (lf 9076545764274534137878) (lf 10478164980977407000588)) (node (lf 1564851) (lf 9371864810638310735902) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 16644735060) (lf 2056395) (lf 2056395)) (node (lf 211114689265728) (lf 129752774836312) (lf 211114689265728) (lf 211114689265728)))) (node (node (node (lf 1089541) (lf 3375425) (lf 7231763265011608305676) (lf 1089541)) (node (lf 101166211170440) (lf 136353133649996) (lf 7674674288259443916838) (lf 101166211170440)) (node (lf 125907571875973) (lf 1135043457082949676) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 882790748511567884) (lf 16443613413) (lf 16443613413))) (node (node (lf 1946263563) (lf 3482023) (lf 7231790287708884205582) (lf 1946263563)) (node (lf 8781442908838841073806) (lf 7084333436405832597532) (lf 9002893914660080746552) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 7896125296833490157620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 1130538756333289492) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147925139) (lf 1134996726899245086) (lf 6493929535256949604372) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 7379472335485979164702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 9298113881832055013440) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775308983) (lf 1130511270958104632) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671546511) (lf 864791188510081078) (lf 7305793441184017317910) (lf 10671546511)) (node (lf 4094074925) (lf 9371954882630858309662) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 9298167936022699835476) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 1130538762238869612) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 6493929530858903093260) (lf 11074117765)) (node (lf 24741897609229) (lf 17046683715) (lf 8707800042780114944038) (lf 24741897609229)) (node (lf 963880284776317062) (lf 105564793733166) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 1130538755796418572) (lf 7986798631) (lf 7986798631))) (node (node (lf 918820095354028164) (lf 3383707) (lf 7231862345302922264590) (lf 918820095354028164)) (node (lf 12953460909) (lf 7896026204447548293148) (lf 8707755023276515573828) (lf 12953460909)) (node (lf 130305886822541) (lf 9298167918430513791028) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 1130538756467507222) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044239291965446) (lf 918828887084392492) (lf 9076590799171296296980) (lf 10256777044239291965446)) (node (lf 1405158271937331252) (lf 9371729702649489375262) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116066455) (lf 139651399532616) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708437688) (lf 107762542248004) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 352291) (lf 900827140743299136) (lf 82470352125974) (lf 352291)) (node (lf 9298023808193998979228) (lf 1116991675177533484) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114603743) (lf 698139315229851656) (lf 17114603743) (lf 17114603743)) (node (lf 3375389) (lf 6493893499862860808200) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 7231916387398939181068) (lf 4765048839)) (node (lf 130304812884133) (lf 1135024762163740739) (lf 882802289893998640) (lf 130304812884133)) (node (lf 57729796874309) (lf 1117004869451481134) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 882790748645785614) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988614) (lf 900827138327379996) (lf 7231916388498450808846) (lf 95668115988614)) (node (lf 31339638579221) (lf 8265042150715703230492) (lf 1071965570348154950) (lf 31339638579221)) (node (lf 123159329734856) (lf 116560447045686) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576213) (lf 1130512369261789222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237129) (lf 864786790463569966) (lf 7305649325995941199894) (lf 1237129)) (node (lf 1515701) (lf 7822284265248361283614) (lf 1515701) (lf 1515701)) (node (lf 1007709) (lf 138552156323916) (lf 1007709) (lf 1007709)) (node (lf 1139548161054703804) (lf 1130533262130511942) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99517413499013) (lf 1008913531800387648) (lf 8707655926492527198244) (lf 99517413499013)) (node (lf 12819292335) (lf 9298023798844391161900) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 1130517864806744072) (lf 876645) (lf 876645)) (node (lf 3309861) (lf 7231916385199915925512) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 74773770731528) (lf 1204357)) (node (lf 12416508069) (lf 13691543628) (lf 9076734923155465437220) (lf 12416508069)) (node (lf 1663171) (lf 139649520484396) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 698140415009931276) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004101) (lf 3211625) (lf 936825694213242892) (lf 13490004101)) (node (lf 97318524477583) (lf 9297870667660967264284) (lf 1062946276331159600) (lf 97318524477583)) (node (lf 15772246155) (lf 9372080992216517935150) (lf 15772246155) (lf 15772246155)) (node (lf 16980484269) (lf 882790749048438804) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013707411) (lf 864777994370547742) (lf 8781541969884674048014) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 8265105201110486532124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 8265060184905422045248) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798732086116386390102) (lf 96767425839152) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10537312397) (lf 900827139937992756) (lf 792716003695263766) (lf 10537312397)) (node (lf 1466539) (lf 16644292638) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 16644751446) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 129752774836328) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 639588119879991308) (lf 4630585349)) (node (lf 3154485291) (lf 14228414548) (lf 882796793409601574) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 7084360467899201519662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1130512367516958732) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167620109) (lf 3252619) (lf 6124994650483552600078) (lf 5167620109)) (node (lf 1450033) (lf 1116988375568859164) (lf 9002902921859335503928) (lf 1450033)) (node (lf 114912724082829) (lf 116560312827956) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 1130500273559961622) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147990677) (lf 783720904101576748) (lf 7305649324896429572116) (lf 12147990677)) (node (lf 135802102669463) (lf 8264916051025648255006) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 9298122889031309770816) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323415) (lf 1062950677531951160) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302685) (lf 12215148598) (lf 8781532967083465801750) (lf 1302685)) (node (lf 8389107757) (lf 7084333445201925619756) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1117015867252277334) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 5534653800828964536328) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 7305649320498383061004) (lf 13221798021)) (node (lf 59926672416781) (lf 1008922871206674499) (lf 91266445148198) (lf 59926672416781)) (node (lf 1646665) (lf 1116998272381616174) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1130485979371716622) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707908) (lf 3342721) (lf 738668411193950222) (lf 918828892453707908)) (node (lf 1466419) (lf 9371765730346996776988) (lf 107759119564868) (lf 1466419)) (node (lf 8707854109071898132620) (lf 8265006136212335362102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 891802896575283236) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429708439) (lf 13087637548) (lf 882786897804951572) (lf 14429708439)) (node (lf 106115288719541) (lf 7822230222052832739358) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 9298113886230101524552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712106168) (lf 1071964473856475204) (lf 16712106168) (lf 16712106168))) (node (node (lf 1466531) (lf 12886237248) (lf 9076861016248450646038) (lf 1466531)) (node (lf 4362592287) (lf 7896026213243641315372) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 738675560167014408) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 639585920856735752) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 792710507210866700) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 136354475016259) (lf 9002893910262034235440) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 123156980039726) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 936833944174329870) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435940877) (lf 10940022812) (lf 792711606722494478) (lf 5435940877)) (node (lf 64325255864357) (lf 7822338307344378200092) (lf 114356189331536) (lf 64325255864357)) (node (lf 16309199059) (lf 139650191573046) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028021) (lf 91269867831334) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1515669) (lf 918841538044854318) (lf 8707601875600417259542) (lf 1515669)) (node (lf 16711688377) (lf 9371810767442782191646) (lf 16711688377) (lf 16711688377)) (node (lf 1827037) (lf 9298113888429124780108) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 1130538759688732742) (lf 2089087) (lf 2089087))) (node (node (lf 30239724199943) (lf 1135012667535679552) (lf 7674674287159932289060) (lf 30239724199943)) (node (lf 17114325167) (lf 7822320301741961707564) (lf 17114325167) (lf 17114325167)) (node (lf 942147) (lf 85221278810120) (lf 942147) (lf 942147)) (node (lf 3227943) (lf 792708308187611144) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1098953083654569992) (lf 1204359)) (node (lf 12416508041) (lf 963882481382768716) (lf 9076861023945032040484) (lf 12416508041)) (node (lf 97926681115943860034904130) (lf 9298113870836938735660) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 747682759690207244) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033271307) (lf 3342697) (lf 1098955282677694476) (lf 5033271307)) (node (lf 96218744414351) (lf 7379472334386467536924) (lf 1098975073887125552) (lf 96218744414351)) (node (lf 59928820162629) (lf 7379562419573154644020) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1130517865612050452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 8781587005880947834894) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 9298167905236374257692) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 116561118134336) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672243) (lf 1062946279485440048) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14832607389) (lf 954862082686738484) (lf 9002803823975835500566) (lf 14832607389)) (node (lf 2056363) (lf 1117009266424315934) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 138553498501216) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 138005084799080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 6493920523659648335884) (lf 2483200005)) (node (lf 11611234443) (lf 15033720928) (lf 7674737338654227218470) (lf 11611234443)) (node (lf 1630279) (lf 7084369475098456277038) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 137998105247756) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 3187075) (lf 7674521152677973508110) (lf 95118293049483)) (node (lf 4362477613) (lf 7527082315773431414812) (lf 101162049798200) (lf 4362477613)) (node (lf 121510062301381) (lf 138550545711156) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040730801) (lf 936833944711200790) (lf 16040730801) (lf 16040730801))) (node (node (lf 99516339626117) (lf 819749701120606252) (lf 7231916391796985692180) (lf 99516339626117)) (node (lf 135801968320663) (lf 6641611579735509680158) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1135043458425126976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372063017957968363734) (lf 1130538758749208632) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1843359) (lf 1008906383028650038) (lf 891795196571336726) (lf 1843359)) (node (lf 12953559197) (lf 8264925065921484406828) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1135043460572610656) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 7305541231908302716936) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3473749) (lf 8707601870102859120652) (lf 1543577607)) (node (lf 90673421238059478307651620) (lf 136353670520916) (lf 7231952435987167510576) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 109962840309806) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720617126) (lf 747682759824424974) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3154239495) (lf 783715955829489692) (lf 7305658328797149446158) (lf 3154239495)) (node (lf 12148170899) (lf 7822284264148849655836) (lf 9076861041537218084932) (lf 12148170899)) (node (lf 53331750395977) (lf 7896107283534492270646) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 90170356203556) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 136350985904172) (lf 81370840498196) (lf 118208171532435)) (node (lf 12953526455) (lf 7822239229252087496734) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 9371909869724328706120) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089211) (lf 936857584546742342) (lf 2089211) (lf 2089211))) (node (node (lf 10773348923200854310916) (lf 954868685058244672) (lf 7674593222366639472676) (lf 10773348923200854310916)) (node (lf 8523341879) (lf 9371765739143089799212) (lf 8523341879) (lf 8523341879)) (node (lf 53332555800657) (lf 1130500272620437512) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440927) (lf 6124994647185017716744) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 7674674273965792755724) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 138555109433468) (lf 891809490222497840) (lf 8707709976289488437388)) (node (lf 57730333745161) (lf 8265096203806836424750) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792478797) (lf 85221681463310) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3288440841) (lf 136350381867036) (lf 7305739393590442262542) (lf 3288440841)) (node (lf 93091568025198314593337364) (lf 9298077833243826683932) (lf 129749620686936) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 1117010367546572854) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461525) (lf 1071947981182058534) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 237595) (lf 954858784151855150) (lf 7231871356900223533078) (lf 237595)) (node (lf 1007679) (lf 8265042151815214858270) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 9371909871923351961676) (lf 1810587) (lf 1810587)) (node (lf 1148555360443678910) (lf 114359612014672) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10847144907794593103878) (lf 1144021520621748288) (lf 882795692824231972) (lf 10847144907794593103878)) (node (lf 4362543153) (lf 9371846803936382615596) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 1071941932593037320) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 7674728314962298044424) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 7674737322161552801800) (lf 90119)) (node (lf 12282290311) (lf 954873085252239432) (lf 8707755005684329529380) (lf 12282290311)) (node (lf 869299194305118384) (lf 1117004869317263404) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 1130538755527983112) (lf 1892547) (lf 1892547))) (node (node (lf 4899020807) (lf 3514795) (lf 882782499758440460) (lf 4899020807)) (node (lf 61026184060943) (lf 6346391615862070296604) (lf 936845485422542896) (lf 61026184060943)) (node (lf 114362699792580) (lf 1117010367009701934) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906726093) (lf 1130537656418992142) (lf 15906726093) (lf 15906726093))) (node (node (lf 1225023080049508360) (lf 1144003926019784732) (lf 882783599270068238) (lf 1225023080049508360)) (node (lf 103915996881045) (lf 16644276252) (lf 1108015258624950376) (lf 103915996881045)) (node (lf 64327403610181) (lf 1144050657008795702) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040563618382004) (lf 1130504673351368752) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1269899) (lf 1135002774548742190) (lf 8707610882799672016918) (lf 1269899)) (node (lf 1548459) (lf 8265060166213724373022) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 9372081008709192351820) (lf 1728715) (lf 1728715)) (node (lf 8523849793) (lf 1130538760359821392) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1597579) (lf 3473723) (lf 6051171644292049518604) (lf 1597579)) (node (lf 828759099600830600) (lf 1008918479804039244) (lf 792724800862027814) (lf 828759099600830600)) (node (lf 117111747322053) (lf 1117015864433705004) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1130500272888872972) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3211631) (lf 6051198666989325418510) (lf 13624270987)) (node (lf 131404458745999) (lf 1116987276057215004) (lf 7674728341350577111096) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 9371846808334429126708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648378493627318318) (lf 1062934734143586324) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10182981046450943836164) (lf 963857187447791646) (lf 9076861011850404134926) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 6420241643651337650206) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 139650862661696) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672183) (lf 1130537658700693552) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551816850382935736334) (lf 1144013272338382900) (lf 828744800714293270) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 9371909846634584522782) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 1117010369559838804) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 1108015258624950299) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 8781316788803793485836) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 16912769148) (lf 9076689888258703278118) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 9297978763947629002798) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 1130534357749841932) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 3506557) (lf 9076473702282449567758) (lf 112711552835717)) (node (lf 12953460911) (lf 9371756723147742019612) (lf 7674737355146901635140) (lf 12953460911)) (node (lf 130306155323533) (lf 8265105214304626065460) (lf 130306155323533) (lf 130306155323533)) (node (lf 15973613744) (lf 1130533258909286422) (lf 15973613744) (lf 15973613744))) (node (node (lf 10256632915856606773254) (lf 900814494413422636) (lf 8707655917696434176020) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 8264925058224903012382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 123158724870216) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372058511608756486326) (lf 107762542116932) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 123158188507292) (lf 1144014371850010678) (lf 8707800033984021921814) (lf 123158188507292)) (node (lf 12684992669) (lf 98967589650476) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 630578722877046792) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 9002641686692668473352) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 747674510937079820) (lf 4764852231)) (node (lf 130304007577765) (lf 1008923977362178134) (lf 9002839867066505691184) (lf 130304007577765)) (node (lf 48933166964745) (lf 9371846805035894243374) (lf 48933166964745) (lf 48933166964745)) (node (lf 197919140266056) (lf 1130500273023090702) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 86871016292486) (lf 864780749122306076) (lf 8781397854696597929998) (lf 86871016292486)) (node (lf 8929043885775664726162) (lf 7527172387765978988572) (lf 1062958370959065158) (lf 8929043885775664726162)) (node (lf 14027432137) (lf 8265060179407863906358) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028083) (lf 882796796832153638) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237141) (lf 819750800632234030) (lf 6493992586751244533782) (lf 1237141)) (node (lf 12953526453) (lf 7379562407478526738462) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054346960968) (lf 1144050658216755272) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 114852565098911132447113276) (lf 108862053875782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12148056197) (lf 963877535526600768) (lf 7674638258362913259556) (lf 12148056197)) (node (lf 12953575599) (lf 7896071249239915102252) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 891797947497889800) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 7305658325498614562824) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 936823495189987336) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1008916278633300040) (lf 8707800041680603316260) (lf 127005875364007)) (node (lf 680003) (lf 123156845821996) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 698139315498287116) (lf 1925283) (lf 1925283))) (node (node (lf 13490004103) (lf 3309923) (lf 891789699013197836) (lf 13490004103)) (node (lf 91277957943850287122169894) (lf 7895918118056491204636) (lf 9002947953457562779696) (lf 91277957943850287122169894)) (node (lf 114362699776136) (lf 9371954891426951331886) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906676941) (lf 792718756500865044) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 819744752982736926) (lf 891790797451083790) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1117009266290098204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 1117002671636152384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 1130512369932877872) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606868) (lf 1144009971319988270) (lf 7231916392896497319958) (lf 10478164998020038606868)) (node (lf 1564843) (lf 116558836432926) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 138552693194836) (lf 1663131) (lf 1663131)) (node (lf 211114554818624) (lf 138004547862616) (lf 211114554818624) (lf 211114554818624)))) (node (node (node (lf 872488965) (lf 3408193) (lf 7305550241306580729868) (lf 872488965)) (node (lf 101166882275464) (lf 1135019264605519939) (lf 7305793449980110340134) (lf 101166882275464)) (node (lf 125908377247941) (lf 1144050656337707052) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 882782501033508876) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020005387) (lf 3277173) (lf 7305577264003856629774) (lf 3020005387)) (node (lf 8781505959783715651726) (lf 95667980976156) (lf 7674737348549831868472) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 8265060178308352278580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 747682760361295894) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 1134993975838007326) (lf 7674521155976508391444) (lf 14295408787)) (node (lf 93696104730988573316399126) (lf 7527046288075924013086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 9371900858127027437632) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 1130512370469748792) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12819095695) (lf 878307492667850806) (lf 7674728322658879438870) (lf 12819095695)) (node (lf 4094074909) (lf 1135043456143425566) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 9371954912317672259668) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 1130538762373087342) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 675616916899020812) (lf 13221601413)) (node (lf 59926403964965) (lf 963886874261880899) (lf 8781587019075087368230) (lf 59926403964965)) (node (lf 1035937878814244998) (lf 7822284274044454305838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 698139315632504846) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891447050372) (lf 3408255) (lf 7305649321597894688782) (lf 918828891447050372)) (node (lf 1450157) (lf 8264961085922410414108) (lf 936856480538820676) (lf 1450157)) (node (lf 8707854109071898132676) (lf 9371954894725486215220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 792723704772952100) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 918841537910636588) (lf 9002839851673342902292) (lf 12282159251)) (node (lf 171527639580724) (lf 7084360459103108497438) (lf 171527639580724) (lf 171527639580724)) (node (lf 1108007568553951430) (lf 7896161336625625464904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708437688) (lf 138001863475268) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1351843) (lf 918839888039215168) (lf 1062931982679998486) (lf 1351843)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1130484879457419272) (lf 15101321375) (lf 15101321375)) (node (lf 3391773) (lf 7305550239107557474312) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3293529) (lf 7305703363693911605260) (lf 9597689991)) (node (lf 130303739076749) (lf 1144031964036055126) (lf 882802290967740464) (lf 130303739076749)) (node (lf 44535120437257) (lf 9298077843139431333934) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 1130511268139532302) (lf 7449960491) (lf 7449960491))) (node (node (lf 783713206178758790) (lf 918823944650850332) (lf 7305703364793423233038) (lf 783713206178758790)) (node (lf 29140480991253) (lf 9298059818845317169180) (lf 1098987168515031110) (lf 29140480991253)) (node (lf 5839167571) (lf 123157516910646) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 936839992360697894) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1515671) (lf 900815593925050414) (lf 7674584207470803320854) (lf 1515671)) (node (lf 16711622837) (lf 8265006123018195828766) (lf 16711622837) (lf 16711622837)) (node (lf 778315) (lf 139651667968076) (lf 778315) (lf 778315)) (node (lf 1139548161054572732) (lf 1071965573368102982) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 125906229502117) (lf 136352328081472) (lf 8781442902787499622436) (lf 125906229502117)) (node (lf 12819292319) (lf 9371810775139363586092) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 85221278679048) (lf 942181) (lf 942181)) (node (lf 3326245) (lf 7305703361494888349704) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1062924286098604040) (lf 1335429)) (node (lf 11208532105) (lf 13690830915) (lf 90166933520420) (lf 11208532105)) (node (lf 1728707) (lf 7896161321232462676012) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 675616918174089228) (lf 1876069) (lf 1876069))) (node (node (lf 1646729) (lf 3228009) (lf 936825695286984716) (lf 1646729)) (node (lf 131403519221927) (lf 9371657643955939688476) (lf 1071953475720118320) (lf 131403519221927)) (node (lf 1053954476615417994) (lf 7084369478396991160372) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906480301) (lf 1130511268542185492) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 900809546275553310) (lf 9076689875064563744782) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 1117010365801742364) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 1117004870659440704) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086116386390070) (lf 138000521166896) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12684861589) (lf 918833285130903604) (lf 792716004769005590) (lf 12684861589)) (node (lf 1466523) (lf 138549069316126) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 138552827412566) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 138004547862632) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 8707502790911056789516) (lf 1409392645)) (node (lf 7181033515) (lf 14227767363) (lf 8707745999584586399782) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 7379508373079091216430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 936833944040112140) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167751181) (lf 3277175) (lf 6493929531958414721038) (lf 5167751181)) (node (lf 35737416622125) (lf 9297942725255005323292) (lf 9076689898154307928120) (lf 35737416622125)) (node (lf 130305886871749) (lf 117659824472116) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 1130504671606538262) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295474325) (lf 878297596391964716) (lf 7674584206371291693076) (lf 14295474325)) (node (lf 135801968418983) (lf 1116987276191432734) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 9371909865326282195008) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323383) (lf 1130533261190987832) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12953313437) (lf 12214362166) (lf 9002893895968383074326) (lf 12953313437)) (node (lf 8389107741) (lf 7379481350381815316524) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 9298167937122211463254) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 6124949611188743929864) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7674584201973245181964) (lf 7231862348606289805445)) (node (lf 33538124849165) (lf 1008922877850550356) (lf 1062940778773020710) (lf 33538124849165)) (node (lf 44535120453701) (lf 9298023799943902789678) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 738668406630473742) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 734173611149213724) (lf 9076536752677232869390) (lf 1171471)) (node (lf 3691421747) (lf 7379562406379015110684) (lf 1062957271447437380) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 1116998272918487094) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1130512369127571492) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 954857684640227372) (lf 7674737328758622568468) (lf 14429642887)) (node (lf 12416639157) (lf 8264952079822667284510) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 9371900862525073948744) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1024123) (lf 1130534361507938372) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 12885450816) (lf 9076897045045469675542) (lf 1351717)) (node (lf 8523358271) (lf 8264961094718503436332) (lf 8523358271) (lf 8523358271)) (node (lf 1144037465621446814) (lf 747682759421771784) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3522845) (lf 9002650693891923230728) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 8707655913298387664908) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 136354475827296) (lf 9076680886557006659632) (lf 8707655931444491223180)) (node (lf 57730333810761) (lf 16644423726) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943787) (lf 85221681332238) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288457225) (lf 10469531676) (lf 9002803819577788989454) (lf 3288457225)) (node (lf 64325255864341) (lf 7896125283639350624284) (lf 1062963868517204048) (lf 64325255864341)) (node (lf 14295916691) (lf 8265096208204882935862) (lf 14295916691) (lf 14295916691)) (node (lf 136905641205973) (lf 137999850209318) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416360585) (lf 11678277678) (lf 8781388851895389683734) (lf 12416360585)) (node (lf 16711688377) (lf 109961766567966) (lf 16711688377) (lf 16711688377)) (node (lf 1810643) (lf 9371900864724097204300) (lf 1810643) (lf 1810643)) (node (lf 8523800687) (lf 114359611883600) (lf 8523800687) (lf 8523800687))) (node (node (lf 56628540203047) (lf 1135014321366990912) (lf 828752497295687716) (lf 56628540203047)) (node (lf 17114325151) (lf 8265042159511796252716) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 137997836943368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 9002803816279254106120) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 9003074032256896827400) (lf 1335431)) (node (lf 12416589989) (lf 963882476215304259) (lf 7231916401692590342182) (lf 12416589989)) (node (lf 97926090784102505085681668) (lf 9371900847131911159852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 1130494775330652172) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3195245) (lf 1062926485121990668) (lf 9597722763)) (node (lf 131403384971407) (lf 7527046286976412385308) (lf 9076861030542101807152) (lf 131403384971407)) (node (lf 44535388872717) (lf 105565196386356) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 85222083985428) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 10603749406) (lf 9002947934765865107470) (lf 1220629)) (node (lf 31339772698647) (lf 9371954881531346681884) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206549) (lf 117660629778496) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775538391) (lf 1130533260654116912) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 103914386137229) (lf 963869282075697204) (lf 9076590800270807924758) (lf 103914386137229)) (node (lf 2056347) (lf 9298113863140357341214) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 139653010145376) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 138005219033192) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 7231790286609372577804) (lf 4630683653)) (node (lf 15772000427) (lf 15033172035) (lf 891803991590617126) (lf 15772000427)) (node (lf 12027736550504451858498) (lf 7379517380278345973806) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986815079) (lf 85221547245580) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 3219847) (lf 675618015336906766) (lf 112710479093899)) (node (lf 1369129474381430828) (lf 98966515908636) (lf 1098979471933505592) (lf 1369129474381430828)) (node (lf 130306155323589) (lf 139650057355316) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906513073) (lf 1130517865746268182) (lf 15906513073) (lf 15906513073))) (node (node (lf 117110136348821) (lf 878301994438541356) (lf 7305703368091958116372) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 7084333437505344225310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 1144050657679884352) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372063017957968363702) (lf 891820488761327684) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15101075615) (lf 136351656992822) (lf 8707754997987748134934) (lf 15101075615)) (node (lf 16980123837) (lf 9297942734051098345516) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 1144050659827368032) (lf 6510338135) (lf 6510338135)) (node (lf 3490065) (lf 7674476113383164837896) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 6494001588452941152268) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 1135023665269669972) (lf 7305739412282139934768) (lf 90673421238059478307651596)) (node (lf 48933703852103) (lf 7822320302841473335342) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 1130494775464869902) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3154370575) (lf 878297595318222876) (lf 7674593210272011567118) (lf 3154370575)) (node (lf 16308936883) (lf 8265006121918684200988) (lf 936857580050448454) (lf 16308936883)) (node (lf 5436448841) (lf 8265042165009354391606) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415221) (lf 1062939682415673380) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782145171) (lf 1135001675037114412) (lf 1062930883168370708) (lf 118209782145171)) (node (lf 136902151184567) (lf 7896026205547059920926) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348809) (lf 1117015866312753224) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056435) (lf 1130517868967493702) (lf 2056435) (lf 2056435))) (node (node (lf 10773348927598900822020) (lf 954868679756505152) (lf 747687704002871332) (lf 10773348927598900822020)) (node (lf 4228243487) (lf 7379562415175108132908) (lf 4228243487) (lf 4228243487)) (node (lf 6510321753) (lf 828747552714588168) (lf 6510321753) (lf 6510321753)) (node (lf 3473695) (lf 7305586267904576503816) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 828739304229896204) (lf 13355901063)) (node (lf 1433647) (lf 138555109113923) (lf 8707755012281399296048) (lf 1433647)) (node (lf 114912455614661) (lf 1117009267498057774) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478765) (lf 137998239596558) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5435924489) (lf 136349911375900) (lf 7674674275065304383502) (lf 5435924489)) (node (lf 93091568025196665124454420) (lf 9371864809538799108124) (lf 130849266532440) (lf 93091568025196665124454420)) (node (lf 8929188018558074372242) (lf 1117015865104793654) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 1130534359494672422) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 253979) (lf 963865988708352046) (lf 7305658333195195957270) (lf 253979)) (node (lf 417835) (lf 9298059819944828796958) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1117015866581188684) (lf 1827027) (lf 1827027)) (node (lf 1148555360443547838) (lf 138002668781648) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10847144912192639614982) (lf 918844286085726280) (lf 882795693897973796) (lf 10847144912192639614982)) (node (lf 11806208975238779568176) (lf 112161729380396) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 1130534357481406472) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 882780299661443080) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p36474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x498a8a3ce911e2e451c78d50f9814e039a180c167063203f4043805f00b6016418090d92272489407385090046489c0b2852f25410c06576816708320c6407e80870156016c0428059040a122c20984530a5e153487c84a3016e0c04931d0f3215643d48a3c50925410c0620c808500b2122c102841308a6150c2a6854902a214bc0b7823103a2071c0b3805b27660a8407382a5053a004c05391470af606742d9830107424ce417386d30ea6498c94e9379228a4e4c9325263a6d2498c8a192990a1a4e4e17b8cc2a6d34a84284850722954a8630e800d00024d5421151478b220e2c0d143018af606742d9878307424a848a39143252a1434318830125314a865f28c190f12307a8a3c5090a0e451c8a5862d06030c040f850f9a6d24a8415290f8a6d345149d49292a5430034000861d084220f43cb88950cc618f431f92a0800f4da4003538b882611329b6d0bd052a46029b4c0fd00ba017c030805b00b24da416480bb26a54da624c8419010e017402f805b010a01649b4939326da0fcc0c182950366174c9c553938832021c02f806100b6021402c81ad02aa4e2c86e841308a6438c31d934aa71708149bf848aa6d303f4043805d00be018402d8059271602ee0d6815521de4df486c400789322bb420c80fd01fe021c055805d00b6016400380b326d217642d584e909a2124c07390bd02ce42c405d9118a6d3021c1649368a6db42d414d918526d646229b4c1c70b6e060424c805d00be018402c936d26a6059c0d18383070e4da441fc83f27114da60068009000244fc9b4927aa713104c227536d838e126402e805f00b64e2c2db818102ce05bc0d1838b0832016c042822f040a122c2db81810932016420984530a9215342a185910926039c9d3400781fe02ac00385ab0832017c030805b010a016427484d1082a124c073910d275a437a9a9d19108264e4a41fc6530f6f196c1554799a27e49ec05dc50926a5001e24c8aed01fa021c00680070002071c0c480bb26da1edc3cc883f084218749c4539188264e429c4c2c926f301749bc8167232d4de68a2850925252bb69cc81bb010e03fc07e8aed016a4e9416583e726f24e240e28373180a1e1420383bf18114de616593a527760f9c9bc93b8a777017402f806100b249e48c992230826196c22981670a5e45049d49286a77307141b993b5077e139c5fb93b78f0a2fea9dac2cb270d4ece9a38e62a763078c01553a585964e949c48bfea74b0b2c1f3937900c20b2c20c805f010a01649d293afa4f2488c20993ad8cb6123c22753ab8b4e166c61453a580be017402d82cb27420e1c1c593a5271745ec9c590b6a74b016418c83e709ce2ff435882af0f02039c2e893a3804605929d0c2cb06e64e1e1f384068fb34e1c3ec539995da070455082c727130dcc9b7c3e726dd48ae20c808509152bb60dd80fd010e02cc05b93a105960f9c0e281c124562bb41b98785080e0efc57753698a12049c9b4841ea457016402d806100be0174165922b216e43bc86c8413274548ae02c806100be017418c82cb01ce008c9c4917b244205942a69227273248aa9c4c41905960214152848f00ba4e240e0831900c201640b381650a5e4e9489f927b275314249ab53a58a9a139c9a68afaa7430214030805900b601741658373045e08140e08b0b274a42dc877841327414e9e87c90f4a74b0f9c18c80e70046009c152939d0ba2114c0b29190a747196c9d0c45321ea153487cd39921f14e7e2e8939d8eba1e029cdc23b030606b4070919122f63ad4015865b07421a241728614a73318fc9a5539783020f1c13981a303ca01542db85b3087542e614a90b8a72b1d7410886550cb21e0a9c9d19122f64e4632d844ea71f0744108538187760b349c0538d8772101a9c5c2a52713465c9b5919aa70f233443f4139825e04e4015538584760aba9b6c00d000e000405d936d083d4e0e2d78524a7030dcc203537f8826114a9bec41326f7196c229537986e64dba9bbc1d10cb608429bad195035a43ca9b9c2cd080d4dc641e88bf10394dbe1dd8406a6db20fc45a87b6a6d718f49a5536990824d9e45487c2914322d445053658d9e1c0a9a8d3510f814d8e3ad8770a6a70034000856726a6107a9b0c8bf10792186466886090cb1efc44047ff91861ffa3d2c7a510c94d7e006800b000218ac21081df26bb210c43e87eca6b716d426b5359858e0eec99d5357801a000420f93558ac64d4e41e9351917e21aa9a7c81511761f429a6c3750ea51df63ae877ca6970034000861d084219949a4c83d117e22529a3c183030e039a9a2c23b05554d0e2fc873ea6834c54463533f8ca21cfa99ec1d303aa0e8299dc23b04f14cae1c382aa8ffb0f4499547a78f4e1ef408447cf905e1efe46187ce8f531ea43df42398f261ff411c533983c20f041395337905e204e4618812a66b105420b8590a6670ed42d39312a66313bc29e532f84760f041d0532d82fa169c0c7532b85ae0cb2994c63308714c9e3f28837917a1fc2075c0eb003603b23d5c7ab106d201e4568806900b23344025325822600aa991c4f30a4d4c860f3822c9183230c460531f905a4c7646687d88fc3221c3f048cb919a232a98dc3c104e94c6644988bd11154c5e2e18b94a62b1ea43ea531382fa02cc0c8931182124c3e3e788c30f754c3605980b5180d) (ReplayFast.packedGroup 6 0x21c92084bd0a8a13cc923871121f6490a25ec4110a9e16442f384bd0596071c3c085b3087617e42fe86330eaa1cfa91cc439222713cc2c850fd91160c6407e808700c2016c02c800b0002074487e82110c764da487791112213084c867861f0cca22543cb87e703ba096488950fd911603f4030805b221243bc02d8061052e4454857c06100b6059c0b790af247243f2889c6bf222548e6043806100b6084c88890cf246f0bcc8855109852a0a9413f9108a43f12fc33c510b8016000431e861f24e14426030888b01fa001c9349281035a0c64043805901ce43e4009802302ca14bc030927b02de10447878f0d010a49f431e910921d2152c942871124fe18bc25f843b0a02199c9508562a1d343a42c851098822151427992850e2249fc87dc62f097e10ea874c52f082212f43338231113218dc3ce843b10da14042b1488b800e0c6407f805f00b60164445937721d24da486f50e986324ddc9b490db1cbe3974873c47f08264e2422685f90c0615242a190d90b2212c424b8013086d43662f384bd09d9222e445827f000e03f407f808700be016c0b3816f21b248c491190df227648b492481ad0536493c7788eef08260c6402c80e721f2004c01181650a5e15242a6854324a6164486690e5249a1c4492550e58c5e132421d50cd8a02146c86682f724a1436613f808700be016c02c88b121b2436c23f808700be016c02c938921c6194c32b90e721d21c4435f90e4a1b309fc209831900b206b414d80e721f24d1c009802302ca15242a6854321b211fc9c485f9086e12fc25e85911dfe3bdc78187111df5436691c923524761c4435f92369163104c90f8ee121b23b8c23f81ad01ce43e49c4844d002617e42a48543086e10e42d785909117001c07e80ff010e016c042800b0002059c0b7888b116243c485890ff052e084c88e911b21a218f49b748b1852a49ac8a0928711624a22866c00900024d423e0c8bf0f8122c614a82a5251a49840d6865b04fe08c431b8055116142b645e88a491633c44789841300b2114c87c852f0a9215342a192910b221c4494584c90876140428d8563251e21bc17b861b0d9a1b943d088b09117016432d800701fa021c02d888b052a42b48c19106a15b196c04380fd000e222c1098295052e05bc0b3805b21593a0e7428e830b2142b62098059001600049c4845308fe1534856910921f64334885864526df187c17992718cca077c8c5d39b1129222e02c865b00b6222c876918388fe4e2289ec63700aa10da445c16f02ce01640e8865b04fe104c02d8085001200040d682a1054a039c9d990f92712114c009823108fe15242a685431e1644f492e927324de1e0c93b85910c8a179c38892710c62199c4458753112a1ddc0e38d3f0f2e06241a587c10249222e9b7938d03e11c46322800d00161864336866511261e4c44588a50bee1c44352484390fa210a3e1c65308a5001e003831901fe017402f806100b21f0c8c191b926ee46028c1c0fd01fe021c02f806100b2059c8c19279247a4b7c0e882110caa084c971939925c1460e07f808700be016c02c937721be492489d81ad01ca008c0b2852f0f311f0e003831901fa021c02e805f00c201649ba87c3232245fc0e882110caa084c8e091bd0fde45b23e1c319000e4dd402e805f00b24ddc8c280fd22f6460c3e1918b22571af48c447c380b20c649bb805d00be460c8c2861d01fa45ec0438085001a002c004800102f644ac28484231082210c3ce87a10f861fb409380b303ba087c8b2537582ce4dd49b493928f33142400480010f314d4609493510ac54e6e45f87e6a73302ec3f7850922694e4e043805f00c2016c02c90dd221e42bc0e882110a12195488a80bb22214dd602c93770826021c02f805b00b20034000936921c242a487185090c3a02ec21190e7107a194c3cb845310d614bc2b15369835a03aa0cec19d0741462e043805d00be02ec9b587ef0a0e128c8b2918b230e073c028863104ce0c2c0f847ef8c7a1874005800126d6199405b889d03ba1e8e3d187ee8153061c0544aeda1ce0c0628480bb801a000430e863d26d1001e180800705920fcc07e808700ba017c030805b00b200340058001017646448bd90b7082607441529375232e466c30e863d0cc622543cb87e7107a108421184a3016e1424283919903ba44b48ce916700a218b418581f104da4e6a180c0fd01fe021c02e805f00c2016c180936d02ce2bb49c9910d052a48f29c9c059001a00049c4863b0cb644ec924924b0a124de630e93698cca4d242114aed8832021424747998ac64d5c43588bf016a1f0409343018832017c030808500b24eba0cbc48f2711001e1648007063203f4043805d00be018402d80592766065c27693530bb2070c2f385e502ce0c048778f0f227e49ec3cc80e721f2164428480b500462bac27981648603016420991470899065e02c805b01fa4ecc5768319010e017402f8061060246448bd90b70826074432d82a101ce0a9414e9195232e114c011919b0c3a14bc31e81970bb219a42b292a19132498e454886c832f187475a800d0002071c33188950f2e20f421185090a0e44b48ce8197026a0e84915c6d305cd0c0618c81670602179c2f2922b01fa021c02f805b00b2104c8a3816508a6008c32d80e721b1451e02c93b30a5e150c8a3859121f2)) (q (ReplayFast.packedGroup 6 0x2ec07e805d00be018402d8059216e4d4c8cd845308fe0a948c7937706c202ec02e80fd010e46542978799225a016c85b8059054a03a40528023002603b40d881af010a08c40da91950a5e3ad4759829d066e0e8418386b90282466428084a326ad001e00682130176021c02e805b0016000400390c1216618f430f8665112a1e5c3f381dd04b21afc8614007801a016432d8219042602ec043805d271211fc00391a123521fbc8b4400780b20a4c07480a7014a008c00980ed036206bc32d938908fe104c2299347001a086410993770176001c043805d054245cc76191cd23661e0c89883018046004c02c865b0826114c10c81bb036a06f414e83370a820e842c88301027616c416783cc8603008c009814105d20f149af84990b750a8605d808700ba02140da817b053a1504150916b1d72164488582e905ea050428f91b6854318f49a587ef09461afc8ba429d8686154c16d84f302810a4e00682950402003405d80fd010e017402d888b042643043f790b2801b196c20980bb01fa017402f806100b6016485b935308a611fc8cb852f232a463c14980ed01d2004c01180bb00ba03f40439197060244b431e800d0fde14042839167233a0c2c0da8140852702ec02e805b01fa42dc043829d054218f475a8eb303a24d2c00687ef0f32128c2839167225a46648ce8051061618b40f8820104da0e8408a922a817703f407f805f00c2016c02c80bb0526443493c923d035a1e7228bc5170a361642149d0a900b2016c030805f01760a4c86e81ad01d942a605d805f00c20a4c07e82c924410a4e05d80fd00c2016c02c81d1052643bc8549115052e19541089111067a445c31f806100b603f48779111010e002c0009108a15302ec07e806100b60a4c85790ee903f19643a942938526207a458c63d0ccd207e02c81ad26d2039c011820102c90a4e02c81ad05261e7614a80ec8a97029414e80e4852714bc05d800701fa021c055806102ce05bc89f927b0f3249a49b4829d054a06b402c80e721f2004c030928124be44fc042927d246e479431b928124fa18f4208927b24be3c3c786852f03a2081414990e90bca152c942879d06a20d3c1fd82e9038e4e5c0f8479d9036207c3c9879d1166226414cc7190bde1992149c41109f213cc30a921f0875067601180e6801b003400093788177067407f808700be016c05d88b121be05bc0b3913b05260a62576c2e307411b2e2d784d4853306b4916841300b24da422980e705320a6c2fc86090cae004c011924f2496059491b834123ba0b6c16081f0852749240b7922d02ce44ec29787992462150c2a4852f035a3bc4777841300b24da407390f905260a6c00980250b22493c86690e5249a19e49258413246e42c48ee86cb0c6e185422384389163067402d805f116243840b390a92156016c02f8e5d1cbe104c043805921ce114c87190db0ca62bb2855c19d00b6017c45890e102ce42a472e8e5f010e0164297879921ce436a458c0bb05924da23e1c2db068102ee0b3819d082603f407f808700be016c02c9223227248944588509244e02ec3cc92290a5e1f0a0cec19d0cb642aa87fd39b103942c631e800d001619b430c85f72632199a0ced149033a03fc043805b00b24ddc14a82970426086487f911d223643440b392372161452632d90ab033a03f407f805b21e2196c003805926ee0a94150816f0826114c2a4854d229145363ce886d0ac5452694684bd0e224a42855c41300b20564229419d8cb6104c02c819d08a51e0e315800d00021424179842326e20d3a322d30d15f602dc553419d833a0164164815926ed12f63ae8782833b03f402d8059033a399c73184bd21ce43b225ec05b01fa067432d80870826016422990f30a5e059c3cc90aa833b196c0e88413000e03f4043805b00b206b49b490f927664e2422982a5053a0a8423f852f0a9215342a184bd24ee49cc785859102b2179c93786451e1606b4073802302de4974333889311321e4c3ce88b3103e1c641a8834f0d960fec17481c705ce06728a3c351228b226438dc8a9103d12f602c865b0826114c9b482a1054a06b40ac854d0a9214bc00380fd010e016c0b3816f228e15ec3c1871b097a4a5c3cc91488e3745143cc9292897b187431e84bd25361994449879311661ddc38d44bd897a1c463a987771a0d12f6180914c800f0c6407e80ff010e017402f806100b601640058001000e12f438891b9217646448bf829503a2084431d8213237a43f68b6861f0cca22543cb87e703ba096435f91be8e230c6402e805f00b60164388919323024db49bb471188260c6402e805f00b60164445917d1d5e45ec85a8eb108fe113486c93890bf2194c32b9189231a1afc8c3871101da03a40d88013014e48e285cc4f308711c4602f805d230a021c13f87109117017402d80590cb64ddc8c190b9231d12f618c80fd01fe021c02f806100b6016444584bd221a49e491e829503a2084432a82130432059c97192e124024abc91b9156897b222c02f806100b643f486e936901fa017c030888b21fa488400384bd245d43ee20881cf00aa00aa25ec05f00c2016c86e829b248a09fc0d68319010e0164073802302ca12f42a592470d7e490c3889240897b0c6402c805f00c2016c86e81ad01ce008c0b2816f002643e414d9245053209fc2088eed1dd6) (q (ReplayFast.packedGroup 6 0x4ebe02f808aa75b20f445f93a98f5e022a9d3c4cd086d4e9607e9057006a00c48fd9137099a489a9ccc4cb097216422a0c5410b214e5e0ba808b006244da9c9c4530b214e3613f80e8a44f012c07b922721a14de645f883d24854dd60d880e6a6e31c7430a433b80c2192a19bc33706760e829b7c82b1171223645f888d0bed22ce45e88b2a6db027c074536b8396017c871c64d21c54d7e1fe8352a6af102401a8422a6a705ac8b753518f7e1f6a45ac8b510794d2e0cf8140a65300d492153198396193419381fea5c7072c32781fea5430a0c0fe529784fe03ba948c84d24e607f2325c40b0c9614c4222527f80a605ea8abc05924fe3f8c03a807100e648048b79157252211949055291a416102c299924f088949fe93f928d88fa482a911d2230ff549fe907805924fe020403f91dd22de190c9469137006249de93b808aa51b4a2c0ba91f4a517190c18f91b72182497293fc059240249fc045864124ed4a0642388bd0f5a022a93fd201006244dc9058641081601648c78893117a211c222853302ce45ba93bc7b510562274331527390fa1fe2927c84d249e197a938c581099d09a613480cf093213348fd8035084149ae008801b0c32483c30e826923f61334067525d8c321992929c6510e8e494630586b6a49f21f444d524d8cca492e2219247a156224a85ac0312169491614281fca48710243138507084542d60b391368aaf104c24090b48aab15542bf8556a47b02049c8523b89e6154a91cc6cf0c66185291bc173226d48c62848422a45b1044994522b80ba052c001808aa453012c913c1952215489619391b6a44720ac44e8660a44300cc0179056a43f102c22281490f92212a8e5c64b0a6e11128e4d18f00c2471e44d808b238321f43d943478cae01d42284345868a0e341a351bf808644ea452c1c9114946de0e591a4a36b072c19081ff2353430433350cd839607f4866808aa34b190c03481fea3431b3c3a487428897104c225519d8396044418f81ff0296466e3fb87c991521f2218bc07b089d0c4e18b8385062546660aa85d30aa5465e09b85b30a4d464e2bd857507e21dfa386c72700191c1e38685fd0e0d1e061c583830f0123164628801915a20028c7c6410cc9463611a8290a31318dc0f85187867a0cd411445198a3216428c2c09f0195460e3678704a3031b3c3198704827f104431b81f1026204fc01580bf087545f61f6833ea2f7184c0155177905622728abc6410c8648f20eec1c9007209640ee5149813e039289dc09f019d44e6089809f00551d1636787088e831d043028744a2630744897c659042144ae074823d013e09ea88ec4110b5216ac21d48199176206288bc27504fa08f406651158e7e1cf419e8550a217027c0665109830e060406650fd89ea1b6a874c09f01cd439e0e9823d0055438e19081fea1c3007c30a50df8c9e110e2058442a1bb102c0368444915f1fac45488aea1b70b6c1d050d983a2195430a50cd906e1eb2862c3890b2122d645f87ae901f22d440750c38cc607f4860c837112542f645e880aa173211c45e87ac833b00740ce50b784760aa242dc8bb10b542d60248438a16318543af86d50b2142be2048420887f102c21f50ab917a211a854c1c903b93abe3af8eae9d7b102430e846d08413abe3688590914b0bcc30f803d03bd222e30e84710cc91fbe0e58069063e07f43f3c34f0f8b1fc445e881a8f4308ec05280e48f3b1c043b7479982aa174c0d940d58baa0fdc3c040d181a2004c06a479789c204223cac5af084e13423c9c75d0ba21ce43bf478389ce1b223b8c6fd0dda18522b5c75d07d617343bf8651077e16b43b886710b7512be2e686a4895312a42b584ae8d4b1d741f587808a7b14f43d287dc8cd716d43b845bb8eb61dbc3b886cf0c5a185228fc2cb0d85146e029843488a7008c00e85d301cd0c1e3d78301801e1e5c3ca42a18cea125a076c07f01d90a763ae871d0efe15fc36d40ed8826153432b845281770fd425e400b8c3e0772003c0bb00ba001c03080fd2322002c8e080ff0d7a46e2005c0bb00ba001c03091bd0c7a002a043c3650ea500361f8877c801702ec02e800700c2017c8bf80fd232246f407f91b9010e002c000821321f9001e05d80fd01fe021c02e805f00b6021402c8413000e464c85e918126da196c9bb8213043245bc00680ed01d2114c9c480130046029c85e81b1035e47248e2848f0c3e3afc75e841302f606d414e87390a821adc2c886bb0bf619ac28e8669238e10ec44a825909321e5c44f868285271e843e2400da38a18f430f91a50826002c00087ef0cca46bc44a87970fce077c0ee82e905e60bd412c912f2396471c02985210c6610ec349870d0e161c843a94007817603f402e805f000e45ec895805f000e02ec02e805900b642d48c28eb11d5e104c14980ed01d206c400980a7001a45f423f90d9271211342c885f921710a4e02f80070176017402c91850c7a03f48bd808704fe00348be847f0d7e4e248c386570cda18648c6866911261e4c45287770d49003602e805f01fa45ec043936b09461afc8c34007800e02ec02e805b001a0a4c35e90c48527003405d800700b2016c02e829301d2029c05280ed036206bc32d938908fe4d1c10c821326ee021c042817b0d7a3b248bb830123690a4e14a829721890036003865b0826) (ReplayFast.packedGroup 6 0x10ee208843a8cf31d8433c476f8eb61dba3b6c75b0ed91dae3ad876a88a3104c22842e783aa0b9a27fc41709fd06ce0c181b28ee71d6c3b94437882210da219c411086545be32b93f08f270fc43c940d58eba03528a2c08126ed44f6208913ca187476c8fc86430a391fee26084368fe3058c10080ea84fb13cc2a7426984d205b413e45578cb210e228ec4710a3910e6367874683ff190c0e584cb03fd09f613487fb00e645bc13e806b2402196c861938884fb1fc413487fb00e610e42ab865b089d09de13b838704f944de24093888ff71fc43fd489d80d2072c9e2919b23490a66238829890e301d4226c4130a5e11323fdc26922de47740348439241a190c8fa855708aa482c91b8413228a09a22abd20b22de10e42098269241a47d489b91dd0396190c18f91a50ff620ac438889d111619948fd86170902155c2808563228b14bc29a8347242944de861826910da10e2868c0752711430e04b8268a1830ff41a891450cd142d601f8298a0af008c0654fe380ea22fe329938890db01d49c848598c5e4e9a3eac7d50702221c4144847835a039241ec82b0ff510e613481730871108601d80b708411fc60bc82688f8f072c14290c28177174405d4439a40248349058465226e190420582690f8e45bc2998445108e22f443485630a02142c284921323f618cc2088049012e10e23e3c16d04d11ece33886148a3b00fc44593490531132e860866484d33f8c906928d00050866040938884232204002c8c310b1000e7f1821923ba017c10884cb226e4d4c10c91dd241a190c33384cb226e48347f1920b0a3a08648ee8643238e47ec02981cb0a5e2254449889b117e22f443e883d0f8e1fc43d981fd011609fc0028003244209a40a444cb9fc608648ee920d0c864fda10cc21904210a66204861d24610a5601a808a8423147426591e71fc642d414c805900be017402d91dd22de43440e8865b052a08440b180072292415a14cd1a902ce42d414c808104590a66906920b23ea42d47f1916f053248548db86572352104c4369401241a471c90891fa90db42d49068fe3241645bc14c92150cae147429784cb23ce224c44c889b117a22a443e87c70fe221b43d9912f0aca022c91591dd0bb2000c9108319042205240ca82c7241f06940e351b783a208b28d4d0b51fc6483428e913727ca1ed4415889d02f6153490a863f0ccd42d69058fe3241a14742979201091a102c3208061088a471c426884723f621f445e889b0f5a199492e808b0c2e483c9d392208a3b42d428e816b235114768b790b50a3a47747f1920b00ba46dc9cb526b8f9e0ffa8dbd20d0c861ed43d9882b10fa22743fc8665244a186c90a91b724250866265821923cd46de906926b23ba190c3da87b3105621f442787f9236e0c648d0865724024a462059402a4d7196419991a0a16b42d40b391a8a38f00d48e3888aa3533f8c28e91dd00be483432193fea16b3f8c8fa920d22de017428e91dd0c8646a489742998a6a0a6228eced92169045e08b85908a33147428c5211a41a199492e861b241e484c91c86711162484285acfe324020184935916f216a48343209392a4d74804246920b0f9714cc6a2429986461f2c31f8298884710242115157839607fa897c1cb0c864f3a134c269034a037c9e94edb83964f8c1459290917301f40e8833d225d09a626591e71fc6483400d926b04d2455a14cc89d11720a623e5c82b0f6a1f2c91544cb9fc6482c76d852f056a08ac265916f26f6480404093ca8997483423e805d274a4f9404584cb226d4e96906847d0f6a20ac44e93a5280317ac33453a58cce4832265c4cb006a47ea9bdd20d08fa102c3208061274a111276dcedb08260ad49bd822aa16b42d4045537b81024dea76dcfe324160ad4900940104560184906864108fa501489b803101164e943da864b1056485444e8edaa80b01849068641081611f40b593a522de500e2998444a8030ad411853ffa7ee44da922c1cb24894ff632192a0a7f701ec9bf53f98c3a18f433153f78062022c9c9c7b51056227433352278c36463a76dc65906664684331861b24253b66040937c8997014c20881d11db63b6407b80fd21a2415c03c809f244e00ac26584b9022e4e4a9fad349231d45de8bb87b4a74b48342348641109a211c43e88bd11361eb404593a524ba483a2a0c5470a814fce3fd85f710562242227c413089d4fc6209807f0a9a11428cec06923391f163e28350a7df465c0e3444f88aa113a9eec05f0c9a4f729f6c51d02f5227e45f889ea7d70c843f390e2a7d3095431184a30d0548de8ce923691571a9c3fd882b1155208e466882307014f9e0888509007e04a2950c1cb25414f96018808aa7af14cc9eb53e38c8e110a9ebc40b27ad4f861e2830ca7af193c9eb93df863e4b8a9eed0e30d9a4dbe38c936f0ff514b639683448a5314a42bb852ca79b01b49e653db8e5a15529ecc41108714f5e9398444a7ab161c2c0854ea7a7452486850bda17a1fc29e8c8bd0f8d4e8e9d180e4a79f0c7c0ff53a78822013c9d353cd8c9649cc871c1cb21c54f2e07e905701ee4ee4868486b907a142445f886b0acd1a0e3368682a793065406653c78a5e1d029e2c11102954f0e0d290e8a78306b407353bf8c0e182401553bd88160c9c8e592e324e749cc42653bb80c2022a9dcc1ad21d1)))) (q (q (ReplayFast.packedGroup 6 0x14249c6921d042e4dde92d9377260d4e3631590a926ba108a9bdc471260d4c4e1c78278884310849c6414b8a664c02007c111001e052a8a6d14d10954a2e240928a884310840b99163044a088498392c5243a190c452918b2625108622a8421224e01940b9916326024c1c232864325e201d41128221258a487445287e5106e07f414588bf26114d4e0b9916288434c1c9c892dd26f64e4496e8221243a4c1c9a990a3043610829c8c0970092088490e930726a6428c01c861f044a4b1410d925b2722458c97181692616475417a806903be4c9c8975391844a4b149838221243a187c9c888a5272f4e6c44a8660a72b193c0bc816d02e64b148ea8e5722c54e46321938d8436496a8b8d39b22e14dde03490c3863e430a210c0390c3e496c321920d112a4d849cd842121514d4e021809f26a64bec10d82250442496c90e8643271a4b742369376a71b4e3423b9300a71b187c32192c500de198c44a889311324e6c90d871b114a4bc48b1848125c64c2c0b482f5069e0c7c8ea5353813e01bc9a993090c7a010c110921d271a4b7426091bf22160b040da9148a71b4ddc9bdc47126014dde020861f0cc622549b0939b215e42a424c8249237d4d4e14d80e8a627088490e861f0cc94a4614d936ca5174b74980912700ca190c0bc92c52186147418f916302d2475291bc1792589136602f93e489a7134c2bc84d8a443193c036828523cd107e01f841ea437193c0368837271a07f2905c2a5214f19549c74e5b9cb614cc85347cba43e1f2a904c6412495481e8558442a3f704440a3409d812e02728fbc06b252147ce1f28406a3e3200441251df904e22028edc2e321f945e69a485eaa2eb047401551738a6a1c628b8c8950cbd45b614386a6a2d7148421d50cd8c82187492640a18cee028412345058a0a45b206cc64f081601940e58111007e0c0406c90cc883f142420f516987e20e828b2d263109544a63258531225144d62d6876aa253212c86ad2630ac9434e329937ea19f01a489750cb90521f32435c86b107143262d48524a18718740ff50b38c3619923e5c03b23f5199e2038385067d11068f4853523e10276946922102da027485990d521a6433c320853300d64324222409d8f964a34910809d02da09a40b9821b2186019c865844101f647a2220c0670a66110407d90ab0cce47aa865d1730c82110c864d2470bd5430e9029203226a17ac44a9361107247e442c86c8a14f14dc90d4e5ba2e214c48bc47cb82f24a34910809d02da05cc3e54e578a6646723e5ce5722d247cc3e591f69caf395c6a28e5b23be476a72dc31f2416481490191352516481c8614e57a2e245b4894917322ca190c86f851d215645ac449885924ba45d2504c31f241519a62bf85e88bbb0b8408e45db8a4a161c26845058a6614d4904409d82da19a4813922104d2434c04e90d4863b193c8ce409da166395c72d90c9219e102c03585330c822824222884910961f2493185650bb617740b98179214e432c0888037278a0524180831d0ac602740d5850521af1f8c2b950c9a16601d41a3845121ae4324193853519ba35641b283448cd34a34910816d246e09a2333c8930bd719a42f58666a46f351491b80f5209214cc82c51df8a66477a971c52124594a3603a938aa4e717540d952398b9a17a291bc0f520a94886134922100ea46d2918c49301513b5e76a8ed70b21003e3e4800ea44309a49c591b4a43f4d24906520790b2481a90ac6410885484e03293fca423190c0fe520d8c3a198a905d0df240349cc8cd51fb893e3af28fac7550d9e1d4a8f3d1c921bd47763178436a36b46d49018461242d472e2bf8526a393213c8e3c83d03f946d623b845f2409114632d8450a22b196488a50cd80d6487a85ac64323693b6e02f90cc919b11a48e4413f839e04fa461c3b326251f1e32187c68843102421048bd8c86199a45dc6471db522de02f93ea915b01b49eb48a983a24e523fdc4110ff522462329226911f0c849ee488780be4a82442c411247121f603693bc90f7102c8e5479d80da4f7a005c1c9001515ae3ad879c895f15ac257418f82fa063a0d3c17f034d06ae0bf81aa8ecf1d5c3b341db8392076a0efc1c903bd06460be8190832705f40c9418b82fa062a0c6c17d03191076204841c883f102420f4425881210923fec34b0ff906a60bf81a883f3072c0fc4445881611120fec1cb03f907ee0e581fa8ef31d643bc44418816110241cc47121691f8e41c87e28faf20e43eb482b910e2212410c82b10411ed641587b48f3f21f43cf486f90fa21ba426c87d1099215645688548f7b22b43de481591762052413c8c3104d1e6e461879a90a7230c4294829919a20a243cc8a9116d1e4645e87908bef22442fb4877911e17da2b9c87b0ae521d643b857290e721e42b9482990e615ca413c8750ae50e064148380904b209c1c0479b904a0e02007c79b001d1e463c8800e8f3f1e7c00751a98ca6112a8d2c06727c5466e03692e2868f104c1a3433b88ce0cea18bc413062d46260e79188a1fb1d7c87e41dd8c4a077286fc06d21bd1e062e687808f33060c3cc42a1882a0a82335c75b0cd5146e208851aa1cb1044872454b80f2152a08ec18502391b6e3af86da848f074c123477b8eba1dea3bfc75d0efd125e20a8496834706040d141f1839e07c221ac4110869) (ReplayFast.packedGroup 6 0x86492d42a780c640847d48fad021e4bec0a6921d00a201ec13090a3005e4c1c329844f2726095a0a5c14d243a4c1c0319021087a1ec40168035006200bc96e9163214618dc0a5930b27b24c24260848c82974c1c3208063204211a43d8802f2146052c13f92fb013e226c0748077280247520a5d2fb00c640843d8802f2146027c01a92dd082200c48b1802d260e11a4320814d243a073c087814b088a212c42787c9107a1ed4908925b00f23eac0158319022648ac8ea414b80c640843d8802f214600c48b1803525ba00b40a6921d25f6043c7d68fa904c201dc0a591d484c3027c31b8411039e00ac08a812d03e209ac13083a1054e03a23d8c06320424c1c234864105361eb485592770f613eae03c920a8f634c1c3208063204211a414d87ad21561114297883725f647543d8925b2336484418c827f1f4f06b4412c07727451ec697d810f054a4da497d429b80c6022c810414da60e4bec06b810f0d46018c8108fa71f56075c019814d25e20184234829b00f2496c11582b50116187c01987af0f5a4e6c41b800b03be48441d6823510490a6e983814d25e20a6c8518063204211a401982570c3e449a14dc06303ae4bec14d810e829b075c97d810f00c601ec0a690a30537027c948822b054a03a20a6c063204203f4087865325f601ec2278063204200cc0a6824d8fda470412b414d821e4bec94f865300f6113c03190210066093492d814d0f62095e003808a829b4bec087807b24160c6414d865326fe14bc03190210fe203ac3e491d5034a01740a6424da60e018c81080330016093412b861f03be043c97d80d70d463e9c7d5864309962096321805f2422455c16b83d90522201c412540b87ee17543bf540980f622fa45ac03127ca22d414c5407a2da4f92a02c1ad02c9500e01a88cca803213493b53ff8c86222a9fec07f0aa54f4e018847308414e5617981daa5f74e5497d810f0d7a4f4a856c63721591b4e1d086d305cd4d2e025934a843317ac087865500c6086481053f790c614e29f1c04f08694df62a4937ea6ef187c01c53098c6e015421d530181460a8293bd1f72601481e33b824684331154234821925e145b68e0889b0bd5449e8e0889b00c64084234918e8293182c2fd8708821f449c08790a300c64084003814900c6408408790a3005e022a893d1c11136052498488b1260d42b602a93d88bdb4d248574149a60e018c0a49020821f4c1c0319021021e052623e9300821f018c8108149260e043c90e861f27c64c2431e806324ee40820a4c05900ba016c8ea93b9224d043e9f180632042043c893805b0116043c8939309260e18f43d691c127ee42b444d929f0cc617b48b6410f809a073c9f1920725e2104c98380632042027c03d802b021e43a40d2937d01161eb441b93d126ee14bc0ae814923a94df6031902100ba017c8ea925b02ba4df29bbc07b01d24dfc13f865b26ed4fde031902100b64c1c98487ad106e084c92d93f1851648429f1d20725e2018c810802d006600d4018921d25ba458c31b93c927c64bea9f5c13f01954f8e031902101f2040c893929f032a09948c253c988fe1fea903c0632042018498493070c7a481c016804f25ba187493b5377a422496a903c063204201849849207224e4694427884d0f6a226c045912700c640849bb930700c6408401980350062487496e91630c6e130421d930b8a424c04448930aa40f027c0319021240e00cc01a8031243a4b748b1819527924614260826525f6040c94f53df8c7a4932903d30700c6408403093090c7a022c90387aca78301dc9e053dd80c24eb2971c05325c51fee02787fa90e7215443952458c9249129ebc19523094f4e94f8063204203dc89353cf8a5e4dfa9e5c62b215d4f0e2488678a1ff43fc1a753bd80ee486a9d3c50927194e9603b936c908f01dc4235395a24e018c07c9020a72306b403b90e8a6f709fc8f3537781f24bea01cc03904a242a29a9c03f05e6077a962c069063e455a945c85b10e948de020845b03be462c8c751c985b60fb41a1512f8aea154a438c5f9271121b60a8811c8fdf0104315842105e621143d181de88431424211406382da018a0a3c2f3114a43fc1a94063a60e018c9788075028e18ec9c4930100c64bc422a848125ba17ac44a936110e1051e03192f100ea051c210852f0fde4df492d47ef8a5e1fbc9464421a3aa108492d817322c6467491b47ef88aa4a2a210c09700c621b49784063a3aa051c8938063260214cc210925b260e085c3208465243a111430f87ee884314cc0318421253e0a0c983864f08ca4724222487190724d4a3f7d247231d051e98087ef2146051c91b481d8a66117c2224147a3aa051c438881d27364c1c897921c90e348744388319260e0d2490e806f0842187c114920b261218f43308895273644be452935290e30d3c1799352828f027c0378223042e4b1492d930700d2190c897831f0fee20dc3e4889311164b7487d810f2786051a3f7d1d52602025c9bb92dd009205e40b992c522c6044401b87ef10e2487417981db0fd64d9c09485010a164f64319930a90e305cc8b18179258a085c92d93070c864e548ce887125e11fbe0248421253e092412882b9243a085c8c4925b260e0ba432187eea6ef108494f803b26f64e44128921d0446085c9bb92c4a72305e40b992c522c6)) (q (ReplayFast.packedGroup 6 0x3d1ca3a848322e13a7e12a84a31802522407993471c9d3a662c5857d00920114292858f09ae011c94b8255290e128c60094891d3e521445f8e98a913060454f8389072e048c5e2cbc502f20c32a43c0491d463d1c45f91719e7e3d34312864108ca45c2a42c58f0afa106422c84d717e145c68b881dca9072554a399297268e03cc6e4547582023d0a94bc02d1b8a012402380451c5a4a5c70d8e0f28ea38faa3fc5250a123002a3ac00b0fda210c14c8e38a8e703f4a3853e9894611d48574eeb9ce24fa47755403830e060c9f4c2a501dd3a8e751805500923752751cde3008e3b4a451c39b0722228c9a382ae9147228c9f48187030603cc75180e51b913a8e07e88a3a7d225544518ea3252e371470d8625005a42a49cd88951c7e18f4331847d1c714f1602e93c4a7d3024c4aa4ea39c8a03f40498dfc9147255402388a31c8a03f46fe48a38afa163c0c3818521f6135c4aa8389073609e40288047030e061487d802d03ce51cc45180fd1bc5228e12a81810946188c9f48a9f178a228c42190af084a048c6e684751d454a5e94b94751c854a5e12882551dbd3bf694b828705063bf294bc58f0b0a15f42c58e5d050a3a0a4c5c187030603ba4aac389073609e42c781850afa061c4aa8f1d1c46262c7678259252e51fc26b52979d9e09640c2818728f212842518f111e12104401581d10c02521421b498b9c463c741c4839b04f2163c0c281810afa061c0e790fb0056135c78484a3129e02cc4794955a52e0e241cd8279280606140c3895504a6095470d81cf005609540c3818504a6386c87d857d0b1e135c70e839b07224d1c1548e0913160a0c3408974931738741cd8389072215f41548e0905064d8c4c5495587120e6c13c8954a8f306140c3894b129e00aa4aac185030e2554a3c547f882251e64a8802aa52f0e241cd8279280606140c38e431df251e401581cf0c123b7ca3f8f5129063dac94b87f327364ddc7ca5485890a08aaa41d38929031204115547f87120e6c13c81cf1dbe390c128818111b2163c2be841909ae51ee05a894aa52f061c0c1864f00da4a5aa3cc389073609e4a0194791f294a5e9509296a8f33be42098f6b00da193c2088f5108b651e44268442a8f301b4327818703061fe4909929783fa4a5c74054038b1e06142be818703a200ac20884d72806390ca3c8edf042e03f46fc547983020944a3d54038afa163c20884d70826500c1298625129e51e47168e33008238fc320845b28fb45c400554798302094ca3c5403882610440c0940304aa51ee4a79479816a236aa01ce2d1c66386c31182171b8a500c71f5477830a061c49b8935005551d61298e1aa8e7011c6e29471830e060c07b80e71c1115ae2d883c50ad54536298914d0c9551be101820526fd51b605c8190a8d708041b0822ea8d304ec1b6817aa8cf0de40bd805104615196343868f0c29518e20b84130aa15186317862d0a45517e2e9872d02c6154aa2ec3cb0b7250fc9b186e728a1197639484470d5e081432e4831903220c2a2dc76128b319d42c8442b89ce10ac24754578b821d640be859b104d51562798524a8a70c2ca1d54518d1a1a1430a544f8dde1bfc30a544d8c0a17e4384544b8b365112a24c447090d031631992e327b203140d154478b0e16042a9544185925102a22c3b301660642a21c5b30de650faa20c201055950fe1e5876ea82f16e4a0b5437874e0adca1b543d8c161c2aa1dc63503e150e6101822685631c942e8877e855b0ac41c782aca86f08d412f54278d6250ca39cc739284d50d609b8524a8670fd49ce54318b5a4d8aa17c6e305f950b627d811ca8570efc9b154298aee154aa13c159068550962e886a4a8471c9c3bf54218fc22022a0fc201055550764028290a83718d43188772a8331a042d18766a82f0f2c9b154158d621c32a09c6f50edd21de106917c8f3f1e7c43b54118d221a2430a52fb87924beaa07c1e1061950363799324a803160426a53a38c5e4f629c9c207067d4da62c384d4a64b0f242d6876ea61704ec293530790321f7297dc5ad24154bc63198436a5bb1ac41fa82ab00f20aba94fc4f70239217e3eb885ea52304d4188527783c20c3a92dc4f30aa148760468230a4171a549b151dd8cae112a8eac4f30a4545fe1c78274a2c744f4844512790b6143a7efc0b91fbd42e61f382aea1470b5c4114fdf88363f9c7ef84a8a0433f7c2534fe7875a167405c812303253f7e42a87d29fbb195c8684fad892e16427d4c05323b91fc6383863503e21c1402886d10a491ec610082a88f2f01fc9c54567816e037c15c81ab0f2e113e3de87de854f0a9c227806d00d63f72227c2a71fce01a47ef42a780ba017c030917e8537017c233864f011642e422240398c5600e2130c5090ace498c01f884108410866284803f26aa108a0d0c04b028206040d08590829b01dc992414b8c9e07f2087c27f063214bc7d34063a5f6043c03190210296016402e805f00c2475492d92f10caa0a948a287f126fd052e0a592f1260e043c32992fb00f6113c0319021029a458c018916d0535045608a82e6829b052c978810f0ca64bec03d844f00c640840a692dd006a022c8e0889b260e043c32992fb00f6113c2f5414d821e4bec03d8653029a48740289307089e018c8108fad1f520984851802f04ae470444d82a70c86) (q (ReplayFast.packedGroup 6 0x2464299817902e625240798e691cba0c7472749499c52387418e8e0e923339c471948ed9c2a03cc72948dfa8ea38e23a2c0ef073616141c8858b1c461d1473180f11bb601c403980751d660aa47868f150aa214cc0bc8ee11d660e441cb81831e0a0cfc18f8b5f01be310a3a2c06f00f601e403b8ddb1e1a3b84759802f1e2a0866299829a81df03bc04b81dd01de51fc5e283890736086413981e3114607940e78bf111be1a2c30a84130446085c0f081810b0a0e441cb858b030605b40b9938312e20cfc2a88a0711da24644ca89b10e8a048c0a28e8a84330774077947f178a06140c38219039e011c10b82230056104c0c0858507220e5c2c5818302da25c419f8551129223b448c89b10e8a02cc0a28e148433386c46f849903ba03bca3f8bc5043203cc716947128c60104315948b007138b670d821901e60774077947f178a4d1c7368e7708e239f270dc1dd01de51fc5e28e2d1c3638e47228e391c5a05e40b98e290fde383a722c4711c7d25d62a9928c91bf03bc04988de92e325d44b8845b08e23d824bacf3f1e9a11947a34971a91a3d9a4b7c6010055237e7228187030a25bc015841303ba03bca3f8bc504320e241c889710d72237c10e8217080e25d4a438ed704a23b74768845b13170ff44e649758302236c05a947891bf0e6c0c083910556262c77e88df28ee02e44ba49719c8a061c0c2896f00560774077947f178a08641cd8389072209cc10b8ef512e23b9c35c82ab291e3d5277ac6b91dea0e6c1c882ab1f32523e142897a92e3104c1cd83910d720aac4c58efd12e2116c738c0f31ce139160c3818512de00ac20981dd01de51fc7198bc51c5a1ae472286471c7e116c30e8663112642ac71c91f702da38524b7c1dd01de51fc5e2821907360e240c08391039e074413986b90556262c77e947712de23744b99487017238fc2388e38978b18bc02484851789523622c8f88a9174d748575487a90e38b2a44c36502b21cb41a14ed78b1e16142be858b1c66094476b5483830a061c2088049005551fea418219268e51fc07d8e08a8ff51fca41548784a23b4aa42c1cf008e00aaa41ce37043203cc9a38e74a8ff040410c5473a68e3a0aa29c6e70db503be07782191c7e03f46fa4f77a64e07f23d9c05128a503be0ee80ef0d721ecc7bb8deb08ee37ba7bbc47d08f63dda077c7b308aa0864a39847d08d238e47b080ef28eb03cc73b54738f66115410c8dc501e637240778de708ca37ba3dbc47d08ea3d1a077c39b0722061c0c180ef0f6e0c5aa38d3471cb1518e9a38e6c9e53182c35047b384323ca43d980fd1c713ca63d98dee9bab01b43e347b3843206140c387b328c637146f190fb1baa4ddc9cd8f28a8c70864a38916d04af00bc12b47b38f660862792c06108891ece30e818503023c94332851d112a226c9b0939b23821ecc6e28dcd007600e421192431baa1404700805122e30c2c0a04f259e4a3ca644a85ea9e4b190c3208185030e4d849cd88390bd6226c8e087b31b8a379c6eb8dcd007207446ea8051082600aa3d9c03504ae51c2199c67121b108660ee8e231e323c541998f050432376c017847d04ae1ebc8e093612736226c3d9841108263c24786864111151ece8b88f090c3a490c9ff888b277e3c94770863b0c7a3ca431686cf03a21ecc7905171830a061c87d91711d9e00ac30f81d10cca190c77042198666086494bc1cf03a208a210ccf191e2a0ccc78281dd252e518c0c28187005610442098f091e1a18740b9816d1d1e3acc2998218a8c7012402380451e123b3c3f78e8ea52f11c4a3a947e94171044209848a8667282c78c81dd1e2a0ccca3f816f1d6606140c3817922ee00ac20884131e1a122c506c533141945de0e781d10455282e199816f030a16140c394630056073c0e8817904551d160c281871416283401543339e2a3c6471181dd0b0a162c016917b28e63b841998f290e8a154c8bb845508ca11447865177a2f64a5c9df47459e5205c46ed847d04ae45dc9df4333a2f600b410e86591bb611f43a28f09066605bc759547f88aa11c423b8f091e2218bc5e25473a8e611f42388ddb28eb012478454738c8645ec711865f252f00b444a889b26c2470494b82571bb51d1610a82571d9e1ebc9b0939b2486108c0ef8f250a020ba431687490e890cce02e847d22f600b400b8585072201540298ecf1d1e4f943d791c12736226c0ef82f91e4a4efc79487490d9e0ccc442873f0ce24e729dfc63f0cc94a5e02480451e1220e4747517b8c3a187c78480551d9d45c602a80531d9e22947474bf1830a061c308917a978b12fc21b49558de61dba451c185030e4efa126c6030d4107764aa88a31e3a388c5e28f090092376c78a81dd08fa3c620eec0491bb60154767802d049a07725e2c8a31c463c744aa802d0c462f1412c8ecf008e01446ed8e8f1e2a11cc9e988450f6a095a5e2c57d0b1e106426b88a31c463c74251895507120e6c13c8bc500a23a3c20c857d0b1651fc78a4bc58afa163c20c84d71146388c78e84a312aa0e241cd8279178a015c0ba8230978b3b3c0228e8f178a0bcc0bc8f04978b0e241cb8bc4953b2a7405a8bf09d4711647c648a39146390c0798e9fa68e3a0274cc8b51f19228e4aa8389073609e42c7857d0b16228ca39929729060124023804509ae149474c8e9f1d46) (ReplayFast.packedGroup 6 0x3dac7ca80371ea201c476f862b08aa4fd400784431f0202246fc84831ed63e547c680371ea201c476f862b008211540c28181084610842808ea7008a05041749236811300dc7a880711dbe010400784550112022c04d8ea700e23b7c0078f95006e3d44315804108aa0e7c2c781850b0a162c3d793612736108c85781df0016140417481a1016e390a04dc00f1f2a3e3401b8f5108aa22d4044c05900b63a7a038c071008e37e4008804d129101c67ca800f00e2025c6fc4071806e3d4430e81cf001e11540c28181030e00d40388f6b082600ac7c68059116a3a9c04587af26c2108c994850122e23e8a038c037010a003c21e848a806f110c7c089b108863e0400784851bf23e3401b8edf030e061487d802f08fe3dac0308f950c82115404587ad215647dc7628077114500de2218f81001e12146fc802f1f2a187c23f88cd1ed5003e0ee8299001e3a0403d806f1091003e14c81dd001e3b14038807f1091003e007829901b23d442218f81011228346fc8e43006e23aa007c1dd0fde37e403a8f6b0816251c77c81cb01b23d4402c84431f022834721809b02f205cc7c68f351d4e14cc18f800e93632834721494785320774040807310933dac4d88df88533077414c807910923a0214cc2991bf203647a881dd08863e0477c88491d0201ec03b8a0d1ed63b14721802f04323e32424c2991bf21fbe06c8f5108863e0450680f11c850a660c181dd00b216142c5806f00e601d40388e811df23dac7628f8d0aa2193c29991f716f6213c06f91c681b30a640ee87ef1bf201bc039807500e23a0477c8f6b1d8a3e34327853323ee212406c88eb82e63a9a3f7c1dd0fde3be401a829900b2022c3d690ab1f1a077403e8ec501023dac8fb86411f291fbe01a829903ba01647c6808b2382226c9ff8f9485330a646fc84731f190a660ee80751d463daa0eecf9511d63d440ee84711f19077614c8e43268e3a040ee80f11bf107760ee88eb1ea215f42c7829909ae390c1cd83890302162c02280471f1a1494753827b0a122bac6a180b917e907769a388eb1ea20a647218f95073606141c481871d02077422d84751ed637e420988bf0056281c13d8bd483bb23ac7a8829903ba390c0788df902f208840b98f8d1e6a3b7c3f78ea691d70a647218f95073606141c48181030e104487d827b16be00ac9a38f8d17aa22fc7b5846511d602cc4a34bd59d02074477c839b03020e447d082b305162374059893496bf01246fc82991293390c9a388a381e23a0214ccf9508863e045068f5112923dac45f8fa1114600b4021804b1bf23a9c23a8b5f05323e325afc63d08863e04506921f1ea1228e7ca84431f0225247b588bf1f4218f42098a0d1ea218740c28181030e228c0658e2300560c5c1248ef9039e3a0476f80650516010470e49499f2a110c7c08a0d1ea218740c0818712922d7c5ea84991b8a032c12482651dbe01049e588450f4642a26e2cb5f08863e045068f510c3a00b402190af27ba37e25eacb5f08863e045068f510302061c0668043009637e475380611d3128360278a0c96bf110c7c0846908b637e47a88043141b130488449499f2a110c7c08a0909823d4422d8f1d087a0e6c1c481810b0a162c0c389491bf2010c0658f8d02da09d47628551141a281a504c39b071206040c380cd01a2013413a49b188ce3e324a4d34701ee3a02221c185030e25247218bd50822013c7148f6b0886282401589b1140128267ca8dc500e23b140398ef916be38a47b584611412089479a44439b8a2f5422180912905110e22a8e151d0238a47b580671f2a1904221884f107a060c0e8891d1df2037c0fe4b5f89b625247218b5f07360e247074e2997aa2524721804f1b8a120403a88a3271137166fc8e151b89388e0c2818703a202040154e1b808603325eac4db0afa163c2678e151d022524721910900862f5270ace151c3538767bb90a89c374d1c03c8ef91ed6193c036934700de37e4231818326f603aa70ac9491c86136c70a8f1d1c12061c0c1807b058a039270acb5f1292390c26d839b07120ad4707c2751c13163c0c0857d030e0344065804f099d2d7e4a48e4309b6163c0c2857d030e01345af89491c8638247408e0f01f63c72707c04d0302061c7074e099292390c0268181030e382478e8e0f84ca032a704c06f020637e26e2c0f91d012f5607c8df896bf43ec26791089293252407f8df8929303d44a48e80940f06140c39484936311847ca49958b9206aa4a4c06f268d24662c28391273923b6476891901e203d46f549199b8a03e471b48ed9b92382407f8e7491bf0da420347c18d720aba3a2c7250a9d049e3a288df024e03cc07b8dc4824f237c07781271b8a382403d807900ee38cc70e8e150f8238a471c846711591f063e082191c711f0601881751c1d049e46f874501fa372446f874501fa37bc3a280fd11be03bc03d8de700f2375c32781cb081601dc6e8805900220e6c1c481810b0a162c299855111da05d46e68111006e24643f987f90f820c0442680ad015e11140938aa308aa116428082792746378a48cc18303fa09fc07548ed8e8a03f446f8dd10a66375c32781011bd603bc02c839b071206041c883971bbe0cfc18f879d159a1fe405980b5109a2f54672844504f2116425f8de291bf1d14077807100e601d403788ed11be))))) (q (q (q (ReplayFast.packedGroup 6 0x19e2777c1451dd7171c0d44ee78b4e5112770c2c91d8a1b0a294c4270a511cae390872b0c293b7e05b825e85230a44402882c9dbb04d41e181a29daf06d45d64ed5859e025c769c1e104613b461e082c503de3b3e11d82749d8b1aac35786148acf0f7c2b347f19cc61fc275ec05527d512fe2da84be9bfb0f9c6fe450b807a142a0eec46103b93ace321925c9d4f119c9dd4ea388c24f7a3e5c46d0f9521ae238886a9d3f116c866413f80a604fa062c633018938561628e149bf316fc6fc4e998c364efa39cc3f10e713a5627994349d1f0f0c9484e8b878249da26cc47d09b13a0e01e93949d03017c9f84e7d80824e32210c03f084108e603292a0839b073411c4e5d8582397272cc3b31cb1376e1e28dda9ba30edc6e8414b80da052a73bc473265139d6329937c9ce30ed4a0c487b80d621ea264c6310991110e31984429c47104c7114e6d877e50c2734c5b9287d114604084509cc701548c444bf8eb612fc25890c526c539761fa86b5040a4d1272cc5a528d9394e2d2926b28d9393e100917c9c8b1c8439594649c8717341f8877e9c6f16ac27485e89c5b0e9c15e83fe818b10cc2db80c49c531684a224aeb8b4a2baa70ece150c2a1d7c16f932e9c2b081435793449c1f1ac406a4e059c7a38e42c8453d8a7a06a2700c1ab089e042a6fec2cb2656101a6fcc55b26611ec61f687b09bd715d42bf8de78df64c2a6efc15307de0cfa6edc6f50ed9375e1ca838503c209d26e8c5a7032137361c78383059e1a5c13c4dc9a18e14c485f4dc58e4a1d3a5fac07922612f561f58d0896f716cca1a469f8d3e19aa5afc13703452bae05a8190941b0fd4358877c940f0de43a949b18e464dc24a4c3f70baa03543bf86ad26e104c6186813121cd251e1fb927291770f4415b823507fe0e0440ec31b05191326026826f03e112de25b84c90b211f1e01a861d119906be0d783f501d5142e28582f90251132e02f92108887014c8b54089830a061c04441dd80da4f7a038c0112711016626581fc806f0c7c0ff4003800600dc0388deb1bb6016407d8dc880e3003c02c839b07221f0422181d100e2000c01b80591b9237bc6ed8127001e37d40ee8dfd050e18f43e38de70826388c4a3804b1bc614746e647c7830a061c21e846512f63174015804f0915110e001803700b237246f7800f1bae01942218de71bea119445d86b91bf9110e6eb81271bb6251c35c8de31bfa37d430e84710f8d01c6093800f002201c202cc127001e110c0088071000600dc221807b1bce37bc03b8dd100f2375c32785850b16154402c8ddb1bd6117c910881d10fa37f4427884d1c0a20f444d865123361e7418c8ddf234238044488df4806f00dc09348b582f208a201bc00f116a00da475c16d0aa522d6008804301dd034e03680d2914701b445d4849808218ac85447b780f243a23d1c02121c1110e45180ee81a7193c8f3400b8c564d4a001c00f024e000c22a88590f6e002a044c1cf009a00aa001c0030017049c78c81830016004407b90e91cf9002e007810300e23df2001c127010a003c0c081870016104c3d18089005a00d401980311c46212422180d3128e09bc00140898f46049c45a88eb0112049c00587a3116a23ac20989491c46013c4d84949824e002c3d188b511d6003c0c28187136243ec4a382691f063c44777861f129126c69a38f0901ee39b24a3c62f279123ae00788490022442245ac7a30016049c00788b5002201ec0388a0c916b1e8c45a8089811207749a38a068113022400748b5928e18743d1812711d63b84788805f1362012c45a8e8e936301c400748eba68e03dc72e88eb1293017c3e349478f46002c20981271c4601344a48081128d25262098e23009a012c0409403129226c4506cf11140f03dc73a49b1801e060426380d1049226c402d80f7116926c672c93a71ced252674780f71c9d251e042839b07224d1c157914506c208c2475c58f0b0a15f42c59472916b22d478a48a3830643a23d1c7a30022040c07c93b28fdf190c33147a38f46049c3f7800f0302061c08180cb128e4d744a447efa212049a3d1c127001e040c3f744439da63a54318826f03e20c0c117400b824e110c475800b005a00d408188a3001d002e042800f0302061c0058103019a01c406589b1049209bc42287a3000526c624c82991091002e0078011001626c424c8a0726c20a640818848801701340088249140e4e6c00580f728e1281e9d481870306018402f805b1dd526c60c080d091d723ac78649498932131c2668f111d7a3c224a3c00f049209bc0058ece8fdf06040c387ee91d701840078181030e1fbc0078181030e23ac0668071019612642668f11049209bc7848ebd1d9e21143d1c7a3001523ae02790cd1e11110e093800f08863c34790806111d600de0c08187006e0332475d17b27bd110e007858f0b0a15f42c580f7020623ac4a38e831f06110c03849478c82003c0c0894710924424068802d009e01341248ed30c3e51f24a3c64100c2492c9fc48eb801e06047b78f5d098e01c450680d1005a013479f82491daa4fe48c5800a91474424424c4c7099a3d0a3f7c02d006a00cc7848ecf099a09bc069444380224d1a14cc61d215d077635c800e81b311fc04dc4bf2279022635c8f1080e3131c88440378d2e032a007c00f08863e040448df90906) (ReplayFast.packedGroup 6 0x7844638230a1c350c485d89e913da0b3c0f082272806231c0e3808d026307841e08130918f0784a189463078205cc0da8313061a2b7c36e88c71bad42ee1678dc98782101a3d0d14503c207441e0943500e6500c9c787a10c0e3724098d0e126720e540984dc9848e2a44567816d0aaa2c540a28dc9217551de7e6902b01fe43c207acfcd1f7203d47f854758e060c3aa01c1e1078201140219402a8e7047c186547189fe1642a37cdd1261e0412463c5a7076e19ec34b8767118e3452870c0c321c1518ea188d3b06d250c469d83c1059a101c1e783e928c543861e08195017a4384186546da60e0cbaa31cbab03c250c469d82cd0782101c1c6838f07d60f9c18693391b82323408f80ab032a1e8c58e87db02761efc6d685a103193b468398ff301e243ca70eced10d123872a1fc231045250d60399130a14f01cc853539382c24e4aa18c3fb01755076393940a9da31a447685419818609caa07c72d02c60d0aa01d339072a0c329f5c7a3175522be08f93ea8dcb22bc372407d8baa0fdc03e53f9966a1e8c5de4edf846a3b7a9fac3c50cd54fc637a8754a7d702ac0c553df8d0e4f0a9eec67b1dc14f2e37d813b06254eee3288746a7671c3c9d4c6a30ef14e9e1b885b6a72b0b3c13b538d82a6071a9c2c6f51cd102ee6cd80bb26f71bd41b88754a6e3366c9a9c6951bb502ee05d8d9c929303543548948a68f1a54a0b4571a63a037c192857103553cd699a85ba9153047c09d818f031616840598c1880fb22a403e8f34a66302d4988531f871e09ea90ec3a9057a394a335c6930cd544261d48aea81770db43c380ba948305b4a3541ef82ae11242aa40bb83de48743b182e90176367c16483c303021d741fa86b1141a4cf45208d9b22121c8c36386c328ca13b290ec1ef0f0e071c7078d9ea42315dc2c384d6a19b05b44a381c6a18f07548704f7d8aea5002463c8c7262a2baa7bbc69722153a3e3b0823f074107be0f787871b3d0c960bf931d100a0c9441148039ec226523d1c5c91ef91dd66158ee7163d16de90e8752851f03242db42479522037c55941ef8eea1a8c0f7828f0f460b6c1f886a90eba071c0c083c3026a3a3c1d0933d061a028412386350346009c79091928f470fc416d8153036a251c1a180d70e4e4332147cc7503de0a3c6cd8cef0ea63d84392880326a50a3e7cc81ef1f461dd435181b519de31d41d58757263e303c58287cd0f7e08d40be8805104620bc147831b07fd07be1e081ef05b6431c90841ef8eea3ddc0e3813507821ab43548d9b03de1e8c1c6940e8f4744243d1938f26153dde3ba83f70baa01f498541ef83de1be418947758eea1c346cd4803a66220b23bac0d51ec21dd467780d51f323ddc9b8877b0b7a200c63a47a78f4e1f7a401c3ab0eae200c3ef87e1100e2e4c0bf9346900706ac5c947a982121ea440153719eee03547cc882d263a4dc45a381ab0b7a1dea9b8c82d263a1dec5c985d1265d3dde06a8f771b3631d4392935387561d5c5c9817f265e1f7c3f08807268f22ec6075331a63a4cc27bbc0d51f3220b498e8d9b0e4a4d1c5a38f7719094d1e6cd8725105a4c7406a933197264cbe90f8d92a6572cd47738a90a6532ef47738ab2a46f48dc5eb531f981e3b9c5824775a43a1d8c1748775017603543be877b071a15d40e383c1026a068c18680c904de0994362c4ed0d89487616781e126164874898530b859e4a860f08228a52313cc8cb524b87be06aa8bdc0e322f5487e06f83df1e11431e1f8875d0306377c0a983a1128e08f47cac07901d102ee8638cb91b3e02ec90f8f95249549de0598ee724e750dc935c8010fa5492e6cd87550ea61bec04b81c7026a05ec07688b90916123411684e726113e567ca8d9aa46f3b9c5674f9587ee175488480d528161d5435486ad00fa1c9437c87a326fe3e5418482290d7a488604b848c9f2b502c39280d50d5a0fdc88486f90d521e8c9bf85d503061d7499e8f95110a06cc0b6848a9f2b035435686a912921e8c7ca521fa316366a908c1c707820b6c8f3c135281d471e3818310a19b3e8c6458c2716360f4c11a90cd1dcd462e3938752817702ec6cd4f1d85923c727c1c42709a502ee6cf90c719720b2405d4deb804e039a05dc6b1286602ec1fa86c70d86139c7c18deb0eaa1be435082430556025ca37848b261208c27c1c6b11c1e08ec7c192dd21d24ce2454c8b9115201e44a3407d9f5622a403e81b2a31302ac6e8442988523d428bdc0e1005545c604b8230a2d70b7c36d51498df21d52884c2df0dd60a7205dc7250175438616e802aa19b50743e64325851a0c940d350c786da32e22dbc5b70345431635886c69e431cdc79050bf9ea20044024937f0919382612082b28b1f15f42c78e0909a93e8e15d82bd17793e8602691849f330f4c7cc47a18f42452499c4f9987a231127cac02701d13e360cd93349f070fd49c24f8185be0e827bec0df03553dde0a281a69edf2c345758d709ed7322c06f8ba89ecf17f42fc87429ec331d406f8b929ebb4c7c1ff4f55809e10ea36ac6d50c293d46247848700ea4dfa7a1c427099d3cfe05282469e6b17541fb84bc9e431cc430a4f1d84023c6604b822e9e2b025c2474f118d023b7a786c23f27853c262e381aa9e0b16dc1e380c902ea068a77ec6b1058a1b0a77cc2cf03c2375c1864ef5847e)) (q (ReplayFast.packedGroup 6 0x1d4aa54c22102f50d7e1af840692ab16c44aa532b82464caaa53c0e903655296349876aa9470d2c66554a18696208a76dc4670c9e3b6aa4fc025002e032a34cc5b50d310ace159877886ff08a41bf822ea93b171c6dc42b38d460acaa4dc153128d5266367873e858f0f9c163949786ea101aa4ac3732921524e1df876e8d331a64a46c6f10ed5521e1f2835b080d51de3798754a6971bcc3b551f1802203a20b1c3ef02c50bb617982ed23e2096a82bc04b20ae4d2a175c3ad05d550c6367944d0e7d50be2d8870885df0bbc12d542387c6172416383e704020d6ca1187e111a2101c1c2838706824ecc155542386b60b1c1f185c9020a06a406b8143281f1ec41ca8e4e9483290472753f98696340a9f5c229045e0dfc3aa53dd85c2393a7b0c3d31c59208e1e88e2c853f0a7c7b042eb8f9a1f4c411880105d50dfe023943a85d70dfc175825a9f07139c7c148318786161c3ca47fd90621ff29d5c123285d20c641883fea7271bdc3aa5387875e1684091818e9ddf0f6c77753078bf21c12196c1450b8e0cb498381a8a66f0ffc99b82faa65f02d409e532ba69e0bf2994c6f70c2904f62d383b7027a374258ec025002e033205dc0bb163948de00d8011019d265601380190195237e2e483e303511c061e287010b621dca082c3e3132902ee08283e701760f1416588de8f9f1f3c7164e098c0e1944704802aa40f111c24651f387a20ffa05dc0bb0592041205dc36d0175444e27983c3884e4e0a05dcb1d01760f0c9c381048f6f0abc3db82aaa1c301bc8744161840a0ab20adc7130ef104c60b0815b005502ee87081c701762b7c09880bb17d234ec77387d71192169c1da81051a7627a44f68e0f118a1d5436e86f90dd64f743b350e1820a0ee49c34f818ebe3e027d1c04b009a0c4a7b7c3c528253dae2d791129ec3029490348c5918a36f279ad33d1e6903d607a947701e203e48384f358b720604a0b8f350ce20352462c8c51b7d04161b681049ccb1b3c9a187029cc30fbca074a279446289c0154e0b87e2508a552c30d0c6a0c42082c1050176041469048c58f0e34e2454c3ef2725200e3cf87a28eeb3e8c3ba8c528f3f1f841c042d591a21de2123c229046201cc9c741f7846a2312082c1c105aa382c12381f7078a1dbc2ba876d0f3e0b4c0fb8247078a1dbc2da856b05aa2acc0988aa5080e0fa43aa81048eeb0aec15c8be885ab07dc1e282470ad61db4335867b18ea1dd416a479fa9221aec3524775876602cc15c82351cca097e935825e85ab04c460741f7960a50c416a41f583ee07d43cf42d59a420ee416a857185a6524216ac3b910061dd40dd82470262523473083b3057208d445482d505b615c411a83b302fa1d64411879b0f9a1f6c77393ea915302cc1d98131061e0c440eb9493115139860988c268eeb091c3aa45719b821dd45d685710f99200e09881bb1005382e05d8ade848f091c58ec0bb1a4123161da8e71118a3c420b1c5d302c606ca40ec6570e7d091e0dd881d0e020ee40988b1d18ea091c3358f6101d603445c98b0507be05fc11a82b9076602cc7328e0b0f9a0c94411931d19de0b5439c932e848f2c7463a87010dea0ee4098866b020a0b4c2034105a91a08d415c8e61163e2a441238af90f4602dc3ef87bd100e0414146808503e60b4c1174e6187ca0344a468235057205f41d980b31cc23dac73287cd100a0a342b88bad16c21d6418d88228ae34c742b887a31a0539961d98e291edd3986201906a963b04c437a8c26903b06ec40e4307860e022a40ec3b905a652448f982d318ea0ee436e840701d60ee4169838d103a075c870481d826248dca46932927560ae411a8e6121d639949958b1d1b822eac1d9881d0f454cae11a82b9291a0ed440e93f9290e4caca49d26b04b54fe61da8235057215c43d187cd0ee920763ed87df0f36201c40e53ab826230a46158aa5166a4eac9fc83b70b921f6c3f088c111a21d9c613867b0d861a8c3bc870f0ea54ca606f932905722cd209ec7d7027952461f58406a91f02cca37548d87be0f845d6548b8c5a1b02a43cb3501662a42a42c6ad0ef94f7e35493dea90715d42924803991e2d1c1f18802a46f340491b8d0316c24dc63e683e1263a1e8a994c24701be2eac9958b35076e1f4c05982351002096a401cc8d191e2d1c401932882634dc4098547f89de14f62e3853ca8fb08ec1608274a61f4c3c086547987b6380279ac75b281603542ea86511e69518e34a917fa2fe101aa0cc3e70586101a0f6c3c103da50629b9c3eb26e550ce1e086ff0d361db2a01c6950d85231e1db8aea82630db4a1888c70262518c69c83c1071a07841868e8b0df634a42cf86dd03c20e3c1e0813528062b7c3eb83b711921d9c33d82cf04e9500e08f813515be4cb61db932c918f04c42008131118e0e341e081e121c30c340b9823090071f3498e88029c3b13e438f86eb22d537260b68554918f100c09842079c3a071a098c1311b9250c410389e913da231a85dc5d1286538761e08135051d37261628130918f08ec1e081e104ea19ec0018e1c840f0da410347a185b60cfa103c13105863722098c36d026104f6464876682630b3ca1883c1217627b44f490e103c21e8416d8207061a04c446381c6826304f409847a1859e42ec87081e12806071c0c487a10461500e85d82cf118f) (q (ReplayFast.packedGroup 6 0x13a406886b909d603dc0df9091281240da0dfc0f7010a17640df94090ca6112c7e590350a5e3acc44c90d52ab106fe07b9063211e40bc02f861900b209fc15c82bb01d606fc5ef403389d2034435c86bd09d648f4ac9803320de424430c908d08fa0d6c83d90c1063203dc7d5902e86b703dc8178fab06c608548138bf8806713ac27486bd0d720344ac9864108d20d6c83b86190cc6226c8e090730f8e00cc836913d20a50d6e27584e90d7a1ae4068959308d21904030835b249a02143e3916304610d6e07b84692b2a40dc7d5835b06c62fe415e8d0eab2b11a43208061249b18649265027857a094c15c90271f560a941ad8c4aab2741d407b90352b230a94ac2558f88ce4262ac6c6430cc2224c41b823902963ecca048fbcab170dac9da518f8c3a116c8c740598c86016216ac7e105a9504e1e285ad28250e5e1cb8391067d151e2a391dc8fcf1f9c8cd558980da0a1492290bda17a0afaac3c49109a956160de80eaa1bb193c86e535d80824d72ac1c383070a45bc228833eab03161c2bc8522aaff172c92d557d8b5219a4291557b87720c3c20355798b5e148a8bfc3bb22fd4d769ae8424aaef21942f155758b5649c42f455738b524c8aab8c3770ea955be9969351035155b6349934aaad70efc335540387ea1df2814c3af031d3f2e81480fd1f954c2e1689402a3170d648c54f1d86de4c2a753c3611e3900ce0198ea68d370f2434d42eb86c20baa73ac07f1ce922ee1cd80030cf60e2413c4809901222ea729c3b31ca5519e0499466987b0f7461e54b5830a52d2ab4c3d707a60f4462453dbaa7e54847ffcfff08da40526d4c3b30321356e0ac93da94170e0c1a1496f941625bc2474d559b52356c2ad8d549b53157c2b08da8a797195c3a34a5186e24f2a436c55f0ac22942096c12d10d9559e2e085c30b7e2e9aab2c6330875492e06f924aaac730c44638aaaaac303d407b80f301f63efa080c10302023ecaaafc01b0022032a69ac65b0c2934b6696855b1a6955760278436a50f55749434ed19da25566aac8fd301fa40ca7aac4cd1ea909161228678aa335464aae81031fa55576a8c9118aab754fcaa0cfff2a824052aacc0f301ee3f02aabc5870af2149aaaac2b917dd554e15d82bd17810c3e1c68383061d55460118015019d550e0e79542aa9f16e43b9554d8b32166c577554b88ea4b3a380c6950e0155262cd88c2aa8f013c9ec554587520642a9fd53f25aa1174972554383a609d2aa0c45b201154fe2348475259154f62cb85951a253e8e7d1913a90db13ec436553b82b21e82a9cd13d0866146c3198312aa6f38f407e8df2aa6b16642ca8d2caa672b9405a8d1aaa630f941f391449ff3166c2cb859515e92e765ce855b17493eee7dd8feb02023fe2a97cdbb0ab636caa96c5b5099d3ca62fe8f28aa571a34349843aa36f073c8db4227839e089a543c0b5150d24d615e82bb1269278e77789e2aa53180430786a090db0b74436424d8bf20932a93c5990b36165c57e50fd871a43f2a92c4f90e5e154aa91c5990b361654588496f92de10ea113c1d1044d548696f92f508d2403aa8fc62f08653d563178f54862b0e341c18314aa3b1f640d45169816e02cc5454e8b8eba0b6c8b44b3f835a05ea593cb27167d375e6eb836d1d15471e8e38d32aa3705542a84a9b816a2a6a628c2b918a14a861b692a0aa3303dc07d900e967f2cac15c8b3eaa2f18142fc8702a8eb073c0ea86130c0251d2593c2bd05762c9a12cd07304b247a262dc4e309c2316aa8ac5990b2e16546ba51c78ab634aa552caa5238d544e9c39511a6a23bba994c01d00220502374c6e926514d2e2d8934a8233060c08c81b2aa1f16c43b8876eaa1b0b5ca6d433187420cc4154550b8c6a1c1274ac5b31d29542631a870aaa0f18c40f8411982320e82680cd0119993cd61fb81810eba0f2c79a4339a98253fa08cc33902311ff61e887fcaa0b010c88551f1802647c2a81c0130022039a36ad3350daa164234dc69b2a031bc43b64119823253fe36b82e6a9fb1c3ca7dc2d7065b0f6c19654f986f21d529eec5b10a450bb6316870a85d7053c9ee419382fa0bac1768192851f0f1c14754f7828645f2a7ac3e70586525aa79c179091553c60bc875282b70f740ad54ef81be38023d1c3e10f4553b62e9923aa9d70efc1afc3e506bd53a616b932aa9cf0efc4aa42fd874a0bf2a69c2e129a54fce0e593f303f55396387874aa9bf1c7ca6f54e38dba1d2aa70c71f0e525042a6fc72928c90a061408328a163195c85853eb84024faaa6ec3db07c6340aa6dc235075a1e6aa6cc3b10ecd535e2fc8631048d53563029250a9a70d8c72745d78bae164212ec7ff0f360bc412e40c783c6031aa68c34b1eb9533e10083611bbd53360f282768ffb0d2c3fe54cb83ca08a2a64c379045d4cae1d7932b270d531e9a8921ea98b009400f80e4a987029c24b54c18046007407454bfa302149a851c3d9214552f61ec82d70fa9031e0638272a7570faca4b534f875e4e1c9a793aaa9771b6427d82e6a94734e4a518cfea9730b8c1a042fb85ae0beaa5bc2c104020fb49a253978ea610e621c8754a6ef187c9cb9376a96b1d7c17283a0a967008c00a80cc82b717140ad54b18156373299bc2d706964cda680c34b1a011a7e1e4869ea95f078c0498230a95b079438554ab8e5a) (ReplayFast.packedGroup 6 0x48940fe92451e723cf413f88b48ac7085c0b6803b21563ac42b184391dda33768fb8ef28ac705b410b8eb104463b941cc8393067e00ec2f5889924c622cc2c185890ac6195c7818ef30aa614d4191809719b9158e6ea84130ec21d7c0e788ad0c2a3ba431a8f010ac63c0c19186cd0e3214d477945638ebe1d742b187469bab104c3b0875f0eba073c31d863f115a18547818ee90c6a1d1c78085638a5e3bcc2838562987f195c2a6874697bf194c35b483b9dc620dc78390cf02da3ad201dc221112600ec2f58f1a8077224c41d8223042e17ac7998ef700763da45ef93cd1f152f7e10b82210446224c2f58ef7107600ec7b4864f00da3e7c5ef81fd0ff2213486e852f1baa194461f4dd59dee193c03681fd0ff2213486e839d07260aac7cd88a31cfe03ac0d68ec30a663e2a61fc75f07261d741cc874717e705b419f4bdf9f3e085c77b87610eba09fc1428f9b116b194435b48ad8ec21d7c0e784110c6e1852310c6210a0e127420e403b842e3bdc11182210ec20e742c6839f0b060e4c2bd8589039e104c4568f4f116a3e7c85886170c6218d40f28f8b0a463e5c7ce85072486107401d8499093a39047bf91bf09060aa473f828318bd22d610b8221044622b47a7840908263bdc79987610ebe0e4c3ae8399039e1c3c3268321068222d430a86170c6218d47cb8f9d0d9a2f7c7cd8bf317f709fc35b4bf39dee0c84326807503f61fdc43c93cf0e312f7e142866d27e522d677b8321073a0e4c32982ab1f360a1404b8c3e915b104c77b8f330ec20e742c6875f073e160c1c9857b0732073c31b8481216218547cf83410ca60c841558f9b050a30fa21cc6410c863bb2210cf8f178a3dea130c2611ce6397c6ea8e8484c342ac41b92131dfe469477641779ed23d3c22e8df68297187430d8f5881a7193c11c9327109100ce27584e90d7a1ae4068803301a6427c83a8fc31fc6423c0a5903504c2416c1298bf301a2427c83a905b04a618940bb907f07fa10e42109087086e10d431985a921421dac3b282f517da55ec5e7443980921084843417782ee08748334177a0ea193c11c87f3273642a401e817684c341d427484eb227a421c130842188b24262130c21720ce40d432782390ff221340b690dd213214cc827414b81a613a406884eb00663f0c7f1908f0d7a41d435c909f0bb2564445a9067210e188c84c84590296094c82d822320fe22b4130904f02d2410a0a5c45901a2052c82d8e7d045214240bbc1772085052e83a822320fe0ff40e28bde81a700cc27480d10d7213ac069814b084210e47d9940917f510e67e2861908722fee7de84651f8110e691e8fb705065632210c03309d2034435c814b1f8a186406984eb08423ef4a04923d1f6638e47db4421806613a406886b902963f1430c80d30c8210847d98e3900ce3edc32a8fc10cbe224c855844523ee192c2978fb51f9222e419e86b10e821d1c0b791f4884300cc27480d10d72052c7e2861920961084ac88fb6884301b402c414b89d2034435c86bd09d63f8c21c8bfb116a40dc210909120d24224320861d0cc6052c44944218c32034481b88b51f72190c331889511264d840a59081211a10840b99040829720dc0a5904b84fe56127dcd0630c823ee281bc8b520913f2e12990a8916b44f445a4bfb887213ac7f184e901a200cc06986b917f63f2c8248049086e40dc30b909120d219048135049a092116c2329084a0934204238908ca06f18647f1903720c6190c81350378c8211948329027a446484a7e5d02f08ca40ca5fdc4e901a213ac7e5861f204e38e45fd9036a04f2fec8344fcb89d213ac7e59069206e417471c913d0c3a42227e5c6191f96418c8178e3980ca38e27e5c6190c823f2c3318893215605b481991f720493f2e320861900ce38e47dcd24f02da41948fb904a9c730a0c02c443989d63f8c27480d10066034c35c9591042e10e471c86411f72417430c90590cbe224c85591f702da41227dcc64101a2187c331889321562fcc129903700ce485271cc217212241545fdc25317e51fc61fe82be8873085c21c846508e2424482a908104a6012421b84350c6608742d490930ed61d543b28c2c8873085c846845b213642140248437086a18cc10e85a90ed61d5484e8765185a0d6e129905881a71af42758fb91fc641bc06986bd09d63f8c83786b920ee18641ad905f2b2240ac03387f120e61954320865f112642ac222864b0a5e41e445c821d067a1ac421c87408fe319043f8435b86b641cc7f1906f0c86197c44990ab23ee05b482647f1a09a41cc92791f686b73f8c83780d388ca41ca019c4e901a21ae435e84eb0066034c83a905f20ee0d6c23e907286b71764759889924c60d6c8378653089614bc2b2907286b73acc0dfc8932156437a069c03309d2034435c84eb037e0d6c06980d10f8e2fcc15c87f120d24184129913d20a11fc60a58837112622f2069c4eb09d21ae406881bf06b6018401980850d7a427c83385e701a61fc415c82530296416c3fc913d23820a5484347f1a13e2f7c117822b1cda0d9c1ba8bfb0fe21d9485040d38576034a1adc4692b1d06fe27480d109d606fc1ad8653117e112c00d80110b960a8471c8e411c7e42642398fcb210d38e623a847d0b96421471e8e391f9710d421b851917f318ccab9435ba11e11f484641bf8066)))) (q (q (ReplayFast.packedGroup 6 0x397a447c619115a18ec7818faf1f26017c23e925d00b2226c14591c11d12136412b8ead111e393238bc619054e00ec11788ad0c76086477685591eea19447b887171126226c41b91c11d0239cc03b8f6508fa136412b8e9b1c6a223e132809f1d791c5e67e8eb28ab3488c9b5442188fa4eba153c2190076378477282a71e5a1c5c79788ad0ca63ce4799807f00aa10440e784211126226c41b91c11d0239ac798847d09b23a4c089802b013e1562210cf33084217aa38bcf33007637847728469037e17aa2acc2571c550a9e772803b1bc20a9c797864f08ba113479942a79e663b940e782190076378402f82a71e7a193423a844d8e2e4832153c4130ec216343af839f0b0615ec3ae916f0a9a195c85884550e8e185c18c81ff1e65086601d8975054e37847728f331d6e017c321844d1e7a156410c8f2d0eef17bc906471780be17be44d91c11ca9086601d8de11e66156432187610b1a0e7c2c1857b039e104431b90b11e5e086444990ab23ee3cc210cc583039e10442bd87610b1a0e7c31b90b11e5e00ec6f08f330ab2190c2f78f3b0432099c92e8f368bdf224479842198b06073c208857b0ec216341cf863721623cbc3d98e9300620864798455988ea11a47968f2f0cae22b2226c03b054e3784772805f1d6e3ccc91287f9106e4704449844d08423a6479d87b327ca3a4a226c2cf12e9108623e8f30869f00bc30c93e8854f25d401d82a708420d3c77b8ec300be19349b587f9238215647a78035011611540bb88b705d21134167943b03e23e742fc888f0a5e112a226c01100a23a94226919c8ab33bdc1678e6305d222da1a7c975054e156431f8421059e0d3c2f5866108f611d423485ef0c32198c190936b0fee21e43bb87168cc73bc47748eed01b23bea1a7c8931132226c41b871b23824dac758805d06460d3c72a82e91cc63ba22acc2a70c7e25d4210870f07320e4c19f82cf05a6335c7588eff00ba0c8c35e86bb1de23bec23d85590c32198c3a6889b0f6647049f28e8c99af017c85a847d08ea11a4445cf651e963e4432988ac884300ec6fb8dd91ba6489441b88930fee21e41908643007619842f787190a6a37ca153c97500760a9c2108df71bb2374c7038643219e195c41b88ad112637944458df28843104c3b0858d073e160c2bd81cf08423bdc7588f0300ba195c85888ad0c6a3ba47808e551de633743d7442180be108431d86571f3e3b3486787f9106e47044498cd708fa3e4a72ac4750529108602f84130ec21d7c0e788ad0c2a185c31a84211caa190c02f80370cca3ae47658ec119ba225272ac4211e9e3e7401a8e3981161ebc7c58cdda6c239da210c42117f73d3c2398f8a884311f423a8f4a854f0e641c9833f00762fec4568421054e395466e8df71bb2430c6f24cdd9caa38e466e4e558ebe1d747618ecd1d763ae421c87470a5e1114923918e9c730c7c71c879d219e3da271cc75f0eba1fdc3fc87c9238248ac045852f006a37563a38f5a99bb3bdc77687c71dd12fee01d82a712ea18ec5fd8ef71bb23ac477684691baa33743d64dd588d2095c0458e1f0062099474687b31e0242cc4498cdda15633725fdc63b00760a9c4ba8bfb0ca23e7c7038ecd1eea11a486787f9106e47044498cd784ae022c8598e4d00623ec413287b31d592fee01d82a712ea335c18f8dd31d863aec234920917f5335e31d9157106e224c66b803b1ed23dc44588de919fb11f47b24cd78c76455c41b88930ff247043fb871b0bf200ec1678cd719fa2f7e6fb846517bd33f601d8469069e05dc1748e6299af00ec2f58df7069e022c174802d03e12fee6e98ec31d9211a44584bdf9f1611a46f94975807608ba310c3210ab31d6c3ae8cd71a0a1e1c6834421884237cc7b2845d1e9510862108de508ce3d02210c45908e637a201dc2170442088c01d84550c4205b42ac8fdd07320e4c19f8455008e0e743af85830eba162421c855110761d1c31b84370ca20aac5fd84211e1e3bb475d8f711eca0c7c142847718863d7c274855f1889108623284611de610845ef897497f73cc42328f2e92eb01b43ce8eb5248a3b222acc16d0c4200ec111821712ea160c2c4855908720e641c9833f08aa20ec5fd8f65215a3cbc7768ebb1eea0c7c29a919d19fa3a6c290875092eb05b401d84550b0616244ba4bfb88ca11847798f311f26108403690e317bf1864911483b9076116c2328f4a90773d942388f408c4305b410b8ef704463ccc76186211ed2193c0b98f8b1cae3a92310c2211e36085c77b803b08aa088c0b68621050a0a0c7cd94091cfd188677b8f331d86115431094091f3619240b98f8b1d4a46742978535068e3e7a310cef71e663b0c18f839907260cfc22a839d0552158c7cd81731d4a1884324919d0a5e0d1a310c75d18921ddc7cf45638ec21d745ef403b842e088411185631e3600ec41b8f331dee18840b68ec28c431d843ae8069258a0c7c922863b03f22fec7cd4563807620dc1118221042e1d841c9875d073220ec2f5889526c205b419f85630c86484c6ea875f0b061d742c48eb71caa3b040378e391d9a188475d855100da1d1c92286511d9118863b0858d073e160c2bd81cf0826195c85888ad0c6218d475c8ec71d96188475f8483062d38e676085830b121c3c19093cd0aa607ec75d828521a63b226eac069258a) (q (ReplayFast.packedGroup 6 0x44e2f5802d8002087c01d81cf1e3637dc77b81e7005a044c0fc841100aa22b431d86530ca23da47cf887d1d86099c3fc88871cfe07fc0bb4267909a099a0bbc05f0ec21d740bb8f9f0c9a07f413f86b70ca63da4940826786763e2a0bbc7610ebe1d74328933f0d6e0c640bb41f980023d3c01681e7007637dc1b680351dee017c3af875b2a1638e47ce417784fe07e2089c113005a000401d8df71dee017c10f8f1b1f3649143fc91c102ee0a547a741779dee017c78d8f9b248a1fe407e8e41109a192431b93c91f163da48fb81771d85044e000803b1bee087c0898f1a84cb0c0c73141ff80ee00bc0188e4122723a92016c03b1bee2fec000803b1bee087c0ff802d1ed108661b68e6283ff00ec21c8df683cf0de400041779dee3c6c1ce839305563e6c4518e7f00ee03f49b68e40805b18dc78d802d1c824f24089c1031efd00b607e8f1a800300ec10c82a70002079c1178ef7005a1d4c2c181ff039e15ec3b0858d073e05dc7a7841121623da421c81771e9e22b43288f9b0b0607fc0e7857b0ec216341cf841121623da4394872b007609944518e7f00ee044ca0242659f16228c73f8ea500623b6c13f8b3f104905de0ff803b083200d40bb829b1f164ebc3d7936104ce3e5c311826527a61ecc75242678ec21d6c13386a10f66126420f8ea4853700ec20c817703fe1d842c6857b0eb60a6c7cb82670d420b2435f8f7f09a203e49d28e7e82ef11548b7817685373e7431381ff07160e64132829b02ce0c4214dc67b1f3a10642c6857b0b1207c4028804d1d4a14ac72084d705ee14342518caa84cb00d402f82651c82128c9d690ae83ff18d4a7c402d83ce000415382190ec21d7c3ae81cf005a22b47a7840903fe104c30a86170c6218d40f28f971f3a0a6c2a6873c85373bdc0e583930eb60e641a08f9f0c9a0c849b586cd107a34145ec867f0bed07fe000802d115a3bdc01d8f6902ee10843af875d0e7a1cfc297831903fd00b60f380011dee017c01d822f04321d7431d86070bf2108432b86511ed23e6c01687410632455c3fc91c10536390412b843988ce3e2a14dcf9b1ed200ec14d8e7f1146115423181770ff63dfa14dc04d039e01dc04f802b02620672016c52f1f16119c14d88a3005a00d401780311cfe3d3c7208ea500ee099409f91848843000477b803b045e0a9c1c9839906823e7c169862083ff480486e41e7800200ec6fb410f880e262a000c2a7043200ec1c98399021e079c6ec8de50c8618740ff8de9084200040328dcb01da0d0470383210cc200ec703861d0c861d7c3ad889511264d8441b88b303f609fc7d3852f0e3237cc36684710a3a380c2118dcf0c6a223a210c03b03fe37a4321875f0eba0d3c449883721c6455c7038319187d0d3e01d93ff1be507fe8c7845b00da48220f3c10f054e08640f387c708d2018477490b51eb617ac23480610c821d744498837215607f48ab844504fe0c6429792531eae228c7d38e6e83cf043c1538219039e079c774805f03fe42d423e8f4a83ff3d043af875d1eb615642a6865722de185c3a38455063207fa0f3c2a70432187423a81e708420d3c9b088950cca1fbc21c80ed1e050d3e15381e708ea187433191c111361fbc1a74663854e079c331834e884311d430e863f0cca22544499361106e4dac1a7cf011cee3bca0f3c4750c3a00d43b0875f0eb618d4210863f0cca2254449889b26c220dc8e09357215e4dac28084990e16079c0f086a11df60d3c0458e1f00b644ec72f44218c6a11d430e87610b1a1d7c1cf85830af6073c21084130c2a42c431d86651136470438b488f8a020c2c385442188ea187401a8eed0fde226c8e084211ec91c5e781866380be39522acc7610b1a0e7c2c1857b1eb63d040eec413216106fe9d69356821f0a9c01d822f0ab2043c38b81dd08d2198c0df802f22da4eba38bc1dd0a421c5a0dfc03b045e06fc456875b0c32186c7258fa504ca133412641bf854e00ec1178559021e07743318469037e1fba331c46900c222b47798663005e387c1328e630f663c0430d8891112642ac19d8f030ca23bfc8d28ea31cbe3bc42608fa28cc71c4446682670c361ecc78041dd88d201840ee94071d1907762348061087a22b401d88b7091a223c23480310cc63a8474e8859279a3aa475686190ca2077475548b788d222b402a88b70062198c750826509824f3489d8ead1ca219444518eaa916f11a4030888fa2da022a38bc43d0c6e015401d843b215a139c24647119df618644664663805e00c4709410f8ab200ec15382191bb201b401d88ad0c7637cc23293cd1c0e19446ff88a30bd6372c44988372156466c0fe810f0889156631b841100760a9c3b0858d073e160c1c9857b0732073c2ac8dd91bd242c41a08e07064222b43298dff0b0618dc0e784110af61d842c6839f2162381c3ae87108ab322b401d822f0eb615643318f6d04ce093435f84cd1ebe03fc71a46638ab20a9c01d822f115a18dc20c84110ec216341cf85830af61d6c3ae81cf21621c5c13380d91cc6093416982e9099a1d4c2f48663116e3e4c7c385e11189198e33180ff1c3d1c5e77d80631f1e017c23e90b48ab30a9c01d822f04321c5c45686530b0618dc0e784110af61d842c6839f216201fc30c863b111e15643308ef3113611f48e082571c3e4f2477880f92772) (ReplayFast.packedGroup 6 0xb40008213039e3d04785808100be07940f584130732162407e80f71c6239bc8c2809f032a00ac9e0811c80ef01dc018802d0002084c2c183990b12073c31b88ad00be0814104820b0cb23da47878f5f0a9e17ac44d91c104ae03dc71a8e73098248a404f8fa7023a43ea03bc001007601dc32d88ad09b6196c040819680ef00c401680010426040c787405f8ec21d7c2098d34806300b40008215042600ec3b0875f039e37a4209865b115a185431a8e031bca15ec2c48df30a46141c6ee8de107160e4c203875507fa34aa016c00100761d843af85830b1210f40168df70c8200c46f985eb112642ac8fb8dd300ee37942088637115a436410282090cb237fc2a7805e80ef000401d802d1be600c410a843d0af6162420c848b00ee18d470185230a0e1d546a94077807600b40008215087a106424580310426073c6f08ddd0ec21d7c1c58393080e0ff44e68d0f103e185202fd1a51f4e372a018c03b17be00b601684390002084c0168f1b00c200c445686591f3e017c42787b5011600bc7208f8b229a1404081930909823dfa02fc02d000200c445686591f3e1d843af84110c6e43647cd8209040a18ec79291a510f614bc73f8fa71d8500c621e8061005a00047a7803501161eb485587af26c2084c10a8f1b1e6600ec3b0875f07160e4c0e78f8b091639dc19d8f9d1f3e18d432c810f0c2900b623485eb000200b44568659041208143b0875f0c6e104486c84690c82084c44990ab1e4a14bc0188f2b1e4621ec8d28eb51f4e399a018c46900c2224c855889b2382040c018833b27ca095c7568f871c9a03dc26092291d1100c6030808b0062017c0b38ea080bf3b0443d8f92805b1f1c0168f5908d21904030807700be3c9203bc84f109a1ed444d808b04ae49740188e311ea63a5c18584c880bf14bc000805f1d7201dc7ad833b1e9501de3af875d0cb20cf43a3405f8a663d2a016c4690c820004109875f0eba00b478590b31126226c85591c11e4a14bc12b8e3101ee39bc03c90e9013e06b40748eb90402081443d8dd4805b11a403085ef244d000601d8001005a017c6ec80771dd2026c3e38eec81373bcc20984750ec216341cf85830af6073c04d8f03216218d478091791ced026e23a861d006a1d7c3ad863f277e147444a8e8d26c20c0c0ff92430a02542478040778076017c6ec8001043e3b8c45680771dda194c0818ef101b21b0a03bc03b00be3764000821f1dc601dc0818ef080ef017c000802d043e3b8c01d8dd91de611a421e88ad0c760e741c98077005e00c470f8e8d0982110c780861b1122224c8558f25067647dc2978f031d62194419a82ab1f4e098203bc05f000200b410f8ee30076376402a80fd01ee387c72f84c1227609bc388405f80020de401d802d0c86017c000821f1bba044c449883702d60c6485588950296380c30d8df303ce37a40bb845508e211dc6f28ded013601da0bbce03063207e470386cd082637cc9b081cb0ec21d7c2bd875b0b12073c0bb88ad0c2a379429186310812141c6fd888d1b6219f420e4177863207e47038ddd073a0e4c32982ab1bfe05dc142844718c507e63af875d1039079e3ae806d08ca192c86e93c71c0d05de6ee839d07261d741558dff050a324c3898c8682d707ec8cd827f050a37a42b18dfe82971d7c3ad816a822700b42f5805f0076044c6f2802d0c86115433086191bf6026c6f684771be5044e02f834f0059017e016805f106e224c08984691179044e02f883711261fcc9b0802d0002052c089841903ce3dec445847b1161052e0bb811383f2052c08941f98ebe1d6c18286350e1614040fc81ff8c3a11d49ab41f99e96079e23e88bc82ef044c30c85eb08aa11f404d8f8e8227190c33040778c6e0e741c5857b0b1242b43fd852704f2099202fc05f005a000410f807708fa11d42348f17248a222a03bc02d0002044c0bb8077117905de01a81768227017c016811303f2226c8e08e5500ef017c000821f005a044c0f380fd1126491490984cb04fe3d5c7378e31013e07fc9128eb900ee158c90d8f4083ff3d5c3b0875d116a3d6a0fcc14b0fdd079e321805f0eee3c2a0bbc61d0ebe1d6c18286350e16140421193490fdd044e0168001043e22b4089817703ce194c4588f2283cf05dc78792271e4e45b431b875f0eb60c1438585211d22136478b4177915a224c85581771e46194c3288f0f1e560cec78b4177899609fc7408e6703ce05dc78941e791364704449864303ce095c71341e7a15618dc9e4809f1e2e3c3c8fb921b00ee3ad20bbc89b2382017c0bb80ff1c4e132404f8f1f0c323a8c787807b01d105de18193e51d21044e02f9245022605dc0818f8482ef00b42f5802d0002190c02f91572426044c456865102ee132c13f81e7244a03f418c875d112642ac86e852f0e2607e41b781e106ce30bc15b8d3e83f3000410f81ff1f4e07e470641ff9c3207e626486c883cf040c7c34177915a194c0818f5e82d70c14a85411380be49140169213115a132c13f86430226224c07e81770ca619440b58e731eea38d4912809f108e3aea0b5c8ad005a190c909805f248a044c449889b238203f40bb86512156000401d816b24263e4ca9b8e7b244a027c9de8ec082d7190c8fb84d906763b340b58eac82ef42ac31b8e851c8e4f2404f8f911ee2486c8fb80771d91))) (q (ReplayFast.packedGroup 6 0x11c4902924102da05cc8de915b063e044c17990fe8473104c20891f9259648bc0b68173235a10748a8421d88221164232926f043605b491a91b302e6193c299919d22a907f601c841303fa1164238846b25c107f601c8413082207f49658477258d07f6232845f25a100e6208836f00720cd20bbc5ad01a7172c2f4406d84a6212201cc1fd007201b4890821d24aa0dbc14d80d325261af4164817725fd034e327841125aa17fc00c82390fee1c6c0698249067607c411182e926be4af2069c64f04721fd4407828301a60afc90b83fd04464af210ec41125aa0a6c3038021043a086c10b92bd2526485c1fe833b10921fa43f5880f0e360afc13f938f063205cc1a682f322b907f6036803906de0a6c30380210822190422d910525ae18640fe91fd04ca0a14919821d04364aa4936839f082a09fc9c7831907fa451c330439f88220dbc22d829b0c8201b4882803925ae18640fe91fd04ca0a14919821d25521fa4452839e882b203c3f8428585361044142926d04721fcc9cd90a9007a0e7e0b99152850b104435e82cf05924b64145893684cb0dbc22d8411053601b4882803925ae07f48fe825324da086c35e82c9246605dc96c41fd8c321904110821724da409c91941db804237aa036c02100720dbc208802701d20b240ed845b25ae1864361864104fe0a94919806d244607f20edc027004203a41b781db0c8e193c97f82a524a9076e01c92fd004e008414d81db01d20b24949841125aa09fc073836f04ca0a9492a806d03fa1fcc3fa939b101e0a1490b833b10910a1611192bd07fa0afc1248255213206d44ca426588224b5497e8623252609fc24c829b06de4bfc97e866d04ca1a9c92a88a7042e227c19d868284cb191c13241db883e1154208841312e2099c276403985360064013839f0072131c0678e1b083e1afc35c824904de076c1428f8c83b70dbc14d841103b6190422d910524da47f496c82870c3e19844498897106e203c90982bf24660ff410e92a883b74b5494992ff242e4484424828701a61fa492a880f043a0afc1fe92bc80730e7c20a84170072130c0ed86bf083e42649498591050a03cc89042858042009c9ba41db80720dbc209841108b641240ed86bf24d9076e261836f08b6076c0108411004e03cc9ba910480730dbc14d860d0c0e17fc0108411004e1afc35c82852526426496a92ff02f24af41fe84210d420924ac49255042e485c01c87e50fd24f4440780f3057e448413f80e5048e05b40b981a5063247348ae806b23f5108634a8421016e02cc4e981c111e510864a78945016a070446d428585360dbc20984110c82116c824926d25b20a1434a8179082249b42ff801925520ff421087550dea07c49bb91fc850b10441b7845b053618342ff86a1049205e495483fd02da05cc8d89153028e47f410b9233050a42f48674421945a27cc05a81c11201107e209841110763e2a1cfc413082225c21b7c29b08260dbc91f821d2562086c93d821724064b941fe8147073d0dbe209829b06de05e4958436f88260dbc901829b25ca05b40b991bb22b21076867932711490e7e0b9915886df104c20892c905364b94321861d04464ac40b691bb069f488c867433d88b649b219dd21704a64bf2128c25121350cd619a92cf08b64bd219ac46108ae4b5214dc41108260a6c182d53f08ce11f423992ca85370c14209841105360c8622c846520010c0e3798302860b104c20895408607104420b93dc854f21b4533855d14ad07fe2e881fe85373fec14cc4712015099e20a841704cd0a56169949685270b2436142678bce17942c841db8822076a132c06d050a22ac922426184c23fec22f8ffc84c311ac22c900684af0d5ca9d421f859a4eaa105c3b92b1507fe20984170e8907ee05a902083d7104c20881e7812e122a0edcf4b1e8e4cd20cbc7d110b614420bbc28b12f505ae2e68e3682974a6c29b9194825318fc28e412589e6520c92d411385e600f40ef800b0c4a4b2c5e292ea81370ff497282f3007a0444089809b0526423c3f6825103b5044e088803d27ce142c09492cb25de1404087c0492459026e04d824904a646fc06cc4c725d5026e02182f3007a3a0c3f487eb11424d9c38d8125013606247d5910b25da126426084c725964bac315868281370c641a640778a4a4bc429340678c4a3f2a02fc5ad292500ee32b88848063359c3c28d64805b15443a0400980ce3a7a000c0010012115491e8009005a00ec6f48cfd1ed1002602f802d0002084c0188f69042a01dc01d875f0eb6026c0048ed30bd6225444d9361238207fc08985011d761c2c0b38f730a1a3a6a004c05f005a00c400082131e1e03f471a804d01ee39cc03b8f690c3a00d40f8918522760ba40c4819509323a6c8578841108a4d9c3da81250012395204dc05f005a00c400082131e1e03f471a804d01ee39cc03b8f690c3a00d40f2913b093217b42f5405f80ee00c40008213073216240e784130102017c31a81e503d6026c06c8f1b01fa03dc720814b1cfd0366209810f01fa03dc06c83990b12392c743814ba30a027c0ca91748227017472a410f9d6a01742f785ea8137026c78d80fd01ee39049dc8e7e813700d404d80fd01ee036472593b91d0d036601a85eb112a4d8414c8e77093238f489d8e7a81373c9c2f58f1726f2225203bc0770062) (q (ReplayFast.packedGroup 6 0xcfc1a283f10e791f9e17987e68ff30bcc87f88a48feb1734a1347f387060cfa3f8c8fd016625723f7c9ef0f1629f23f6c7230e3a17bc9a547eb869653ea3f4c6850fd24e742ba858126c60e1c33c47e987060e3c9b187d98af219e2006c61d00191cd639a871882030d2ca7440f581ea55840808fd101fa40c23e3c0b7016a2aaa3e2c2af06660aa2130c30504c24f6a3e1c3211ff51ebe00d801101991eb616d88768f3b04ecab9477785b60d5c1884773a28644b4299913e8d6b1c8c35a94028ee3050c0d3474590420d420aec4fb02ba154a3a0c7350e5e1562395c0eb2055097612e94d88a27170c925425f8166097ca2542118ab613bc2f182110a251c662e8877a8e2f0f143b747118b9a16b43bf86832739094e2d0812304a51ba64da8a351472247447a951313311a9e04a808f0055012e3b785750afa1dfc99e861a8033027c02580188d0719449b186710ac519fe3938e428cfb01ec9c5466d8ce2194c2ac429d92aa4d2c1c28383053a1df435685ee8ccb1c9c04346638b8654742f14309809a09ac184943a8c9f1d0c745873c8c97013c7aa843b0c661dca0a6c6730146125a00cc0190299192600c90c68c8f0064a87463f80321ba2098c0190261189e00c94de8c4b0064a704621803245ea30fc0191291187600c8f208c3700644d8461580323912199c0190665184600c94108c1b0064762460780323b822ffc0190e5504e600c81388bef0064a2e45ef803251422f6c01928c916ee00c944e8b070064873457b80321dc2257c019095d158e00c85ba8ab3006430a402b803200aa295d3890c06125a28ec5d10e4a1dea286c075226d142e1ac87c28517012c9eb41f9809210d2016c5830eba16240fc802c80cb1d7c2bd875b0b121c1438386330a490186030846722510166145806500b1141e15286b689b317e439e44a3803209e413a809f276112861ca83870619022600c808901dd127e6c287891a2d127624f84a1212a127484244a18942128c967449fa5ee426c24f92d689a30db411744cb86ae4722263c5cd0ef5130e1f8939c88270fac209443985a6521a212c2d306ea08c2211c17f0eb20f8c401442187d61df20b8c1710aa910561ce8414883f0efc9d0441da5764a9c22d92ae882f46843bf4415800209d2209c3bf080d10463d381aa86070ee4181439faaee4e1a1b7c5e306d7215444141ff87ea07fa1aac3f705610d362ea83f71c1e529a19dd40b230e251a19ac7d90bc50c0e1b58406854f0f7ca77429ba63a492a142c693282d0a0e1e486950ed9099e1e4920a84a74e1c42f851284734d449c342238b62087634a942a83ff1ac415741fd8d2a3b3a0f5c3eb0561076e1e581a2829716d47b74147878a0c42092c53723a1044e2e9951a81cb16c429240d985b60d541f2833e81371af406a4019803207ac50240418b5a48e201cc70b0ea9009e0a5927a8043172c2a84019803207140204019808200e400c846508b20a6c2088417004e008415381c10136157c47c81732706288470d80b5210d026e01c80210032119422c829b0822299c299816d23650086010852f053605b40b982848043010401c801908ca11640fe821d0536115430385ff08260084308841101360ddc6ad82390eaa05b48d984ed2ad61c2c17483b906a6562c40d938f106e1e7491a409b8536104c208816d02e60492020c21d13b1006610e80390536104c2088019259601041128221043608e48fc922f028e45440b491ad219e0c7c3e24041843a07f4208841312e200647a0804101ca087401c80410abe15844f389e1013627ca020c0190826104402091f9053600e410e92cb06e608e40a38334808310442098019053600e40fe897125963d0420b80270446085c11c922f0c86010484080d904ce05b40b981c1235a454470d919d270614bc15340d9843a07f4208841312e200647a089f301b2039613389ec81b3087401c855f0ac2279c4f0809b83fe0c0c4fe878513ed0106208841300324b2c14d8039043a07f44b88217245e190c11182391e820104133816d02e627b48d691510abe4672020c4110826006493480f3220606ec0ed4019882600e42388041240a044c01c8471043a0a6c2ff8019042e088404d81f113b2104c93e9241256606ec06c83e7038205b44ca91bd0f42423c18f88e5016624fa06cc4130042009c0729111050625ea04dc413007211c493e9241013606ec0ed9111050625ec1f390b68137104c01c847102264acc7b4841112e207f410e829b04ce05b40b989ed237a157c18f89e7050a356c4d74041882600e4238829b02264acc0209241003207f410d927d004e026c19d824904a60364067433b882611c495988490fd64d9c209816d02e646f48ad82f327cd026e209829b08aa07f48478413043649f4079911102da05cc8de809b22b5044e0bc829a808307cc020862b03ae00e410e829b08260d2408987eb0fda1c6c421833b084a08a424c8413007211c400c8027069a4bac251908f059e033a1a6c6bf03f90cee238850906a2456c18f81692379044e209803908e207f414d811302e6456a19ac17322a1087614d817903fa00e414d821d04710a1601c8413082229dc5348561024a297211cc4110472116423292aa8473104c20892b308e24a9210ec41308220ff410e823904cb49f423892688473104c110821b0472) (ReplayFast.packedGroup 6 0x16b49b186bf0cd60acc3048017003e00a4012856b2a56223c0bc896f27120984508488f83aa073c1868173236d21de2c288770d7e17a2445d3312211221e35c86bf05590acea0982b290db060c3ad886c90f702ac423c51301be1e9a422c1d103aa0d946ef4739a85217a2187c845061e1ce4447836d0c02184c382888b10f6224452c89a3150204043c989be8e732114423830f111e29f430086130e0a172c00b81d5112238dc54089a30e7226fc16b834b269e29642d491d501a613ac21b4847908a29f41878845110e0f042e5888f0f0e38dc540895d14521fd43409277130521160de81d1061e0acc1b8852d039e2944422884710bf1c943a94847911e1fc44238a8310be24c2423c3a902fa1d643c3892d14be270c4af8e2905921efc98a8987105e037c404484583a23c72307c27b0d7e09ca2e2c0b328f50c3e1878a428913531c773430f8b8a05ac58e888f108e0e441c187f50b9a0acc52385a70eba0ea430786090c02005c0e9801f03aa073c012937f092e22541b88a51061e0c3421d86dd023e05cc99684890fae23243b3867b04f624d44224895856600a430981cf0bce2944a3848478b8a17343fa939d05660dc4300801702d6073c528843b148e18240e88f1d0fe224d4a9486bd0eaa3d4436e8845908e180400b843b163a211451a484792b225fc0fb8a1c908b285424e855d140120de27782528f431adc36045c58b8a0d2444a888f075207440ea8a47106e29bc3d081bd108a24c42e3884714622bac3e6931d243e06a4a7b898c90bf074478e91b7252e258c04282b50592523c06f898c906f1e1c52347cf8fb61efca2247a18692182430988368b8b225444782b306e207540e781bd108a17143c38a6f1262171c3e787a1028606a4ab787db023e1efc18683c11dce258a3e7c1cf05660dc42e2878714de06f449885c7108a07544e381450f9e55bc1e094728f43073c15983710f0e07440ea87a122fa0e0c4c6830d023e531c99645c5837a211415983a914d62a0c49685c510be050c44f81451385227e0e78a5114be16841b881d103aa1e848be8383130e0c3408f818f05370a6c3e6485f85660dc40d4931d105a217c1ff47cf9506271c4b183d10f9e3b9a443c1d5039e221a44aca8111231e1c53e488f9206074447e878b0f0e23ec48382b30b9a1fd41b88e3711ba23bc15d87550dba3c740fb88d8911b0de494b488b82ea55ca443c30d027651d2127c183049d21062da94a490470f541e8890e8fe34a5c1bc80ee849f1d741fb933c81df4a5c1b680ef13de005c012884101964a5c443817502de21dc1a4860903a2184c0e7895d137e268c3f888fd074e0af41e8882305ae3884713905320be40f4712904d1ca620bc19381230f3628a43df907914b2093c2d7944b0e8613cc83b8a730b9612dc2924841a52e070c0ba80ef108239a43f748418c02005c30980250e0a0f2c2dc88410345221e1b092968fdf1fbc53942278b9638da0edc5b903b503be44380ef070607540e78367061a05cc1134887910e0dd494b488792ba03bc1f583e507ce0fa41e789a3150224ac4df89830eb205fc16b94db0fb61e8a43eca7310fa29f2202c4e71e8503be0e2840501de1d74443887d14e5221e07784050eb629f243ec785150110161ba80ef0716101a077d29703a6007c0ea840507420604a4f80ee90f729f44d186e314b121de00b801f004a060406580ee90db0fa41df933c909b10dc29242b386f207141598a47109a217e15a9296909b21344ea484f8e260cb2426c84d038623d2426c9990f0e213c1ea884c909f217c2e6867f284e213c1e883d312cd217e0de8930909f0ec42e6867f109e1efc41783ff069606f4487484f918e38dc0de891a909b06244cc8017004a069442380cd109a3b9c4639387129628642d4884f0f0e28c42e6867f284e17a44d994c512e61afc1a580df21d5213e0e79394909b26641d887bf105e1e1c1ff834b149619fc4da48479c6e17343c38a4a908b0f541eb893090870b5c9a742b383860aca420c66b019d20ee46c80b711dd209627585e8856706f4159891c8a0b005c01280cb0d3e2c72159c999037a0acc2828017004a4bec065882111ea0f5441d88251c5a254241dc82f0f7e442450a482587aa0e940e981cf264a0f2413986f3056a0ffc41787bf270e28d2410c5ad1c6e13a434994008a0b07144ea44b39cb6141490142b3869226642d681d1039e0acc46b84b3070625543b789210dba0714489834b121e14b449284ef04a6157448b881d812e08b2259c1c50692244c1a5881d121d0ace4cc84b3038a0acc33f82b11042210c41248218cfe07141a487db0f7e2082159c4b3133207140e881d3107620f42e483e3108626ac42087cd263a232c46f81050f460c8c06b82b312d5210e1a589b490830d24410d477104120f64fc834b138d20ee1a4881d83a20754374c33f02da46da259c999103a0714259804113aa0e0c4aa83cf069226641d292fb10761ba41f688f5146a292c4a889770b421d640598235032520ee3048613126a0fb441bc7470ea512ce1c189550c2600a440e84ff0b5a4d8c1c8875b0c1e00942f285910966125a412c9e313552086410834b11c64e1c4dc482191ce4e1c4ee481d83a20d2429681c5136a0d2c4ea452d82b214b240dc6f3264507f616281fc900718240e8861303aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171c207840b0fb6218c77785390e1e021c4db48318b8e05fc207840b081a29fc3ab88c51382235c3ed88630a7614e40a1870f119a15cc3eb81c311fe492c463932d1ba22614515811f0156132c2728831134a4e1c52d48cd919a29fa46bca7f0eae05fc2ed88cd8b4e070c47f48c58b8e219e207840b028a14ec43387e31ddd22f60e181c511d122de45b81c3121122de0b581c311e121d68938874916b28ec27580d29163174c92d462b8772436a01ac62b08e600d2457c2cf03ca08c2456c8c5115a1e2c3c48dc2915b231469e87851a7d22ae11d838505c209d43f6804d0055051e16d8146914f0b1430686c2914b0eec14a45db881a103c41340bf884e16bc09b8b7b0bb613dc05f86a7091d228e273848e914335642b08da6913f2f043c48bb4912b332c6d586e31b79224616087b0911f0a9404f8f94911b1a5c9ac47a9816e08d415c87a9080522162d288c290fb14d429891a2904702ec65247f1a34646ac29891a683bf0be40ef46e58d9a45ca0efc6e503bd005e00b8822853b005c14e42fd802e0bf200cc0170031003600b800c8d4f005c353466d802e19b23a0c0170e811a0e00b86828e23005c38844a3802e128a01dc01700751b5600b86d48c8f005c323463f802e18fa0eec01703b904c600b81308c4f005c3134625802e1892309c0170c25188600b86208c3f005c30f461d802e187230dc0170c35185600b86148c23005c308460d802e1832303c0170c0d17fe00b85fe8273005c09c45f7802e17da2f7c0170bdd17b600b85ec8b77005c2dd47ef802e22122bdc0170af512be00b84ae8ac7005c2b14559802e1562015c01700550c3e034931883a70e143b486da819f10142c383c2804b172c9bf4017911a033c0e280170fe20eecaa1867b0006074c012887c819f005c3f880cf0fde0c3c4f7488d802e22320e7c3a5039d21de05c92731cb121b6a0e81c6802f0b4c00b8a47002e21b2412c5a9104921b64ea878b147a0c3e0e1830e908b0794a3e483d95d6512c604483b9b0e2bac59246718d8e19c4364482381c60384015813129a5206e1648047845e011c114480985c250b23cac5810afe1e5445783c2896b17a40ba91ca85431bcc3a540a3814612d415047ed858a4cea0dfc3cb2a9d00d601a81be853b1fb4379829c8c030e94300419f833e415a01bc069006d10162d784048643119c190450585a21412069c5a901a514b61b2852c900716c440d415d8ba605723fec3bb283112ee2d491d4829b12ec0a644158716105239ec68b1e1907d62418fe283270ecc0c941cb839607d2192c3d906491c2641a880886630fb419846138cb23822300c3d1266d17161d287fc8a0b0f24a314403876a3c421a6c36529550bf62e887410efd0ace17186da84f70ae442341fd826e0a3a0eac2e1029e45f2067c3c9019d074e0e981d50eba0fac1d041d187ea0e820e7c3d529a23bba0ccc70f0fd503be1a582d705f9033e34a954281970f240fe4029816a211a00bc017004b0f240e981cf0d2a09eca0b8504803f0aec4234017802e009400f80cb019e0664335401f8566100c01485b501de007c05d866b0d260f2c3b588fb03a255b4539424f82ea14920e8c6dd134218043098a530e12040442289bc803f07441598403005216d43008613003e136c2718a010cd61a4c1e283cb0ed6134c4cc88f50dba109c3848a35108a04044da41d1856a1fc200fc2b303a200a4201828511b20ea400f80250f12258c127940b078a1c3c49c834d0286054c3fe893c83a30744014828511e9074615982bd080607440e7944b016655243c487d301ae1ef408680851496251c0b7822c85670acc4ea440381de0acc0e383cb0cd600a2159d56b00531d6c3f882b300520efc4368403267a15f4a1586bf0596531447640298fe2007c01285c500520fdc2ea873d02de06cc16480e88e7b0acc8db45c5856603bc0e381db02ea46da014c1b500520acc3f885c506da46da2e2c2b50592171439e89d503a2075443b8789120e269c72983491bbe20f22e2c5c5139d00a615987f1056a03bc0e88017003e00a40e780250176256c51389a105a6200c0ed81750459200e4f481d103aa071c47d88031ca60d241a58ddf1379200e0ea83d107a626f4a678980856705cc159473d92821e244b145c58f1228c2159c7f102f2021415a80ef0566076c2e2873d021a200c51184e3012e27fa401c4e109be025c507473d8b8a03bc3dd87bf10061cf44d0893928962382401ca2311de252c2cd8da88e7b1ef441987bb0f7e03bc37488d910061cf447d480383a207540e388e71bbe5284471473d877e21b49da88d711ba159e2e185668dd30ebc57542b383aa073c9f040ef81de0acc0e289ee8b8b171441d4609816e50da077c2b303a207544018383078a03bc1a486e906820cfc15986090c2605b40ac873d0b9a4e7402086bd22ed1ba64df834b134503be40183a305664bec1c1888f0dd206f441183ff105a4c7407782c9112217349ce86bd0081224654089830f4624aa077c2b325f603ba447c2bd12b91ba640183830dd121de1eb83d313191ba60e881d506c21ba2401d2fb10060acc0774803837a16b49b186bf0eb60acc1fd92fb0ede21dc99e866b0c12180400f8613111e1c2406980410bd215fc9bf8891236e05b440182c907f12246300801702f205d4246884c911f) (ReplayFast.packedGroup 6 0x235c2ad937b133d0ade05f88d70b360adc52784cba70e1f4442d88a3095b1b74a7c42b7817e0ea446b84ad0ab619944dd834b11da1f343df931d105e3bbc1ff84cb056e383c4be48ed91ae512c05f44ad946e0dbe46b80bf270e048c3e8885b06dd02e646b80bf081e298c538855b11da259405c8a330b6a1a4c7b784ad0ed523b605f840f05064d4c256c6dd04a626a205cc0bf11ae166c204840d017239643e987d110aa216c256836f0cf6048c6ed89a889cb235c3c4878b017e166c204840d11da2a142d8934b2ada099c33d8a3312ca02e42728e5891db0a7441348e986e21bec3aa44e589ca1f4a473c8e705620e0c5248955146d239e5318a8526960a84346868511cb1ca438f85588263090409848e3817212b246ec6a90fd1228e05f8409081e048c28a40bf817e235a175c09305d602340154511847e08f47d640bf817e23da0fdc7530c4e1e0a0f3c427114502fe05f88e503ce07ec3c4851083f702fc47281e703f607043c489df0ac2272a0fdc1e711c6237452481fb11ca237452482850e6a06fca7941fb888e17da0f3ca4d017e23744728a4903ce07ec205ca3b0ab628da0fdc3cb0b7206042e8941703f6111c34285ef1cd2158c27c8eaf0aa6053447341fba82e1744342868d1cd21d0438c86530cda4e2436893fc83cf0f2c33581e7037e07ec204840b09da178496341e7850a06fc0f348e782ce076a472c8dd148a510c52448e383821e244f848e187ee0ac451d48dd83821e2c4eb48758d52186a288c1c10931132e493855b124512664f2855b13bd02fe24c84cb0f0a02fa1b7c409081e165428840bf8932132c2e088f7017e21d40e089e513ea27c4142873513a205d4270836e90eb132c3c484988997126426588f68e6b17dc3948752899707ec0e089eb0e6a132c1e588dc899707ec0e089eb036a24a42e4817f0eb21024207840d14aa1e1c53c8e690dba0a14265887491bb07ec4aa8a748e6b1e1c53c4499893229122d1c6ad0e69126647b80bf0932168c4138a3b11b307ac4eb485d94da07ac4fa482794921e2c46b45a3817e23dc24c8a8503f629ec0e0878b13f512962e190d70a25126624c9417094a1a4c51944a5893212941428a1e894b0f2c4aa8e69282e129433581be894b1b9c31684090816147433692c8893312640fd8409081e1034a0b94431cd217dc33d81bf09961b74413850f10ba215425285a314ca167453d4827949e167453145a389b6137451d859d2892284a2cec6ad0a3914ee1fb8798817f23dc46b80bf142e02fc2df853b09c2165c1b78137037e1024207840d0bc63d247a291de86df165c204840d06de076a29dca490382235c2df853b0eae1e2c4e884e1081e10340da85e3122a21fc0bf88288a7707ec2cc85a31449132e0fd84cb14aa167451244cb8b2a165c50d40bf850a235c2df84cb0a7629240bf840d081e16643ab8827110207043c585e309b6138c05f89ca8a7714ec0e088d911ad132e46b84cb0a76070446cc1b50f16245229dc1b5125d132e46b8a4902fe16fc3ab85990a76176c0a181450e1e132c3c581c113be23644c944cb82fe103420787570b3215cc3f181c10f1626b428984ca91b70af40e748d98eae1024207840d0b3e1b8c43a47158812103c20685950e29192e3c58789150906fe1e585b90c96076c0298443087618bc0df414786b2051a1b7c0ab06de129a46bc1fb147d132e265896c8bb7103c20585da83f707140fd89d68be31024207840d02fa02d42f8489d864e2272466c1bb126514ee207840b0a752316aaf938a917b172c91d48738dce18321bdc04f245907ee522837b03f616ac274816b1c6e160443986932ada1a6445e882083f707ec50b48bdaa8e133a45ac44b271617e4008843683f7070c0fd48b3886e12ea0fdc37b03f5218e22591dd10c507ee50181fb11ed226e2d485e90afe1bcc9a5957d1f52149a439ca4d0f0e2922438c657062d21be21a8433002221c2434c3d307aa242a2edc5db27ed07ee26f81fa90c71ab426347958bf6125a38ad28b0a211c461c883890e21197e2d685e88beb1efc8c4437b86f606f448f45f38cf61b0229dc5db10c614ea272c85509590dee275837b0be6139402088bc89cb0dec2fa804109b6139450b88b503f7102420691090b4a07ea2faca4d0be717cc2fa84e5142d17d62f98a170bea0dec2e4875902fe103c206869f116a254c2d090cb1c5117d61bd85f50b5a17a42bf8a37084e0f0c0b9848e8beb0dec2f985ad143628ac37984b50ea917ce2e4875906f605fc207840d25f6254c45a85a5219651122f8c873094d0dee1bd8a49038617c42f985cd0eae05fc207840d0bea20a43e688f7118e05ac50b45f58b26169c2d185e909ca23c22f9ca490f2a1e1c52645f18b9229342e385c908aa17642fa85f30be229142b2886910de22cc44d871514760ac439283f5035e25e406f865f224922f60e289fa86f729241bd88b5838623da1bdc37b116a0dec5228a371476172c2d3875702fe1024207840d1c6e285c46387cd0fa220a442d85c90a1e293436e88b78e4a1d2a418c49302711e560e289d686f720c42e3817f0386071446287bf06f61e542d385a3117a1e1c45b4795920a27d488485a1075228bc53084e50f2a38da1bdc7bf0812103c205840d104e1d5c1bd8f631e9224140c8847f09023de407f8df0918b)) (q (ReplayFast.packedGroup 6 0x43a20d3c325034e21a63fa88a31a3d200e1a48754834f0c9468f8803114636540de816b119a239c4348d69075602d488488d728de1f343df84df010a4c744178b911a8a0ffc0d383490286123c3aa844302f521a646684db11ae02d46b44803864a070c58142eb85920baca354325864a364a3e0c7871b7115ce1e98868864b1e2c1928d1f0ae6364a38ac2c71b6915ce38a81c11b2a1f0427087851b3215cc6b447c19b2a1e143e085731b311f06163838705960f9c06888f720e2082c58c8c251afa235c34080d70f8241da105c2cb03760b1c1c3820b06ee4b740ff880301ce55c4009943b22e1200e2b984ec8e2b0eec206c2c7081a200a201c7151a610c962018d1f064a06ec6da837310f6321c48481c1162d24363df944a92132e944848c2290f70eec168949110050c963ab837710f602ec6428cc7076206ec5d180df120a308411a81c1162a3b9c3e6931d064a492c3d18cfb0b7a382c6dc490b85ae108a482c3bb0d2e0b440e0840729222c541c78db911c709e447187a290f70ddc0dd878510f624146398b91181a242647c8512920f22e43a9490583822c0a43dc3bb0d2e0b443799491080e35746448ba7071e138c43d82789207187c03e890186f223fe16794ca919b23345c848fda49623e69a8944a8807347c20181bb0382364c6bd84e1190e2c5c0148ba4908f321c6118ba50ace35ea201c3770376070447c8847190a35e458a8c2110ae49ac201484791ee2e44466885d108e235c55848f987760b44a4888f9190a35e458a8ba31b7223ee9b888c691f323e43c28d7c91f313843c28ba71632322405a80df11ad23de47b80b7016a2a8a47bcc0301662bda47ac0b511ad23ce16486c891e31d7c57647e587ae0f545d347918f221f92477c61d28150c1e3c38c24817302e418341cb8172072a3c8c0b90f210c0605c830091db13ac91c48e787aa0f4c5a248e38bea1f6a379c2d10de523861a487fc88170eec20548d98b3e1b8ca6c4403857208d420148d7a6223742466c0df18e5113e082844f020d1e9e3d381049157121c32b8f5091471e1c6cc486987a2310a38ac7150df9219e70786fc85230aec1e98235052238b242ec4e11ad1215e77388c71805214627384270d8e1abc7a848278e0e4a62327cf810c9d200e3c28dba8be71a8c2f947e386fe19641008746850f043414381068e9f0b44181471587ea1ac41629345141a34cc32c871d0c223bf2386c2bd18a11bf63c2878b1a6d1bce34b87828daf2ccc15c8b448c97184445545f18b720872140c7db0fba1e6c40c82808bb71bcca7c45738d622834391871d09cb17b428f44a58c1a0aba207c23b07ea1ac41628a0d268a1edc36b86590c221fb2206c3f52701102e168835e8813195c325436f8ba20e0c1c4939d28b60bf215bc5d109e616c43ad876b26c61bf41c1838905fa51649ce41478c6610ca05fc5b10af61daa05cca4506de051c05c8409150a1d5c05f88d70b3605f4207840d06ee102c4b28ee7056e1f32205c0bf11ae166c0be840f081a06ec3fe8933094a263a204c0b911ae051c05f840f081a1e14a2b840b0fb61f5c1bb944b12c206ec3fe892f0a26262215bc409105102e60a394e706de0adc3eb840b0fa2216c05c84e50db626a2272ca63017e235c2cd88a309331b74ab8440b817e235c2cd817d081e10343ac85c10ae50ade0a394e7017e0adcab58a1b1cb2255c9a986e913390ade1b780bf270e0adc4d48ddb1ede16d45198e590d2a2592204c5c311990ade05f88d70b3617043ac9387028e539cab582b70bc223b42f886db132d0adeab580bf11ae166c206840f0b8205f43ac882910ae515c44084090bc6143c36e8283056e51144a642b789c2235a0a3c36f056e02fc46b859b02fa103c20689fb0eb217043c2882913ea1f3420589e509ca277c24c81470bb61c4c4d644e5817e16c4ab6826713a239644a14147817e235c2cd840d081e05f441488570f9a102438a93870a1e047c4c986dd028d102e05f88d70b361034207817d10521f3420580bf11ae166c2b588031326047c814440b93be4e1c36d899286df0adc46b836f0b7e170c470891503d6249a1b7c4e5056e1c343a7840b0eae0adc29781eb10ba0a741b789de88170adc272870d0e9e1d5c46b89d71476247c524886729ce102a3a7c8d9017e05f446b859b081a103c2b987e314763bbc48f470d8376275a325d37f01da01ec4a344e58cca26da265c7271c1615fc1be91930e1a1ab435485ef291a15621bec2e328a50ade46b878b0f120adc1ea83d106fa192c497941d13890df61e8837d09960f441e983d509ca2444707896889cb50743938a0d10d1132e05f88d70b3605f4204840f081a27241a68a71017216fc2d8934b2ada20a4133867b146621444718964856f235c3c480bf0f16166c15b88e7104e139436d84cb13511b6e70e8ddb0dea0dc42f787290e9d139615b882711ae1e2c3c488e706df1c9405f88d70b36012c4cd93870fa2216ca7188a2856f235c3c58a4909ca235c3c480b9056e0dbc20588d686df012c46b86db0b7e23bc1b7893b04ce1a6c2ba861f1c162434433899091df235c2df895704ce1a6c2ba861f1c16248c43389ba8db7293c1b7899e856f0adc4cd804b8eb63dbc6ed83c50dea15dc2ba868d0d0a012c30d838d0db61dec35685ee91db23b49bd899c91db) (q (ReplayFast.packedGroup 6 0x53b4394880284ef42b413b4907a7124ca40bd49059a162b5c9c38c9c90e305542e9919910e21542481c70b0e95239e68b80b515c1235e026910a885b10b424548cd8696210a453cca715e2048c6ab47e58fca0304015452d86da3b520e8c75d047607420d7c3c7005602f40d744bd878e02f42c181af8266068a08ac72503de0454096c16f0ea504560da87250ba21d741e3818110ea154ca23812d09f213ec05e81a3026600ac2c180a9035e03ac25e83a1054a14b408a48a18cea530a44dc22d2612122a442c1e1059e4c6a126cd5b247a14b2096c3c7026a04b412648758aee44ba434c6790ab11a7634e868b0ab11f963f2802a90cf1adc361485d87ae215e1f08c3c908f138c6a6483189c235ba414c4f90aa5200e279863f11ca10bcabc47e58b0648c2022c04503b507b611d82c12672200c0f687e490070db416081e1011a50e224ec157093909360d180bd817a09323f4c6950fd91b4e2ca86d28fcb02f401547e3908a1832305c4970c16180c39f47c184760b14139478189c23442386c5950b2e2e12369c5971aed175e2708d6a8a0713cc2d78de689532dd43c28b72893b0544015440197621e145d742438b060e8210fc3c723cd078e16894868343126c10f81a7009e08742d885790aea15dc168869506121a7c12183bf0eb6521c9c0838f07d609d413c81e103c61ebc06680230342059458b83731af610040bd80971141100627084010bc617046dd421f834e0a0c02783bf08161b9c10f930b27764d3224dc1bb009d100644087bf0dd23322184c1c1009d05360a685d6855f1c3c506419f88020d9c36940b98c361ab4210409584020d84a5c404f834e02e404a8d950cd60f142d686930ed613a497d86992ada1b9c41095750612067c02793d90d8218341bc8097045a241c0bd4095834e02e497d80951a3e0af460640958fc61c340d380b925f61f040688d1f0fca36646b4875925f630345818e531b2a44243e987bd06921f3497d88f7055e126c3aa94770ea61bc4455843b217e025432b848c893716b42f485bd282616940be889b095219ec3b586f10866127424d84df1a89126e0869083093611cc41485031a9d12a66a28cb70f023622157d1090fa621543de92fb11ee16b426d84eb0066221408680d7119a12a49b18383070e0b2415744a989b619ec35f84a920e611cc6a2478189be3f7a386c1a701724bec3e088f701a21fd438687e3119a03ac815804125f616b401986bf0f024d8a3f1c1bd01711f060e180b88e8f0f244aa40b98172364a2b9c69505061a6c37388a681df0b241028379045102e60d380b90d3e19ac14283a3078a03bc2b98d1f0f1236542028d988ae72e4438688cd1a3e0f542e181ab0f121f6c98e8d95181a1efc416944b07fe2c64560834b09962b32077cd1f0f12365434c861f1b3102e607780b9038d101635887e9284e15d450687230e3a10342f7948c8173347c3c480b91c1e366205ccd1f0f1236546cc81a701de347c3c484050e8e1c3447b82430096132c05c85730f82551458147c18f7e20bc40183fe8e8f347c3c480ef034e1d1c0e3477d8d36186a3a3c283080b3664a0580d50d9e1ab435485590de23652077c1a7282e1a343428d1f0f1210140778d99141a186c6ca40ef90ba16e4133870d119a239c4238c0d172203bc2e18411016e35f2077d3850bee39a436e94170d0a1a3430d84cb0d5a1dec2de81ab08221f6c05580b71026076c6568ce5023e03ba1b5c5970ac2106c2f1836b095110160d38f351b31033e7c18405019e557c41847278e7a1562206c61b28050c1e3df910885df1ffc1d283d3046a0bbca6d424d818600aa05cc3a9074a2b02003c0070171090e2cd859715ed069e0d38d968417397435883f51dfa1df438e8610834f069c105840d038a0ad438682430e1a1fd469982bd060d090e3fa83790e4e47d43aa87530df2181c30686c709d21a8412682430e8e0fb4a0f472786f247d43aa87e30ea51c5632c87468e1b1c34489440d84160714206886904151bf6101808d299116de1bc94ae881b069c2068d330576321a206c1a7056a082c2db840d0f0e347a2dbc3790eaa1d4c8fa867f0e46100c308863f0d521b0a206cd3705763222201c3790ea616dc3aa91f5295a50fa105cd931b2a069c201840d0dfa0ad43c28d990d62082c36346fd8dfa308415c8c848dfb0dcc0e086fd03761b5c3c28c73056a0ae42898909184a1f6c9d587bf070e0ee442b932d17924f7c0918c170ea64e4c30d46fd95460ae4558440d8806069c1dd86fd081a2c54393871519091c9e1dd82b506e606eca488ba31b721e8c05d87db198e1efc37489051af1103620183bb081a069c20183bb0dfa06ec3c282b506e64e04a488c8916322e9c28987db0f7e231c6e894b11af91bf60e084038e4e071c0d384031a3e0af43c58c2088071bf40c0872704760f1c20187c10f0e36e43ae83f511ad1f063c5840388061bf60d3870d1226069c48181a7056a34c437e8d3306f21d4c8fa86650e4650fc30881e510ea1b0a393c1a70e4e245470788670f8124564338d308e4f1c34393891397760aec5f347278e4e240e15d878b19091c9e69886fd281634cc393890292230ebc0c8402989c200a2487c2d10776525246bc40f0741228e4329108834f069c6cb43258c3e0dc48a441a7864a07140d3487b8f5e) (ReplayFast.packedGroup 6 0x1e024cac5b128c20ada355c6a30d5626524cbc99717de1e2c61849978f121e145f649958ef218fca7246af89f2514a0b0c2c90d5e05824c9cc2f0f122faa4c8cc2f0f0a30b24c7c2010459263605b8a9893171abc363408980020222254c4a90f121e2c5d9498995c61e1457249878ace2aaa4c2cdd11cb230c23eac17d0faa51121d9c17d288a0ecc3ea498387c21d64a864981aa4e539c7fc497f816e2a1a4adc5c11731153e4ad854e927b160c49e42118b7e0842106c2d3041902e630180b8812b0fb404a421f86da087a37ec2c90df916de16785b68c570f943154933874a24ca1ebc3d507ad1fa61e487e88343028c0d0437d8e420df2448c23b11211c261d3870884231654108425f8766097a4bec59b0bc51c063808abc92f723741e288b70b7615dc3b6868d0bde1d048b549758f16360a4b8c7891061214e429851c917739645f148b7878a16ec3b748538b3a1aa445b41158e5a04523f2cc570f0a316237fc3c50dfe1db2255c5970f761ef44298883095615bc2f14495aaaa3162122ce1d0df21562028c495048901160f88051009a076a021c04300891d2e731848a811308ec04442cd800625c445d420d812e0832121c4ed1249032ea7f8242818f02f40ca942c80e701cc0b689548147032c1dd93a10145030687980f91fe5028e06583bb059a521c3a580a303760dcc0758407071a0e3c06387e50d2e3734060849d0d860fac4ba820d2a6215523f2c16d02e60234a1687e48e97028c065874b284a4c2c3254979816a24424acc9591925258e06f8c7692b31e146484953a302515249fc9630aa9247e49f8c768e97032c4ac80a30776521c1b9840703820e3c1f5897529aa1d2c48f820d12a6372248fc6550666247c9c74977a85e0a0a4a9c1f50ca6254a4bad33f0ca249424b9c7851b05192e6d187851b41015e0b3816d00ae1272201d3630eda16c4a26420d86e608ba044c20d0c9602241d042c3858608ec1dd8402824f000c09389718cf62822325c2e3041e192a072c4f301c925be2ba927092db0e5408e858292d713e425b49698bfa4d0a4b3d289202203dc88d49658e760d124b1c4f90e7d257e0f084a1267108f632b9498815308f405442b389f20aca4adc8b90aa125162708ca891af48f47ee8344901315dc2ba88751fba15420afc0bd032a057c40442b38e660aca262c5830945028e06583bb29ea028a201d35911ae09d2051c94501960eec2ec895906be028c34f895b080e0e3c34a82790f5e24943a984ed22623c62051c0cb077625644ad8407071e25141af87530c4a1ca413c80a30de61ebc9c7809729910e4e06f8c788147032c2ec8959077625144ad81bb0ea61d54312917f0c6a03ac36486c3080e0e3c13c80a301561a8c026870f079e0e4c1c8835f03d613b43fd80c1098a12742a0840309e6149492d811f02e616f44af954d0bbe556a4afc95d12be25843c28779119e1efc0c68b0892c32e6406f8c7a92bf0c147e983211f9d25766a687851a95255e4ab875492b70ddc065495985a2032a4abc48712ae12324a4c75312921d524abc0492ac901be03c806f045d25062ba858109ad162e2c58940909b1bdc4264955a28a44c42aa4171888e1d4c0b8848a92a71b1c33886b692a32d343c28b4a929f2e043c28b7e866b170c19a8512807347d401c494d98ce1e14632494b99021e1464149498c6a23924a2c1c10195250e47287528c6309e4318827292831624a5d83a0927b00ac05e80a88ddf16642cb8c6e822b2394a7f8e8e81970454691811501961a7c11f40cb822a348c06581150f1208fc14194330dde368c089c8dd0e8215643568718819704542ec893d07921a541418267282e15dc2d88113047624a406587e9009a442c4488941038d044e49e811502261a5414182670b620524a2686b710ad044e08a893d0506099c2d881490aee1a54a0b83c90bb2044a4a0d4312331044e08981c6927f037c5ca4113a81614ec3a08635225601ec089493d822a24ee11f8d2292670ec41d78ae2925f184442bc2cf0d8508fe3c58da0822b17644999347038e24cc34f892f022a170413385790aee4d4c2b9869b0d2a4d1c8cc945f0e1e239442b823f0cf21a8c3bc88cf0f7e344464f86e915b50e7e2cd8561073d045608a892f1a4d24ce49781151213349c3c28d2490cf34643c28d1a8e971a442fd85f9059e211443341158bb20d54392893306aa24bc2ec8781038e167428e874b0d521c942e8855909f20454484474b85621744a13835501d6244c392811517aa13b43a587532232446c3198179126f11f42388ffc925f17644979347038e24bc34d82830dce24dc13385770dba4d4c3a393470f12517c65f8939961636440808cf4926f167446e8558926b1e2c49a493187aa24c2497c78b125e24d63c48da4925f1e2c49749339266071a45bc63f116d24ce14781750ea524be28e86a905620f3c39283550b3a1e4c2e89427125e38742ac86f90e9524be5cb8cbd19e624bc63c493185763d74289492f8576144c1d294d0925b2194463492b89c63422489c91316d524a62e89426924f1a5c3614925859e1b22491c23f27bd24861e08ef8923f1ebc13c407f89e6153c03f923a87af0f5c1e88b64923b0f441e98c4092371384579491796da2d3c9c38a88922b166c2ca8adc9227037c62649098aa6153c0ab88be9007)))) (q (q (ReplayFast.packedGroup 6 0x6840fd849f060604c40d381c12ad6097cab3829b24961f6c3df84a92896193c61144a99546159c57b429b96662a3c36b89c30cf6376c5d241fb893e07ec0988303053618a425481c10d02028c2e1924b0fb61efc36d878518251b6e3e38985130d1a062b3829a8953028c0f584a88c53028c14d86db0953159c608429b81460a6c25481c10c521e145cb4629952e2ecc59d82b90d0112a636d8b94853707ac5ca41fb8952170c24f83030262028c12f81fb05360704a9385030f0a2bf492593511339140e2818afe8537028c2e181c10ad61b6c14d89a08a07170c47e8c0a83f7028c1ef85c3038255ac0fd878501be06ac3ed87bf138d07ee4b083690382028cab589cb0a0618a42e183df03561f6c3df89c1263a21fca91944b138a26245fe82d303f518a6051956b13960f7c2e1924b01be1f6c3ef931d0f7e201c43f862913ab1e144e34629aad6548c5898aab13120ae48c68af10d46139c31487529397170c40d88fd1321230e15c88c29327153c10648679a0e1e1468246f59b621e146d946298c4e1b022b8c2b9231912a624f8131172a2e0c0f5814b172e1e145cc425f8772097a24fc04f0dea0c0c098849f0ae2137436d84a90146159c4cb457189ba1b6c2b8878b0f12361a2b8c4dd0db6219a24fc6f5060615c44c9849f0f1606843148567185918a62d186288a9f45142a749938ae21bd4181849f0146159c5f546298ace264a24fc6290b46127a2b8c13113961e242b885a31761272e0988b708deb013c37a89cb0f121e2c9fa84dd1b49274e271833493974fd426e89088deb4fd449d457196e21e2c5d74303987231dc2b883030dea1e1463d49898ac2272a3f2c78515711bd663c864f8dea55c2181c57118ee0fac16983028ae315c43c58c4c89bb0dc42ce8dc50a3a1aa4122436b89ba0daa2b8c1310bb2071c63b938518f10d561aa8c5486cf0d5c0ac873b068a196c2aa43258c9e1f9212fc3670ae104c612f8131064a06ec61a4325837631541b8832518b21e149f88c56864b0c9462a46d990ca512a173c605260d097e12f81310376327a114c6d905cd011e11480472a0d097e0dd813104be0c94691462b8cee18aa12fc13104be06ec691425f837604c44c4825f26a6242212fc90917c6376c11a82b904bd26260dd898893a3156c5874989931206d4570498986e206d49f88988939f156c2af8d0a8d031a044e149cd8572270a4e5c4e30bc5097e33d825e9147156c661464f8f121e2c64a43558f12324a11fc5bf1b2904c61aa8cbb047e0f141aa83fb0c9e028c0d085bf0f1219ac2b581b502622c8c24f952f0bae228c4be464f847e0f141aa83fb0bb206d43c4866b1b46502c06a83f701a20f140c188dd0b461ab432785bb1e7e1db486689b70d7203d24e4c59b0b2a2c3a11fc355047d271e609944b1611271660f8ee7162526f6616944b164120ae41585e286ab0d544de81a126a6271c3c489c4938f166c2df87470d3e103c3c48cc51966156c270957722110d564de937b0f120d544e2c9c51e6a2afa4e2c1b5158d0d564de937b0f120fec1aa804f197e0a744d28bc70b7e166ca2587bf195232d444084e10ab6178a1aac355197d270e11a825e93832c94a258c30937b26f44dfc78b197926f6192893493771ac46fe43b19c1e22b212ec3b10eae230412e49b386ca05ea0b2c9371365005600a801102c926e61e683a0936f1aec06a4937936e24dc4d349b788d611dc23c9000936b4044a908465200d26ce7ff900e9363014c21b4919a17e5592370d1b504d1093e0ba94bf049d1a86316943d0d41161632885588afb15f42c286e112310e561c7839506c20cfa4d6ca0d0d62158c32c82ac934b16d4349876b0dce19ac1c1869911ba186ca428558932b12849c447f3870a1fca170c2e1025e4a7a4bdd48b0019134e7be84d30fde1dfa05fc8dd2816035432880be8f8b1a1434685ef11ca1aba2bdc8dd134615ea39bc14528da3bba2b6c5c929390bbe3df8da9031615b417746ffa8424632376c5c71b251b86341877e808b0f2c2dc941b00890b7e1c6839505be1f1236fc5ef0c0d158e46e8a0d284e15d42b1466d91ba072c08982fd0e821bb487e457b91ba02fc2bd868d135a17ba2d1c5a312f50ca646e89a523261cdc37f42fb86960bea17bc55510ea19b49b142378e1e050ca3f41cb89e62652090c3b70eae0b5c09086df05ee1b843cd8329046e072a4d7d3f9199d26b630e91da909f16a4293477b8ef63bba129c6e304a50c1e183882e84df09bc11547e989d61b22198c2d7109d0b0e2f79362833f08ec16883bb0eb617c410e86950fd20a0c9da857d058652cc198819e93571694aa249a9886e004c008852a934f4b4497a847320211f0eaad83050f851286329923d0559098e13184a092eb1574a3f462992ea345a0efc62903bd269646e88b7134717e44d146ff8e6218742f786fe93471ab400649a19ae6301c7148afa933f02cc5e8499da88a30224cdc78517151df657f878515f9103e46e826705061a6c3be8575081d22ee45d8ada93330eec9b9474d89c20cd21acc6f51bb60d6434686850bfe1d3240dcb210f0a2c8a3d8c69512491dee3f088d102b5103e373877b0d5a15620e8c40f03a104c614188dd2816035432885ba802f0d8c16482011036005c3d88131281d0a869a582a10d1a1a142ff497192e2) (ReplayFast.packedGroup 6 0xb3c88b441d8226103c14e89a5065f1e0448a89c3065e268c2f1432f91021efc45d42af96d62f8c2b38d10852308fc691823f0012044c14e84cb134a1e04027953d16d6268c4f5423f80120ba419782910f26013c11f841d055e002479a82912936035c197857b13921e4c02780d50d460f4c15d85df0a7e171442045df9e6a0a0c2e2c6dd160e27d46c64291855e383c1978c77065e00241578f350522013c06a940b0ca21cbc2f782b7139214ec0d08e0f23e2461406b88dd0d460fdc1e982bb0a7e158e42084d30fde139c90888708a7f175c32281090f721eec40287bf0ae224445534291855e0354351940b0ca21c3c0048f351c1e0cbc2ec852f1ece1d0c36788410506034405f829118ed02fe32885d5030623743ae85b1017e1b544db86b91142277a204c2830d2a1b3c2018742855f0cbc157804f125231dc157804f0f260cbc1d28b9519e20d2c49842af865e4c5c00482e9055e102420ec57b0a5231dc6c686b1131e158c2ad800d18220f2c26d84cf160d102600482af0af60cbc98b8b951b1a492c2ca855b0fb60cd43df85d7270e0a1458342af865e10245ca8cf118ee0abc3f54409865e0aec5ca81cf19e10cbe0048113009e2694265829d081e1014197940b01aa3cd438786a3052224746208bb918d22abc1a5921c852316fc1488ced17a6338c565855b09c2133a148c2bb069614742e2882f02861efc4a380d705222ffc8848aa0865f0024089804f0996103c202832f1686310446d8bb8865f0024089804f134a132c14e840f065d095636c8254865f0aec1978b5b17a6159c671432f8b7e0d2c0e7851d0e1a2e0c5c7883509c2156c4154009801224ea155c2c52689079e164820105560904175400985d21764004810b86f2217c1058a0d0d621ad414986fd05921c742f6937f218a13b404b848b1cc608c2004c37910be069c0f3941d081201f4197841d001227644e74009883a0de442f81e705d20de442f8409283a01f419781a70b7e24ac69285990bc6220c3de861f11fe1d54319863506fe08b415a809b010a4b7c97a92cf0012042a20ec78b06f2217c0f3941d00fa0de442f8409065e352c271861f11fe507417487550c660dfc04d841d069633ca197c61f06f2025c21489d91135079e33289f9065e1acc4fc8c4d13f20cbc2f081a70ab60de43aa91f50ea61c8c04b81e707be05fc36e85df0b7e492c3ed88c11a4a1d5ca6c867b19a2268c16b863f29b61aa442b8be283cf2dcc5b689130c7e079c3548b690f5224bc595432f834e0cbc6268b6b12561e4419a432f989a0de45b587530e1e11541ef80eb0b7e244c925910122421f742f588190f4a224c44c90ab0e360d4416b81450a7e437c19749f98cca0de40d387530e1e1e2c67987eb172d10a62fc84e708511f162708d6c8b3b33443c58cf28a3b0e948f942f796761e1459c42b197b61e145ee429b85620e3414d83830e4a147417b88750de21dba089c59d05620e341c1829b0f8a54040894975828a25d24fbc6e313eb156c41b49f3870a282a4f8c75729b50486090876693df2a5c3c28a9493db2b543c28ad283e3091c02394d703e225ee008938e832f048c0cb8fe6805f3bbc0a2817f074a073c1a582d7005d094e2778252801b0fc446e939d12f600342ba868d0ed51026204940a93d716fc2f1887f263a3bbc66849e9828a157c33147838d261e0a4f3c34929f9105e1f583bf043a1a5414185750806105a426c5870af22134aab49a39a3e156c68e485d90ba31641ec8cd88d6734242af8d1e8a4314844d942fda1761acc17e498f87921a5420185628e03165ca9387011ff126364c78d7a931316544c44495aaa6125225ac5a909690bee1d282fa8e0b1a3c3c142e187aa0b82376c3bf276907ee29781fa8afb0e242be456d8b8615b2357c5c30dd914a630189a2833f55ac0cf429b8e3e1aba05cc5f901710a061818c3a84530ba414d411b823608a2017c3d90501001e017800683bf00f40ef44f595521ba45e743c38b36165c54f435b884e40a4488811f01560964294862d13b9096629483c309ea1c1212ac98d15910946128825904aa0d6a128d21904a24a524f2c0d70d4642e24f1c62d0e0905c6394817093c305d40ed498f8ab635ca3c8c5991a4900fe1b0898e801700fc0e4879100150b861f183df18b1053e0a782e08f3f0b5c3cf8eee881b1ac4a13857f0aea1034a3086c2830b1e246bb41178282061408b49dfa19a03d245dc8bb1a212776908938293b34e4c30f48038d2602fa2e9c5af0306174c0aa84f30aa248ec40187610922150209bc1370b66465c29286f72ab9275e2708c0a9397138457f49c590ca24424e1c5bf1a3d26b69c281c693432684a9148f991f2487a36bc1db0dae26b24d0c1c12a69267e60f855b1849261e5f2855b17cd26164e88b1692ff0ee41b493b492b7308c2ad8c1a927f25fc8b48b2e926b4c7446f49098b86256a47ec55f0ab6354a3e1c2c903fd1db622e850e894b0b2425246db8d7e1db236cc0b5133d1b5ea81913a8d03138c267464f952e511459d4629a8962c1a267c6d912f90c8649a8908860b16bcabc9581099e13d42f64299aab61f0c18283210531113623192e481835464060928684c315dc9b442038e2a1d4a048c26124924bd4807844d259d020e1018091010512a649f8550893f2d943c28b628537)) (q (ReplayFast.packedGroup 6 0x144c5ce85e284672bec4fa8d7282431ba4a258246819f134c47c8029180d02b60048073015a256437781bb12a2033c05181a12702102c1e780b10242316c4f4894c819f0024056895905a60ddc1748233069a033c3a9875528761ca44bd837e84670024056895900e6070414886ef046651143df888105d2069c314894d041a025c76c874b084904866238785189102b60e081bb00e6549c16980090472028c1dd81a1270210e41c783cf06b602c405689ef07261e145bf812117150e4e5c68b8102431ba44328628815b0684a9380090a261f6c3ee931d0f7e206443f8629072602b42cc40b1a69a55c42ab820c815b051416b87bf02fe0ebc4889029015602c405682790cf6048441d877b0e260a242114121875e23040904393801227b420e86e90f0a33a21adc0090802206c28987db0f7e1ba44b98d84847301cca9382d307f600241ad843107260dd411c439386b608d415c83ad01a2549c004839313de24fc24f817d288a3894a5e4239aa4e10c415c80d106320d340d3823913de24fca22906b20ea1efc1a888810e3618a444c85ea8863100440d87cf0a251076a93800913da25e46754393801205fc28985670fb6140c3c2898319d10d6e00482f700120ba428987db0f7e09743c284f51811097628987db0f7e558c281423991f2159c3be423397821e145df40cfa87e1d4a039c1c103760d6cab5800906ee033c0d381a100e62544148825d18f501ce1a6800900e627bc4f6817f07be144c16b87db04661e144c18aa884672c944f88aaa80e70d34004817d0b360ebc03982330eb21e1411c87cd263a144c24f85df167108e6a229387183908ce1d7859b02fa002411c87cd263a144c59d849f176608d41194239a88a4e1c60f4073875e166c1a6800900e61d643c283e10472127c59c838185ae107211cc7850b36144c3ed87bf288a304a039c3af0b3605f41a6800900e62cec327849f176608d43e682338eae428a039c4f30b5e0ebc2cd817d069a002417485c307be144c3ed87e10f7e5114488902913820ac4055811f0eae0b5c99191130a4a0e045fe84310466138c0759231093a05ec0428073054e0ad41bf40cfaad6002411c80cf05231f9455b40cfaad6002411c835b0522033c24c894a8523166c1ad956b00120eec16888a50de61a5c1c7894d04f218a405589c4819f55ac004823912a20d6c1bb80cf04bb1e145df944b0f9a4c741c98104819f166c5e0944b0f9a1efc98e88811dde18a4624894d0ae2033a11cc35b2ad6002412e9523047227bc90f87db263a21fc31482910de61666577878515e10a46460817f2ad60024148878515522bbc15c853d13064d3427386a313da18543604291964a2aac5898af111b20ae429e84e70be508e6ab59523001218fc00482910f0a08e45cf8499893227d211cc8f9243e08e460e4291852223e45d989f717410a4660f89f718610976297835b06ee002412e840b0d2e198c19c425daad6002414889ef243e4c7443f87db0f7e0f7c0bf89d5164a2aac2cc82b9046a18a412e8af10cf6033a148c35b2ad600242cd82910c7f0eec16888a50de61a5c1c78279015624443e687bf263a2204289894f0c5316fc271855f0bc50a46ab5863f0f0a18a4328428985120a42328d56b182518a62df88f9139a19ec067862916fd18fe004863f0ca1198e92987528ca3002460a463f8b7e23e44e6867b019e2e04314c55f0d010d6eab58009103625641ad81bb08010d6e2cd80090a261f6c3df9445270e264437a81a10b36002417485130fb61efc1ad80310abe274a2efc235214517161b285b38bfe1d4a2b8c6150ea515a621388ab0ea50ce616986c282330ce408c45638b662d7a29fc55b099d14f628980df07be1bfa05fc3db028a02fa29dd3111221107611a87d4881305fc3cf40bf8a7a15a43314009817e06ec00440bf80120fac05f83bf052a2e5400481c1017e102429d841d1b2a24a463b453b883a002429d8ab515a228344f386ec8a770ba400484172ad6166c98689110f9a4c74272ceef19e1107600481c105d2002420e84178146105a20ec5c324961f7c40387db0f7e0f7c06f80092ad61074272891b0a7650943518571154d14ee47b827b154513962cd89110dd2512c9c388f70cda300220ec41d09a7246c322827b154d10762e1924b0fb61efc47c86e9180d105e20b8998881302fc004832f877e10e2123d387180102fe0048247017e09461ae8201137507c650687310d6214a427240bf801202fc0f8824703c62e543c981a7160e304447c8c7683c70eec0f14247848e07c40048251141a24a438781a706e626ec0f98cf105230b5c1ed873684a3091c2e181f1017e00241f5938118ee492c3ed87bf0c523042123cb9503e3199417485d90216002405c82e906ee266416981f1048e1b0c354823f8ea61d5431a861a817f0704004c009047e0a447078f35083a31541748009047e0a4405f804f01aa502c328872f0bde3cd429d81a11c1e47c48c280d711ba10741fb85630f022fac57082b92a9102fe79a841d01aa502c2ec852f04a215ec2d888031ece099c06880be84a33cd42978e0f083a471c06a940b0ca20fdc46e8409065e1a4c42086cf0e861564a4d863523e24614269809b04a22f8a197c52f065d102679a852f1c1e1074a0588dd0d3e0f241418695081223bca4d863523e2) (q (ReplayFast.packedGroup 6 0x4246a641718012017404580ad01c600d42b981b5050a25c473486dd288617dc68e80db246e43a40b041559cd21b741429443015602dc06d81851a2504260b8810881b7076c4f0811f0e6a036a071c08b03921e2456d81c903660964004808b12e202b402e803501c605541bc94f90cba47d437886de82ab170426787891345038e0e485c10012022c0d98971099e02cc3c482591ff200d405685d9139e013c0e383f302aa1e6406b80e301c221c429d84fb056a519c01541c980122c2c0048035011602b40d9897104b2349c15e8ff928961efc41781d90392013c1a68cf483930af4a2587bf105e076444081c90c5233e47538d5684b302b42ed805c836700d402e80ad029b1a4c42086990dce181a056c08b0159042627f814c811700d420f805d811604241ba80350596017417481b3269a55c404b86cf0e1618d411841b3806a0b2c0dd810900ba0b1c1de837500120ba401c87550c5a1b2426d825903660024484839f12b909660048258855f2c443c28b1284b336443c28d8e846716fc29786290bc6156c6aa87851aad01760048321038201720cbd3b717f9017602e808b006a1ff41a483bb058a068400481bb058e521c200881b10ce166c1988eef1b861f6c3df88c712223614055888c80bb0024190805d0012065c0d9cb0b0f0a2c220cbc009006a069c0cb81bb05d217641d78109121206cc3c2883d0f9a4c74465825909da08ca12cc2c7070e0ddc0dd82cb269a4e4c38f860d21720a4c04b95032a0e08c2119c2cb172e0f8c08280d70d8e058435541b386ee002460a944b0fae23246d28d6f046639c20cbc64b00e70ddc3aa875323ea1bdc313860d0a3d01760398785161200d402e9527075e1e1441e810906ee14bc00481b304b101763c28b090f0a00d4165859b032e0ddc2cd852f00ba271c12cc7bf110218a46a541978a5e00d400489bd0f7e22043148851006101ce00480731616549c01a8009032e0422119c6dd0ea9084626d86c6832f16fc2978831032e157c1bb8d4d03674d349c991f50c1a37f47538714832f133c2f18c31125a302a084c0090c9501ce0048b0b006a01cc1638377070a06ec2cd852f006a0b2c004805d0212157c5c08bfd288a1f3498e8eef14823382084c009108e16fc2678c1480e7166c01a82cb00120ba44c894450f7e2204314803109ce109c382898b04b20c143d9837322e101762738568806b00240398035034201741aa8325268e1d1c14186dd02121e2464189f51571042655689f5189d017601a81a10b7e002402e8789074a0f4c15d835b05061a54133869f0dba505c2ba85930b62042458989cb15fe156c27783350422178c54b811f1102222400287ab0a1e07641ff841b15aa0d2457883ef02a6025c59f81b2821327d46c8405d806a0684039835b05061a5413386dd282e16c468e89f515b500d60398009046600d444f8325032e1e24aa9805d1572510c1429417190631c433d80b70212013c12dc3790e690426270855b095604240da896080bb00d40cb87890012554c039889f0b3651143df882f03b23124192823300ba0a841a68c711906013c27081c883b30d2c28e41c98b7e14fa02ec1970f1200240398035064a08cc420956d0dba320c08089f500ba31220cbc073189a00d61198035001201cc0e48997050a510c0cb8789074a1b4c4eb81b5167624c419a83490e6a267a0e4c035046600240cb878906b60a1473494170de21a140e481b5173107261d6856712620d2c2e28cea832f00d4039835b050a06d415740db8422013a01ac0350f1201cc06d8be281bb47c48c2958681b701cc06d80350f122b6a06dc23505720eb401a83e10f121d642cd9445016627343ea87d30cf60b5c400825b05e208cc039835b2696347466889f500b9022e0048320806b002401a8c1480bb0d34027403580122c2c1c980d1046a0eb41ad8763001201cc24a823305d217642cd9445016627343e987bf0cf62004417934b04b6075c0e3808b07a63d841a482f503260bcc7248e1102ce05cc22193291c2e371c11687531c7638bc02e9131006a156c1a6849a811702cc11a83ad0b3651143e9880104b607640e487bd0012346c3c68d2f09c2234c46a853b021a1ed406d80dd01160c0420d856109e2065a1c9c009161600241198073092a0d6c1c988410dba55b45cc80730012349c49c8d91069a27d424d4393aada1a4c2e185130a7a1f6c98e86a30f7e21fca258b1313121b042738af086b700240398320846701cc056c0ad0012368a090cda3015b1e2469140738012176403980ad024208cc05182230be20a0c0d086dd06b6091e205824686b72ad44fa8c7e846707040568233077e0ba41bb82d308720a463aa875306fe50fca1a88b90f6605ea119c121156a048416981bb1692170c05683bf06e6101c1e7807318da1ba43e6931d12c606aa090c0ad077e01cc00485d90872048405182230be20a0c36e8233048f1ec405884ec846706842df8ff9014608cc0dd84e104721ba44c28335152504860568073038203441df843905a600241b981bb080e0f3c14894e7130204841238aa10ace2a32123ca9f15fe2a2c56483ad046a242a090c121048e1f3498e851316610a46068829115f62a9c2b38a928523166c1238c070dd21f3498e8513166d091e15c8235016641ac712819284731f343df931d1102) (ReplayFast.packedGroup 6 0x2f499d400798f2037c5cb4005800e00249bd800500b900260028030800f007c002c007006a00a40028405172900160028009000e00d401483030576010c02593f50b4615ac1148b890e1a2e742df84e10bc608e444091090ffe2a4c9a39417166e19ec1d38ede80870024003803516a500a6002878b000e00d45cb4005806a001c0028b6a800f069400285d90052010c4d6800700bb00140904043800e00c60028009197e1e2464f4029800e007e0028320800f001401480310096001c50686b50e3a007c26d80430bda1e043c587c480871ac4360401f800e28343878029282a001401884dd009e23a4025801f0ab6268c3c58d8e803f001405f859c800f001400f800700861e2c3c04043800e007c018802900961f12003c029006219949d38005006200a426e804f00120c0c474804b003e545419a855b000e1e2c6ba85671839007e01881a5000a1764103801f0bc2002418185130fbe201c3f087db01be0f7c0188029009605fc0d280eb00861e2c609918b19e639e438440438bc20dc4025800517c6349415c8235076a462c3ab828d0f36334418d9100803f00c40148371003e248c8a4861b0ea5007e0048303000a00c401484dd009e0dc4474804b0b86001c3c582bb003e0a9c055808500860cd42ad8d55183a139c3aa848d091e033c3a9803b0d461a1c36040438b263b74a9140078a264c7443f87db01be0f7c00280310052137402788e90096170c0bf89a1066a18a42ad89871a5a199466989db057209ec11a83b5015e1d5ca3c879b05b2001a018c029000a00240188405053a26940898303128a013c02183350ab632d2021c5970b2a32aa018c009137e00140048c9e8053001400480b111ba00c4051934704ce0a0c34a869f009e15d42c985b1284e0c0c02185bb0d5a1b0c36082b509b600a419a404380120364451874c806302c404593f50bae0174a1385750162022c1e29363141a237445b86570cb218ec49483290ad64fd4002804f0e1e0fd40d28031037e04d40ed86d72aa248dc35f90e9090e184c47e8043012100c6002804f0062156c6c640319ff200c2045c00919750176058800500120c0c28987db0ffe02b49fa856b0b4608a402e8135282e076c33d80ab0116138468b9437180d02b600483030a261f6c3df80b1015a159ca2580d9050a2b1206cc0091961033e15c853c8163001449d408b84f6007c5f540318b86178c05f888115a224345ec402993a200a44c64005800a02c41b493f1000a55ac01880b10ad600244bf813106d2070411485bf03f62e745c484e11526133c0458b36816306ec018800916a500c6002803106d24fc4002956b006215ac4bf81c106d2002418181fb04520174045c1e10a0901767fc80cf0572301c4ad874c80630014ab5805d0bb2022c01881c1001200141df808b058e0c0cab58bc70a261f6c3df856728962af2045c0052ad600240458249033e099c0d081550606164c19a84e11961022e0e080ad000a0efc0048ac528961f3498e851301c500c60518246800b01741fd800901160ee4018897f045204c41818369080223a44d080b10e9e102c168838d071e127c0e089ef01b20014296894e800b16fc271855f0c5221fc4408883119621843df80050f7a37440c68bb3173e047c0ad871309de0c4414385390dba1db206cc0ab016a09e434b899b171902c6004808b12fe04c4018805d03820bdc02e8009011625fc098803113de0fec0fd840111d22684114944b0f7e220431480d90162253a06cc08b077210e2018c1c101b20174018817115561e14554403181160fec1dc800906d24ed402e803111d226841818513263a21fc11481850a5a08ca0c2c2d10062102c045800907720da49da81fb00ba08449a695710dd64eea0b8c00901160ee41b493b50606144c114805d006223a406c87dd0f4a4d343878171056205146fc8c1f0f0a30720b8c08b0062017400483b906d24ed41818513263a21fc11483fb11d2268431480d9032e55c437c934d06be171415a8029030a139c0b841858a261f6c3df825d0f0a26720b8c7610c2a1b042c7862a80630364004808b07720da49da83030a264c7443f822900ba26440e0881b0b3618a4296803081b3002404583b906d24ed418185130fbe201c06f83df0452017415c823511f20a340f981c1103623a4157855b01b227b40a2947f01b71c3c50340d987ca036411b850a811701740048cbf00121e1465e405d8382097c04580350012036c0b88b29081e01720b8c08b077e0fac14a80db01160efc00480e3011655ac004894502e205540d08bc682e3144c98e887f0b860cd44be87010785055645182231799036e01a800916a6022cab58009128a036c0aa8303125232da0aac2b901be159caa48abc81b7022cab58009077e036c071d3a10605036e47c85671579022e12f808b07d622940048bc7001200d45a9808b03d6069c00485d901b6042c18140db91f22afa045c25f07d60024562808b270202b60048bcc8117002401a8b5928961f3498e8513060624a40d38eef04a2326a02ec1e3082d00d60048e0f0261002601a805d015a15cc004808b01b6038c5f1410995362f82071c7891829036e004803500ba022c05680e30ae606d4a0b867b1cd21b9c36e8285288606fc2fb85b903021d6c2ec8971121205540b887891ade364406d836b2aa2))))) (q (q (q (ReplayFast.packedGroup 6 0xb960028d7085c700145cd42dd800a33da16cc0051a510b160028c7c858300146d542b1800a36b2157c0051b5d0aae0028db6854f00145be4295800a2a42147c005170d0a360028b60851300145ab4287800a2dba13dc0051a7509d60028d1484bf0014686425d800a2f2a12dc005195d09660028cc084a300146504239800a333211bc005199d08ce0028c288453001459a421f800a303a108c0051809083e0028be8840f001460c4203800a309a0fec00515bd07ee0028b1e83ef001457c41ef800a2b0a0f6c005161907ae0028b1a83cf001458241db800a362a0e4c00519dd06fe0028c6a836b001455941b3800a31d20d7c00518a5068e0028baa834300146b0419f800a2eb20cec0051b81066e0028dbe833300146474197800a30aa0cac0051ac506360028d46830b00146524181800a31820b8c00517ed04d657180b51a3103363c38b2280070d84a5b82c10006007c30682e31481007e34894cc800704d400183851122533c43d40039122027c160823b000609d402680cc800719ec3488003003d059621a93e300923efa0afc75f0ec215620add511118d05561c1931282a300146e08b1f1a06333c4668dae826f0b3c4428f77267102ee00280bb001104d6004821f05ba07b2099c71307be1024144877a8263157441b412d8d2621044b7837b1ef904860bc8754814704840e180a3008a0c240028d21011e04aa041c00501061e1c4d7412b800a00d43c38d9c82430114184825b0145045626093e28197059449b80cb134e11bc96a40cb88f6552a063cfeb24c203fc83540c5800a1dd2061c0051a1a0aec63040bd800a357a014d083212a11c484b40098382011418480a3078e06d401480c5001218943f686fd21d10026062823b0052011418480a3078e030c16280c702de054405e80090c621a244a140c7858a06d40228309018608ec1e38875033a43a4004863103461a240ba8942818b00a40da80ea8187055c03d85548053028c1e380450612031438f8625018e00a411d82c50fda00240ca8151285a0e3442284a48053031c06280450612028c39680c3036a0fe406581c30c4a00a41478242818f028c37e80a306f203140518181078e0074022830901861cb40da83f9022a023445740c58052011418480a3078e031406382c5024205bc0a880bd00121f043448948824326542aa40c7808a0c2405180c5078e031c0b38151017a068c2bc85b71279031e0228309018a028c014824d018606d41fc8155268e0f1c2aa944710ea04c49c4828f034618142fc80c7026e1c2c0bc8750818b00a402283090146055c2aa944710ea01d406383c71e0a03240fe869709ae03143a840c78386028c01484ed026a065416780f48187011418480a3011f0de442f4083800a3402014c0a3078e01141848029011e1c7c04182c50c4a1fb4004819501860544a1640c384760e341bc8097115e1292041c1570892020a047c0a3025a011418481ef005208ec0da83c70aaa511c43a84470262068c06380bd071a0b9416286110fc61eda014c1b5008a0c2405183c703020484047802902b205b40b3815107f202f40d18579127a030c2a6842d0229030e014812d014500a60c0804506120f1c05181b5268e048404780290e521c7c061892f078e158c35b85fb06f200e2065c3c7030204cc09581310b1a032a061c0450612028c38f8729018e0e6449781950192030c0cd80450612028c39481810d6e4c042fd854102b64a443a4809702f5056e21d94f3007105561e3857709f612f42c540298302011418483c7014606d49a38121011e00a42aa944710ea15fc22381310346030c0af80c7017a25b44aa82e50c22055433c89010ab1055602283090146155422386b70bf6240c74a8481026b0de40bd4131826604ac49e408f803a07bc224808f0e5a0fe408a8379091618cc3aa4121808a0c2405185d10e4a07bc014816f10bd00a62a9944710ea13ec01440ef800a322a06dc0051751011600280450177070c05d40d985920de4a7c837f019f47d410140458386001401780cf01b20704650810b199e1e1c6669347008903660028ccb019f0704002802f019e022c06c80ef0f0e036c090810b1dad048608580051a06236c61540db800a022c067878701de036401781b504162eb468189af05ae036c19640ef805e036404580cf0f0e0014a0a8d9e81b3022c067802f01b200143b188ad0762283467f8199175103660678763005e036445640e3a96e0804480860c81b31ac41fa81e6819f012c048802f019e011602280ef0bed033e0488573005d02fe0028dbc805f070c002802f017602c60028cb8815f001466540ad800a02ea017c1b5005d010e0028d8103ee30aa017c1c3005e00c60028b92805f070c0028c75000a00c402187871b3e010c01880a30eae00bc002866519dd028e0e18091800a366a045c0051a4102260028d388087070c002804300622d1c6468c8b1cd2505c9a3862d0d0a2ef446d85c51889010e0e1804280bb0aec1e98f5d243d010e00280431b39012e0028d9c808700140188b93000a0aec1e585b9243e073c3ed866b1cd2505c13387ff0cf618b434280430b8a339c3048bd6808700146bf8609184d00d60028d9e806300140e181c11a4100a60d780131279007e11d83ed11e21834162823b07da23c4155820f0112184413a4009878e) (ReplayFast.packedGroup 6 0x5f41b2834d0b8a1d4c33b81fd271a00da0fec75b0792025c19b94c8806f013c06282ef01a241d483b906b209a41cc30c80370a66417c76c906e83af1ae43b191350397030c0dfc3650ea905f6378887282272ba40898d4b16ee05ac6a0867f19b6231c3e687bf18ba4c7441782bb243e07640d384dd1945046e08d89b882272ba4a0984af0cfe336c0de81130fea312c61b8b4102fa0af497d8bb682fb12bc62581d9039e20bc02787bf03964e1c62f4113837a504c257867f19b6044c14e804f02fa32745b395131a3905f6a098ca3057619fc66d834b0a3a20bc3df9387105a4c741ec81bd095e05f40eb81cf01be06fc02741d796f2503459641bf8ee20a6a0cdc3790121056e21b8bf90869055691686330fde145c2488436826710f419e845908ca49ba004c90f0266066c00483bb05a2521c06181bb03ae0ddc16388a503320cc41e785c90ea61c3c0ad815501560e846e8415b8ec61a5c31281bf02b6069a0ebc3bb274203ba0cdc3bb05a2521c18d82c705ed04ce00483bb05a2521c06181bb121e04cc14682f705e21e8c47d88a50fb60c143df86971ba202ac0aa413383760eec1689487121e002406181330336036c3d188fb27021f6c0eb83288267243c056800907760b44a4380c3037622940998289046e1e8c12387db03af17d46e64133806a0ddc13f83bb05a2521c0618009076e1d8c3ab81bb03ae088c3a985770aea16bc099854f0c4a08341214009815a00240f341d787760b44a4380c3037602b412f81d7015e0a2416388a503fa0a0212fc1bb07760b44a4380c305820b8c16388a5058a07f61c7825f11c5075e1dd82d1290e030c1db81bb270e07f409186e30f9a1f4433d931d102a09e41bb82c722fe075c17f82d7051a1e8c18d4279a70e1f3498e82f701b60b5c3d1932b11c203ba12fc3bb05a2521c06181bb0cf61a5c056824703fa0b8c47d82e4848f0a2447d825a8447030c1db837707c21d8c3ab87532726088c099c1a702660b441bb80c329f247d436e93bb0672249c33d932f051d088e387839105a213cc472862502aa02ac6e887cd0672232c351945b0b7a1de2108c6110c0d07f69c3934111b106a61c3838507ce17241f1931d119606a4082814301ae0d0c9d990b8829b01ec869414b997636343718da081c7065412f40dd81ba09441d481ee81bb0e941d781fc8187012c108822301220de40a680dd09ce210436e956b0d3e19ac1c1814b01c6004404980c3045a207c9c740c3802247c43cc938b03ae398c14c80c281c70de40a680dd10821b9c34f866b070e1a640a586932876091c9e1855901c6207c11640e38cd61a4c0a583790d3e05342ed80dd0d32139c9ec84db2ad603141c18085011a05b407180ab021a1ef4419808b0392076405840e3a6b6250407142478d7a0dfc853823081bb0a143358383134a1a6434f86930b6a1b043a992530f320374472422380960844ab5838c8423084410ec1c1014508460258211015a071c1df837305a61bb42098407071e0f44111869504f20a0c3d7821d080605249c786b7041a1b1210ec21d0aea15dc34a82d306e6104c3768247124a264c27643d1838e0b4c1b980d105de0a4407583d120560fbe0d9803087a303bc15c8202850f013c02281c684eb0a1c12881fd2a260b62108c04b0376022c04883eb037602b4051837928ee0fbc18281f704ea0b9420783d102021efc36e882f050638b410843ef8376028c0f3809107d60de4a3b86e90f7e20bc1f781c907a20d2c0808e2d0dba0a0c10f43ef85ba0f441a581d91c5a0aec103857305890fae05680b087430ce43e686a311961de2154c15505510bbe20f80b70421046608c83a08367037c0d9417d82fa0e9405982ee8797128486843c387860fac1e583ef20110eb61d6846d08c246b2218c5fd09b10b5616a8104816f02dc05981f6872709241c9442d8492107c0598ae682cb13ac243875323ea4f2a014c4df083e05940144425884622ca084c41f021202cc56c44238976014cab94303860645448ad847122b10c0e181915d08b24552181c46506050fe684c908508b6423219ed293067a49ea181c45b22a506161fc825e8187061412f83030186180220fc0b5016e2a8220ec7590eae067220bc5a11a850ade28482b6881f063c2d082e4831f0ea4884818f04b6048c172427584ea096c1a583048817012493f44058a3610d4024817a8803100495392a908ee4aaa200c401257211b495e440188e211ac95d43f9834206563c3819487df0fac230901487d70f0c1e5847708be402a1e5c47b08f211321e1c9b52a4211f423392e0877b21f495b43b987064c7a1d6d1c5237a115c8d9439b873614421cfc5ad0e2d0e662a2860b0b2109dea8f827687271f1c0598afe86d30e64000830c81c7124ca53409581c61c8404a42eb815a0da2070c2c902a6503c07082ea871b028c0e3437b8c5e1b221bac6251052184215bc47126aa20e20e5c4f30b5a1d6c2e58711056e072c2c8867306de1d0432384c70ca609f2002c00511290dc6002882280c30014030436b800a53721b4c00529450d6e0028f9886ab00144354335800a2ef2198c005168d0cb60028c8c865300146bf4325800a1592190c0050f1d0c6e0028c44862300145674305800a339a181c00519bd0c060028cd485ef001467f42f1800a340a174c0051aa1)) (q (ReplayFast.packedGroup 6 0x16c0898ff480b7084c32d850d247a11fc22a80f912ce43c402d8167280e450207cc2130cb6143491e847f0182115404080f921ea044e2f5889924c64f3c19240c7818e044c7dd41658726302a099cd6f0f0e35b40148d6a826313cc9ea85908197032c2478058825b000489e90ad09623daa093c96b0bd9047e0de81bb05d5044e08180fd20f9043e06187630761039624683c300b103861b080e081c70a6402c40bd88360162043c5cb09e6034c25f80e480b3021c02c8d08810f07140c640599a92021c05e805901c606f40894087810e3532071c0871a9a1fd402c4087810e1e1c6a540bd838601661fd80a300b202f2043c0291a9101660438ae900b20af41b88ee70f7e352441781d919b6038c1e994150301038e02c82bd06e22ba477387bf105e076466d8d490b4e1d5c04380b31c5a064ca0a82350301021e1fd80870309016602c80bd8342021e01480bc80b32ba46a4817100b2336c1fd866501c501661b88d49074a0fec1a588cd05d2016402781950416060402e82a706f2276202cc371119a0ba46a483fb10a6038a02bc5770cd100ee2e5873880530de401440378bde44d2014c763010e030c0e181c5007616b40de92fb282600dca3b91f50eaa1d4c378802909d203442198127021e050c0b3916f02da0a64098811f009e23940ab868500a24d8c36180e700ae0e8c109818b00b21f345bb8935114d047e2978715002a06aa087c763010e030c3a987550de2049c01d9477005213a421985e503864bec06884db0e1e47d40e281bd282600dc096804f23ba1c54099817b010a043c35f8046821f1d8c06185ad25f64d8c36183a3056a059418181bf021e0fe408f825507b625d2087c55d021e051467641bf927e04343dd87bd0f7e20cc48b83f90aba2d740ec8b5482cb04c4987818a826705cc3d9822c825b00ec3b18087018616b4a09803711ca1ca43429363070e19e42c3855121a2241a093c8dd0c35043e08791b308b246f2087c35508ca46b2014c763010e030c3aa86f10ea647d4a3b81c3038a00ec0de92fb282600dc0bb810f0d8e1b04020804f0e2a4774219867b037e059413f80eb025a049c0148221053100a620080d1009e08b40428173013a0c0c1798133028a00a45a8412d84fe03ac068813116ee037c09641bf802a05b40d5d43b0459059601b86c70ec6021c061875525f605943d994a882cb00dc360867b0d8e0ad401d8763010e030c3aa86f128ee043c219875302ee47748fa80410e2a071402781c3037a4beca09822d02e60364075809d02ca336c5a08c4b039e30da0b2c3030802049c1798133028a2cf201dc763010e030c2d6803709d623b40bb810f0d821a141bc94770eaa1d4c4ab803b02c906467e485351f69047e20f8af50166300202cc0d1026240fc82390432076408c822862300b1043e01b86930d81021e0438365006e043c34d82670af23bd42d9410f823e00dc08786990cd60e141c18387278606442ac410f821e06fc37885c4832317fc1b282090681043e01b86c1021e064436d876b070e1f620c8c0370322505c2d6857700a2180c360934b06b20ce40d54191806e014430186c1282e4d2c1ac936328560e1c33c8587032206ae27681ab038e05cc0a985dd0d4d06ae27681ab0396071c0a989b283974ca41a6937e8357122cab281c706ca054c2054191806e4d8c1d1942b0bf61b04087941726960d6426584eb08660b241b187530e5a560c02781bd02fa0a640988b7705c2171c0c587cd263a06ac06f8c5c83172ba448281911356105a0bec383070a086c5f9412da05e40942999032823f1b9c1be85770ed5043e36180378ec6047c0618037010f1a3434285c4806f021c3b1811f01860a841ac80370d92505c087834d06ca1d543a986f123ba17fc0c6867507860214167822101261b84916952d08020344179802904b5043e01b80870ec6047c06182a1069a0d943aa875323ba06341e18173021e0c0a043c03724421d8c08f80c3006e194c2fb80870d3e1a4c34c88410b6a1b9c2ac867506c613543a9955f0e5a434a043c6530ec6047c06182a1006e04b4043872d123222aa096c7630396047e08f86bb0d2600dc97d812d29f205f42d685e90b9e03ac0e181d6825b047c0968769024104b62d6868329e1047e01b85ad0bd201040bb913526c61b9c1c28383023e0de404b848d0ea63b6473a833f2775047e2d6936307460e0c1c2913502fa1b9c7369417006e1b249a585e90b9e16f4020817725f6504c09691a90d46013c1bc87530e1e4eec08f814302da0f0c574813116ee0b8477581fd0fc21f34468818b0ef2229a08fc6a3067e086c1e1817b15d204c408f818b0f9a2ddc0fec8cb263a0b84784877912c1075e06880f4824f0eb4093413398662aec5e18c9910ee325a093d1c5235e116c8dc40378d72505c3b18037018613a497d84eb006604c49a581d70de210cc0be8ddb0d7a049c91e88bf03ea0044a1d822a824f0a64853837906fd00de0eb86f102fa1ae4a0b934b0d7a1a8ca7584cb006e13a497d84eb006610cc0988133024e0d8c3a9870f0e5a013c0de8b270b8e0b8424a80f305a904ce1a691a8826310b454e41278266099419e40378d7a53ac0eb86dd0d72505c9a58ddb006e1e0c1b287530e5a013c0c680b103ce04c40ed403783ae1bc427684550d7a1ae4a0b812729d6) (q (ReplayFast.packedGroup 6 0x22b2037d1f129820b3c35c84c506c201ba0fdc6a911dd07de27580bb8176071a0f7c4eb00e506d63c382f0834716a44a99572833f422c0dc9096833b01640c59086832f221c11d82a882ff05fc0cb911b035644420cbc181037244320bfd119221e06b4890414d829a44148878195224105360a6910303fa44420a6c1930372441a09ec13d00b2062c883413da20a080489040f3a05a40cc0fe903481b3031484c908f0326421a062c0c5210a065484640c5837207f4840409d838a01ce048820b015a0ad4039819d0cca067c07083e5056a0d7c1c294890ada03141bb8029001205340e08335036a06643a983e30e1e12b4106407381c20ddc0568009056a0a44105819f01c20b1c1c383e700120ad40e080c304ca1d5c1bb817f015a042ca7c875301b20dac36e870f013a2a840f7831103f60b5c2e480f3020a2304738876703ee01cc05341058b92233c3ed877913ca0412079c67b04960ce43cd86a3119e1de204ec36b01861d5c05685a701e608dc0cb82f101660b5c04e813c81e702b42e4820d034603cc177810500e61f6c10387bf270e09720d1c1a31ba108360598ee7034704f43e6867b11964ea419c419f815a038400480c5056a08a4198828906e61bb40e081a3052a1d5c2d380b301b6042c3aa819d033e1b74146813d05ae0f7404e420b81c2002415c821e833b0d9404a93ea829b08cc15c832d0dda068ca11819c82570974103823304a62a82087c045061103bea8180f481c30e34062c1bd037603bc07080c506f2043ca0e861f00fa23fa087c10f0576022a087c0e101de00a40d7832d0f0e0662077c0e101de06ec15d808881c306f40dd812b01c2043a095c14d1c1e00a409542098f0e00d20a8c78702a1036606c8e15272d05360dd808a813b092c1d9406b80d63fc40df927880d706ac0eb8fee80330a0c035848123ca47ac320801923d2027414c884a813b0064104828280d7478c8f591e902e60d54899401980d614bc04e8269050647a410591e5090205348f591e323de0d5431e87cb2266414c00c916711561102105c27923d101ae14191e9090612148f591e523c60d54899828f23d20a0c8f5848523c6120c8f2864106aa44cc0b49167041a01ac1054299a4c60832147d1e90a6605a48b34283a3d20a0c8f281b923d50a0e868828304d247a432d91eb23b207f40b691e322ce2f148f6861902ba05e48f04283a3d206048f542798a6609e202bc0570041082e8b2820a85030c3c193936e84f305b48b341258fe2049495885372581049629983bc80b7049402d42778eaa1d4c11a86c684cb0edc1da8aa084c31e1c16c42358d9e1612092c235024a4c0a12fca89016a2da212dc04902b509562618f66848f15dc43a8fdd004101de2d480768487485c902819323fd03a62e580e924b508d6299853123ad0896937927d03264a4a111d26d037249a2109d2bf255a064c95a420d88aa0c92105c4550889082622a843e80b311cc02c420188ea01620fec47100b107b6237805883bb11b402c41d788f201620e8c55d00b1072e2348058837f119c02c41b988ca01620d8c46300b106b623080588357117c02c41a188ba01620cac45b00b1064e22c8058831b115c02c418b88fa01620c2c47b00b1060623b805882fb0f6c20441658f8e05920b8c22502f90576321834e82ab0e741cd414fa7c609da09fc379103900be13f802e803f0b3c00f4139aad22172097c38b06d1047e1cf80ac823b0e442be41139c1e0742081cd850f0e360a07dcda30f0e368207cd28d019503a62d485cb117a13ccab986570a4a4e24008815481931ebc45f40c788d60162053c59f0b4e07b2040c04f2856069a02fc71f1051009e01385330a62467a02dd2f325d2470c2aa8535009e017c0d34023a322009c29a92848003000402a8e23247a11fc10a86370cb61434109808100b603d4011843b018e02ec07c9145029e00ac05380e901924fb407d40e980aa008c31b843b0cb6143491e847f0426016c07480f481f716440d880ea81f3388c32d808101d203240bd812f027218840538519004a03da064c167035a03242d480f78012071a064c52726fa0322074c4f327f5031e011863700aa10ec0008e230cb6143491e847f0426016c07a80811cc651a405681ad004a031c064d0f90a2d031e3ce93fa8047087431b8055247a11fc0118e63015a447401285e88047000402a8e23247a109c31b865b0a1a11fc10a821300b6031c07a81e101d2008c05280a7028203242bb857f04c21a2c34e81dd0da21d4402b8090819311fc07a865b0102032407b854902f503de25b8591094616ac1dd8b3f038d03a632d850d08fe03d4040802b0192039c074815d054a080439e88e5023d032623f93fb01e9016e02a8e230cb6020431b800100b6027c01580f701923e8407c939908a64dfa07cc4fb09fa053439340c980aa016c07b84b9099a020404f802b0cb618dc064813f1cc619249c880ad285a04740dc814d09fa152c43440f7a27602ec88540258cb60204012405b8cb6143491e805b01ee084c23f86c881ef1324a348f5480b7084c32d850d247a11fc06084550102016c07c80f70206044c88d40f980b6084c32d850d247a11fc060808101f2259c22a811281f3084c32d850d247a11fc0608455010203ec0898fd480b7084c32d850d247a11fc06084550102) (ReplayFast.packedGroup 6 0x136c06f82bb11161044700841f010a4bec58482cf0756068402e8349011102be0d28c4d1226344456d921f0b4a1f6c46187bf17c6231c97d8d24814f027c0d2802f01d613a400184db011e029c62689131a222b6c05a85a511862f8c97d8d25118e1f343e9931d0f7a215492581070ade129c20c813c814f35ac63b80df0576222c58340a18b5a0b0a04fc1c5005f01cc10e84db03ce483c00481b3005e4ccc10f402f8366000c00a84db018615ec3c98233065a0aac35782b907be00bc05d81e68113000c89e823080f3022404881bb00f1026e36386c90d1e0ccc023407980f2082404540278816045a00bc43b01950036045801701861d8c05680a3001a054200bc091015a00340148027002e08e4022c2370f0e0942013c2af04c20ac200bc0a303ce0d3402784ad09de4e1c3e8885b0246168441b851503a210640018f14801b011400a8003001a1d8c01382d3015a002400b80050e0e431404f4015808a00343b180a1002a0b4c03ec073015a0014413404580fa009c143401580e6009c05680a1001a1d8c03e81a7002a043c33281e7008a0fac0e7825305b901165c7825305110056332800d0ec601f40d38027002a0c040228274802b0284006876300fa069c01382d30172112c01881db0162072437181452532465400a922d02da026a050c00d0ec601f40d3802703a22e3c160810f00e619940f382dd015a3bbc12c87db039e1efc16c8ee70012081a006c00d018602849a3832f0215028606180a7001a078c13d400d8186199405780c3017e0fc4294807d004e237408e800d0d6203ac1f780d501ee1a342f786bb0c3a1dfc2bf81d311e2028404b80f481ef1b24a0b82d302150356225817e815f030c0418079017e55ac142810a814f030c03e83fb02160114027407d80fa1e4c061407d815a1d8c03e808f0ba2509c1698707000a009c04fc0eb00e60fbc87b407d8f26023c10e807d03cd02260dd81b70215009e05681bb0146009c0f3810b011e030c03ec08905ee0b0446680ae804f06ec05685d507ee1d74051810b01861d8c0488e0f0c3e0354a05807d0bf6009c1a48901013e0a7c866823f0459009e0dd80ad0146042c06181e7004e0b64180884304a1009e0dd80ad009e01cc051810b0186024430f8e0f014e1d8c06e81e706b60ffc41787bf031e3b9c6e884290156009c09581d1040d009e0c480f7003e187c0484023804e008a0dbc1b7014506d692f8feb039649920ccc1b50601033e10880cf033206e49664211a5ae4bf40ca92e680db4d7403641a19f9a43b40d090ee841b4a64941819324e9082e32682808137026c93d41fb8a824772099c1331a2107de4d88519030717e40c1801b271107be2728d9483db080488280f1210907ae0f581ed0372072c80b41eda01a062c97341eba0364bf40df92ea83cb070480b900303fa406a0e0c1c125ae062c96d41c18402016497e419b83da075c96b4199819e4b6a0c1c5fb085e125a0b1c3a9074e2a820a9c36102f504664388162822702b42d481590bce16ac1ab8405019602b40ac8246821721b404840b785a602dc0688042819f07f40c992ea817702cc208409f83060f3408c409b9fe60684936406f844a088c0ca81fd24f5010e0e081e707f60ddc8358009015a005c04d90750376374403780430fa60b1c37e87bd070e20fc83781cb035a043204dc0c306420c643a288d4802f00a400180172ae24d3436386710e0a08d2041c00309d901be1f7872a80870fa41f383ef01d601cc815401780060ddcab886c90ce209dc9c986a0800713ac056800300520242001c0bb0006139c275809f05de034403781ef038e53e436e807901160de43c380430592005c085808320d5010e1bc8043283a026c14840438086066205dc4eb0121027e03780a280f300a4025406f800613ac0568091012e0b4c1b982311cc64d34ab8848b287603b4a33400389d6002416784e7059a13ac00180c30ec601bc0678079022622b40fb85b704760fcc3108e15296a24bc30887e280f3025c06791f1298213ac167806f0006030c3b1807909d60b3c05d800300fa066c1174079915a5324167807917ea00ac2c1809f04e608543a940cf812e13ac00180c30ec60b3c05680cf01760794457822f228a01f445691f50ea600e445c88b10e29033e03784eb0006030c3b182cf09ce0b340898161115a0de48fa88af042101be00182cf09d6139c1c183c700de025c0a9801f09d6030c3b181c70f32079411780910c3e033a0f2c37902de251c4564153878e0e1c0618763059e09ac13887af045608c43618655271e0de43e188ac80df13ac00180c30ec60b3c05d806f0d86035413688ad012e0de4118406f81ae000c7d5809709d607bc16783c70006030c27384db045e0de40f588f50651000e16784e709d601bc1e380030176082c0a9801f03ca08a444795050455054e27584e700de0f2400180bb04160f041c281fb29aa22b41b18e611152434ca7c870b012e054c290848a80df0b3c27384eb03ee000c037820b045207eca6a820d015a00a44bb8266841b07dc10582cf09ce000c037822903f613ac1068363115908a62fc85fb03ca0cec35b420d83ee082c35c84e7059e13ac0fd8415059a22b43a985ff0cee0cdc78c420b859e13ac105406f89ce07dc00182cf09d601bc105c6c301aa1a2434886950b8a)))) (q (q (ReplayFast.packedGroup 6 0x7f4963401782464c8400b412383d208b2000c2cf0001044e05d8fdd11d503be3c38164801b003404b80ee81ff13cc09440ef801a02460b680bb10120242061c0c301210006117800104610036065800d0176013404880d302664c240bd815901ab039401dc22d04620b248a2400d82f204f490380bb01960394317844902be003421585ed17e2049a006c36d02f2032c317813d06f205bc903811302ea028410e80bb06c2003430882cf09f2154c0918f5501de10ea006c0cb0c5e044c0688f2913c6035421d95030076003448f814b01fd00ee0898f290e7e00ea09ec179009a032c05d80d32a3d04e605d952481ff40e488f80ff1fad04ce02990e4825b02ec28b406b80d64b3c96481ad25a901ae03592df032a4bd2035c18d03ba4b92004c06b001102c60588008814f029c004404b80960022095d57f0011016e02d800880430084004407780ee0022094d0c90011048e0d18008804b009400440e981d2002208fc2270011047642780088233056c0044117884a002201dc03b0011044e0bb8008821b197c004410b8fd20022083c4c700110416431800881ef48e400440f5a26a0022071c8250011038625a800881bf1fd400440dd82d6002206dc821001101060208008806700cc00440d5aae60022069ce370011031697d80088187447400440bb8b96002205bc5a9001102ce2e68008815b173c00440a3838a0022050c1bd0011026e2748008812317a4004408b8bce0022043c5e50011020e2d6800880f316ac004407380e649b41008ff280e7062c0fe8fec809b034c00440358bf24f62018c2b51bad00be24580e2801b0fd417e40098122003403c8009009a00bc0c48073016e00c40068377001202b4169803523ea026a03cc1bb0019013610f8009801200360068090808b062c93e400d8146071c00694f90df6028c06e86dd009a19ec03c80c303ce169c3b388c90f560de49c9861f01c201e4061819901160764022404d801a53e437d80a301ba079c1bc875323ea4e4c0148607009a071c03c861f018650fc09c841d059e082406185a704a20c040d78381041d013600680a3038e0de48fa86070c3e01e41bc91f50ea653e402682cf124a1b0c04185d32775013637d83790f660a44731943b0442013406589dd010501ae27d8020806f4a8c94e929924ea04a48a54027a55a4b0c95f82b7229d006600c929d22961fe49334005804e02842798005006e0464126806b27dd00de00280a1049a05642e588bd2afe108c25d923d1fba021c1cb812d247a08b2013c159049a028400280bb004e05e446b85550e7600842c38173016607142e582b31c6e096c01b814b02b205e446b85550e76001405082b3049a084c060820d0d7a1afc10d8221072a18e443440c187fa348a05dc21d00f2071c035c03501b5009e03580050bce087405d8361004d02fe02b9018804f172c0ac817b017e008407185870b12009a05fd23d12ca4e2205dc06b0b960d5c1b393891c6e54e4071406b838a172c0de821d0f260284126815900d605d4994811f0f5a03ac71b95390f5e247c07980fb11cd01f684e819d1f8d01ae0ac815280af052c7ed9005056e4072002c159000a172c0e180d30076015c2f4873b1fba16ac089938900224ca40ad80ca800b001403c838c800b1e4c05082b3049a05641f2835d038a002400284f305a601cc203866713e648f488a873b0aea1604291852706f626c40b985ed0d9601ac14580c0800b01f41ae83e5015a0cbc1698073000a199c7fb928f247a06c4941407d86ba235c056832f05a601cc002807d250606ac94740b9818a4262050c24d012209340ac85cb017202ec91d925b0e661cec91e93890022021c0bd813b0fe60284a85822c810f13cc2e58159247616a41ab824f02ea021c03b40bb86c202e40ac817b03864b8c071923d068a1cec9c49329061608b205cc0bf02b205e446b85550e761cccabf8793049a02e42f780a102920e1405d40bf82b205e446b85550e761cccabf81730f2609349b287070bf618b416d8aa50177393c35b81710d8502e61e280a081670d5c0b9877706260e0c10b825681630b24274867104ed02be91e84a8814f00540de893e813f0314847405d81a2020c021801500ba00cc04f8adb16161e1c5848029160d027e00a8043013e2f8c60a8787182200a4609409f89b6005402180850266169404180031b521f343e9931d0f7a043415a82bd079651046938cd111be3bbc0a1804f0126172c92d8d1d086a02f4044c0c5210d017620f8bff01662bca025d2fb00521912021c1c5006b005401a821d034a01cc26d80830012087c02e87a707de035c1f1956b00960b4c00181e71ba21f343e987bf01224c743de837700860b1c46f810d2abe0e1c0d48085132a04140e4832303690176059802f843a079a00ac02f0fea02b402e80c30ec6000c00a80830b5e1ac41fa81a509b608740f381c70596002435284210afe02241c39491292e093a044c7f500e6030c0ff93df01ae1034999820280bb00bc3fa8083043a07c4085402f805e070c04f80a7009e171c017800310c6069407584e909b602bc1ea80b115e631a41d480df057601742088e01069202cc0428bff059e02240d040b189b600bc274809f014e013c057800310c6069407580b1155e44243e6931d1dde310433f8c7681630f542e384e90006) (q (ReplayFast.packedGroup 6 0x1d404d8027003a087406486c2803b007415a8009004e01f401380f30cf600bc91e8075043a028436187650066065c003401d8cf60ad40138009005e48f403a809b00e6015429780ab00fe087436188bf003a0044322803101fa3b44028805680ff0ad4013802f00f3502436140758012032a039c0b709e6148c07f8055004e001405d807500e600243ad866d006a16440b3823d288d01d607f812b02d200ba039c0ff0276015405b84f30a460b9c0138005017643449c480350196006c0ab807f013600b48c180718f2a150202ac11f004e0154004816f00c71d4c076802f227a08b411882c911710156004802706f205ec02a82b5299253e491e92e3005d01561bc817b004e0014a7c92e300d600bc16787b30075011e0ce81ed21310036013800d2a3e1afc0354027804e0de402380538146348a023c0a1172a009c0018349001a087405d80d3008e0ad4085404787aa2c1c1d483ff060e35aa013c00900060394065802702f60564029804700aa00ea029c00301ca032c31b803a808f02ec00180c2804f02ec06980090006032c0268053240e10ec2fd80630f26011c01386b7052e000c00686c8804f000c01340478f26003410e80470f41018e00480030196013498480d480b306447e0404581422e52010c0a3009205e4010922d0ea900860bc804500b210bc06980ad005201e407b80b101d600840bf405980ea00249c54045809207e421b86f7024100d601a80451f1201647a64045831608047a340359bea37bc0fe8de2801f07ac007841903c9003e03880351f2e0114044923d24b201e400792fd03ae4be4258807300c6027c3cb80810a6a474a04fc64d001e14bc05d85910a86474c193830f0fee1f2443c93c50dca45849719304811301c404d8089008901c601a8f97001e01c496d408983364b4a038c8b5017601c408c801300224e2429585f90866145c08b4045a03600d60078035200637ec80b81812026011480f92e31fb2024403c84b100e648f40318fe9011214bc05d85910a8622747f040918c66051c21b8013002222d4295812c808b405c0c090131bf6003c02280630a8e01cc047c65723ba01c49c48011023101ce03c84b103f5011680b8181202637ec00786cd00e601e4258923d1fd2022429780bb0b22150c0228fe0811302043cb85351fc101ce6fd800f227a3f94437850103be3f6445a80bb00e100d601a81c080e307dc28d4035830a062c97b8035116a19f4260912301e2426a01ac18b030a4bdc7c7800f017600d405b84f30b2212c40c189a8806b21bc91e9257022a426c05d852f1f1e003c03c84b10b2215042a18063239e0c9c18787f70f924f14078915f2246014c01a831680db03ec691406980d24252022c6cd041500f601e806d037e0112036cfef03723fd201ed2931fe6072c93d4037806e00f2035c07324de4a4c02c8ff480d342340d6909880cf10cc0fc84350bf201c4072405f81424382005c00b00d50176051804e806f00dc95e8193255500de21e8195006d00f601e92b280a308749508140808f0fb40ea8257028100f695281fd2561009e00686c08043001c4b087871225002e00581810245002e00581ab018e4b2a005c12725a1002608f8097000a0234049816d02f205cc10e80a10146046404880270eaa1d4c394800900563f740058245004201bc35f86bd00a100863aa87530e52091401480bb007a011c010837501a202e40c9809e808f0ad404780ab12be05940848787083e0af4604403d856a1d543a98729048a00f4055895f008e042201ec0bb00420dd4068808880430144490803280171d4c7ee80210b12161c014818701321ca438787550dba02ec02f808f01fe14bc01c82ed0c2e17ec31a80cf001607cc10d895500de1b0c13f82410546141c08d80a9049202ac02e803d008e0afa01ec80d101e4e6c44b806d00ce00f48aa806922a101b68ff91f900d31904330405d80d2017415f880d2736212412181fd032a480a02ec06d07ae0172036ccb5017a32a2034caf3017a2c0202ec05d017a0404671405d99da0b5c1a5832b102e1efc40989ab00da0bea023c3fd255600de95481b9254900260b68008801700dc023819303fa4acc8de915b2482481408880690015011e02392bd239a4574972831d24a9011e3118195256246ec0ae923e806f011c30c803724664aa40ae91b0808f4aac8aa91b323fe48d4965831f0fcd00de0dc8619254a46b40ae922e804f01740488173012e024c08c800502da05e410e80a1004e031406880bb009600cc09b80850592509c0238205015d009e02e809102e6025c049811901fe05e4051852f0e0e035c0a5802702261afc7ee80c1006d044e35f80c100dd035e0b980970126046407f805d0e0e0244002816d02f2087405080a30a5e035c2aa802109f202140a586bd267e009c037801507fa2dc206bc091012e024c0b98119043a02840fa80858d860b3c16480d10c8a04da004c4fb0226002202ec09102e6025c0498179043a028402e8119124203443228033052604da02ecd6b011a024c0bc81730122025c08c80ff000a05b410e80a101461afc09980d10c8a04dc02e8b8f166e2dc405e82bd20d9017632284db010a005402e80d7089e368a09bc0eb123e03ca099c69104c607841e0813725420c3416f89548123025c048412783264b82091c06b0372) (ReplayFast.packedGroup 5 0x362003c009000a4a34087809b07fa01bc16782c901a203ac06c814d014e03bc0034009800a0024006802102f2002c1a38752801b002400280e523ba281a004c005001200340bc816f001e032c9c5844b235222d400886c101b64e8c070946905cd003e006817901c90036051800d001e0014228938b08964a343cb80110bf20004116817b27b204ec731400f8012004c00680e50092003c002810f0012007421b401381b60374036400f801201a40cf81ab0302423a006c00501f2002a004c009001e002c05090e110b200340bf80a111e6247a007c00901c9003600480e50042002a004c005021e2314002810f00121ebc9c540098d2e00148d486c0800b02ec069821d00aa003c00286450011001605b804d09e60034013913d00aa001405d81550026047408b81670bf2154491d802d2712023c3d783890c1d004e05d84f3016e0554026913d25c618cc03b87fb0026183c1c4838b06de0244098839901d1002600780a3009a136c050805501a200cc01880350ad6002406f8015123e2ebc5938a9311ea2e22004c00d004e4b8c2798055000a02ec0048051005a05bc0974009804e0034004913d000a02ec01d4035801a009c971800909e644f402a80050176019401a8051007748ec13e816f007501469718077002602dca4c86030cae125c28b8e051c6606e471f4035801a015433691810e3100c600484f3001a009c89e8005017604740b3817500761542007c00d004e44f402a81f9028e146c9f1951f01ea003c0188645006a014418a814a80a300c49cf803300cd00d67e3909d03164282018d51f27c644f40a783b9273e1af4033400f801a009c21993e300aa003c00ec01f0c89003e013800d086617e421a80112712009c002800d086601544b481472a3e03d42fc93e303f202ec254816f2a72052c8528fc7213a0184849400d80aa009c03980750136003c04180c5043a02840688009005e48f400682b5009604dc01982ad062e01ec07380a5107e0e0c3b784d1289900360138009001a01d200dc6bd0109003e0078009005d003e00d82b500e6015400787072a2e009c91e90d109a1006e02a8073001e545c03a809b004e0024045802f006a01ac9c486bd0036055c00e875d02721c640388702803b01cc02a800f0e0e009ca8b8009005e4e240ab8005017639942a984f90e0618d41b6803a801f00240138075001e00360358055043a1af404d8073001a028404d8084801f009c004802f247a01d404d82b5003a003c10e803104de0342018c009005e009c91e82b500e60154297822f06da05d40a5807d01fa02fa00ec2b5004e0024017867b00f219ec15a8009005e))) (q (ReplayFast.packedGroup 4 0x1b2005c00500b9002600380032441001e0028009021e026c003800b251a22d49c591dd020a1e5c33e87af001a028c00780470c8a03f4167806a801f0164691804b020602d40668b20801b002404d8005001622d4946804f05a60274035400b800a01740058007000a0024087809b014200340518179006e348c1fe806f0d7e006a006c00d0016001c00280090136012489e84370c6610c40b6817302f212cc02d8313024a0bd465d400d8142001c00480df002a00340518b7105762d22006c0a1001a001c06f80eb123e0532006c009002a02cc050800b000e026c0028049227a10dc319816d02e605e400686bd04aa041a006c31300461dcc1418f670632006417c8b5880170284002800b009e0b4c04e803c8017002404d802f227a001c002810f1ad62e5458380430b4a02d469195450f9a4c7490f81ef007e31da003c0050012026c00383790ea61d548ee802f25c6018c0bd400782f2002404d8755000e012497840078012001494680370052069c087809b010e028c050817301260234003800b00de003406c80d100be05344898005284e02540b09396801b00a404d80ab026a1d5c0848249003e257c01c812909ee21340158099015203ac13f9427057e54cc40588110e360d4c1a8893304be05f43bd866f0399002e16780d10212) (q (ReplayFast.packedGroup 3 0x1d4c0768ed902f61ecc09f400b8142001c001800d0082004c5cb8013000e000c006804101ba08740058b210022360a005c00b0b8e004c003800d0006010406f80dd0146315c007924a8027014c10e8b07001601142e38007001a02cc07180df01ba00446b98c6d0912492c60387db0f7e4e1c2968cb08023003406f800b016a26ac3e6931d243e31da007c7db0f7e028c69280a3043a031445d400d80a6001c001800d021a031404b800901960094007822d1cc64fd42b58016801f001c001800d021a002401280970196002c10e80c502c602841a4836104320f5ca4082b505920ffc48f882d263a3c245ca400d8146) (ReplayFast.packedGroup 0 0x70016000c0028097001253e41bc80cb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36474 : (runProg 6 (evenMask 217) (s36474,get4 s36474 0) p36474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h39 h60 h64 h72 h76 h80 h84 h103 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z6842 u116 116),(R u1 Z3 1)⟩,⟨(R u84 Z967 84),(R (R Z4558 u39 39) u103 103),Z7531,(R u84 Z967 84)⟩,⟨(R u80 Z1638 80),Z5474,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),Z6018,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3759,Z6992,(R u65 Z130 65)⟩,⟨Z1149,(R Z4726 u60 60),Z7656,Z1149⟩,⟨Z1848,Z5570,Z1848,Z1848⟩,⟨Z2754,Z6150,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z369 8),(R Z4180 u60 60),(R Z7121 u108 108),(R u8 Z369 8)⟩,⟨Z1342,(R (R Z5165 u39 39) u103 103),(R Z7825 u108 108),Z1342⟩,⟨Z2136,Z5700,Z2136,Z2136⟩,⟨Z2991,Z6440,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4402,Z7324,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),Z5276,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z5810,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3261 u128 128),Z6610,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3587,Z6876,(R u65 Z27 65)⟩,⟨(R u84 Z1027 84),Z4600,Z7569,(R u84 Z1027 84)⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z6053,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R Z7024 u116 116),(R u65 Z226 65)⟩,⟨Z1191,(R (R Z5094 u39 39) u103 103),Z7683,Z1191⟩,⟨Z1940,Z5603,Z1940,Z1940⟩,⟨Z2785,(R Z6208 u108 108),Z2785,Z2785⟩⟩,⟨⟨Z465,Z4226,(R (R Z7152 u108 108) u116 116),Z465⟩,⟨Z1369,(R Z5190 u60 60),Z1369,Z1369⟩,⟨Z2182,(R (R Z5727 u39 39) u103 103),Z2182,Z2182⟩,⟨Z3029,Z6478,Z3029,Z3029⟩⟩,⟨⟨Z715,Z4450,Z7343,Z715⟩,⟨(R u93 Z1499 93),Z5297,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R (R (R Z5835 u39 39) u60 60) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3326,Z6674,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,Z6908,(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R (R Z4632 u39 39) u103 103),(R Z7599 u116 116),(R u93 Z1082 93)⟩,⟨(R Z1787 u39 39),(R (R Z5524 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6080 u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z3874,(R Z7062 u116 116),Z283⟩,⟨(R u84 Z1228 84),Z5121,(R Z7716 u108 108),(R u84 Z1228 84)⟩,⟨Z1963,Z5633,Z1963,Z1963⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),(R Z6268 u108 108),(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨Z510,Z4326,Z7230,Z510⟩,⟨Z1408,Z5225,Z1408,Z1408⟩,⟨Z2229,(R (R Z5753 u39 39) u103 103),Z2229,Z2229⟩,⟨Z3048,Z6536,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4503 u60 60),Z7366,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1531 93),Z5430,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),Z5868,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3413,(R Z6724 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,Z6961,(R u1 Z92 1)⟩,⟨Z1127,Z4667,Z7635,Z1127⟩,⟨Z1824,Z5546,Z1824,Z1824⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6121,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z340,Z4138,(R Z7100 u108 108),Z340⟩,⟨(R u93 Z1292 93),(R Z5145 u60 60),(R Z7770 u116 116),(R u93 Z1292 93)⟩,⟨(R u8 Z2045 8),Z5671,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2964,Z6402,Z2964,Z2964⟩⟩,⟨⟨Z555,Z4363,(R Z7278 u116 116),Z555⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5253,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2253,Z5781,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6574 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z920 84),Z4528,Z7501,(R u84 Z920 84)⟩,⟨(R u29 Z1568 29),Z5455,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2452 64),Z5988,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3465,Z6774,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R Z6849 u108 108),(R u1 Z9 1)⟩,⟨(R u84 Z971 84),Z4565,Z7537,(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5479,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6030,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z154 8),Z3764,Z6996,(R u8 Z154 8)⟩,⟨Z1161,Z5062,(R Z7661 u116 116),Z1161⟩,⟨(R Z1866 u108 108),Z5576,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2764 120),Z6164,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4187,Z7133,(R (R u8 Z377 8) u16 16)⟩,⟨Z1351,(R (R Z5170 u39 39) u103 103),Z7844,Z1351⟩,⟨Z2151,(R (R Z5709 u39 39) u103 103),Z2151,Z2151⟩,⟨Z2996,Z6454,Z2996,Z2996⟩⟩,⟨⟨Z671,Z4415,Z7328,Z671⟩,⟨(R u93 Z1487 93),(R Z5282 u60 60),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3274 64),(R (R Z6630 u108 108) u116 116),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,Z6888,(R u65 Z31 65)⟩,⟨(R (R u84 Z1037 84) u116 116),(R Z4610 u60 60),Z7574,(R (R u84 Z1037 84) u116 116)⟩,⟨Z1750,Z5501,Z1750,Z1750⟩,⟨(R u49 Z2531 49),Z6058,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3823,Z7040,Z244⟩,⟨Z1195,Z5100,(R Z7690 u108 108),Z1195⟩,⟨Z1947,(R (R Z5617 u39 39) u103 103),Z1947,Z1947⟩,⟨(R u120 Z2815 120),Z6216,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4235,Z7174,(R Z483 u12 12)⟩,⟨Z1381,Z5209,Z1381,Z1381⟩,⟨(R Z2186 u108 108),Z5733,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3033,Z6486,Z3033,Z3033⟩⟩,⟨⟨(R Z747 u16 16),Z4467,(R Z7347 u116 116),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5304 u60 60),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z5841,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,Z6682,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z6918,(R u65 Z65 65)⟩,⟨Z1095,(R (R Z4643 u39 39) u103 103),(R Z7605 u108 108),Z1095⟩,⟨Z1800,Z5531,Z1800,Z1800⟩,⟨(R u49 Z2588 49),Z6091,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z293,Z3879,Z7082,Z293⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5129,(R Z7734 u108 108),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z1967,(R Z5640 u60 60),Z1967,Z1967⟩,⟨(R (R u120 (R Z2892 u116 116) 120) u128 128),Z6280,(R (R u120 (R Z2892 u116 116) 120) u128 128),(R (R u120 (R Z2892 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z534 u12 12),Z4332,Z7234,(R Z534 u12 12)⟩,⟨Z1413,(R Z5232 u60 60),Z1413,Z1413⟩,⟨Z2233,(R (R (R Z5765 u39 39) u60 60) u103 103),Z2233,Z2233⟩,⟨Z3082,(R Z6543 u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4511,Z7373,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z5437,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),Z5958,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3427,Z6729,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3725,Z6966,(R u1 Z102 1)⟩,⟨Z1137,(R Z4684 u60 60),Z7643,Z1137⟩,⟨Z1828,(R (R Z5551 u39 39) u103 103),Z1828,Z1828⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6126,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4147,Z7105,(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,(R (R Z5149 u39 39) u103 103),(R Z7779 u108 108),Z1307⟩,⟨(R u120 Z2070 120),Z5678,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2975,Z6412,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z593 76),Z4375,Z7309,(R u76 Z593 76)⟩,⟨(R u76 Z1451 76),Z5259,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2298 45),(R (R Z5790 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3202,(R Z6580 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u84 Z924 84),Z4534,(R Z7505 u108 108),(R u84 Z924 84)⟩,⟨(R u93 Z1582 93),Z5459,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5996,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3491,Z6813,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,(R Z6857 u116 116),(R u65 Z19 65)⟩,⟨Z988,(R Z4578 u60 60),Z7542,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5485 u39 39) u60 60) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6035,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3774,Z7004,(R u84 Z177 84)⟩,⟨Z1172,Z5068,Z7665,Z1172⟩,⟨(R u109 Z1905 109),(R Z5584 u60 60),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2773 120),Z6188,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4207,(R Z7139 u116 116),(R u1 Z408 1)⟩,⟨Z1356,Z5176,Z1356,Z1356⟩,⟨Z2158,(R (R Z5717 u39 39) u103 103),Z2158,Z2158⟩,⟨Z3012,Z6462,Z3012,Z3012⟩⟩,⟨⟨(R Z695 u16 16),Z4423,Z7334,(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,(R Z6640 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z6893,(R u1 Z37 1)⟩,⟨(R (R u84 Z1041 84) u116 116),Z4618,Z7589,(R (R u84 Z1041 84) u116 116)⟩,⟨Z1756,Z5508,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6064,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3848,Z7045,(R u8 Z258 8)⟩,⟨Z1199,Z5109,(R Z7698 u108 108),Z1199⟩,⟨Z1951,(R Z5622 u60 60),Z1951,Z1951⟩,⟨(R u120 Z2822 120),Z6244,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z491,Z4250,(R Z7182 u116 116),Z491⟩,⟨Z1388,(R (R Z5214 u39 39) u103 103),Z1388,Z1388⟩,⟨Z2197,Z5738,Z2197,Z2197⟩,⟨Z3038,(R Z6508 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z759 80),Z4476,(R Z7355 u108 108),(R u80 Z759 80)⟩,⟨(R u29 Z1507 29),(R Z5311 u60 60),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),(R Z5850 u60 60),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3355,Z6704,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,Z6946,(R u65 Z69 65)⟩,⟨Z1107,Z4652,Z7609,Z1107⟩,⟨Z1815,Z5536,Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z6104,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3885,Z7087,(R Z297 u72 72)⟩,⟨(R u120 Z1242 120),(R Z5135 u60 60),(R Z7742 u116 116),(R u120 Z1242 120)⟩,⟨Z1972,(R (R Z5655 u39 39) u103 103),Z1972,Z1972⟩,⟨(R u113 Z2927 113),Z6358,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4338 u39 39) u103 103),Z7248,(R u76 Z542 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5238,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R Z2237 u108 108),Z5769,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3102 u108 108) u116 116),Z6550,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4519,(R Z7380 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5445,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z5966,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,Z6740,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3732,Z6974,(R u65 Z116 65)⟩,⟨Z1141,Z4691,Z7647,Z1141⟩,⟨Z1832,Z5558,Z1832,Z1832⟩,⟨(R u113 Z2708 113),Z6134,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4155,Z7110,(R u8 Z354 8)⟩,⟨Z1316,Z5156,Z7789,Z1316⟩,⟨(R u45 Z2090 45),(R (R (R Z5684 u39 39) u60 60) u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2983,Z6420,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z599 76),Z4384,(R Z7313 u108 108),(R u76 Z599 76)⟩,⟨(R u76 Z1455 76),(R Z5265 u60 60),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2304 45),Z5797,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3208 u128 128),Z6588,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z934,(R Z4543 u60 60),Z7510,Z934⟩,⟨(R u93 Z1592 93),Z5464,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2493 49),(R Z6003 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3498,Z6821,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z6866 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z1020 84),Z4594,(R Z7547 u108 108),(R u84 Z1020 84)⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6040,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3797,(R (R Z7016 u108 108) u116 116),Z194⟩,⟨Z1182,Z5090,(R Z7670 u108 108),Z1182⟩,⟨Z1924,Z5589,Z1924,Z1924⟩,⟨Z2777,Z6198,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z4216,(R Z7145 u108 108),(R u65 Z446 65)⟩,⟨Z1360,Z5182,Z1360,Z1360⟩,⟨Z2171,Z5723,Z2171,Z2171⟩,⟨(R Z3023 u60 60),(R Z6470 u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4438 u39 39) u103 103),Z7338,(R u80 Z711 80)⟩,⟨(R u93 Z1495 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R (R Z5827 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3322,(R Z6658 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z6898,(R u1 Z41 1)⟩,⟨Z1065,(R (R Z4626 u39 39) u103 103),Z7593,Z1065⟩,⟨Z1762,(R (R Z5513 u39 39) u103 103),Z1762,Z1762⟩,⟨(R Z2574 u116 116),(R Z6074 u108 108),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z267,Z3857,Z7058,Z267⟩,⟨(R u8 Z1204 8),Z5114,(R Z7705 u108 108),(R u8 Z1204 8)⟩,⟨Z1957,(R (R Z5627 u39 39) u103 103),Z1957,Z1957⟩,⟨(R u120 Z2869 120),Z6256,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4318,Z7215,(R u76 Z500 76)⟩,⟨Z1402,Z5220,Z1402,Z1402⟩,⟨Z2210,(R Z5744 u60 60),Z2210,Z2210⟩,⟨Z3044,Z6520,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z807 80),Z4486,Z7362,(R u80 Z807 80)⟩,⟨(R u93 Z1527 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),Z5856,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3392,Z6719,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R Z6952 u108 108),Z88⟩,⟨Z1114,(R Z4662 u60 60),(R Z7618 u116 116),Z1114⟩,⟨Z1820,Z5541,Z1820,Z1820⟩,⟨(R u113 Z2616 113),Z6114,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4130,Z7095,(R u8 Z302 8)⟩,⟨(R u29 Z1266 29),Z5139,(R Z7750 u108 108),(R u29 Z1266 29)⟩,⟨Z1976,Z5662,Z1976,Z1976⟩,⟨(R u113 Z2939 113),Z6370,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z548 76),Z4346,(R Z7258 u108 108),(R u76 Z548 76)⟩,⟨Z1443,(R Z5244 u60 60),Z1443,Z1443⟩,⟨Z2241,(R Z5776 u60 60),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6560,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z900,(R (R Z4524 u39 39) u103 103),Z7489,Z900⟩,⟨(R u29 Z1564 29),(R Z5451 u60 60),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z5980,Z2435,Z2435⟩,⟨Z3460,Z6759,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,Z6980,(R u65 Z126 65)⟩,⟨Z1145,Z4703,Z7652,Z1145⟩,⟨Z1836,(R (R Z5564 u39 39) u103 103),Z1836,Z1836⟩,⟨Z2731,(R Z6143 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z360 8),Z4168,Z7116,(R u8 Z360 8)⟩,⟨Z1327,Z5160,(R Z7803 u116 116),Z1327⟩,⟨(R u109 Z2121 109),Z5692,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2987,Z6430,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4391 u39 39) u103 103),Z7318,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5270,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2315 109),Z5802,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,(R Z6603 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R Z957 u20 20),Z4550,Z7522,(R Z957 u20 20)⟩,⟨Z1604,(R Z5470 u60 60),Z1604,Z1604⟩,⟨(R u113 Z2506 113),Z6010,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,Z6831,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,Z6843,(R u1 Z5 1)⟩,⟨(R u84 Z968 84),(R (R Z4559 u39 39) u103 103),(R Z7532 u108 108),(R u84 Z968 84)⟩,⟨(R u80 Z1640 80),Z5475,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2511 113),Z6020,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z139,Z3761,Z6993,Z139⟩,⟨Z1154,Z4730,Z7657,Z1154⟩,⟨Z1851,Z5571,Z1851,Z1851⟩,⟨(R Z2757 u56 56),Z6154,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u8 Z372 8),Z4182,Z7128,(R u8 Z372 8)⟩,⟨Z1347,(R (R Z5166 u39 39) u103 103),(R Z7830 u108 108),Z1347⟩,⟨Z2138,Z5701,Z2138,Z2138⟩,⟨Z2993,Z6444,Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4410 u60 60),(R Z7325 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R Z5814 u60 60),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,Z6614,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,Z6884,(R u65 Z28 65)⟩,⟨(R u84 Z1029 84),Z4602,Z7570,(R u84 Z1029 84)⟩,⟨Z1736,(R Z5496 u60 60),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z6054,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,Z7029,(R u65 Z227 65)⟩,⟨Z1192,Z5096,Z7685,Z1192⟩,⟨Z1943,(R (R Z5609 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2787,(R Z6210 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z478,Z4227,(R Z7153 u108 108),Z478⟩,⟨Z1370,(R Z5191 u60 60),Z1370,Z1370⟩,⟨(R Z2183 u108 108),(R (R (R Z5729 u39 39) u60 60) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3030,Z6480,Z3030,Z3030⟩⟩,⟨⟨Z722,(R Z4458 u60 60),Z7344,Z722⟩,⟨Z1500,Z5298,Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R (R (R Z5836 u39 39) u60 60) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,Z6678,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R Z6911 u116 116),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4638 u39 39) u60 60) u103 103),Z7600,(R u93 Z1083 93)⟩,⟨(R Z1788 u39 39),Z5526,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),Z6082,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z290,Z3875,Z7063,Z290⟩,⟨Z1229,Z5122,(R Z7720 u116 116),Z1229⟩,⟨Z1964,(R Z5635 u60 60),Z1964,Z1964⟩,⟨(R (R u120 (R Z2888 u116 116) 120) u128 128),(R Z6272 u116 116),(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩⟩,⟨⟨Z512,Z4327,(R Z7231 u108 108),Z512⟩,⟨Z1409,(R (R Z5227 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2230,Z5754,Z2230,Z2230⟩,⟨Z3049,Z6538,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4506,Z7367,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1532 93),Z5431,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),(R Z5872 u60 60),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3417,(R Z6725 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,Z6962,(R u1 Z99 1)⟩,⟨Z1128,Z4671,(R Z7636 u108 108),Z1128⟩,⟨Z1825,(R Z5548 u60 60),Z1825,Z1825⟩,⟨(R (R Z2651 u20 20) u56 56),Z6122,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z343,Z4142,(R Z7101 u116 116),Z343⟩,⟨(R u93 Z1293 93),Z5146,Z7772,(R u93 Z1293 93)⟩,⟨(R u8 Z2048 8),(R (R Z5672 u39 39) u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2965,Z6404,Z2965,Z2965⟩⟩,⟨⟨Z557,Z4366,Z7285,Z557⟩,⟨(R u84 Z1448 84),Z5256,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5782,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3158,(R Z6575 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z921 84),Z4530,Z7502,(R u84 Z921 84)⟩,⟨(R u29 Z1569 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2457 u16 16),Z5990,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3467,Z6798,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3545,(R Z6850 u116 116),(R u1 Z10 1)⟩,⟨(R u84 Z972 84),Z4566,(R Z7539 u108 108),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5480,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6031,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3765,Z7001,(R (R Z165 u12 12) u20 20)⟩,⟨Z1167,Z5064,Z7662,Z1167⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5578 u60 60),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2770,Z6170,Z2770,Z2770⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4199,Z7135,(R (R u8 Z378 8) u16 16)⟩,⟨Z1353,(R (R Z5171 u39 39) u103 103),Z7846,Z1353⟩,⟨Z2152,Z5710,Z2152,Z2152⟩,⟨Z2997,Z6456,Z2997,Z2997⟩⟩,⟨⟨(R Z692 u16 16),Z4416,Z7329,(R Z692 u16 16)⟩,⟨(R u93 Z1488 93),Z5283,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3280 64),(R (R Z6632 u108 108) u116 116),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z6889,(R u65 Z34 65)⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z4611 u60 60),Z7576,(R (R u84 Z1038 84) u116 116)⟩,⟨Z1751,Z5502,Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z6060,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3825,Z7041,Z247⟩,⟨Z1196,Z5101,(R Z7691 u116 116),Z1196⟩,⟨Z1948,Z5618,Z1948,Z1948⟩,⟨(R u120 Z2817 120),Z6220,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4242 u60 60),Z7175,(R u76 Z486 76)⟩,⟨Z1382,Z5211,Z1382,Z1382⟩,⟨Z2187,(R Z5735 u60 60),Z2187,Z2187⟩,⟨Z3034,Z6488,Z3034,Z3034⟩⟩,⟨⟨(R Z748 u16 16),Z4470,Z7351,(R Z748 u16 16)⟩,⟨(R u29 Z1504 29),Z5305,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),(R Z5844 u60 60),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,Z6683,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,Z6919,(R u65 Z66 65)⟩,⟨Z1099,(R (R Z4646 u39 39) u103 103),(R Z7606 u116 116),Z1099⟩,⟨(R Z1812 u103 103),Z5532,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z6092,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3880,Z7084,(R Z294 u72 72)⟩,⟨(R u120 Z1236 120),(R (R Z5130 u39 39) u103 103),(R Z7735 u116 116),(R u120 Z1236 120)⟩,⟨Z1968,(R Z5644 u60 60),Z1968,Z1968⟩,⟨Z2893,Z6284,Z2893,Z2893⟩⟩,⟨⟨(R Z536 u12 12),Z4334,Z7235,(R Z536 u12 12)⟩,⟨Z1414,Z5233,Z1414,Z1414⟩,⟨Z2234,(R (R Z5766 u39 39) u103 103),Z2234,Z2234⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),(R Z6544 u108 108),(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4515,Z7374,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),Z5438,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z5960,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3430,Z6735,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3726,Z6971,(R u1 Z103 1)⟩,⟨Z1138,Z4686,Z7644,Z1138⟩,⟨Z1829,Z5554,Z1829,Z1829⟩,⟨Z2681,Z6128,Z2681,Z2681⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4150,Z7107,(R (R Z350 u72 72) u103 103)⟩,⟨Z1309,Z5150,(R Z7782 u116 116),Z1309⟩,⟨(R u120 Z2073 120),Z5679,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2976,Z6414,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z594 76),Z4378,Z7310,(R u76 Z594 76)⟩,⟨Z1452,(R (R Z5260 u39 39) u103 103),Z1452,Z1452⟩,⟨(R u45 Z2299 45),(R (R (R Z5793 u39 39) u60 60) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3205 u128 128),Z6582,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z925 84),Z4535,(R Z7506 u116 116),(R u84 Z925 84)⟩,⟨(R u93 Z1583 93),(R Z5461 u60 60),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z5998,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3493,Z6818,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,Z6858,(R u65 Z20 65)⟩,⟨(R u84 Z1016 84),Z4587,Z7543,(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5486 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z6036,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3793,Z7006,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1177,(R Z5070 u60 60),(R (R Z7667 u108 108) u116 116),Z1177⟩,⟨(R u109 Z1906 109),(R Z5585 u60 60),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2774 120),Z6192,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4210,Z7140,(R u65 Z434 65)⟩,⟨Z1357,Z5177,Z1357,Z1357⟩,⟨Z2159,Z5718,Z2159,Z2159⟩,⟨Z3018,Z6464,Z3018,Z3018⟩⟩,⟨⟨Z696,Z4427,Z7335,Z696⟩,⟨(R u93 Z1492 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R (R Z5823 u39 39) u103 103),Z2329,Z2329⟩,⟨Z3318,(R Z6648 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R Z6894 u108 108),(R u1 Z38 1)⟩,⟨Z1042,Z4619,(R Z7590 u108 108),Z1042⟩,⟨Z1759,Z5509,Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z6066,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3850,Z7054,(R u8 Z261 8)⟩,⟨Z1200,Z5110,(R Z7699 u116 116),Z1200⟩,⟨Z1953,Z5624,Z1953,Z1953⟩,⟨Z2828,Z6246,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z496 76),Z4251,Z7203,(R u76 Z496 76)⟩,⟨Z1395,Z5216,Z1395,Z1395⟩,⟨Z2198,(R Z5740 u60 60),Z2198,Z2198⟩,⟨Z3041,(R Z6512 u116 116),Z3041,Z3041⟩⟩,⟨⟨Z776,Z4478,(R Z7356 u116 116),Z776⟩,⟨(R u29 Z1508 29),Z5312,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z5851 u60 60),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3357,Z6713,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z6947,(R u65 Z70 65)⟩,⟨Z1108,Z4654,Z7610,Z1108⟩,⟨(R Z1817 u103 103),Z5537,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z6106,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z3888,(R Z7088 u108 108),Z298⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5136,Z7743,(R u120 (R u84 Z1245 84) 120)⟩,⟨Z1973,Z5656,Z1973,Z1973⟩,⟨(R u113 Z2928 113),Z6362,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4339 u39 39) u103 103),(R Z7250 u108 108),(R u76 Z544 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5239 u39 39) u103 103),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R Z2238 u108 108),(R Z5771 u60 60),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),Z6552,(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4520,(R Z7383 u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z5968,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3455,(R Z6741 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z6975 u108 108),(R u65 Z117 65)⟩,⟨Z1142,(R Z4698 u60 60),Z7648,Z1142⟩,⟨Z1833,(R (R Z5560 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2713 113),Z6136,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4156,(R Z7111 u108 108),(R u8 Z356 8)⟩,⟨Z1321,(R (R Z5157 u39 39) u103 103),Z7794,Z1321⟩,⟨(R u109 Z2110 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2984,(R Z6424 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4386,(R Z7314 u116 116),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5266,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2312 45),(R Z5799 u60 60),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,Z6592,Z3209,Z3209⟩⟩,⟨⟨Z936,(R Z4544 u60 60),Z7513,Z936⟩,⟨(R u93 Z1593 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),(R Z6004 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3500,(R Z6822 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R Z6869 u116 116),(R u65 Z24 65)⟩,⟨(R u84 Z1021 84),Z4595,(R Z7550 u108 108),(R u84 Z1021 84)⟩,⟨Z1723,(R Z5491 u60 60),Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z6046,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R Z7017 u108 108),(R u1 Z195 1)⟩,⟨Z1184,Z5091,(R Z7671 u108 108),Z1184⟩,⟨Z1930,(R Z5595 u60 60),Z1930,Z1930⟩,⟨Z2778,Z6200,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z452 65),Z4218,(R Z7146 u116 116),(R u65 Z452 65)⟩,⟨Z1362,(R Z5184 u60 60),Z1362,Z1362⟩,⟨Z2179,Z5724,Z2179,Z2179⟩,⟨(R Z3024 u60 60),(R Z6472 u116 116),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4439 u39 39) u103 103),Z7339,(R u80 Z712 80)⟩,⟨(R u93 Z1496 93),Z5293,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z5829 u39 39) u60 60) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3323,(R Z6660 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z6904,(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R (R Z4627 u39 39) u103 103),Z7595,(R u93 Z1070 93)⟩,⟨Z1763,Z5516,Z1763,Z1763⟩,⟨Z2575,(R Z6075 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z272,Z3861,Z7059,Z272⟩,⟨(R u8 Z1209 8),Z5115,(R Z7706 u116 116),(R u8 Z1209 8)⟩,⟨Z1960,(R (R (R Z5629 u39 39) u60 60) u103 103),Z1960,Z1960⟩,⟨(R u120 Z2870 120),Z6260,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u76 Z501 76),Z4319,Z7219,(R u76 Z501 76)⟩,⟨Z1404,Z5221,Z1404,Z1404⟩,⟨Z2211,Z5745,Z2211,Z2211⟩,⟨Z3045,Z6524,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4487,(R Z7363 u108 108),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1528 93),Z5425,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2381,(R Z5861 u60 60),Z2381,Z2381⟩,⟨Z3393,Z6720,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R Z6953 u116 116),(R u1 Z89 1)⟩,⟨Z1116,(R Z4663 u60 60),Z7625,Z1116⟩,⟨Z1821,Z5542,Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6115,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4132,Z7097,(R u8 Z303 8)⟩,⟨(R u93 Z1281 93),(R (R Z5140 u39 39) u103 103),(R Z7754 u116 116),(R u93 Z1281 93)⟩,⟨Z2030,(R (R Z5664 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2942,Z6372,Z2942,Z2942⟩⟩,⟨⟨Z550,Z4350,(R Z7259 u116 116),Z550⟩,⟨(R u84 Z1444 84),(R (R Z5250 u39 39) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2243,Z5777,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6564,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z904 u20 20),Z4525,Z7492,(R Z904 u20 20)⟩,⟨(R u29 Z1565 29),Z5452,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2440,Z5982,Z2440,Z2440⟩,⟨Z3462,Z6761,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,Z6983,(R u65 Z127 65)⟩,⟨Z1146,Z4707,(R Z7653 u108 108),Z1146⟩,⟨Z1837,(R (R Z5565 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2734,(R Z6144 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z363 8),Z4170,Z7118,(R u8 Z363 8)⟩,⟨Z1329,(R Z5162 u60 60),Z7810,Z1329⟩,⟨(R u109 Z2122 109),Z5693,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2988,Z6432,Z2988,Z2988⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4392 u39 39) u103 103),Z7320,(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1472 29),Z5271,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),(R Z5804 u60 60),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3258 u128 128),(R Z6604 u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z958 u20 20),Z4551,Z7523,(R Z958 u20 20)⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6012,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,Z6839,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,Z6845,(R u1 Z7 1)⟩,⟨(R u84 Z969 84),(R (R Z4560 u39 39) u103 103),(R Z7533 u116 116),(R u84 Z969 84)⟩,⟨(R u80 Z1644 80),Z5476,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2512 113),Z6022,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z141,Z3762,(R Z6994 u108 108),Z141⟩,⟨Z1155,Z4731,Z7658,Z1155⟩,⟨Z1857,Z5572,Z1857,Z1857⟩,⟨(R u120 Z2762 120),Z6156,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4183,(R Z7130 u108 108),(R (R u8 Z374 8) u16 16)⟩,⟨Z1348,(R (R Z5167 u39 39) u103 103),(R Z7834 u116 116),Z1348⟩,⟨Z2140,(R Z5705 u60 60),Z2140,Z2140⟩,⟨Z2994,Z6450,Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4411 u60 60),(R Z7326 u116 116),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z5278,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R Z5815 u60 60),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3267 64),Z6616,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z6885,(R u65 Z29 65)⟩,⟨(R u84 Z1032 84),Z4603,(R Z7571 u108 108),(R u84 Z1032 84)⟩,⟨Z1737,Z5498,Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z6055,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3818,Z7034,(R u65 Z232 65)⟩,⟨Z1193,Z5097,Z7688,Z1193⟩,⟨Z1945,Z5612,Z1945,Z1945⟩,⟨(R Z2809 u56 56),(R Z6212 u116 116),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z480 u12 12),Z4230,(R Z7161 u116 116),(R Z480 u12 12)⟩,⟨Z1374,Z5192,Z1374,Z1374⟩,⟨(R Z2184 u108 108),(R (R Z5730 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3031,Z6482,Z3031,Z3031⟩⟩,⟨⟨Z724,(R Z4459 u60 60),Z7345,Z724⟩,⟨(R u29 Z1501 29),(R Z5300 u60 60),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R (R Z5837 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3333,Z6680,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z6912,(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4639 u39 39) u60 60) u103 103),Z7601,(R u93 Z1088 93)⟩,⟨Z1789,Z5527,Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z6086,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z291,Z3877,Z7064,Z291⟩,⟨(R u120 Z1231 120),(R Z5124 u60 60),Z7725,(R u120 Z1231 120)⟩,⟨Z1965,Z5637,Z1965,Z1965⟩,⟨(R (R u120 Z2890 120) u128 128),Z6274,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z531,Z4328,(R Z7232 u116 116),Z531⟩,⟨Z1410,Z5229,Z1410,Z1410⟩,⟨Z2231,(R (R Z5762 u39 39) u103 103),Z2231,Z2231⟩,⟨Z3050,(R Z6541 u108 108),Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4507,(R Z7371 u116 116),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1533 93),Z5434,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),Z5954,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3418,Z6726,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R Z6964 u108 108),(R u1 Z100 1)⟩,⟨Z1133,Z4675,(R Z7637 u116 116),Z1133⟩,⟨Z1826,Z5549,Z1826,Z1826⟩,⟨(R (R Z2652 u20 20) u60 60),Z6123,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z347 u72 72),Z4144,Z7102,(R Z347 u72 72)⟩,⟨(R u93 Z1299 93),Z5147,(R (R Z7776 u108 108) u116 116),(R u93 Z1299 93)⟩,⟨Z2067,Z5674,Z2067,Z2067⟩,⟨(R Z2970 u60 60),Z6408,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z564,Z4367,Z7307,Z564⟩,⟨(R u76 Z1449 76),Z5257,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5786 u60 60),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u64 Z3169 64),(R Z6576 u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4531,Z7503,(R u84 Z922 84)⟩,⟨(R u93 Z1580 93),Z5457,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2470 80),Z5992,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3488,Z6801,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,Z6851,(R u1 Z11 1)⟩,⟨Z979,Z4568,(R Z7540 u116 116),Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5482 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z6032,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3767,(R Z7002 u108 108),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1169,(R (R Z5065 u39 39) u103 103),Z7663,Z1169⟩,⟨(R (R Z1869 u108 108) u116 116),Z5579,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 Z2771 120),Z6184,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4203,Z7137,(R (R u8 Z379 8) u16 16)⟩,⟨Z1354,Z5173,Z1354,Z1354⟩,⟨Z2156,Z5712,Z2156,Z2156⟩,⟨Z2998,Z6458,Z2998,Z2998⟩⟩,⟨⟨(R Z693 u16 16),Z4418,Z7330,(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),Z5284,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z5820 u39 39) u60 60) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),(R Z6634 u108 108),(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z6891,Z35⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z4612 u60 60),Z7580,(R (R u84 Z1039 84) u116 116)⟩,⟨Z1754,(R Z5506 u60 60),Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z6062,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3830,Z7043,(R u8 Z249 8)⟩,⟨Z1197,Z5104,Z7694,Z1197⟩,⟨Z1949,Z5619,Z1949,Z1949⟩,⟨(R u120 Z2818 120),Z6228,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4246,Z7176,(R u76 Z488 76)⟩,⟨Z1383,Z5212,Z1383,Z1383⟩,⟨(R Z2188 u108 108),Z5736,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3035,Z6496,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z755 80),Z4471,Z7353,(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),Z5306,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z5845,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,Z6684,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,Z6920,(R u65 Z67 65)⟩,⟨Z1101,(R (R Z4647 u39 39) u103 103),Z7607,Z1101⟩,⟨(R Z1813 u103 103),(R (R Z5534 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z6096,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3881,Z7085,(R Z295 u72 72)⟩,⟨(R u84 Z1238 84),Z5132,Z7736,(R u84 Z1238 84)⟩,⟨Z1969,Z5645,Z1969,Z1969⟩,⟨(R u49 Z2895 49),Z6288,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z537 u12 12),Z4335,Z7236,(R Z537 u12 12)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5234,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2235,(R (R Z5767 u39 39) u103 103),Z2235,Z2235⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z6546 u116 116),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4516,(R (R Z7377 u108 108) u116 116),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1552,(R Z5440 u60 60),Z1552,Z1552⟩,⟨(R u109 Z2411 109),Z5962,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3451,Z6736,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,Z6972,(R u1 Z104 1)⟩,⟨Z1139,Z4687,(R Z7645 u108 108),Z1139⟩,⟨Z1830,(R Z5556 u60 60),Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z6130,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4152,Z7108,(R (R Z351 u72 72) u103 103)⟩,⟨Z1310,Z5152,(R Z7783 u116 116),Z1310⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5680 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2978,Z6416,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4379,Z7311,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5261,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2300 45),(R (R Z5794 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3206 u128 128),Z6584,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z926,Z4536,Z7507,Z926⟩,⟨(R u93 Z1590 93),Z5462,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z6000,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3495,Z6819,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R (R Z6863 u108 108) u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R (R Z4590 u39 39) u103 103),Z7544,(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5487 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6038,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3794,(R Z7009 u108 108),(R u76 Z182 76)⟩,⟨Z1180,Z5071,(R Z7668 u108 108),Z1180⟩,⟨(R u109 Z1917 109),Z5586,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2775 120),Z6194,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4211,Z7141,(R u65 Z440 65)⟩,⟨Z1358,Z5178,Z1358,Z1358⟩,⟨Z2161,Z5720,Z2161,Z2161⟩,⟨(R Z3020 u60 60),(R Z6466 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4432,(R Z7336 u108 108),(R u80 Z708 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5289 u39 39) u60 60) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z5825 u39 39) u60 60) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,(R Z6654 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R Z6895 u116 116),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R (R Z4622 u39 39) u103 103),(R Z7591 u116 116),(R u29 Z1044 29)⟩,⟨Z1760,Z5510,Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6068,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3854,Z7055,(R u8 Z262 8)⟩,⟨Z1201,(R Z5112 u60 60),Z7702,Z1201⟩,⟨Z1954,(R (R Z5625 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2831,Z6248,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z497 76),Z4314,Z7206,(R u76 Z497 76)⟩,⟨Z1396,Z5217,Z1396,Z1396⟩,⟨Z2199,Z5741,Z2199,Z2199⟩,⟨Z3042,Z6514,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4482 u39 39) u103 103),Z7358,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1509 29),Z5420,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),(R Z5854 u60 60),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3359,Z6715,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,Z6950,(R u65 Z71 65)⟩,⟨Z1111,Z4655,(R (R Z7612 u108 108) u116 116),Z1111⟩,⟨Z1818,(R Z5539 u60 60),Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6108,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3892,(R Z7089 u116 116),(R Z299 u72 72)⟩,⟨Z1254,Z5137,(R (R Z7748 u108 108) u116 116),Z1254⟩,⟨Z1974,Z5658,Z1974,Z1974⟩,⟨(R u113 Z2933 113),Z6366,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4340 u39 39) u103 103),(R Z7251 u116 116),(R u76 Z545 76)⟩,⟨Z1440,Z5240,Z1440,Z1440⟩,⟨(R Z2239 u108 108),Z5772,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R (R Z3104 u108 108) u116 116) u128 128),Z6554,(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R (R Z3104 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4522 u39 39) u103 103),Z7390,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z5448,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),Z5974,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3456,(R Z6742 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z6976 u116 116),(R u65 Z118 65)⟩,⟨Z1143,(R Z4699 u60 60),Z7649,Z1143⟩,⟨Z1834,(R (R Z5561 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6138,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4158 u39 39) u103 103),(R Z7112 u116 116),(R u8 Z357 8)⟩,⟨Z1322,Z5158,(R (R Z7797 u108 108) u116 116),Z1322⟩,⟨(R u109 Z2115 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2985,(R Z6426 u116 116),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4388,Z7315,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u84 Z1457 84),Z5267,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2313 109),Z5800,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z6596,Z3211,Z3211⟩⟩,⟨⟨Z953,Z4547,Z7514,Z953⟩,⟨(R u93 Z1594 93),Z5466,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2502 49),(R Z6006 u116 116),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3501,(R Z6823 u116 116),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R Z6871 u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z1023 84),Z4598,Z7559,(R u84 Z1023 84)⟩,⟨Z1733,Z5492,Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z6050,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R Z7019 u108 108),(R u1 Z201 1)⟩,⟨Z1186,Z5092,(R Z7675 u116 116),Z1186⟩,⟨Z1936,Z5598,Z1936,Z1936⟩,⟨Z2779,Z6204,Z2779,Z2779⟩⟩,⟨⟨Z455,(R (R Z4222 u39 39) u103 103),Z7148,Z455⟩,⟨Z1366,Z5185,Z1366,Z1366⟩,⟨Z2180,(R (R Z5725 u39 39) u103 103),Z2180,Z2180⟩,⟨Z3026,Z6474,Z3026,Z3026⟩⟩,⟨⟨(R u80 Z713 80),Z4443,Z7340,(R u80 Z713 80)⟩,⟨(R u93 Z1497 93),(R Z5295 u60 60),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R (R Z5830 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3324,(R Z6664 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z6905,(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R (R Z4630 u39 39) u103 103),Z7597,(R u93 Z1076 93)⟩,⟨Z1765,Z5521,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R Z6076 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z3866,Z7060,Z281⟩,⟨(R u8 Z1215 8),Z5118,(R (R Z7712 u108 108) u116 116),(R u8 Z1215 8)⟩,⟨Z1961,(R (R Z5630 u39 39) u103 103),Z1961,Z1961⟩,⟨(R u120 Z2876 120),Z6262,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z502,Z4322,Z7228,Z502⟩,⟨Z1406,Z5222,Z1406,Z1406⟩,⟨Z2212,(R Z5750 u60 60),Z2212,Z2212⟩,⟨Z3046,Z6528,Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4494,(R Z7364 u116 116),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1529 93),Z5426,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,(R Z5866 u60 60),Z2382,Z2382⟩,⟨Z3395,Z6722,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3712,Z6954,(R u1 Z90 1)⟩,⟨Z1117,(R Z4664 u60 60),Z7633,Z1117⟩,⟨Z1822,(R (R Z5543 u39 39) u103 103),Z1822,Z1822⟩,⟨(R Z2626 u116 116),Z6118,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u8 Z306 8),Z4134,Z7098,(R u8 Z306 8)⟩,⟨(R u93 Z1286 93),Z5141,Z7761,(R u93 Z1286 93)⟩,⟨Z2041,Z5666,Z2041,Z2041⟩,⟨Z2946,(R Z6378 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z551,(R Z4358 u60 60),(R (R Z7272 u108 108) u116 116),Z551⟩,⟨(R u76 Z1445 76),Z5251,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2244,Z5778,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6570,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z906 u20 20),Z4526,Z7493,(R Z906 u20 20)⟩,⟨(R u29 Z1566 29),Z5453,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2446,Z5984,Z2446,Z2446⟩,⟨Z3463,Z6766,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z6984,(R u65 Z128 65)⟩,⟨Z1147,(R Z4722 u60 60),(R Z7654 u116 116),Z1147⟩,⟨Z1838,Z5567,Z1838,Z1838⟩,⟨Z2742,(R Z6146 u116 116),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z365 8),(R Z4178 u60 60),Z7119,(R u8 Z365 8)⟩,⟨Z1330,Z5163,(R (R Z7818 u108 108) u116 116),Z1330⟩,⟨(R u109 Z2128 109),(R Z5695 u60 60),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2989,Z6434,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4395,Z7322,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1476 29),Z5272,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z5806,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3259 u128 128),(R Z6606 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z959 u20 20),Z4552,(R Z7524 u108 108),(R Z959 u20 20)⟩,⟨(R u64 Z1624 64),Z5472,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2508 113),Z6014,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3517,Z6840,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,Z6848,(R u1 Z8 1)⟩,⟨(R u84 Z970 84),Z4564,Z7534,(R u84 Z970 84)⟩,⟨(R Z1654 u128 128),(R Z5478 u60 60),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2513 113),Z6024,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z148 8),Z3763,(R Z6995 u116 116),(R u8 Z148 8)⟩,⟨Z1158,Z5058,(R Z7660 u108 108),Z1158⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5574 u60 60),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 Z2763 120),Z6160,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4186,(R Z7131 u116 116),(R (R u8 Z375 8) u16 16)⟩,⟨Z1350,(R (R (R Z5169 u39 39) u60 60) u103 103),(R Z7835 u116 116),Z1350⟩,⟨Z2150,(R Z5706 u60 60),Z2150,Z2150⟩,⟨Z2995,Z6452,Z2995,Z2995⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4414,Z7327,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z5280,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5816,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3268 64),Z6624,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z6887,(R u65 Z30 65)⟩,⟨(R u84 Z1036 84),Z4604,(R Z7572 u116 116),(R u84 Z1036 84)⟩,⟨Z1749,(R Z5500 u60 60),Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z6056,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,Z7039,(R u65 Z233 65)⟩,⟨Z1194,(R Z5099 u60 60),Z7689,Z1194⟩,⟨Z1946,Z5616,Z1946,Z1946⟩,⟨(R (R Z2810 u39 39) u56 56),Z6214,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z481 u12 12),Z4231,Z7165,(R Z481 u12 12)⟩,⟨Z1380,Z5208,Z1380,Z1380⟩,⟨(R Z2185 u108 108),(R (R Z5731 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3032,Z6484,Z3032,Z3032⟩⟩,⟨⟨(R Z745 u16 16),Z4466,(R Z7346 u108 108),(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),Z5302,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),(R Z5840 u60 60),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3335,Z6681,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z6913,(R u65 Z64 65)⟩,⟨Z1091,(R (R Z4642 u39 39) u103 103),Z7603,Z1091⟩,⟨Z1799,Z5530,Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z6088,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z3878,Z7066,Z292⟩,⟨(R u84 Z1232 84),Z5126,Z7733,(R u84 Z1232 84)⟩,⟨Z1966,Z5638,Z1966,Z1966⟩,⟨(R (R u120 (R Z2891 u116 116) 120) u128 128),Z6276,(R (R u120 (R Z2891 u116 116) 120) u128 128),(R (R u120 (R Z2891 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z533 u12 12),Z4330,Z7233,(R Z533 u12 12)⟩,⟨Z1411,Z5230,Z1411,Z1411⟩,⟨Z2232,(R (R Z5763 u39 39) u103 103),Z2232,Z2232⟩,⟨Z3051,(R Z6542 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4510,Z7372,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1534 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),Z5955,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3422,Z6728,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R Z6965 u116 116),(R u1 Z101 1)⟩,⟨Z1134,Z4676,Z7640,Z1134⟩,⟨Z1827,Z5550,Z1827,Z1827⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6124,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4146,Z7103,(R (R Z348 u72 72) u103 103)⟩,⟨Z1304,Z5148,(R Z7777 u108 108),Z1304⟩,⟨(R u120 Z2068 120),Z5675,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2973,Z6410,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4374,Z7308,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u84 Z1450 84),Z5258,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5787 u60 60),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3183,(R Z6578 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z923 84),Z4532,Z7504,(R u84 Z923 84)⟩,⟨(R u93 Z1581 93),Z5458,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z5994,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3489,Z6809,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z6856 u108 108),(R u1 Z18 1)⟩,⟨Z980,Z4570,Z7541,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5483 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6034,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3773,(R Z7003 u116 116),(R u76 Z176 76)⟩,⟨Z1170,Z5067,Z7664,Z1170⟩,⟨(R (R Z1870 u108 108) u116 116),Z5580,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 Z2772 120),Z6186,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z406,Z4206,(R Z7138 u108 108),Z406⟩,⟨Z1355,(R Z5175 u60 60),Z1355,Z1355⟩,⟨Z2157,(R Z5714 u60 60),Z2157,Z2157⟩,⟨Z2999,Z6460,Z2999,Z2999⟩⟩,⟨⟨(R Z694 u16 16),Z4419,Z7333,(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R (R Z5821 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),(R Z6636 u108 108),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z6892,(R u1 Z36 1)⟩,⟨(R (R u84 Z1040 84) u116 116),Z4615,Z7588,(R (R u84 Z1040 84) u116 116)⟩,⟨Z1755,(R Z5507 u60 60),Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6063,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3847,Z7044,(R u8 Z250 8)⟩,⟨Z1198,(R (R Z5107 u39 39) u103 103),Z7697,Z1198⟩,⟨Z1950,Z5620,Z1950,Z1950⟩,⟨(R u120 Z2820 120),Z6242,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4247,Z7180,(R u76 Z489 76)⟩,⟨Z1386,Z5213,Z1386,Z1386⟩,⟨Z2189,Z5737,Z2189,Z2189⟩,⟨Z3037,Z6500,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z758 80),Z4472,Z7354,(R u80 Z758 80)⟩,⟨(R u29 Z1506 29),(R Z5310 u60 60),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z5846,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3352,Z6696,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R Z6926 u116 116),(R u65 Z68 65)⟩,⟨Z1102,Z4651,Z7608,Z1102⟩,⟨(R Z1814 u103 103),Z5535,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),Z6102,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3882,Z7086,(R Z296 u72 72)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5133,(R Z7741 u108 108),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z1971,Z5646,Z1971,Z1971⟩,⟨(R u113 Z2921 113),Z6354,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z541 76),Z4336,Z7245,(R u76 Z541 76)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5236,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R Z2236 u108 108),Z5768,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6548 u116 116),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4518,(R Z7378 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z5964,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3452,Z6739,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3730,Z6973,(R u65 Z115 65)⟩,⟨Z1140,Z4690,(R Z7646 u116 116),Z1140⟩,⟨Z1831,Z5557,Z1831,Z1831⟩,⟨(R u49 Z2694 49),Z6132,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4154,Z7109,(R Z352 u103 103)⟩,⟨Z1315,Z5155,(R Z7784 u116 116),Z1315⟩,⟨(R u45 Z2084 45),(R (R Z5682 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,Z6418,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4382,Z7312,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u84 Z1454 84),Z5263,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2303 45),(R (R Z5795 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3207 u128 128),Z6586,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z927,(R Z4542 u60 60),Z7508,Z927⟩,⟨(R u93 Z1591 93),Z5463,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),(R Z6002 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3496,Z6820,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R Z6864 u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),(R (R Z4591 u39 39) u103 103),(R (R Z7546 u108 108) u116 116),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5488,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6039,Z2522,Z2522⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3795,(R Z7010 u116 116),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1181,Z5072,(R Z7669 u108 108),Z1181⟩,⟨(R Z1920 u103 103),Z5587,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2776 120),Z6196,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4214,Z7143,(R u65 Z441 65)⟩,⟨Z1359,(R Z5180 u60 60),Z1359,Z1359⟩,⟨Z2170,(R Z5722 u60 60),Z2170,Z2170⟩,⟨(R Z3021 u60 60),(R Z6468 u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 Z709 80),Z4435,(R Z7337 u116 116),(R u80 Z709 80)⟩,⟨(R u93 Z1494 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R (R Z5826 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,(R Z6656 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z6896,(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),(R (R Z4623 u39 39) u103 103),Z7592,(R u29 Z1057 29)⟩,⟨Z1761,Z5511,Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6070,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3855,Z7056,(R u8 Z263 8)⟩,⟨Z1203,Z5113,Z7703,Z1203⟩,⟨Z1956,(R (R Z5626 u39 39) u103 103),Z1956,Z1956⟩,⟨(R Z2839 u103 103),Z6252,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z498 76),Z4316,Z7207,(R u76 Z498 76)⟩,⟨Z1401,(R Z5219 u60 60),Z1401,Z1401⟩,⟨Z2209,Z5742,Z2209,Z2209⟩,⟨Z3043,Z6516,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4483 u39 39) u103 103),Z7359,(R u80 Z806 80)⟩,⟨(R u29 Z1510 29),Z5421,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z5855,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3375,Z6718,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3707,Z6951,Z87⟩,⟨Z1112,Z4656,(R Z7613 u108 108),Z1112⟩,⟨Z1819,Z5540,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z6113,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z4122,Z7093,Z300⟩,⟨(R u29 Z1255 29),Z5138,(R Z7749 u108 108),(R u29 Z1255 29)⟩,⟨Z1975,(R Z5660 u60 60),Z1975,Z1975⟩,⟨(R u113 Z2934 113),Z6368,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4343,Z7257,(R u76 Z547 76)⟩,⟨(R u76 Z1442 76),Z5242,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2240 u108 108),Z5773,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6556,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z883,(R (R Z4523 u39 39) u103 103),Z7395,Z883⟩,⟨(R u29 Z1557 29),Z5449,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2433 u103 103),Z5978,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3458,Z6745,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,Z6977,(R u65 Z125 65)⟩,⟨Z1144,(R Z4700 u60 60),Z7650,Z1144⟩,⟨Z1835,(R (R (R Z5563 u39 39) u60 60) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2720 113),(R Z6142 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4159 u39 39) u103 103),Z7115,(R u8 Z359 8)⟩,⟨Z1323,Z5159,(R Z7798 u108 108),Z1323⟩,⟨(R u109 Z2116 109),Z5688,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2986,(R Z6428 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4390 u39 39) u103 103),Z7316,(R u76 Z605 76)⟩,⟨(R u76 Z1458 76),(R (R Z5269 u39 39) u103 103),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2314 109),Z5801,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3216 64),(R Z6602 u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z954,Z4548,(R Z7515 u108 108),Z954⟩,⟨(R u93 Z1595 93),Z5468,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),(R Z6008 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,Z6826,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,Z6875,(R u65 Z26 65)⟩,⟨(R u84 Z1026 84),Z4599,Z7568,(R u84 Z1026 84)⟩,⟨Z1734,Z5493,Z1734,Z1734⟩,⟨(R u49 Z2526 49),Z6052,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R Z7022 u116 116),(R u65 Z221 65)⟩,⟨Z1190,Z5093,Z7680,Z1190⟩,⟨Z1937,(R (R Z5600 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2780,(R Z6206 u108 108),Z2780,Z2780⟩⟩,⟨⟨Z459,(R (R Z4223 u39 39) u103 103),Z7149,Z459⟩,⟨Z1368,Z5186,Z1368,Z1368⟩,⟨Z2181,(R (R Z5726 u39 39) u103 103),Z2181,Z2181⟩,⟨Z3028,Z6476,Z3028,Z3028⟩⟩,⟨⟨Z714,Z4447,Z7341,Z714⟩,⟨(R u93 Z1498 93),Z5296,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R (R Z5831 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,(R Z6668 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z6907,(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R (R Z4631 u39 39) u103 103),(R Z7598 u108 108),(R u93 Z1077 93)⟩,⟨(R Z1786 u39 39),Z5522,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2577 49),(R Z6078 u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,Z3868,(R Z7061 u108 108),Z282⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5119 u39 39) u103 103),(R Z7715 u108 108),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1962,(R (R Z5631 u39 39) u103 103),Z1962,Z1962⟩,⟨(R u120 Z2882 120),Z6264,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z504,Z4324,Z7229,Z504⟩,⟨Z1407,Z5224,Z1407,Z1407⟩,⟨Z2214,(R Z5751 u60 60),Z2214,Z2214⟩,⟨Z3047,Z6534,Z3047,Z3047⟩⟩,⟨⟨(R u80 Z813 80),(R Z4502 u60 60),Z7365,(R u80 Z813 80)⟩,⟨(R u93 Z1530 93),Z5429,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),(R Z5867 u60 60),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3397,Z6723,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,Z6959,(R u1 Z91 1)⟩,⟨Z1119,Z4666,Z7634,Z1119⟩,⟨Z1823,Z5544,Z1823,Z1823⟩,⟨(R (R Z2649 u56 56) u60 60),Z6120,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z308 8),Z4136,Z7099,(R u8 Z308 8)⟩,⟨(R u93 Z1287 93),Z5143,(R Z7769 u108 108),(R u93 Z1287 93)⟩,⟨(R u8 Z2043 8),Z5667,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2953,Z6382,Z2953,Z2953⟩⟩,⟨⟨Z554,Z4362,(R Z7273 u108 108),Z554⟩,⟨Z1446,Z5252,Z1446,Z1446⟩,⟨Z2247,(R Z5780 u60 60),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6572,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z907 u20 20),Z4527,(R Z7494 u108 108),(R Z907 u20 20)⟩,⟨(R u29 Z1567 29),Z5454,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 Z2447 64),Z5986,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3464,Z6770,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z6986 u116 116),(R u65 Z129 65)⟩,⟨Z1148,(R Z4723 u60 60),Z7655,Z1148⟩,⟨Z1845,(R Z5569 u60 60),Z1845,Z1845⟩,⟨Z2743,(R Z6148 u116 116),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z366 8),(R Z4179 u60 60),Z7120,(R u8 Z366 8)⟩,⟨Z1332,Z5164,(R (R Z7819 u108 108) u116 116),Z1332⟩,⟨Z2133,(R Z5699 u60 60),Z2133,Z2133⟩,⟨Z2990,Z6436,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4398,Z7323,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z5275,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z5808 u60 60),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3260 u128 128),(R Z6608 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z960 u20 20),Z4554,(R Z7525 u116 116),(R Z960 u20 20)⟩,⟨(R Z1627 u16 16),(R (R Z5473 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2509 113),Z6016,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,(R Z6841 u108 108),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36474 ok36474)

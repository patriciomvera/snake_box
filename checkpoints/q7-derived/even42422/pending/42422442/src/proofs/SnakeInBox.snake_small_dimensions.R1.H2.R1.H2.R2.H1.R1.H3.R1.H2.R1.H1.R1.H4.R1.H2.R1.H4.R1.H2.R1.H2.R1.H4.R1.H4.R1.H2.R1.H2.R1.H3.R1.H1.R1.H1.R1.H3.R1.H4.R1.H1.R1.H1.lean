import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s35628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13872496543863466164312) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 17046986878) (lf 1335331) (lf 1335331)) (node (lf 175926223028284) (lf 16107044928) (lf 175926223028284) (lf 175926223028284)) (node (lf 778327) (lf 6789149498030877360148) (lf 778327) (lf 778327))) (node (node (lf 22541129293831) (lf 3162383) (lf 22541129293831) (lf 22541129293831)) (node (lf 10920940896786378440740) (lf 963877534855512118) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128106595147913) (lf 9150539910550412492830) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 13960249412) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980976582788) (lf 3211591) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071961176664227982) (lf 9664462864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1080978823225868432) (lf 1080981565829988416) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 132507057823949)) (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 10603986974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 7969732104954111623176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528306044981))) (node (node (node (lf 1335435) (lf 136905641238745) (lf 1335435) (lf 1335435)) (node (lf 95119098552453) (lf 1144021518205829148) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 14227865684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942181) (lf 127553416003606) (lf 942181) (lf 942181))) (node (node (lf 900799099506311300) (lf 3490077) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1044936279962468488) (lf 136350381572160) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 1116985074618466344) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 134154915053656) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87420906365067) (lf 3424599) (lf 87420906365067) (lf 87420906365067)) (node (lf 29140480991253) (lf 9371729694952907980816) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 9150666041026793046100) (lf 64327403610181) (lf 64327403610181)) (lf 8523751535)) (node (node (lf 10256777044239291965458) (lf 1080953530431176720) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 101717040857256) (lf 139649252048936) (lf 101717040857256) (lf 101717040857256)) (node (lf 66526963769417) (lf 7231952413996934955016) (lf 66526963769417) (lf 66526963769417)) (lf 136905641205941))) (node (node (node (lf 10000343173) (lf 14093884496544902398014) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 107213658783784) (lf 56628540203047) (lf 56628540203047)) (node (lf 6912925767) (lf 9371657643955939688476) (lf 6912925767) (lf 6912925767)) (node (lf 1990819) (lf 118758262374436) (lf 1990819) (lf 1990819))) (node (node (lf 42333143932939) (lf 3457321) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964941) (lf 116554675683395) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 819750793988456494) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803241) (lf 1107999869891428408) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 149534722342924) (lf 3162467) (lf 149534722342924) (lf 149534722342924)) (node (lf 101716973625493) (lf 9150485859658302554128) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 11141341222) (lf 134704470204565) (lf 134704470204565)) (lf 1144045712696983726)) (node (node (lf 237595) (lf 12080930868) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 109962840309806) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 8781623031379431981064) (lf 778315) (lf 778315)) (lf 69826975031351))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 819750800632234030) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166964745) (lf 1080949679992864796) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 135251071254566) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 3506491) (lf 112711552835723) (lf 112711552835723)) (node (lf 1433647) (lf 139648916504672) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 9371909855430677545006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 1071975472529522776) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 3539313) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 116558702215196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 972885277557686299) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16175145169)) (node (node (lf 10551960982613777399830) (lf 14228414548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 136351522422836) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 7969741115451901263886) (lf 6510321741) (lf 6510321741)) (lf 135805189939383)))) (node (node (node (node (lf 548871) (lf 13872496542763149099064) (lf 548871) (lf 548871)) (node (lf 417827) (lf 774708756574732316) (lf 417827) (lf 417827)) (node (lf 565315) (lf 117661166649416) (lf 565315) (lf 565315)) (node (lf 778271) (lf 7305739396888977145876) (lf 778271) (lf 778271))) (node (node (lf 9740205138888510980100) (lf 3457297) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104447402149) (lf 1116992774085738550) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 9371720700947792756776) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 118760544075846) (lf 15638257831) (lf 15638257831))) (node (node (lf 25839664226311) (lf 3342663) (lf 25839664226311) (lf 25839664226311)) (node (lf 3557187603) (lf 9371657637358869921808) (lf 3557187603) (lf 3557187603)) (node (lf 5704933395) (lf 139646433230912) (lf 5704933395) (lf 5704933395)) (lf 132507057627309)) (node (node (lf 117110136283269) (lf 3441023) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136309) (lf 94569274638376) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061472918) (lf 7231871349203642138632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 112434528969722038816768052))) (node (node (node (lf 1089541) (lf 16711884985) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 819744752982736926) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111747322053) (lf 14362083414) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 135249997512726) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3473695) (lf 1138699) (lf 1138699)) (node (lf 7181017131) (lf 954873085252239432) (lf 7181017131) (lf 7181017131)) (node (lf 15772262603) (lf 783720897457799212) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 135256305746036) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 96217938927759) (lf 3359067) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864341) (lf 8855247882485865283600) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 9372026971011221946454) (lf 64327135043605) (lf 64327135043605)) (lf 69826438324271)) (node (node (lf 118208171532435) (lf 13087506460) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 11543248940) (lf 516157) (lf 516157)) (node (lf 136903762043081) (lf 8560117987306438590472) (lf 136903762043081) (lf 136903762043081)) (lf 16443416757))) (node (node (node (lf 11074117765) (lf 17114783967) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 810742501865848876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007083520135) (lf 9150359765465805717532) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047258181) (lf 7231952429390097743908) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3522861) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532857727317475340) (lf 1117009263874179139) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886871693) (lf 918829986595995694) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579048063144) (lf 8560181070686570725444) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9731956877) (lf 3178857) (lf 9731956877) (lf 9731956877)) (node (lf 828761849185206420) (lf 9371900831738748370960) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9002984002601856041108) (lf 13154607172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1657386792662171752)) (node (node (lf 1269907) (lf 12214362166) (lf 1269907) (lf 1269907)) (node (lf 104465551409306) (lf 11677728814) (lf 104465551409306) (lf 104465551409306)) (node (lf 1810643) (lf 7969741114352389636108) (lf 1810643) (lf 1810643)) (lf 136905775538391))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 1080959579020197934) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 756691603112132638) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 7305793449980110340134) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 3440961) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328842320922066958) (lf 85771570872336) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1504262754990112838) (lf 9371909858729212428340) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 62129722712109)) (node (node (lf 29139004465171) (lf 3277173) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407757334) (lf 136349911810076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 118761215451224) (lf 119311441748119) (lf 119311441748119)) (lf 7986896979)) (node (node (lf 14966579351) (lf 14362001475) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 112162400469046) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 13959806990) (lf 6241755165) (lf 6241755165)) (lf 9150697582724241866934)))) (node (node (node (node (lf 1204357) (lf 16712130793) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 89620667170844) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 139651399532616) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 1071971070456479764) (lf 17114587295) (lf 17114587295))) (node (node (lf 9740205152083120300036) (lf 3277077) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 101716168319113) (lf 112163272884288) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 9371756729744811786280) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 15570960488) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154255887) (lf 3539277) (lf 3154255887) (lf 3154255887)) (node (lf 12148170899) (lf 7822194185559232315408) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 9372026963314640552008) (lf 14295916691) (lf 14295916691)) (lf 15906480301)) (node (node (lf 954862087049461892) (lf 1597475) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542185) (lf 11274813480) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603593) (lf 101164197019656) (lf 48934106603593) (lf 48934106603593)) (lf 136905641320629))) (node (node (node (lf 4630585349) (lf 1007731) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 1080953531370700830) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 16107044960) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 7231871364596804927524) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3260709) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 112163273048140) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 9371765739143089799212) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 936857586492817464) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 711647915559436422) (lf 3318163) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337364) (lf 7822239221555506102288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 10402988040) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140203907735727)) (node (node (lf 118209782210711) (lf 11275624488) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 117659287601196) (lf 516147) (lf 516147)) (node (lf 136354006221000) (lf 8560172030501967134728) (lf 136354006221000) (lf 136354006221000)) (lf 69827109511283))) (node (node (node (lf 13221798021) (lf 2089201) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 900827139401121836) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035937878814244998) (lf 9371765730346996776988) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 101166210285606) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3522863) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 117660831187030) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 8855337970971087274030) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052578913616040) (lf 972891881875374148) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731940489) (lf 3391851) (lf 9731940489) (lf 9731940489)) (node (lf 1098979476296204436) (lf 92369446043676) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106587207) (lf 15570526312) (lf 48934106587207) (lf 48934106587207)) (lf 132507192107241)) (node (node (lf 10478164980977407000588) (lf 548928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074925) (lf 100067638165556) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 936849886958518284) (lf 1827019) (lf 1827019)) (lf 136905775440087))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 918841538447507508) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502125765) (lf 9150404802561591132190) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986815079) (lf 13960151096) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093893) (lf 3547567) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971431) (lf 95667175669776) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178579145) (lf 7896125297933001785398) (lf 132505178579145) (lf 132505178579145)) (lf 13429720636300764741676)) (node (node (lf 46732801187861) (lf 3309943) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 95668115193886) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 6124985639985762959368) (lf 119311441649815) (lf 119311441649815)) (lf 16443662515)) (node (node (lf 8191210140077751713934) (lf 786499) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 131953610063926) (lf 17114325175) (lf 17114325175)) (node (lf 1810637) (lf 135249460641806) (lf 1810637) (lf 1810637)) (lf 66528440393833)))) (node (node (node (node (lf 1204359) (lf 136905775325369) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 918841536836894748) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 131955086458956) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 107762206408726) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92918464454789) (lf 3375389) (lf 92918464454789) (lf 92918464454789)) (node (lf 828755251310133384) (lf 13087014976) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560226109437932765320) (lf 9150485872852442087464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 16510484598) (lf 1908841) (lf 1908841))) (node (node (lf 2080497671) (lf 3342675) (lf 2080497671) (lf 2080497671)) (node (lf 16308920467) (lf 7527055287578597376016) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 9371909871923351961676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7584211051)) (node (node (lf 47830836371475) (lf 756694357259911184) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107974313) (lf 117659019165736) (lf 101717107974313) (lf 101717107974313)) (node (lf 66526426882121) (lf 118756383326216) (lf 66526426882121) (lf 66526426882121)) (lf 16712114405))) (node (node (node (lf 2483200005) (lf 1941725) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 92369916002344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 139654083887216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 101166076067876) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3211559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 1117004870861127756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249052438445024641036) (lf 8855392013067104190508) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136904835899593) (lf 1044949475108126776) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 783713206178758790) (lf 3473761) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025331) (lf 1080943082922835984) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 10403037198) (lf 119311307415701) (lf 119311307415701)) (lf 9372026984762366017710)) (node (node (lf 963870386419851410) (lf 13087637548) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 417835) (lf 139649520484396) (lf 417835) (lf 417835)) (node (lf 761931) (lf 9002902895471056437256) (lf 761931) (lf 761931)) (lf 69827109511223))) (node (node (node (lf 1543577607) (lf 3162371) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 94568939520044) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 8855355975473992138780) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 118758396592166) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743115) (lf 3359031) (lf 95117487743115) (lf 95117487743115)) (node (lf 129753983303844) (lf 131952334995552) (lf 129753983303844) (lf 129753983303844)) (node (lf 8117504253868195217548) (lf 9150503890549486485550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 1044949476047650886) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570207763) (lf 3375473) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508519) (lf 100066027552796) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 16510050422) (lf 65426781003847) (lf 65426781003847)) (lf 16175194321)) (node (node (lf 14832345237) (lf 13423370312) (lf 14832345237) (lf 14832345237)) (node (lf 4362592311) (lf 116560312827956) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 936830095883141134) (lf 1663131) (lf 1663131)) (lf 140204310421687))) (node (node (node (lf 13355901063) (lf 3293449) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 1116991674574110772) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 1116979577060065310) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 130854232637496) (lf 7449927751) (lf 7449927751))) (node (node (lf 7526974222789667537028) (lf 3260741) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 855780147877691534) (lf 109960827043856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422757064) (lf 954875276826345536) (lf 131955422757064) (lf 131955422757064)) (lf 15906726093)) (node (node (lf 10182981059645083369476) (lf 3506553) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 109961766567966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 6125057697579801018376) (lf 135804116164759) (lf 135804116164759)) (lf 1108019665060905138)) (node (node (lf 1294492) (lf 16107724912) (lf 1294492) (lf 1294492)) (node (lf 1144019320927797406) (lf 13690830912) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510338135) (lf 82473304375316) (lf 6510338135) (lf 6510338135)) (lf 66528440164409))))) (node (node (node (node (node (lf 155653) (lf 13872496543863466164280) (lf 155653) (lf 155653)) (node (lf 303139) (lf 17046683715) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 16643981376) (lf 175926223028280) (lf 175926223028280)) (node (lf 8523604055) (lf 101165002326036) (lf 8523604055) (lf 8523604055))) (node (node (lf 40133315338247) (lf 3244303) (lf 40133315338247) (lf 40133315338247)) (node (lf 10920940896786378424328) (lf 100066497658934) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 119311039013061) (lf 9150548917749667250206) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 118760409858116) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3227975) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 131951059927056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1144031961552699456) (lf 1728595) (lf 1728595)) (lf 132507057823917)) (node (node (lf 99516339626117) (lf 3359103) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 131951999451166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 8560027915313891016712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528305913909))) (node (node (node (lf 1335443) (lf 136905641238713) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 774708756708950046) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 131955623329876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 129752439291926) (lf 942183) (lf 942183))) (node (node (lf 900812293645844612) (lf 3522845) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1044936279962452104) (lf 139648916504640) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 630859) (lf 1144006672785342504) (lf 630859) (lf 630859)) (node (lf 62129453998121) (lf 135254426697816) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96216999387275) (lf 3539287) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412517) (lf 6715425569931664982032) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 9372026969911710318676) (lf 48933972254741) (lf 48933972254741)) (lf 69826572574767)) (node (node (lf 10256777044238822162438) (lf 1116999919636250640) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136351858475188) (lf 95669054717996) (lf 136351858475188) (lf 136351858475188)) (node (lf 12691900403601495457864) (lf 7305739390291907379208) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 136905641074869))) (node (node (node (lf 11074084997) (lf 14093884496544365527102) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553314) (lf 1144006675268616232) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217821732469624815622) (lf 6346436651858344083484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 127554355527716) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740152582149) (lf 3375405) (lf 24740152582149) (lf 24740152582149)) (node (lf 59926403915789) (lf 116561319559252) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 7527091332868290822190) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789159081) (lf 8781695115361749106744) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 149534722342920) (lf 3195235) (lf 149534722342920) (lf 149534722342920)) (node (lf 134702591025317) (lf 7822338300747308433424) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 12348489755) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1974385)) (node (node (lf 253979) (lf 12080144436) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 112161863598126) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 9002983960264349253640) (lf 680011) (lf 680011)) (lf 113039213253971786519461942))) (node (node (node (lf 4764852231) (lf 3293443) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 95668450885678) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 1144000075715575836) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 7231952430489609371686) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720901) (lf 3350935) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 139651063988320) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449698375) (lf 1080959575597514798) (lf 7449698375) (lf 7449698375)) (node (lf 15772246187) (lf 1108004269548552280) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 117658213859356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 972885279906660420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1085498367919587536)) (node (node (lf 10551960982613777399822) (lf 14227767363) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 139650057355316) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 101164599672846) (lf 6510321693) (lf 6510321693)) (lf 9372063017957968363734)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712130805) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 878296495806578716) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 13422559304) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 936849887495389204) (lf 8523603999) (lf 8523603999))) (node (node (lf 79791760605864921497911300) (lf 3490065) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 1116999922186387510) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 7822203205952626606120) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 127556637229126) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140973575) (lf 3457353) (lf 1140973575) (lf 1140973575)) (node (lf 7717953587) (lf 6420241635954756255760) (lf 7717953587) (lf 7717953587)) (node (lf 102158438002440724053245970) (lf 1144046255204073536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 15906676941)) (node (node (lf 810733704834072708) (lf 3473791) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558569) (lf 95668786282536) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 7969741112153366380552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13724918087123332661300))) (node (node (node (lf 872488965) (lf 136904835801273) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 89620801388574) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 131955757547606) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 972891878788366358) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3490079) (lf 1006739467) (lf 1006739467)) (node (lf 3154468875) (lf 954875276826345539) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 7822203208151649861676) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 7305793459875714990136) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96217938911371) (lf 3391835) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 9150395787665754980368) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 1117024657037197408) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523735087)) (node (node (lf 118209782145171) (lf 10940039198) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 109962706092076) (lf 499755) (lf 499755)) (node (lf 136903762026697) (lf 7305793433487435923464) (lf 136903762026697) (lf 136903762026697)) (lf 134705544077493))) (node (node (node (lf 13221601413) (lf 17114718431) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 819749701120606252) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044231) (lf 7822203199355556839452) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 7969822192339821985828) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888517) (lf 3359023) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532865973856059404) (lf 1144030864524427348) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121510062301381) (lf 95663954591790) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855486620552901755048) (lf 8781541999571487998020) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956873) (lf 3211625) (lf 9731956873) (lf 9731956873)) (node (lf 1098979476296319140) (lf 9150666003643397701648) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 13288824902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 202317723713644)) (node (node (lf 1269899) (lf 13087719478) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 131953073193006) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 101164465455116) (lf 1810635) (lf 1810635)) (lf 136905775538359))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 1144009973803499566) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745161) (lf 9371720695450234617886) (lf 57730333745161) (lf 57730333745161)) (node (lf 9003074085041038983332) (lf 972891879862108198) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479126669) (lf 3473729) (lf 112710479126669) (lf 112710479126669)) (node (lf 11142328850567594852366) (lf 86871082516496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1504253957554880526) (lf 1144013269855109172) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 62129722662957)) (node (node (lf 46731190509587) (lf 3309941) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 139648446742556) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 76974940848136) (lf 122610110881991) (lf 122610110881991)) (lf 111830139851395719213236274)) (node (node (lf 12819095695) (lf 14362894422) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 116560447045686) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 118756785979406) (lf 14832804045) (lf 14832804045)) (lf 9372063017957162926262)))) (node (node (node (node (lf 1335429) (lf 16712130777) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 107212853215260) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 116561923440716) (lf 1630403) (lf 1630403)) (node (lf 139652943757470) (lf 90170020102166) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 92918464454791) (lf 3293461) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160357) (lf 116559171977280) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 819747497601056808) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 15839395948) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 3359055) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308936883) (lf 6641611572038928285712) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 9150539935839179931724) (lf 16309215443) (lf 16309215443)) (lf 8855504637150434525356)) (node (node (lf 954862087519248516) (lf 1335363) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524816023605) (lf 109962437656616) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882133) (lf 107761266884616) (lf 66526426882133) (lf 66526426882133)) (lf 16443662549))) (node (node (node (lf 1409392645) (lf 1007723) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 1116999920575774750) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 16643981408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 7969741127546529169444) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3309861) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 1080976071694614604) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 918828887084367916) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915977) (lf 7969885253729721565240) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 783705509597364358) (lf 3375457) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593222676) (lf 9150404794865009737744) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 972852292208517128) (lf 134704470319301) (lf 134704470319301)) (lf 140203773485231)) (node (node (lf 118209782145159) (lf 11274838056) (lf 118209782145159) (lf 118209782145159)) (node (lf 516139) (lf 11543511084) (lf 516139) (lf 516139)) (node (lf 136354006204616) (lf 936857583271591944) (lf 136354006204616) (lf 136354006204616)) (lf 66528440377399))) (node (node (node (lf 7231862348606289805445) (lf 17114800369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 918828892922937388) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 1144000075715313692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 107763280150566) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 3391797) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 1080981571400237142) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 9371846805035894243374) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 1044949475913433156) (lf 1925227) (lf 1925227))) (node (node (lf 14026940553) (lf 3195245) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 94568469331996) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 15838961772) (lf 65426915254343) (lf 65426915254343)) (lf 16175194349)) (node (node (lf 10478164998020038606868) (lf 1597504) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 12080119860) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 7969822179145682452492) (lf 1826971) (lf 1826971)) (lf 136905775440055))) (node (node (node (lf 11208351879) (lf 3178761) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 954862087988478004) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 900806791725056030) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 118759604551736) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835717) (lf 3178821) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 98965710602256) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724066449) (lf 1080963973644025910) (lf 114912724066449) (lf 114912724066449)) (lf 16175177963)) (node (node (lf 46732801122309) (lf 3342711) (lf 46732801122309) (lf 46732801122309)) (node (lf 135801968418983) (lf 98966650126366) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 81372987424776) (lf 135804250415255) (lf 135804250415255)) (lf 16577880275)) (node (node (lf 10671595665) (lf 1597536) (lf 10671595665) (lf 10671595665)) (node (lf 12819226783) (lf 136351656640566) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 936849887092736014) (lf 14832738461) (lf 14832738461)) (lf 66528440393785)))) (node (node (node (node (lf 1335431) (lf 16712114409) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 954870333855924252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 136353133035596) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818524) (lf 108861718052886) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 110510650499205) (lf 3391773) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044936279962468516) (lf 131952334995520) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262138234951729288) (lf 7822338313941447966760) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642343) (lf 127557845188696) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3154239495) (lf 3391829) (lf 3154239495) (lf 3154239495)) (node (lf 8929043885775664726162) (lf 7822203192758487072784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 9372026965513663807564) (lf 1744981) (lf 1744981)) (lf 69826572574823)) (node (node (lf 30238650327047) (lf 900809545336029200) (lf 30238650327047) (lf 30238650327047)) (node (lf 136901614297269) (lf 11275075624) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332425) (lf 127552476479496) (lf 53332287332425) (lf 53332287332425)) (lf 16712114389))) (node (node (node (lf 4630683653) (lf 16376496348) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 900812295390167080) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 139654620758136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 107763145932836) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3260711) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1144026466477916236) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 1080958476085887020) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835899561) (lf 1062963873617641528) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 1116971880478670864) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 10403086356) (lf 134704738771093) (lf 134704738771093)) (lf 1080995317913796782)) (node (node (lf 963870385950048390) (lf 11677319203) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 98967723868206) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007709) (lf 972891877848842248) (lf 1007709) (lf 1007709)) (lf 66528440279095))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 127005338427527) (lf 1080958479508570156) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259987013) (lf 9150503880653881835548) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 127554489745446) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 3424567) (lf 112709673787531) (lf 112709673787531)) (node (lf 129753983303820) (lf 131954482479200) (lf 129753983303820) (lf 129753983303820)) (node (lf 8707800064226900869260) (lf 9371864819434403758126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 8560262136579375169606) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 10469507100) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 1071957874639224888) (lf 65426781003799) (lf 65426781003799)) (lf 16175177961)) (node (node (lf 14832345229) (lf 13691543628) (lf 14832345229) (lf 14832345229)) (node (lf 4362592303) (lf 117659824472116) (lf 4362592303) (lf 4362592303)) (node (lf 999920077649821850) (lf 82472901722126) (lf 999920077649821850) (lf 999920077649821850)) (lf 140204310323415))) (node (node (node (lf 13356032135) (lf 3326217) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 1144013272338382900) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 1144001175226941470) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 134152767569976) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 3293509) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664260774) (lf 112159850332176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912656949392) (lf 1080976068271767616) (lf 114912656949392) (lf 114912656949392)) (lf 15906726061)) (node (node (lf 10182981059645553156100) (lf 3539321) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653869361651925158) (lf 112160789856286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 90169080578056) (lf 135804653068487) (lf 135804653068487)) (lf 2007157)) (node (node (lf 10604478608) (lf 16644333688) (lf 10604478608) (lf 10604478608)) (node (lf 1441187619047702584) (lf 14227767360) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794719) (lf 6125057704176870785044) (lf 794719) (lf 794719)) (lf 66528306077785))))) (node (node (node (node (node (lf 155655) (lf 13872496543863466033208) (lf 155655) (lf 155655)) (node (lf 319523) (lf 17047249022) (lf 319523) (lf 319523)) (node (lf 175926223011896) (lf 17046683712) (lf 175926223011896) (lf 175926223011896)) (node (lf 6376054815) (lf 13959856148) (lf 6376054815) (lf 6376054815))) (node (node (lf 40134926016521) (lf 3375377) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168335525) (lf 107214598307894) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 9371909846634584522782) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 127556503011396) (lf 16577798375) (lf 16577798375))) (node (node (lf 25839664226315) (lf 3260743) (lf 25839664226315) (lf 25839664226315)) (node (lf 1466419) (lf 136349106503696) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 131948912312384) (lf 5839167571) (lf 5839167571)) (lf 16175177933)) (node (node (lf 117108525670533) (lf 3383707) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 136350046027806) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 91268592222216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13724918087124272316500))) (node (node (node (lf 1597587) (lf 16712016089) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 783715955963707422) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 136353669906516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 130851950936086) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812294115631238) (lf 3359007) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1400875) (lf 139651063988288) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 9372062974519473537064) (lf 5167996939) (lf 5167996939)) (node (lf 66527500509225) (lf 135255500439656) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87420906365063) (lf 3211609) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638464533) (lf 7527082309176361648144) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 9372062998708729348180) (lf 64327403610133) (lf 64327403610133)) (lf 7584210991)) (node (node (lf 10256777044239291965446) (lf 10940022812) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136351858475176) (lf 98967589650476) (lf 136351858475176) (lf 136351858475176)) (node (lf 119311441764553) (lf 936849886690082824) (lf 119311441764553) (lf 119311441764553)) (lf 16443547861))) (node (node (node (lf 13221568645) (lf 115457101795695841518534718) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 783720904101576748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 774704904257503260) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 134151425392676) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 3391789) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068316684945203691532) (lf 1080980469741125716) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886871749) (lf 819750796135940142) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835670185) (lf 936857587298123844) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 149534722326536) (lf 3309923) (lf 149534722326536) (lf 149534722326536)) (node (lf 134702591025301) (lf 9150503874056812068880) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 12349300792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 62129856946281)) (node (node (lf 1286299) (lf 13087703092) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 116559910174766) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 90169349013516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 113038991888536552793096246))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 107214061174830) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745221) (lf 9150666010240467468316) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 7969822193439333613606) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3375425) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142112669538808283150) (lf 1144046257687216240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449698319) (lf 1116988373153349678) (lf 7449698319) (lf 7449698319)) (node (lf 1071986469458493610) (lf 1108013065641574504) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 10469769244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 114362497417243) (lf 119311441748167) (lf 119311441748167)) (lf 1990771)) (node (node (lf 10671546511) (lf 14228676692) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 12214337590) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 107761669537806) (lf 6241820749) (lf 6241820749)) (lf 9372063017957968363702)))) (node (node (node (node (lf 1106053) (lf 136905775554793) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 783715955829489692) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 131954818023496) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 8781478922788425629716) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205152082650513412) (lf 3522833) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128105521160359) (lf 1144014371850010678) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668971721) (lf 783718700582027304) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 135253218738246) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 3391821) (lf 25840603766799) (lf 25840603766799)) (node (lf 7717969971) (lf 774698305040252944) (lf 7717969971) (lf 7717969971)) (node (lf 14430150867) (lf 1144050653250650176) (lf 14430150867) (lf 14430150867)) (lf 15906676909)) (node (node (lf 954848892909928580) (lf 3506559) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023607) (lf 98967321215016) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 8560036922513145774088) (lf 1777753) (lf 1777753)) (lf 16712114419))) (node (node (node (lf 1409359877) (lf 9187586568371679461560) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 107212987432990) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 136353804124246) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 91270471270436) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3178789) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 954875284275494988) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 783720899605282860) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205487591464) (lf 936856486981173304) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 96217938911367) (lf 3490139) (lf 96217938911367) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 819734301314039824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 1144050653250650208) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192090799)) (node (node (lf 100615985488007) (lf 10603749406) (lf 100615985488007) (lf 100615985488007)) (node (lf 499739) (lf 112161729380396) (lf 499739) (lf 499739)) (node (lf 119311374647496) (lf 936856483759947784) (lf 119311374647496) (lf 119311374647496)) (lf 9150688575524852891828))) (node (node (node (lf 11074183301) (lf 1148553160883421374) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 94568939257900) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575462789314) (lf 783712103512260636) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 8560118002699601379364) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932933) (lf 3457327) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068532865973856010252) (lf 1144030866671910996) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306155323589) (lf 1116988373153087534) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 9002902928456405270596) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114908697059465) (lf 3309929) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098979476296319124) (lf 9372062961325334003728) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834291348) (lf 1704091) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 202317723713640)) (node (node (lf 1286173) (lf 524323) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 136351119769646) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 13959790604) (lf 1810587) (lf 1810587)) (lf 140204444672215))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 819754099167117364) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098123517960) (lf 9150395795362336374814) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1892455) (lf 107764488110136) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 3506497) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142328850567594819598) (lf 92368640737296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1504262754990112782) (lf 918834384642506806) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 62129722466349)) (node (node (lf 46732801122323) (lf 3252619) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669479) (lf 92369580261406) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 78074452492296) (lf 122610110881943) (lf 122610110881943)) (lf 16577896691)) (node (node (lf 14966579343) (lf 786467) (lf 14966579343) (lf 14966579343)) (node (lf 12819292335) (lf 117659958689846) (lf 12819292335) (lf 12819292335)) (node (lf 1810645) (lf 127552879132686) (lf 1810645) (lf 1810645)) (lf 9372058511608756486326)))) (node (node (node (node (lf 1597573) (lf 16712130745) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 900827138327379996) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 117661435084876) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 91269531746326) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110510650499207) (lf 3277079) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447385737) (lf 117660831105088) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 92365419708456) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 15973613678) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497675) (lf 3457359) (lf 2080497675) (lf 2080497675)) (node (lf 12282388627) (lf 6715398548333900709904) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 9371900864724097204300) (lf 14430134419) (lf 14430134419)) (lf 1957999)) (node (node (lf 1237015) (lf 10939924496) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 112161460944936) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348809) (lf 108860778528776) (lf 53332287348809) (lf 53332287348809)) (lf 16443662517))) (node (node (node (lf 2483134469) (lf 2007277) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 1144021518340046878) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 17046683744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 8560036937906308562980) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3326245) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 1080976068271767619) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 963864884029161516) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915945) (lf 8560181064089500958776) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 783713206245908618) (lf 3408225) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740197) (lf 918813493921579024) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 972852294557827080) (lf 117112149942421) (lf 117112149942421)) (lf 140203773452463)) (node (node (lf 819742003734659206) (lf 11543085091) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516123) (lf 131952938975276) (lf 516123) (lf 516123)) (node (lf 778333) (lf 7969885227341442498568) (lf 778333) (lf 778333)) (lf 69827109511271))) (node (node (node (lf 1105927) (lf 2040049) (lf 1105927) (lf 1105927)) (node (lf 127004935774343) (lf 918841537910636588) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575395639430) (lf 7822338307344378200092) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 108862791794726) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136196747268) (lf 3424565) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 1117010368419266646) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 7822338317239982850094) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 8560262135479863541828) (lf 7449976939) (lf 7449976939))) (node (node (lf 936828446616682632) (lf 3244397) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508531) (lf 95667980976156) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106488855) (lf 15973179502) (lf 48934106488855) (lf 48934106488855)) (lf 16175194345)) (node (node (lf 10478164998020038606860) (lf 13423108168) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 109963242962996) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 972891878117277708) (lf 1728715) (lf 1728715)) (lf 136905775308983))) (node (node (node (lf 13355835527) (lf 3211529) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 98966986031156) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 954849988058808350) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 127555697705016) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552966797) (lf 3195205) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 100065222246416) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579089) (lf 1144014369366736950) (lf 132505178579089) (lf 132505178579089)) (lf 132507057873101)) (node (node (lf 10182981046450943836164) (lf 3424633) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418967) (lf 100066161770526) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 6789068426640514777096) (lf 135804116164807) (lf 135804116164807)) (lf 16577880243)) (node (node (lf 10604478608) (lf 16107462768) (lf 10604478608) (lf 10604478608)) (node (lf 17114325167) (lf 139650191573046) (lf 17114325167) (lf 17114325167)) (node (lf 1810589) (lf 7969822180245194080270) (lf 1810589) (lf 1810589)) (lf 66528440295513)))) (node (node (node (node (lf 1597575) (lf 16712114393) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1116999920441557020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 139651667968076) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818520) (lf 13959872534) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 110512261177481) (lf 3440925) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 131948912074816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769480) (lf 954855486422417448) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642341) (lf 129756868477016) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3154370575) (lf 3539285) (lf 3154370575) (lf 3154370575)) (node (lf 1482805) (lf 8855220860888101011472) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 8855401042256591503444) (lf 64327135158341) (lf 64327135158341)) (lf 7584211047)) (node (node (lf 47832447049751) (lf 900827137522073616) (lf 47832447049751) (lf 47832447049751)) (node (lf 136901614297257) (lf 131952670539816) (lf 136901614297257) (lf 136901614297257)) (node (lf 66526963769429) (lf 134149546344456) (lf 66526963769429) (lf 66526963769429)) (lf 16712114357))) (node (node (node (lf 4630814725) (lf 2089087) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 918826693899681832) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 7822131141761518780444) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 108862657576996) (lf 1925283) (lf 1925283))) (node (node (lf 24740152582155) (lf 3309863) (lf 24740152582155) (lf 24740152582155)) (node (lf 24741897609229) (lf 1144026468625399884) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601153036) (lf 9150666019036560490540) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 128108474212521) (lf 1071971072872398904) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 1143993478645547024) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 10403102742) (lf 134705007206597) (lf 134705007206597)) (lf 1144046262788374702)) (node (node (lf 963870386419851398) (lf 11678277678) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564851) (lf 100067235512366) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 1044949471886901256) (lf 761883) (lf 761883)) (lf 66528440148023))) (node (node (node (lf 4764803079) (lf 3195139) (lf 4764803079) (lf 4764803079)) (node (lf 127005875298439) (lf 1144008874291871788) (lf 127005875298439) (lf 127005875298439)) (node (lf 40136939708425) (lf 8855392004271011168284) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 130853024677926) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049483) (lf 3359035) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 136350381572192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 8855392014166615818286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 1044953874765250648) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 109961632350236) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 1107986671658254392) (lf 65426780905495) (lf 65426780905495)) (lf 132507057856721)) (node (node (lf 990878240020267148) (lf 13690830915) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 12080382004) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 90169483231246) (lf 1810525) (lf 1810525)) (lf 140204310323383))) (node (node (node (lf 7305658333200028598407) (lf 3178765) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 100066497396790) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906183) (lf 7822338308443889827870) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 135252279214136) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980976582794) (lf 3342661) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071952929991475342) (lf 116557896908816) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131955422757008) (lf 1144026463994478656) (lf 131955422757008) (lf 131955422757008)) (lf 130307900154029)) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 116558836432926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 6789140484234552836104) (lf 122609976533143) (lf 122609976533143)) (lf 66528306159701)) (node (node (lf 1294480) (lf 16643981379) (lf 1294480) (lf 1294480)) (node (lf 1441187619047702584) (lf 14362001472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 6789140490831622602772) (lf 8523620447) (lf 8523620447)) (lf 66528306077753))))) (node (node (node (node (node (lf 286727) (lf 13872496543862660726840) (lf 286727) (lf 286727)) (node (lf 352291) (lf 756694358065217564) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 116561655005256) (lf 1597507) (lf 1597507)) (node (lf 1040479) (lf 135249863294996) (lf 1040479) (lf 1040479))) (node (node (lf 9740061023700435124228) (lf 3408145) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92919941079177) (lf 1080963977066709046) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 1116979577060327454) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 13960265798) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973579) (lf 3293511) (lf 1140973579) (lf 1140973579)) (node (lf 3691421747) (lf 139647641436176) (lf 3691421747) (lf 3691421747)) (node (lf 7718215763) (lf 136347495694400) (lf 7718215763) (lf 7718215763)) (lf 16175177901)) (node (node (lf 117110136348821) (lf 3408255) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 139648580960286) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 6789149491433807593480) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13724918087124272185396))) (node (node (node (lf 7158066364012550996100) (lf 16712016057) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 783713201077731358) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 139652204838996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 134150485868566) (lf 1892581) (lf 1892581))) (node (node (lf 900812294115631236) (lf 3440927) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3154485291) (lf 918844288233209928) (lf 3154485291) (lf 3154485291)) (node (lf 876619) (lf 6715398563727063498796) (lf 876619) (lf 876619)) (node (lf 108807751488355205487820840) (lf 134156391448686) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 96216999387271) (lf 3277145) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864357) (lf 7822230214356251344912) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045637) (lf 1144031961552781398) (lf 64327672045637) (lf 64327672045637)) (lf 8523735147)) (node (node (lf 100615985488019) (lf 10469531676) (lf 100615985488019) (lf 100615985488019)) (node (lf 136351858458792) (lf 100067101294636) (lf 136351858458792) (lf 136351858458792)) (node (lf 136903762043093) (lf 7969822176946659196936) (lf 136903762043093) (lf 136903762043093)) (lf 16443547829))) (node (node (node (lf 10000375941) (lf 17114783983) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 878297596391964716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 8855211860285916020764) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 135250937036836) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 3457325) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532865973856059428) (lf 1080980471888609364) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 112713566560397) (lf 9371765740242601426990) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 7969885260326791331908) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 79724190736521) (lf 3342691) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 9371864802941729341456) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 12349038648) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1657386792662171752)) (node (node (lf 1302683) (lf 12215148598) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 117659421818926) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 91268860657676) (lf 1827037) (lf 1827037)) (lf 113039213253971785714155574))) (node (node (node (lf 4765048839) (lf 3326211) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 95668451147822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 9372026939125384740892) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 8560118003799113007142) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787525) (lf 3408193) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142328850567594852390) (lf 1144050657881211000) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449665551) (lf 1144009971320225838) (lf 7449665551) (lf 7449665551)) (lf 1941613)) (node (node (lf 1220629) (lf 3506547) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 131951865233436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415315) (lf 118761215164443) (lf 135804250415315) (lf 135804250415315)) (lf 7986913395)) (node (node (lf 12819095703) (lf 14362632278) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 109963377180726) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 108861181181966) (lf 6241820701) (lf 6241820701)) (lf 9372063017957968232630)))) (node (node (node (node (lf 1138821) (lf 136905775554745) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 878297595318222876) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 136352864600136) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 936857584076898324) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205152083120300038) (lf 3195157) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 128104447402121) (lf 1144021519950659638) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013001) (lf 7822230227550390878248) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 14497218648) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080514063) (lf 3457357) (lf 2080514063) (lf 2080514063)) (node (lf 12282405043) (lf 7527046280379342618640) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 7896161336625625464904) (lf 16309199059) (lf 16309199059)) (lf 130307497500845)) (node (node (lf 954862087519248530) (lf 3539327) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524279136297) (lf 100066832859176) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348821) (lf 9076545756577952743432) (lf 53332287348821) (lf 53332287348821)) (lf 136905641320661))) (node (node (node (lf 2483101701) (lf 1040507) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 89620801650718) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 139652339056726) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 6789149506826970382372) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3195173) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 112156629106755) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 7822230229749414133804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404873) (lf 8560172056890246201400) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6420178585566483398790) (lf 3539291) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 7527091316375616405520) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 747672313188892680) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507192058031)) (node (node (lf 118208171532423) (lf 13087522846) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007677) (lf 116559775957036) (lf 1007677) (lf 1007677)) (node (lf 136354006221012) (lf 7969876220142187741192) (lf 136354006221012) (lf 136354006221012)) (lf 2023543))) (node (node (node (lf 13221666949) (lf 2089209) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 107213926957100) (lf 127005338443943) (lf 127005338443943)) (node (lf 963880284776317062) (lf 7822230220953321111580) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 7305793448880598712356) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217674757) (lf 3506479) (lf 42334217674757) (lf 42334217674757)) (node (lf 95119232770189) (lf 117658683703382) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1144009971319963694) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 9076689904751377694788) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14026940559) (lf 3342697) (lf 14026940559) (lf 14026940559)) (node (lf 1098977826827436180) (lf 86871887822876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 14496784472) (lf 1761367) (lf 1761367)) (lf 202317723697256)) (node (node (lf 10478020865789331144716) (lf 1335360) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 139649654702126) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 118756651761676) (lf 1827027) (lf 1827027)) (lf 140204444672183))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 918833285130903604) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 7896026205547059920926) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 108863999754296) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049477) (lf 3522881) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 94567664025616) (lf 96218744414351) (lf 96218744414351)) (node (lf 1504262754990080014) (lf 100062001102902) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 13429734148749317144620)) (node (node (lf 29139004465157) (lf 3277175) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 94568603549726) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 6051198663690790535176) (lf 135804250415303) (lf 135804250415303)) (lf 16443662547)) (node (node (lf 14966841503) (lf 1335392) (lf 14966841503) (lf 14966841503)) (node (lf 12819292319) (lf 12214599734) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 134149948997646) (lf 14832803997) (lf 14832803997)) (lf 2039929)))) (node (node (node (node (lf 1138823) (lf 136905775456441) (lf 1138823) (lf 1138823)) (node (lf 29140078338053) (lf 918823944650850332) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 13690994764) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 101165136543766) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111943) (lf 3326231) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160329) (lf 10939531328) (lf 128105521160329) (lf 128105521160329)) (node (lf 7969930299079227113608) (lf 1144006672785080360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 16376266868) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154239499) (lf 3539279) (lf 3154239499) (lf 3154239499)) (node (lf 16308953267) (lf 783705504295010320) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 9150548943038434689100) (lf 16309182611) (lf 16309182611)) (lf 69826572574827)) (node (node (lf 30238650327059) (lf 13087408144) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023593) (lf 116559507521576) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769431) (lf 13959757832) (lf 66526963769431) (lf 66526963769431)) (lf 134706483601589))) (node (node (node (lf 4630618117) (lf 2007261) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 774711505823563816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 136355548954736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 9002758795676143108132) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3162407) (lf 13624500363) (lf 13624500363)) (node (lf 15771984011) (lf 1117004865827602499) (lf 15771984011) (lf 15771984011)) (node (lf 12249124504285601153092) (lf 1080958476085624876) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 128108608430249) (lf 972891881070067768) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 783713206245908614) (lf 3440993) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973740181) (lf 954842291477413904) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 10403020812) (lf 134704738771141) (lf 134704738771141)) (lf 1144046262788374758)) (node (node (lf 963857191810515078) (lf 11544059948) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007679) (lf 136350985551916) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 8560181037701221892104) (lf 761939) (lf 761939)) (lf 69827109511255))) (node (node (node (lf 1006706695) (lf 17047683312) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 954857684640227372) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 7896125283639350624284) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 13960003622) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720907) (lf 3522869) (lf 86321394720907) (lf 86321394720907)) (node (lf 95119165653132) (lf 1144031966183538774) (lf 95119165653132) (lf 95119165653132)) (node (lf 8707854109071898132676) (lf 8855355985369596788782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133265261412394) (lf 972891882009591878) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 98966515908636) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 16375832692) (lf 65426915254295) (lf 65426915254295)) (lf 132507192074449)) (node (node (lf 10537312397) (lf 13422362691) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 112162266251316) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 81373390077966) (lf 1728667) (lf 1728667)) (lf 140204310421719))) (node (node (node (lf 11208417415) (lf 3227913) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 1080962877555081268) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013063) (lf 1080950779504230430) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986864231) (lf 129754720993336) (lf 7986864231) (lf 7986864231))) (node (node (lf 6346382602072256233604) (lf 3227973) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 9664200720) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178546321) (lf 1080973869248479296) (lf 132505178546321) (lf 132505178546321)) (lf 132507057873069)) (node (node (lf 10182981059645553156114) (lf 3449251) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 135801968320663) (lf 10603724830) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 82472499068936) (lf 118211661586583) (lf 118211661586583)) (lf 16309182643)) (node (node (lf 10604478608) (lf 16107044931) (lf 10604478608) (lf 10604478608)) (node (lf 17114325151) (lf 13422362688) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 972891878251495438) (lf 1826911) (lf 1826911)) (lf 66528440295481)))) (node (node (node (node (lf 1204363) (lf 16712114361) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 1144003926019784732) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412128261) (lf 117661971955796) (lf 46734412128261) (lf 46734412128261)) (node (lf 193520556802136) (lf 118757322850326) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 756683911430455428) (lf 3473693) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118005452542083208) (lf 131954482479168) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443753096) (lf 1080956277062631464) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 130856380121176) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81604190059559036492267526) (lf 3359063) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638579221) (lf 9150368766067990708240) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 1144030862041153620) (lf 46734814781461) (lf 46734814781461)) (lf 62129856897071)) (node (node (lf 10256777031044682629126) (lf 918841536031588368) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136901614280873) (lf 136350717116456) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426865737) (lf 135249057988616) (lf 66526426865737) (lf 66526426865737)) (lf 136905641205973))) (node (node (node (lf 9463472261) (lf 14093884496544902529118) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199943) (lf 92369916264488) (lf 30239724199943) (lf 30239724199943)) (node (lf 5839069255) (lf 711654509474201628) (lf 5839069255) (lf 5839069255)) (node (lf 1990851) (lf 13959987236) (lf 1990851) (lf 1990851))) (node (node (lf 24740957888523) (lf 3326247) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403964965) (lf 963886881576763476) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285601103884) (lf 9372062976718496792620) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 136905372803273) (lf 1098992670636671032) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1224988445433233416) (lf 3539297) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322573461) (lf 7527172381168909221904) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 11007123492) (lf 121510330671253) (lf 121510330671253)) (lf 1144046262788341934)) (node (node (lf 7896026205551422750854) (lf 13087653934) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 11677466670) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 8560262102494514708488) (lf 778323) (lf 778323)) (lf 69826975260759))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (node (lf 6715398561535624495238) (lf 1144021519279570988) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745223) (lf 9150539909450900865052) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 134151559610406) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093899) (lf 3391803) (lf 112710479093899) (lf 112710479093899)) (node (lf 129753983254668) (lf 136352529055840) (lf 129753983254668) (lf 129753983254668)) (node (lf 8707854107422429315212) (lf 8855401021365870575662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 1062968273274765400) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 112160655638556) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 891820483057057819) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16175177937)) (node (node (lf 1302559) (lf 13691805772) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 131953475846196) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 91268994875406) (lf 6510321749) (lf 6510321749)) (lf 140204310192311))) (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (node (lf 10920724715757726105608) (lf 107214598045750) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 119310502125705) (lf 7896161313535881281566) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 108864805060676) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980775231620) (lf 3162439) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260750) (lf 117657408552976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131955422724240) (lf 1144030862041055296) (lf 131955422724240) (lf 131955422724240)) (lf 16175177957)) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 117658348077086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 7231862342004387381256) (lf 135804116066455) (lf 135804116066455)) (lf 66528306159669)) (node (node (lf 1278096) (lf 16644595832) (lf 1278096) (lf 1278096)) (node (lf 1441187619047702584) (lf 786496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 91269397528596) (lf 6510338079) (lf 6510338079)) (lf 66527500640313))))))
set_option maxRecDepth 524288 in
private def p35628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6416e4009800e1a541068413089e020c09d805900b6017402b80551bb63dc4712845508ee11bc17b854f1c3e38647ac8263026e04cc21081ed001e007c6fc837306da0e64004858486e7113c02c80831c3e153c2108df900ae376c02a813b05ee04cc059801f001e04dc0f681eb1a7a14f41b983c88a7b0df42c2830f001314340c840078d2a0834209844f0276016402d805d00ae01546ed8f711eea115423b846f1c42153c70f8e1900123d6409b813304c602cc00380818ffe1fd470b836d1c51001e22780590106020471080071bf2015c6ed81eb1a7a22d4709828511210026227805900ae376c040808305de0bd400487ff0fea385c714836d124900263378d3d041a3cf400488b5084212d42908e131bf2388c713804d068e197c11b824b079205747c445338a6614f42ed444f80b601742278e55089e017402b8de700aa04ec227805d1a963c247c6457d8f8a1884355444f80b6113c72b844f00b6015c2be8dde801300240008f3a8afb113c09d805b00aa07947ba8f391f1604c47c3801f036e15f42bf85770bb6396472d8e610fea01540f2813b0262007c0db854f089e020c02d805703ee07646ff84211f2d3e5618b83c89eff17ac26e4ee5861e0dea6f8c04f0321249e4938eb71d721fd47604927924e3b743fc8ee4924f1ffc3fb8ee290c315c422a45a390c2249c2d1444f80ae113c6f4813b1f1a015c2278de91a9a0bbc17a8f9b089e015c02a8f949bcb056c0dd4dd7879a3bda227c13b00ae01547bf8d391bae113c6f24dd780ae3dfc34a80810106104c02a8f8308aa15fc6eb8df09eff04ec02b80551f1a3dfc784c2ef05ea3c247cdc37107913e2e2098f8a9f3310441058051004d132e28685da889f11bc2098f83089e189c318857d0aee132c2ed84c1095e003c21b44cb899613ea7cbc4131ca635046ef846f03ca04c47c38f83089e003c313857d0aee10dc21c85eb0bb53e5609d8f091bd105e6002800102f1223e4bf888e9f2721944b54f918cd2014421b4f8f926223ea46bc1e5036a007c09744218a460014000842082f305e446b85a2915f25fc4574f8d83ca04d27c5c57108ee113a7bac4791ecb1a1c7c14def8ae211dc229492588320204041813b00b2016c02e805700fe01547bf8def1c3a386c70a8ddb1ee20bdc17782f508ee11e47b28e251c3e38840038df911220a1470988b50fde1fec1d183451c4d224602c8e2100fe385c1518925009a146c2908e27068e06440bac15d0791001e3248009000e00140008523124a109470b88f911f60a1443088651c2622444598175018a086a6f7c081010604ec02d805d00ae01547848de71bbe104c34a8f8308aa15fc6f88de91baf0024003800108ee11e46f58ded0c9219c47ba87f501921aac4a5885f115e23d410d84251bba146c29185211bae37bc0ad8f4f809a0d1c0c84f0983ca3c2245ac66f0c92001c0008f4f0d5603244a7821b10d321a445a40b9839602e2492c0090002192433787ff12493cee32489258d563cec21244218b461084492897f018e223c0ba4f898ee20c6a7c3c0b502613e16209844e9f07104c2284f719c36104c7b84f818d1a1a5417d4f65841a3d927b7c4131edd3dfe79c8d389ecb09943448695093522967b288a49efb1c5417f4f7b90da22a27bcc6630e253c26098801f0369245678489149eef1b6439b4f758fea19c479e4f7384ce1a3c349884c9ee3386c70a8f6f8d2a11427b6c69304c93dae10682669ed3056c0da4f67839a07fa489c9131ecb26144994f63830a05fc0134f61855a0bfa7afc5eb0a893d7620984549eb7104c34a84549eb3083434a82669eaf0ab438382da9eab1c547a9c6e70e953d46286854a90ff25b443f4f4f8cde3cf27a0c985122525564b6895491af3d04447487190e2235a7a6c97f11e93d2e34a8264923f261448f4f49913624d2436c86d122923164c088c49e8f24cc30d492190d624827a2c8fb126222ca7a1c5f109bd108600480010842168c47a8f4192fe249279fc8d512ee227279ec0090002192421186ab1e7723d44bf894a9e73071c0e581309e6f25643a54f358d161cda368c2ad05f51b3e36786270da13cce31986390e6d260e31386290e6d25664c1898512b13cc60c484310a993cbe3a5895d90da2572796c82f0c0e1c8441f4f2b87060f0c1814f29841e08441e44f27855a0b6a77bc82f0e423bda792c71110753c8e350874c9e1f0f647874f2190da22240a04f1f91ce226e4c0889a911723b40a0886f90de222a78ec21f05ad3c6e47388d39302234a4cec415082e176a4cdc99d1336009a78cc5930a0a14ba78bc30f1e2b0ab41e44f138a06176a788c7bd1e1f0c1c1b24f0d8cca10e245bc8ad0e7f25f445b473d8e7a18c439f4135826a005c09b4f0b931e25061fe88ef90e223ba468c87111a1216e42d89410c493c1678288429e13257c4c54f0785d63c164c588cd92be2332465c98511953c0e28685469e0309f43a74eff91ca3bf64c288a49df72634455c93d11553be64c289829def0f7c30388431deb1004779c983130a2392778c3db1ddf0f3c0e08401018a23b40ea88a190de2282443c1c1018a07540a0889b1302221a202c5fb0c35100e20283a908053bb60e085e3079e074a775c1c30bfe0f740f04ee98e4a1d3230fc4a909ad187630f85b50c393b9e37283c70bb5) (ReplayFast.packedGroup 6 0x3f1210dc64f0435376e20a8dda9c431824710403984f200e26f3c4111bcd113e208844e826f01e409b44218d1210820b2c1c902c90ae610782b884c708341314261841a0982257c415095d07760e281dc8473082c11c4237841608da11ac20b0469097e106825e886b104421a443b882210ea229c41308a50c6e108831a8a33105c28c41f1838e07c221bc411086d10ce20884329edb01dc7b6437380ee0dca7acc07b1eb13e462088f909e4b17c4792504787860efc1bd50458f36215a123c675040a3e84123504388ea3e0a7f0c03b1fc141063468f8292e319844b84f1787da3c5a81cc15b207140fe18e8190a07b01b41459002917f238c45f503b87e607f281cc377037540de0ad8f09004e03ac2f984ab09b9108e01b80c9084540d60078132a04b1a2c81250338db2190a7d0cfa10d553db610683771ed940c6106836d0d260982801c20d200540be41485b0a05b14ac815c9351237260448d4fe1881219247f0502980620232810cf1f07f514fe205902082c71dbc2ed81630a3114d629f85348afb19c42be442588121092813c205048d409642387e2929f04f4045426780ee08341bb82668afb253c4b9857ca04700b404650218aaa110a80fc0b10bb5407603a8f5c9fef3fdc48d50038d26400a7ecc6d9108e1cda430c4130d2a21827adc4290b5d15ee03d8f5a8aeb15ec2ba496d80f23f623f9c5eb0a8d19fe138805b0cfe1fcc4b648b58bfa22d280dc59b184925fe3aa86c692a725fc4a9488192fa220245dc05d02ae0d7c2ae88bb1ff1406602080a29feb196c29c8ff491bb261446e83baa00b1d543439004a02f1db43f1489791c6225a483c767120d405632b86d90ea21c4a806c6390e753e4e02080a088a3104c343848108a13d2e1068f4a92db023c3b387c51f2622fa2a6c041013d15262a485c90a99240e033900c9107240c4b68883023d10e62088438a02717542e88580a01300fc0a8809e8123122c04849718822012c8044907920e25c43e2501186de0e92807c337079140367f88fed011f081404741a382ae068a7ecc687082611f47ec500b8c6a18dc0134fed9fda241a47ac8f512fe21d4046500989aa10da802c65b200915d62ba85daa00f075c02380f89f5b01747f84f9391c625ca4a1c97f128618924b8c93112e10996106826491f700c42908fe90f0b1e147c988fa8123196c366408f8cfe3eb2000c08f00020242802c4730d8d400e1b68264a003102401884249fff1b6439d4ffd8ea21a0c39d4ff588223fd23e3c75b0d911f0e15a83c88c471f1c31187c29ff700c47f44ff5809e3fd27fcc2050d02091a1b9c68906e53fde4c089350c2d3fd624484389fe7102c1028681048e110c1a9854f0fd13fc6205867d0aa6110a7f7cf4d12013fb649888bc9fd7174426b456d8ada15a42ed4fe9881219442908424969b211c3f3458996961c845a645878b0e173c2c44fe780f63dba7f2c50d0b093f8e3b686650c853f8629184249e1b1044786419f8816110c0cf889512093f7e2aa8c089fbb19f42ae844290f324c443c438180d6028a1bfc37f077a0e020a3c03f028e3ee27edc65910461b3201cc20300711ab6102835904e6091c7d086ac9fb315c42294fd7802200340da4fd59f460232226c413089922ee0d188bb112b255c44a4fd380ea11427e8c22503120d427a5c07b1e953f3e242865b0d8d06f601f809f002e03ea0dcc1bd003206e27e5c3911f9508ce105804904653f361ee85ff1c493f2e5f0839717a53f260ad818a918f257c46348c991e223227e3c2a705d53f1633482388a6b14d42ed4fc3834e05841a783a29f830fb41bc4ebd82b606da75dceb91d7a1d1475d4fbf9dc23b743a28ede9e0b0bac4178f048437080c01a82c304353ef60ad81909f77061c1a64fb9815a03ea3f5c76d0f591f9e3f386330fd53a4e7498e950e8a3a42133c69304cd3ede09982af015a0b7246dc97711b53ed63de87b717e93ece34588470fc93ec605680f89f3f143c3bc48919f3e3a42432c86511213ebe10782af004d3eb61ac82469f57006c32149698816019c22148b19162255c4b44fa9861e0f227d3c04f03193e96106868f0c853e8e39f88729f431cfc4a448ff91fe25f44394f9f9d2e1fc474c4f9d8c861dcc2ed4f9b8d061b227cbc3db07f925d61e783fe90d721ac4ba4f8d8812108a7c5c97d11fd3e262e685d909b13e1e101821a9ee301ac0504f3d9e2a1cea3b7c76f0bb500e6192864b0072087279dc64908ca1aaa784c15b03193a961f9873c8203128c2f084b881fb03f400781009c4b384c30c4e238bd610a426c4e2183860f9c08e81e29c371e943c986429c33186c709c401097f24ec49e88ec897712ec2dc84be9bdf177c2cd8614832717b43cd883a831f158c49088a6814f063c0088192814b029c00680a49bcf013c21a485f90ea2176005885f10b9376e36f84ae924b15e42ed445580f2115245ac61b1086224e77c893288ab104c2bf869108a9224674d8e750ff23a92432c8651ce61fdc75148658ffe1fd473e453d87ea2132227c65b0865108632e82890d950dce106836b051a099209bc4131bdd001e02c805d089e386c2278059000e3872040c53b0b5d00264328892800f113c02c805b1c2a113c02c805b00ba015c02a80070012376c7b88e251eea11dc17b8e211c3e02047ac40838e76)) (q (ReplayFast.packedGroup 6 0x8e217ec301077e0bf28b4c70509ad459e2828918a2cb092c1bf51018496411c17d4f07872644022e2c8ef0b890ff61fe88c39de62102422c72b1e0e2112172c8c311960b928b1c69304c1458628a8164a2bf232c461515d80e6097a8adc2a7023a0baa8acc3eb0c16210a8abc6a1101121c64388808a2ab39dc41a8e7aa2a70f4410a839506654546331823491a30bac46884eca29f1dcc28c514d86d601dc7b44f7d8eea431a467c1031ef922ae17588ab119d452e1dc832ea2930c1c1c4832ea28f232c17551458bbe167430a51438cce198c41d50e18bfa43828a0c59d0a5d44fe15382caa27b059c296513b894612f22b1c5050b26158a89cc3df0e4244de3038f3692f71ebc1c1487190e225ea89ac2571f8144ce20f841d2263218c49446f78e061bdc321510b8c06442a889c3df10814436303910c9d870d4c11e838f1cce444c76149798c2a238c4bc512781ca449a897c2ad07ea0bfa896c60907d64432895c39107f944a63918842a24f03640135125843e0a62891c30f069944862e884dca23f136488ec6610871446e1288378a2331c8479b5117894612da4acc9590e8d445611d8362a2271a3c13051119df2210a48ec26d1cb5228e451891ca21f23bc4bd510d8e42210a885c7b710814426350874ea20f20d416c5105843e0d2a881c50d0b0544063c18804a1ff08f41b150fd894613b287dc073004d43e63918f36a1ef1c2487ac0ed05b53cde79b8842a1e73dec27647ed8d161fb2878c5970c3943be1f588411df6078a876c607094643a2875c72b108543a6421891509d9439e402886b13112386470898ca1cb1f0442050e387ca43863dc8840a1bf04a417f50dd8d120982468c8d1122d436e487889ea1b312bc2ed50d7809e25da86ac1950f5e0df2869c24b05f1434603c8f8491ff016c2308681011a23fc22150cf8cba43360218234a1971d5c4128fcea1933ea43d650c782ba0c6a834c07320d1057e0af818aa18b01cc14e50c3916621e4000c0010119430603a90409fc714a47f1496580e6259285fc6750ffe3cea806c633201942f602482348cd32394200456b8cd215aa81fc655207d42ee0248154a1730f2485bc771063542d603b836b04c942ce0268667068e08da21ac04b086942c633480510875376e0588ddaa15f11dc7c146e18dc20ae2856c6390c521eb24a7c02b00ae253a855c15b06820642000c007000142a61a182368ad7014421c45658ad615942ed47f7809e1fda83cc28920f1424632d9090a14f0d0411b50a3864e428a852c65910361b1a84ac6872129426633d802b027a4262851c6530439428624286caa13f12a4372509d861e0df284dc48d09fd4266171909781163e8c12246cf90561234367509588f23f4a849c07720f142462398436a11f1a54131508d91fe0222845c48f02a6029201dc03b064a0872844c667046d421e2e38584a10b03b426d508380da028a83fc03d0caa41fc192908191fa21a410e507f8a46109283ec03f014125fe341897ea0f7010c0504f878caa3e1c7a284249107220c22150798d1219741328263046e3c5c11a50778cd208da83ac669046941ce29f855520e3168c482506f8086027a81fc03d084a087428d903ea0db19d413a824489c3016c13a902289b7136c2e584e092df211c4b7506b8e121d8a834c2f70d1e3daa4b2c2f712c9419e1f7837ca0cb0c74053453f80ca14fa831c55920c3186482fc8df126941761878348a0b7075c1a85059862e3e7a82bc2b50c8541562a0843aa0a71b8405782b8a0a31e8c2a1504f83be07e2826c6830cae1d44364504b87de07f26fdc5231bf541261f883c88fdb3ccc3f6503980d6027a75ec06b1d7940967798842a02f1a347ae4ff3868a150a5a6c81516993fb62cb8afe8ffb06040b246478c8e1ff43554fe38ca210927f0c8250d9d3f7e18881649fbb1a14406901692cf259c71c4fc38a8a3dce2ea84d89e1b0a3c36547f78a823c32356c7f70d593cc630881f09e5712ac05c4f0f87da3caa4c2c3c3070526062cb8c0892fb3fb47fc49778cc210da06bc0d7004d25be799902492cf390c1398e2c92cb1a3c13144538d0e114a4b1c0671fe5257e0ad8fc282c726740b1419f80ca067a47dc46711f51ab633a86ac910f0f5444344238812108a4abc4611fbd235e03888d692a308347b9494780ee40e233fc3590cfd25162088fe2927b102c7ee493b8bd63cc20e9c1c103a5078e0e181e2843b080c10e41d5838207520e7c1c1039d07460e081d0884f10242134931870e3c3a0f0c1c303c1092610282488887102c2214245840a0912121c205048521164178844908320bc420483f905e20fa421c82f108523c62328fe0914723c4451488d91e22232470c93d11c1238e49e893a90cf238c433487b91c621ea431c93110c5243e4af890e9217257c48548c192be2302444c95f111123564bb88d49257260449546d793021b5a46fc98111bd21664c08858921b2604486492d930a24b248cc985123123664c288d8925f255c4b7400b92fa002a3b5c9670ed524b64b1876a925725943b546d792a21b5a312c9470c4924a64a286248b8b24bc2e2491992521712470c92d0b89237e49585c48a17246428543bb91c20eea42cc8df0775002e42c800a90c7218c005486790ce002a7fcc0671ff13eb62308fac9fa7104c7e94fc58416) (ReplayFast.packedGroup 6 0x3eb2367cd311a92353c233875d0cae1b2c36484790d9e352c36c805d0ea21d948d880888ecb119c43a88731e9a3e2c7fd8fad1aae20346ac47519a72139c6aa46cf8c861fbc3b2878d1aae194447d4487829a34c401d82031a9a09a432b875d091a1b3c3658d450d1209c46a0414d807609a40d18203029a353c2498d4d0eba3f820a6cd49008234ec2e685d70b1a148c2a28d4d0b1a195c2e985d70eba124436586870d0a352c6ac858108b2154c687403b8346352401482030cae17641e385cd090e353c0a687510db21a0c44a8d310086010416b8d3f1a761c4c32a852309621364213849111fa1b2c43482970076351244ac14d0d06080c32b8013002a1b6432184871a9e068c6a480291a6e119c6a68f751a96000402e846710ea21cc7a68f8b1ff63fc46ab876d1ab1216e47e887b000120ae69e914d1a8105360d18d49090e353c0a68d3108ce00a41018d37000221d47a68ffb0d4f20d46ab414d890e353c0d18d490406195c69b83c70b9a175c021804105ae34ec2a285231a9a1d74248814d0d123c320a6cd55078e07141e08d4105f6053469c82e3191632ac6258099018a2c6a243c1a31a9234dc1e383c1090e1a0c34486871aaa350417d8d4b0d4e1d5e69886d5a3663532353c0670396071c22e909914a9121e10188251a9a0dce32b875d091a1b1a0d1c2030cae0144022804f1a7e34c469d81a306e61224243875b0c9f20943634487878e0f040e581c70d061a243438d5505f6352c2738a5488a7072c0e3813b027a04bc69c4373808a34c40148d4f08a60dcc34486870d0a35046a58d590aa623fa229c4851a990dce02785cd0bae35343ae84cd1f9e113c3cd85468437195c3ad86ca8347174c2eb826904ee09b46a28d4120060dcc34482651ab234f41a980590436353c2c28557034622544828fad1a9611cc229421b891220ac3664203878e0b6c2438d531a6e1d5c6a48051008a34fc6989097040609a413d827704da35446a28d410cb6122441586890d99080e1e382db090e354c69b87571a92425c02880450052080c6a68d511a7e086c45988791a62120c32786791a96118c4304679826e3f4c861464f9aa234fc10d88af129622b439f82c30c9e34c42e983c10cda19e42318d4b23761a543488d551a820a746ac884d0e8a016c8138c890f721a9a33ccd3f10c234c2101c0511a7e354c69b821b116621e4456873f009e34ec0228d310052004c00a81c71a9a25b41018d4b0d121a146a08d591ff222ec1a98fd71a79080e32d8d3f1aa6086c4598879115a193c101896d1a96432c2058d530bb2174c2e685d71dce355432186d50cf2216a4b6c96d212a430e69e8d39027a46da84bc0451a62353c84b845708c211ac8de5097808a34c46a780511a7e0b0c01485d30bae2184134827b04ee09b46a88d451a82400c1b98d590b0a425c69e4861a186086a3abcd371aa6121c2ec85cd0bae106432684b509be1d5c1618d3f009a34ec4308d4f0a8a148c6094861808634c4014886108ae11a422e91bda37a3542430cf8d11fa21ec0e28b5f018a022402e805b00b2352c6a088611a791d5e2e685d90832137c69b8d53078e0b6c3ab51bd9eca352a8ddc477208146de02c8086a36707140e390a182a607da79cc6811e71425e2ab8bb090b71d9442d4aa7827604c2523c36b1fad267e2ff9172829b072c0e3814c8eaf12d45d64487933e1d5c1e382db0bb207241e085cd0396071c6a98d371aaa34fc24382c309be1044013820d05f6350452382e314ab04e469c4757878e0b6c2ec81c90b9a072c0e38d531a6e267c69f82c3090e137426f8411004e083431b8a231a821d5c13491b50436352c456868100ce1cfc12282e10272047469c4757841a350431b862f146e09bc6a887572141121e69f82c30392072c8db84b51a9a35242088027041a18bc6a08437090e1214698829d04da28da4cfcd371aa60f1c16d85d9039207142e681cb04163e6484b802709be35241348413096a193401b8d4b14aa2864062899f23762a9c7c6809d11fa34c443d91b2a377116c22e8d51052a34c284bc1c9039646ea79cc1cb038e04e479c82e10276425a8ddc235041618b401351b987ba0ffa8dbc1c90396294c52a8026a36b3e0c23a8473053905360a6812ea36701740454a478392072c5238a45004d46c609d8f38a0e3154c8388ff0a35f09341278f5c8e0303440ea46f58dea1c0432150db8bc203440ea90db233146b6330865f0a850d861ec836123570ffc8d4c8db11d1469e36f85daa34b083c10682f8a2f706a40d780268c3f13c438285f10a1a1694214917b0a86187c70d51a38bfa20bc0e085e311bd46862c3858b0a1a16ca8cfc50d0b4a15128cec3470601466e15982fea333178489d51978dfe1bcc32151958f2a1e9c32151938bfa43848c8c8930c313c1615381111e09463e31986270f59463624f84970d0e3d72782c3e90e563c1276cc5e31db143861f290e0a3173d2430c51898bf6461e2f18ed9230b3d2430d5183821e078c452861ca30318748bfc141111b223449f517d83ba1fdc26d517b8d5e111424a51798cca1fdc21c917781e207728bac5d50ba216128b9c1e3059b229430c42c9859a0eac1644ed987aa03140ea4ed387ee215a6deced31b7a117476c517184960bf28b7cddb0bb545b634c829ca2d70f3489f43018cce))) (q (q (ReplayFast.packedGroup 6 0x3534330813080b3014c01d8d511a6e080c02c8d41014e053623584651a6204de0228d48814f019433a84211a6e029c35587fb0d4d029e014894b129a3d3443c8091000234c2032c26f04ea34fc0218d3080b334f46a88059008a010481e80911a9234ec6ac88f908ca148c3fa85570b4501660328d4b0d2a354421080291a7a16342e985d71a6211ac02c8d49014e16147ae40a7a00609a414280011a7e21d47a688af1fd2109410e8d570a360c7432f880f0fd5016602c846b084200a4028804f1a7e34ec13d902310ea22bc10e832b0d4d022633887f50d5501960148d3d0b1a35440e285d30bae10f4339845f0aaa14fc0328583120224247a6887b012234c44ab8b630112126c21580c71829024602280411a9223c469d4053807635440a680530122352c3ab826904fa118c13a8d451a82400c6ac805d0052071c1e08a471a7a423449e409180a6353c01d8d51014e024469840a780a605346a7803b1aa2010c23f8d3f04de3dbc6a0409184ea350434a90af1a99014e01d8d51029a108405380291a9e34dc10183c700a6115c36a8d3108d2118c6a48d4d1a96014426682d71a7e10cc048821d116621e433c86310ebe1c4a029c6d5007635440a68421014e00a46a782031a6204dc211821b00a63512211c3c101151086324864b1a92014469f405390ea22bc7a680290842356440c845108a63524029804d1a763f8c6ab876d06861eb2029c029038a34fc211805288a700a4028804f1a7e34ec10e831d06561fac6ab4451915e3d34014851b084a35240288d3f01220872210c879129a19c435587f10d4d0dce11582d6843721e44a68d4d043619bc3398d552376352a10dc6470d4d00e6028804f1a7e00e469d413780ba016c02c8d4b1a8234f434a81371a99029e0a680291a9e00ec6a88d3704060f1c0e386450c4e1984331865f1a920b5c69f8d5704360dcc698805308d2029c28d842511fa21ec43490a31a8a0f04045805b00b220aa1e0c1c5038e0f02053cd511a6211a469f81c5014e10844598423a0ca0872210c1c510f23e3c7c68d4d0842022c02e80591a9604dc69e44218846031c62140a79a6234fc0e281c705460a748a680a71a7a0c7402c821d116621e404583c1827607d21b9cd571a7e35240e285cd078a175c0208d3b0a960d3c294832b191e313c6578099018a2c9a10dcd3f1a92355c2e683c50bae09ec69880411a76152c1a7852906562f620a6cd4f0392072c10d80270c5a072c0e48d4f0436009c2098d4b1a9a00ec6a882030346352422d91b31a6201743248d37006e17342eb814d0a36109447e887b078209a413e827b06e6351469f90a90a950f060e581c7129e022c5538d3886e709a413e827b1a8a429c69f414d9a9e353401d8d510406068c6a481cb0392086c01384131a9646cc698814d1a6e174c2eb88351aae0dcc134827d04f609d46a28d3f1a8208dc80190b504ca356469e858b07361fc42ae8ad486e7104c6a5845b236634c401b83731a76216c7f14373839207140c6421b840635340d18d490076354469b83c704160b5c10d8469236634c210dcd51041634fc1068d4104de07148d9829d147628dc50380c501a226642798a3c834719842418131899a10da048c5390a6e34ec1958d568077353469b81cb039200ec04880270822352401b84131a9618ec31f814d0406195c1e3875d0436353c22c813105ae34fc389865509623e3447988fd0e7e3e2c43d83731a623eb40d18d591a8a205c3648269051a258c6a04373839207140e58491142a294406281531335068e02e8277011904c62098d4b082235246a78459006e18fc0d184911a6204c402e86c904d20a4c1448d451a820dcc48188731ab21cfc7c589628263104c6a584911a6201742088d491a9e116401b81cb038e1d94044813b027a04c469c437384e202320d1c4590d961b1c2108269052a350469880670eca0232048c03b029a080c0488d4f0346086e4128372834702446a783c704160b5c31e803b0406195c2ec85cd034613643ad87128347082c69f83c51fea122469d84390a6e355c1a7832b1381024669b820b1a7e00d41e382d70c7a00ec0a682030cae02440d186c30e2612c46a68457041634fc24284791a92352c32a81bf11e63e320d1c20b078e0b5c31e865703461d7438986c7099a35242c6820b1a7e17341e285d7214a209c6ab85431a8a0d2c290832714e5068e1068d41041634fc1e382d70c7a195c1e083c50eb61c4c3638f8908721e6c6ab8827102235141bd834b1ab20c9c1ac8a6c8123068c698809108a2352a048c03b029a080c32b809108ae1b2c3ae8d4c812316340d18d311a6e082c69f8035041a35041e382d7007605341018657037e23cc10d826b1a8a02446a48fe91a9a355c2488fda812305342e685d70122122c41184392032151a10dc5d9038a173451b8a0714760344245849109b228f20dfc20d1a82019c340820b1a7e07240e3873f1f1614fc7f884431a7a35642a781bf06de0d4c6a2826b1ff1068e69b820b1a7e00d41068d41078e0b5c01d814d0406071403f826d00b628dc503821b01a2031422b8a3d133213cc0aa8f8908e63ce46a5414d8392072c805403b840634dc1e383c1002a004c01481a31a9200ec134814d1a62121c6a784671a9a1b3c34186890d0e1a146a082fb1a96356402d8453211a) (ReplayFast.packedGroup 6 0x227a85fc4f120d542be214919e9e731c0c79c4963859e258a854c1db01ea45ba853c1330b4542860be8183004d4266619838d17dd425e78f8400a12b3bfc20050938852136a847ceff03c542361cb8b9aa1031b6416c507587860cec16b4951830e07fa133c26712a241b603985a2a0d341a44a8906780ee07c2832c2a5079133ce6718cf3193e08f41c58e50a0af0f0c1e38faaa0ab093404b829ea07f30a40ce8b80a07b0f0c1a550338256009a811c49d099a126a805c3130ef1400e1a5834d1ffb013411a4ffb92ba23aa56ccad915b6190a241c4df090613727fac1870bde077416a83509fe70c440134fe99e2a3ca41898642915738841f388aa9fc717cc0ee4fe1817607727edc3c1069d32be3ee8cae9fb3093409682fc9faf354c00680451eba1272437c86f11d93f4e024834e9f9f0bec7cc82fe9f8b07141878fc49f9312a425582b89eb71a443ed84991eb612727e2c3f50fba1f647d5cf2920ae0f227d0c30507860d8c11d8302998b0f6c6624f9980e609927c7c21f05393e2616a834e998b0f646624f8786260f227bac411082612527b7c10d03c53d1631586270fd13cee1e48f290562190a79cc22d05bd3cc64ce8fae9e0b3edc782807509393c3681c85a29e0b01a47db4ee7809610ea6acc01f0375355e03485a29aab18440fe4d53893e12540378f5c9aa301b412f4d4f838a077419b8f149a9b0ee41734d4b8852135a6a4c0b305713516087860903c535062d291029a7f08ac16f4d3d85b234ee19a83c89a7318441fb884c9a6f061c0ee4d318be603d40ee834105bd343e39a8642995f1f643214cab8222050a647c7150e99322e064913a991303240a04c4f8562427a50ac5ab1429312e30281e2988703d416d4b278e66427a58dc8ef08012a9e1f783c894ab087c2e9834894a3067430281e0948f061c07a81dc94771c541734a1588521522503c6430fa609641bd499b844e190a4ccc3c305b9260619d82dc8fa71f2c3e9864292db232c472496383ae0d224abc30f20cd253e10f82a2929708b44a4c2ad05b124f6396872f0c8524b62f9917c92570fa487c48b5905e22d2244c6530911240e2fd918290c30f5486d4035806a218247ec5df228123ee144909281231e8c04844338cca10ca47cc3e9225123ce3038f0491e3182c87744e188d6138245dc03d1f0d20ce2d08980906320c4496450b881e142a3b5c8310ed51b5e41986d6916720c4495489587aa1c023e3c60b0f8d1d761f2875c90ff119c7fd457d8cc615f20aec33f02b914e6332853890ef014483a4873852a433a434c0511f89216e0e2883b0e161be42ed85130c8520ae8968893080920661fa8735049e1b4240bc5e10c35203e8a582c48e0317a4380480d8bd20ffc78f87008fff17f488c47eb830a0772048c30f030e02423e3c3eb10811d961258fc08ebb180c8724757879a0fea219c4330be645e23a8c60b1dfa3be40f0835b10811b562fe86188d9f0c4405646a7849e1cbc3684695838a3c5a33cc5f90bc618620c7c18f03c119c61c584028cdf186432fc8931081191e1f690d28c8b0f7c87c45d9897e186a2e9c3c30b9b087c16c40ad85f60bfc05690fa8a6b013c29a911c8b470fdc798457d80920b5411c44d3898a134c2ed4369850a400a1b3c36907620d9a0aec15d216d155602d906c8a7f3d34457903e8a73013c82a4537807a1954212452980d63792229cddd1bbe09b46b641cb8392072c22942459f420912244cfe306564202243c01d1f5511e612682f888a7082c024802688a3135424c43c180920f02211c657104e1f1a210c7df07050f0633182d50469091e3fc9070848721fc43b421b838a071c0fc408b84da022a101c60b03c507de77f83fe80f701ec84741bf918e23aa0a6c7cd0b0104de7a28f8c82631b647fe412f8f1a1de2053c1c5038e07da048c39b06990226026919c80cb21d404340598ea61a2c7ec4053809e3f22000c02b000100ee36c8fa48073080c69b803b1aa2014c02c8d450ffe0194698802b04fa11ac000887510f23d34457894d007210442098d491a9619cc79d40398ffe00e46a486491fd242fc79d80891aae3504336866f1ab2197c3b6820d2066355201cc1c903963e6401c8d3f004e192c10686ab0cea3502032c03b1aa2014c02c8d450ffe34dc10183c70122029c105820d05ae34fc6a0829b006a192c13c867500ca28ec3558a37129625240688f4d037e3e346a584751a91029e01d8d5100a601646a282030122029c2c681c9038a072c0e380270822104c09790a1092904be01d8d5100a601646a282030122029c6a681530141029e02280430082352469f8d3b04f241fa048c465026e029a032c1c50416281c1378d3e80b3014c01d8d51040607240e38059036e06d41a9836b06de35046ac812f029a019421087f5048e022402d894b1a623d34048412f8bae16342e98581082635643fa86750a9e07240e581c7014e009c1058d3f0c9609bc123857d00b6018445f8d311a72090c170814b025d016602981c90396016410d84110262009c1068d40843716340e485cd0bae072c6a4821b1a76151429189e513c2009a10dc1c9038a17342eb818d1fe6062a098c03b1aa208ec101805300b2029c69b83c7039207140e584111f32009c16b8d3f04de27544db89b1134a031414e809d1329029e22b84651a92)) (q (ReplayFast.packedGroup 6 0x47cc21d8d57053e1a644b1880910061ebc69c897f08ae13f47058ead1c7e148c45d49638d321e746958ee919c91a9630883f7038a087c1a49201079243940be86431f5e355c14f83738d064832140c0850e0e470c05d8bff05020e1420188eb11122f2419ac11102810a06042821f0e0e0b648e191c912c647520c7c3f1061e1e9c8ca8caf23d5055e302818e810b055c1c2813b17fe029c0ff81fd0bea02141568f1707e60f241d290cf1e52353c19c8335104e20a407780dd1076100c38686fb11d60dcc444828114823fa48198c93004d0a0605d8313123a3d2c6b68411007605da042c13b03fe17d40fe80a702ae0a0438687070df602141d2830f07de0f24794922b106a215c1a78611030605f44ce8f31195e3ebc8368382810b0a0438887070e1a1b9c09d8bff03fe17d40538157070a1e741cd884f104e20a420188eb12ba34c49158c8d0d4a077469b81830876327c48e8f59093602142808d96993f029404f806f09fa1252352c2810dce1c1c388813b17fe07fc3ce884f02ae0e1420188eb12ba323405385f51a6248ac79488891052209c40a839b0df61c340fe80ef03ae037435283130622390a646cc8d193e471c6514e439c86104421d84370c86009c2a384490b9e3cbc8ae90669e5f1cf434b4e438176458c48e8f591adb126c0428144923b472c721891d1b3534c61de83bf0d4a0b5c1a081dc8d4b075c7c4428182762ffc0ff85f503fa029c0ab883b1a620a043bd879d0f521e543d38343067203bc1d282d907de083c1588f310d4a215c308899d195e0e0c7d28d388d4b0e1420188e51df221443528c8d1ada328a352c385080623a443588eb1112239477c83ef087602ec09d8f2f21d21a6435291cd00f640c484692190b5e183c8a081f0a433126c60551cda2c6472e914827504f638b28b1c0bb229b01fc0a250e9900620243d7858d070601ec2c38c210b2630a2798c1e9035a069c798508da072484403683829e5f33948a68d6d87b643aa679c3f510ad328630390e8993b07a490a4c95a32a009c12e81ad24290dce156837304c301a403682f882af04ec0ab82609927096c17c4157a43a055c09d8261814e07fc13085f5106a0a048e682d187860cf416c428185be0d1c0ee42618bea20ec13083c3050248641a84281867648b2130c3c905a20d2a0cfd08d17fd055e09d904b17360ef409d81fd077e0fdc0f381571da61e740ff85f510760d2c16a86e703d62f240cf82611aa22ffc34488b11ada372c13fc13d1b21067e5ff88b119e6100c6f18e5111d60b8c7974157827607f40ef81ff0bea1c1c42a8c9505b20b6c621883b2132084c11680bb03ae1dec3d484031c2e380c91388e902ae39b4435819f192632746508ca30a461ee4402419f880623ac46091cb04763d641309163050209fc737866d1cfa11a42ae819ea397100c47588891ca239c40a2876104ea39d264acc9519de332c11e885510a2341c684838f239548b616a81dca4570cd490952299af609bc6c25227887642c402582d6a44b08ac8f052238c6a18ec39b51fd845647f2910c015004a063290fc6890d9144863d78195224148761f991e4a437144c3e48791201544661f5860b2232456290cc1d705ad485e22d8db2a42b0c3c1bc4d5780d6355a909c2d10791484601f809e9a831fa44248d409adb35b46f1827d1bd9483e7cd86c9241b1a144264a478bde291a8dbc715236d482e34f874ca41314642ed52078c0a0fac3ae819d223148161f4910aa4070cec1e452018456060c1a451f381de47ca8e8d1d123ff01ac0dd51fd807e0b5a1b9c373013d47ee035903923f300440dd51f784b20bea8fac2ff05f21a3c804c06d04c90dce8048372a3e7075c06e8ff3069147c66e78d99027a37aa8f7ce9f1d361d1474e51ed80820d428f5c25306f5446e0d6911aa3d313f473851c187ea47028f3c60311f1479609d81fca3c70fcc78a494b8e06252a8f0c0ef05ad477e0d8837ca3bb03d48e151db91ca476677c90ea9a6f17bc69b51d7a2c63d6412f80770b0d475609d81fe91632fbc1c58b9a810b0214605478991621e228e9c61107ee099a8e8c31102b60d228e7c7df109942368468c329a8b0f346a251cd838a258c1e44c45879e0f3462251cb9ca21ee48b18e7ca3931c1c2e951c78e461d2a8e2c6071081231e46382c4933326641a451c3843e0b7a8e0c7350e663fa28dfc7a1044e0d428b5c70905bd3c868b583cd118a3c826a2c3490792084c15282c49153351408788a8a37b1a7c40451b78f5e21328d9c757037e45aa8d8c77b1005467611283489cf339dc41d91950e6a39e469c87450d0a39d28c1c6e7106a0b1c109834aa2fb0fd41e1831322de3f3c3998643232a45e6385883aa2df0fd439a82fb0d2634e2834c8350699099e13390691a7145364288d2ca2971c543d78d38a1d7181c875514182060502894c43f0b323a22367c3dd1a8905ee7a5858682ef0ef41e186ce800705ec0018176a2431f1c88ccefb03c143563e390d503c143ee2e485d509bd43e61088ff2919f45644678202a1df171c89050e585620f2286dc22d0f420d2a7b7c60b1edd21be437814292831d444a04fe381ea3f8a790c8e7080122a679088a8a1a710fc2754283810a1a9414150cf83920c4478a5033825a40ca865c7df06f9430e0c19176918f084c1a4489f918e) (q (ReplayFast.packedGroup 6 0x2ac61f9860f03e204b409582e51562009c0be9160a38f1c5408182fca36718e431887e8a34b1694286919d88523d7a8afd15f061e44d41f681c5069a060c0be81d922c618b4801876503d226728b1c02705660f228afc3ed041a46940f29214a26b06b489a515d83da2ac6188821109620b945589032a1d308c41a850cb9e16210a861d053030605f4819919b05fa096c0134d07908e341a829c20f041a0bea038c257226a01c417e4e779cee38e41618dcaa09b34dc0c3906c9fd30d247f482349a8b07147c382fb049e190a6a1c24f05f9342638a883e9a0f0bc41bd4cef8a1a16942f584290a85338e0d681a7004d332e1b7807705f11b861e1831322de2c9c32145798bd6353a265c04700920d421b7c2ff05f21a3c1324137826e08720dfc5eb099502ce05986e0831f063c042813b23aa07142fa81fd037e18441fb884f0af20c3c1cc83c906de07741a2834110761b7415c8017016615342d1901106d62134826891d17350dbe09d81fd037e0fdc8ea81c50af20c3c1e4818f010a18441c280bb20a621341b785a31117040c5ff86e39116100a2bcc1bf23aa04ec0fe81c507ee214430885f5010a063c1c28bff0dc607741a2833710760f2437386dd0572005c05980b70b46176c6f28579109a1c54492c40311d625743a58c308dc7063c1c291d5010a2ffc5e483db0bea02ec49280bb031e0e148ea813b03fa06fc0e283f7010a2ffc20188eb1112213c2fa86110dc645042d1492590761b9c8d98bb28dc71e5419c83c9015e414c15c884d0c621b8c49287e8995b365c6f4813d1b993236619910b185123ee6ab80a085cb17cc86142b78a9a48440ee41bf810a2f246718bb2831f02140df91e507ee47542fa81c5191a0c3c1e482a51766063c5ff83cd0806239c4628bc907b643a441d86e71c85063e427830f1f7632742d783f7038a0f241528f290bea18444ce819f2236063c41d834b0dce1b741138caf109a0df41bd8715047623ec4328d0719ca0f341ed82e722be390a0c7c30f109e067c88d8f2f1f7632741fb81c507920a9479485f50c2226740c786e3056e058c01385a3242a05f4081823b03ba02ec5ff8bc91a8a0f6c1724c9d87ee06c48654c8da3aa47940e281bf07ee021442785f51766323441d86e717fe0f3466290d52132239c6a18d47118a390c1828859054e2f22646c08523aa06fc42791e517660fdc0e2877b17fe0f3466290d52132239c8aa90e9054a0afc1e4833d1c71231e286854b0a8e16944b841bfa3ca47542fa81c5179233bc64688c710761b9c5ff83db079a43540df8cca918f47540e291e5191a0fbc794830f07923eec5e485f5010a32b467782a71a120f6c1e690d511ce231446381dd030605f4874879507de0c3c0cf89f31e5e009c05982b7016e327c8ca851904a632742ed514d8a2a176a88dc183233932366468c34a1d3351c88d4c8d979233bc64690e9226f476c86a511b8ef623142fa8d4322aa216418288c703ba372c04482c31c7143a66848cee9e630c3c1f791de99cf3bcc86a4cad995a33bc671c8f31869332e1878f30995b02146658ce7195a0f3442a8ef719c543561e684009f771ea47dd4a3b847628ea846c6c501412ac60e2899d0be62ac26c6c7a30bde3632836cfe9217a0d22833cfc909b934264798d08a0b7182c1f58efd1df243527f4c3490cce0d327c4c3ef06f53cc61f78e42918f02ec0eb88c69e5f0fbc88d4aa7861e2a9a781c2a71481390e1a583c904260a94163499b830e3eec1a88313133536360c38d4e9b0f0d2c3319002908b181c4224d799f920f22478c10d11e135b62f887051075355677c87c6847f090411f91309a9f169c7814d3180d2027a695c60f03e1341618791de99df02145d94ca38d3e1d3a64fc60f036207c2649c6910fc932361f083e919e9290639288aa91431a4c3f2485f91422632352c85f01190a0613c8e5a84cf361c6bc82791b19021609d808523aa07142fa826710761c3438386fb05021a941cf885707ea20645208fe88d4b0a041568085043e0b5c8ea826720b50a068ea85f504ce20ec37d87070e1a1b9c0e28085043e0a041c2839f0732215c5ff840311d625748f2861123a63b4c4ce8f290d4a0d3c1e4818302fa3ebc6ab829d0d321d3c61846a58c22087c1898311066e190c0ee837301de037414e8d57004d0a068ea85f504ce20ec37d87070e1a0714042821f0276441410883bd06260c3c140885717fe426420188eb111207f430891d3133a190c1b9829f00fe32ac5e442818bea20ec38386e7109e0a043738c31227230d2140cccb1a0a33bc68483e10e4644da133c085043e099c41a894884cf475404282670e224772133c7a70f2a1ea43ce91d50bea0714042813b0d4a0e141cc8345067207740fe80ef01ba2ffc14083f70c22099c79490e5133a190c20188eb11d222244358c33191a1634610859f0b26302c614917b0fb611142c34c8d81761dec042821f10121a648a6829c85030a043ce88568d4b1e9c3ca87a90f3a47540e28085043e04ec352830f069248040be81fd13e60fbc88d8faf219129066aa899c8d4b20d45ff879d21320a048ea85f5038a021409d8857080623ac474895d10d607f435289638c222672352c79d10ae42643d387950f521dec0e2821f04d20aec09d81fd1da618441338f290d4a0f0c19f82dd01de) (ReplayFast.packedGroup 6 0x6861e591be800b069400281a0a3d31e6c79251d98416083414d477382e21dca8eac22101e60b7a832d06511b9473e2d38fe4a3970fa48ec4d0f9a1e23928dfc3df23570e4c1ff517d91ca3be4885516389a6150a73bc29b1cee0a827adcf5b17fd457e0ca87af0e2a3c3a8aec6e70ef620ea8a0c76d0fc944fe152823b05f144561f891cea1d71dfc3c086249e0f164c78350c3801a04ca853c103193f0fbc64f4701a27e227c38050938eda463c3f2432186420b1283bc24b0c8e0bf4683c3c31a0d40be36282a09fc3191c1e187649f8b07941bf4f5b872630ca79fc38719e939e6288850f063502ce17980b29cef010c1804de38f5e44526aac16902de219a6a2c3150791343e77e820285db3bf477c905b07862272174c2ed07660ba265dc4f1212532568ce85d51c452b8e77c8c3515bf0fa48754a51a35624c2492c6891f3123561e985e702e2074a467c3d907fd22761f588ce91230f8c528479f87ca44323c5c89b03a5014602890768f0f227446a832c8ee73cfc19846f3803e006485346e18f3e190a310c2db05b201248444489882e10442a1428d8092011c1a441bd9aaa23920c7c78b0c421e1a014c18f027647540e285f503fa0fcc79481bd00520c3c1cc8f2f0eca0f2488d81e9034e0acc14643379ba2369409e8df2851b2674013427f87be4432042c3cd058d00a68ea85f50dc220ec37380850de606f40e2818f027607f41f98f29005207740c1817d245a09fc42b90990c2226741469163004e0cdc8e691e8851b42647ec8715124a2ffa13fc5f510760fcc427827f07860bfc17c86d9049e1cda13fc39f03ba05f40c181c507e63ca41e49219056627cc1f981c50f860e7c69b9163239609347ec87370d6a1a2c150882d012e16b20bbcdcb04fe378a014d1d50bea1b8441d80850de606f40e2818f027607f41f98f2903ae2b8c42b8611133a1dcc1898029108e2a14385865709fa22446194029878609a409d817705f600a411282e5099600fc025828d09fa3a4474b8e051b2e3a0471f846909111dce0e285f50c2226740eb8ae310760fcc794813b07922b7c1a7834d05660b9438584d109aa13248e582910526176c3b98735108e2a147cf85af1aa648f23b9cd391fb21dcc3f48f5b004e40bc288923c95c720ec1f98f29109e0e7c8df834d09960f0c1898311245a0bfc36c92228dc31bcc3ce90990dc12a666ab829e950b1ccc687488ba43a47e407d46e1a3aa07142fa813b03fa1e7442b8611133a20d43d38795031e0fcc79486e11f56222c39a90c31fc11b863d3813b06721b848f4488ba3aa07142fa813b03fa215c308899d037a063c1f98fab0e6a093c44582fc8de706f48ea81c5031e04ec0fe83f31e5217d4042885510a22a646b6883b0dfe1bcc3a98fd915c62b7c0ee818302fa2a148b14adf838a075c56f4ae387e607141e1831105fe351400a922c95bf0f241a782b3044a03ea54cc855213221440c791d5038a04ec0fe83f31e5217d43ca87a717fe2a14201893d11d6222454c81dd067e430c7d54a99a3aa07140c7813b03fa0fcc79487a70f2a24f441a87a910aa06f404280bb1532465482b8fab213e0bfc19c833d028e48c436182a29533093c8a082fc87833be488941bda3aa07140c7813b03fa0fcc79485f5010a2a640de830f0782215c308899d116220ec56f81dd030605f49169163156306b42d148b1838a17d4308899d07e60c3c3e18f290f4e46547e287351a710f063ce839b22bd06f609d8085153247540e2818f03fa0fcc79485f5116206f40ee818302fa48b41e08857074a168c6e58de3207209fa1e0c84f186a22c45ff840311ca3be41ef910d153230c20dec5f5156220ec09d81fd07e60f049148adf074a0f0c189884f104e06f437c870b22ba488a0dec13b09fa06f471f8e911b2e09ec5cd4ab1916204ec0e281fd07e63ca42fa879d106a215c1d28611133a2ac40ee8e77067e32ec3e18e78956307142fa8611133a04ec1f98f29244e45f48f44a99a3aa07140c7813b03fa0fcc79485f515320c3c558883b0ea61d7c56f81dd030605f491682fd195a095c2a64adf83ae3f6a558c18f027607f41f991d5038a2a6418783c905661f0c79485f5156207741a28c9495632b7c2588a9910aa067c428813b03fa47540c78bff0806239477c8ab095bf1e9c3ca87a9031e04ec0fe83f323aa071454c830f07920acc3e180851e5217d407d84af002a00447d5893d04b20bf40f681e50bb60e0c3f08518950b2a145714a9990a230d442a819f17fe30cc4618bee826f195409b4a8595be2a6484c88c3150948fe1e682ca992b060c0be89f31929230e1ec87b90c0e230c201523d8b3e3a3a91dc00d031948e66c3883aa46f3c247f45235802a4654919c34d009a0d2a918c5b30b3e39ca917c0410531488e17c82ff24463e92916c1ed133a40ca914c1d707820d4273bc1dd011239da913c1d720d9487600b800d01f548663e1834b044e1c4a908c60b07d60782906c7a90bda20ea3a8c3eb0ea1080e1f58202a3e710c40c48f5ea3d717ac26f85d50a952b6e571872115b5477e02284daa3bb3fa402183488b3f30cc610859f1815426684c8bfe916322c45ff4ab193de2ac28edc5cf03e12ac661a83df1561473615980df1e55323607d81dc956327cc60b8c8d03622ac28e5d17b1561438e1ff8ef321c5))))) (q (q (q (ReplayFast.packedGroup 6 0x3442669c04d2155334603a813292fb25f44b448f591ea4002547ccd30e423342540c05b129a21e45404a8b896a3e32540c46920511d065478a810f6e2a2a345c68b0e811f1631585188cfb154c33e87c486770cec8634f738bd63dcc2a553158daa12fc46753138b3a177c36a53118e4622d2987c3dd0bfe3862781c11d1e0538be1f68e2ea61b0e344674425806219342124f159e2a439439d530b80d64062759c0eb09b5022e017808a92d31a044b44da39d663aac2338da2a61339ec2908e6ca12f425c77652878bfa4a1c88953078baa172c2a15305984630c42cd8c0c8cbf17f432f53038bd6150a91dc0192475343e6878402a6031e7441d52ff8e42101497ec74b25f7257449c52f987264bc26facdf511d94bde30e84bf237d4bd6449861ca13f1be484f52f3871a4bc696090f0a5df1c2c3d2883aa5db0fac88551ab879646aa879c11d21e54bae2fc92e98b2e1862520c11d14814b9e1e981d29d0b0fa43374e7f9d0a11a42318e7e964f0ad459352238632488a42dc5f510b502b682980ac901f0f444074ec385c23b0a972d0a121f20d3a971cbf70b362fea970c3e5198140861e79020a22317f48888618998f0f7c1ed83d9198d2e5e5cb859b1725406e2d0901a9d3f3a7c72c52df87aa075255fc5950b362afa810d02103a94b766cb826d1cad394e6c98e5304e239b296dc5fd0bfe17e464252d99d02365c22e8e86a5af199421d5279821a49e24bac3dd12e94b5649a861aa5a714e481e48a5914a186a968c3eb11694abe61d85a11821399e26a8e669d6b4abc57c4c9b8bc2177c64d4e8b9b42116c6d14e859d0a11747454eaf9d5e117475a427d9d36366413e8e72a59f3b1c6d752cd8bfa3862958c3cf1c3136be6d792b11b7d366e6cd8d9308b63652943d2871319197e32f861aa223444449952cb8bfa444a964ce711b2e395c74c867f1d2d4b1e1de834aa58b17f41ef8e18a5871874960c4bf08054afe00f801101f54af61898f9ea56b082c95a52bb8bea20ea95cc3df11693f3e1e1830f1f9d4a5694a8af88ffb14443fe479786261e5a553c1c7154d4ade383920c910f178c4434edb8fca162a76ac3cf03a93b1e7638ed508ba3b6a95ac20f05b14ace7638daf2563116c6da4ec788c611a47634cf98bc2177c67c4cd58bc2177c66a52af8b362bf2956c4cb1f7149d685090f924e92d0e2f085df16850ce60e285f507920ce441d52ab8cb219741a552a98bbe464a953c04f06a14a9677f90d4a5470f3c1e68c4899072fec2c78bfc98ab178c2f085df18a9320664085970b3a31fa640cc810b1e320a556c5e10bbe2ab2406c3d510194a868ca883a8cdf17f4337529f9c8239641368d9889af17c426b529d903e0d3a94dd0f9069a0d2c10590a0a53307142fa85daa52f0654166508f8416423a94ac5a116094a4e14680fea523039c01347fd86221ff2866c66321994a361e78fcc8f2f1e5c7cf4fed9fda2c12847c20d0531412644d88949dcf3b5c76e84631b75399e3308ee69c9b0fc43ec9230914b22940f042cd8bfe0b340f04e3587ba423a717ccaf1099360e2ce8b609afb4a342cb859d183d09ee187904884e717e430c42679b0609cc6be826f04f6099a139cd8304fa09cc1334d7d9afa09d47174d839b0638d4135827704cd38d6733826d1b51360e7268e3504e2360a947cb930b422e7a946cc2d0b1e3092945c3c3069d396e9458e511cb609f46c2528ba516366c1398d90a51709d41388e74994f0e346535289838a3fce7948ff307914a1e471861a9d3f0b8c74f5285970a16745be50c580d24312941ce9d1b9e0b0c72052818bfe0f7493fc61b114a078a93ec1c50c7235247c3527b83ee078a93cc3e7133d49de07481fca4eb077401385c902c949ce5fd859d180549c65db8597176145ce2ff83dd22e520ce4198c2d0b2a303a6fac8e30c3921be43784029ba717e42af4d599bea369c09e8dd2913b005c6ac478f9df23bf415683ed11391b863c786e0a4db225478f90d48e0303443768700a07f071c93681f09f470a9c17347738f061dca2aad03f17dd13862aa8fa309c1411e1ce824b208e191a937ce991cae0d647384f6b80ee3daa936c3750791478611091e08eeb17bc2a2437586ea1dd2528c3d914a1430e00790c2a4d708dc00c862b06353e764ce8f9c8eeb05843ba831aa1ff0bbc1c14d4d847a0e3c6a690fea4d317b42a14f0b9e161d72933c3cb1ded1fae2f780ef0fd549960ee90b305ad498e469832c9edf0fa47b74f7b9ef643f2930c60f1fc9497e1f682eca4bb0c1c3b94f5b9eb62f7292dc3cb066149660b090b6a4af013416b515f862a457a92ac7c90a261602929c7af10094946282841b0a55493e15383d110b149363848c42a35301240ee515f873a1d92890c10322bd0c8e1f6824b07d6182c3b2912106f50b1e462885906460b1a1b1c30707b2233c8d48362a4970e741bd4a51870e29423b9c3d30ee6235238fc71f0d361d32924c7bd0b262012923ce790791491605a84aea487007c00c8132a39f1f348e747778eee145418d52418f7206f291ec167065948c618b837aa45b0c1c197522984960fb436850cb87be432a911c5170ef1204e409922286c30c1c1b05223903a1de290cc3f30c6e18f439b9052a11b423414c4361870e0d828fcc6370c7a1cda07cc01f01f1069677e8ef91139) (ReplayFast.packedGroup 6 0x1864081893f023a23bc4df9077225e26e241bc415109e27fc4fc89d3263a009400a81c703e6258c0c689a9106e17c41e78e750c3a26e449a893f113623bc4b3930d138a272c1878f17069a26fc1c28f968c9f0fcc86f441593e6286c0fc8a35082610442ef9339155a2aa420a808f02a6193c6cd4a35943627cc51a933a943727cc0f98a1b140a17f499d42ed91de0fb48dc838505d9293e3ea8ec88317073401280150822105c54a8aa510aa17b42a58a9f02ce062c3ae81d323ce29fc1ea8a651e2e293a99dc61b12663be49985337a66e4ce655693351435286650c861aa66f16ac55f533589e61052999c3cf26414cc64e989f904fe2812766c8511d994cae4e989ff07262712766cecd10ad4ca62f1861aa64f17f447c522188b21ebc69c8a050f6e4882992c0bb23014c8e1f49310a63703a416b53199df22b5a96ec5fd0c3539d643089de92cf23544f2428192ce39d41358280a5a3224c8a24a0f94422b7c5074ad7940a2b7c4df4abd89ce3a1a410c49710421262327c6350c5a193a52fca21157a225452f4ad587d21cac0888ca08e832b5c3a08ae70f822b528bed2dd1c7d39d6728826f1ce9116622c89f29eeb16340478f7513b118ee0948c9e88b3274c31d84590e2a45f44ef4a2da5724b4451652fd8bea1e6c959c19103b93ac675c8ead08b63ac231dc63b24d3214450252218826105c4e589eb0c1e06c42c5517d8bc24ae28b4c3e5116936d610a8dc488b318ec3ac8458882b10542088db4a147052401c507787ba4352548ca13149e2254548505f8bf6185a828c0bb02a941261ed84009e3f4bf430e4ad78e821ee43de8ad69d9f0fac88841d182ce02ec0e8463b8c7618d476787368e030f543804ecf93e63c7c76789a89e3f18ec31a8f1f0e6d28d62fe85ff14693c7e4258ac290c31bb44304f19804a00542088417244241440c54db58be636d2244c5ef09113b3e4e98ecf1d8e26ba767c84f13fe21442f1863b0c6a071c4b185f10bda279439d85fb228a24d449f89d3113623bc1e788d5261a075433f89c51e2e272a766c61115853b2e09481fe9d930e748b24a198bba28640e2899c9d8f178c1e7930e9437178c2ef8a1a9b5b118c6d6490f921e24e2757c43f09d136a622b8da89b5f0fd46d74eab87ba3a8625f83fe9d17412449a4963838e258a744c71509d139fe24c85ac9433178c2f08a189cd314ec0ee4e4f81d23c9a6f7c7831e31370e78d83fa9b830e9c6dfc2151c7136e627a84598be21162451c8d5114614ba6d4c5b3011d11a62348eaf1b5136de15388ab823a22aa6dac0eb09b136c60758d369b5f1cc417f4da38e0e252269ac5f301d60772699c0e91e392b461ef8ad08eeb104420b877495b708d41a84ad38f3a0d32234ce8b08c611a47554ad1879645f48df4acd8bda1512561c1c50bea267245bcf1f03a51e261cf821f06a119fe4ef80d11371194e1f491108b230f7c33744e3832a1ebc2c3446582a2125a22cc415082245a214bc295046d053698c8e88811f023c2c884111d01023e04784590b224c8a047ce8f09c605342328297051e0a54993826908ae18d431684110ec2429436388111d0639cc7208e591d423a8c01e8067116e023a232c41108ca4c9a2c8c14d02a6005422b801d01420532293c3f120ed138e0a68457003a005405144659d36116c741414d829a1194271845d2649138e2098e89029b1044209846508d6115c31a862d08c2119c27186c70d961fbc2938da3102242947678ecd0ca6053455f8590829b18ec31a84130822053456d87371d95194e3b3826908ce118420984110b2a166c33f8e690512393c017865321460c9c3c445278822104c232846b08ae18b431a84e3104e1b1a271c41108261194293876108d73b1c230846b08ce3b22232c52708ca1d8456184e2958f18342ed4ac388261044998845f88b2117c6d84abf8f362b42293d31b2651138e20984111b5d119622b8635082610442718465256642946df446589c62afc20984570c6a116423290a51b6d138e271854f0a4e2b442c84527882636d421f84e38822104c22b86350c5a2b0c9598dbf0d8e138c4278ad715a618ec31a87372655138e56886351586104c6e18db51a6634d455f863b082e36e42c085f70c1a1cdc6e08adb09c62b1c3908acc89c7147429384e320be37ba6dccac30822104c9598dbf08ae18b431a8e7e95a3104420b92689587104420b8ac324d21642561c62d0c6a115c2098abf08b211946db86c71b72104420b8ac30a86171c408858095872afc29089e4957f10446c94591957e2b442c88ac2829b18340a653319b564cbe2328db6a65b0d1c16f532b8e423702994cdbb08261044768845d1dad22962ff83e3114922de45b90a2a647104c743531ba636104c2089322a64f104c744521788d2485a992c4111d054c8e6d68db388b236ca98dc4672635043e0878202829b104c20b814ca6430f7c1ff531f93fe165c4f5531d93ca16744ff531b882610442308ec4a6333a8c2ae8e1ea62f054c74750078db21b7417f48bb8c4e18c438940fd83ae401c07e801f0576063428d88baa1571a1473fc8110d8d366e73f8d9a9517193454542799d2209e47384955945e047453346ef92aa1bba814c47709f52a2e01b8a8a9eeb1afc7ba41798aa605e4123500186a6153c2944f8d89c62462688c7250e56)) (q (ReplayFast.packedGroup 6 0x29745118a45021a343a6d5c38724b936a6398884c9b371a1c80e44df84963b92242c4fd09fe121426f403b85fe00ec17c4d6588d63b9c6d98d5188be36aa694c2ff20a627aa0fbc1f703c13446143900899c717a4063902098871c446214ce187b649b266fc601087e13ba657c2b5213d12fe25f8a2095cf1ea47fa920c95af165430e4ac391d6100a55fc5f9144114be3c1852e957314540d48584955b007c00c8a1c95531f6c3eb805a954b02ec78e4a9f8bea06148bb4a958b1e141430b902b0a5d1d06156874095230ab47b0874185f23c9c3a082d6916f0f3c45b933280a7151c0298542951f3bf47104a85a1e63882451c5e702e2228a53fc36b1aa129c61ad83571cc1299671483591c29297e2558132939718c41cd830f0c66189c4e54a3590ee433426d4a3380ea3e1236cc6d90d1a016a516c4db10d238fa510c5df0c311db63b6880b0fd11b6e0258e670876199441d40b18db602c42574015802a38ba50ec0152535286e00a92e49433005479d4a13802a4a82507c01521f1282e00a9274940f00547f94a05802a4a224ffc01521411b8600a86e093f3005467149f3802a2a124cdc015133527ae00a903293cb00548e049df802a3eaa4ecc01520ad274e00a8cae815b0054056403b802a00ea37bc0150ded272e00a8a0690b7005442d493d802a24f23e9c0150fa5271600a917a937f00548cb461f802a187a37ac0150de9253600a9194915f00547b14879802a449a355c015206d19d600a8fae8c9700547d24643802a386a02dc0150c85009e00a8026805f19d402d8277005e26fc813808d0c9621d443c88af129a08741c486aa937f016c13b802f1fa926e67c18631095d26be0379042852f010c14b453f82b6010429f49a991de268e1c388ce851f1a2414790088117016c045499da49e239a4cbc99719be1c8467049978e561c9469449919a222a3a4b3c0411ee1131e0ee85450a8e012c33284c7086d13162fa87f7098a20ea4b1c3c30691038e00a80db2521035e00a80e301ad20de5c88b9f07262e323bacc8317fd1d0600a86630075072e00a81cb007119fe00a8e4d150918fe76f8dd5096a3b4231ac75902a917de1c884028a3f0f7416644f787960e1c98a44e395be3bec710448987964bda22cc38524bd105e1cb840288270f2c8954411903a3c92203c3cf2619062e3db9112803b180c41785050bbe18544998ef9123e210441f855f076a3e3200ac9f3003a26a40c5858d002a122498e884f140a274c2fa885510761b9c89c89f8802b062c2c680150f3a4c740c38774802b2b0c209818b002a10444f2858f080e27aa209c18b263e4cac56185f70c1e18344e9818b0b1a104c50289c5135e0f2c8dc841511c910460c5858d157d062e4e9801d1352062c00a85f5140a258c0fe418b8822062c30e85fd12663bf477c911321c2488408789ae882300544cb44078c1e07f20c5c9d3003a00540c58407143a268c5738ecd14660f744814407909e28120c5c9ff107a18744998ef910aa4cc2012c5e30daa12fc999401d9ece005622c8025002a071c0f989f3003a17ec271851f0b1a169c27b812907e63d8431a85e30c3224cc49a8ef91136101c3cd818a880f00544f981f3004a138c00e85fb0a3e163427b812908b20fcc7b086350bc6186449a889b080e104420b8eed02ce1e6c2a5463594262884505862d87be1874309c93f11de435227bc0250a3e163400a89f303e6007427b92f5141d13de28f858d13e617ec2f1919109ed147e2718407002a07cc0128411082e3c642a244f7802a27cc2f1802509c6101c00e81c70822105c55f879b0b1a169c2a5861d02ce24d444d8eed0315138e203801513e6009400e81c7133a183c98f861d12664c6400a8407038e26740f781ed004a007430781e913e617ec0f98857127e23bc49a889b12663be422c8f610c6a18fc3f18db91522297c17f83df22260f0c3a0837d070a0ffc99983cd1415101e2f68024811f04a41f98f60803b17b44b14015802a009422c81f9038a17bc4ce89f30c1a213c2fb931f0c3a24cc49f8efd11de274c4d783dd1c4241dc0f189bf1372040c8974015804a116431a862d0826007400a8411080e023c2c685a70b4a27cc502861d12663bf477c8ad7135e27644ff820321c2040c4e591710d9a028c6cd408f940a26bc0fc80250eea061c4f985fb011e101c20989d313b210544728933266a186c2f0933714e2068455c44159dfa3be477584e32225101e0fc86131585009620a802509ee27646d48855082900964e984150cfe00940fc81ed0c1e27cc4b384590826101c42a85af1dae139c77044079bee21542d74025804a10544f98db90bf62ab44b38619126607cc41b8a2d105e101c8b989ae880f104c20884e509ce3594762851f1231009620a8db913be27cc20a89670cfe11642098025002a101c0c681f91c22383c0f684e71bb1259e7ba931c880f27944f984151b722ab42fd861b03e620dc95c872712663be48898677105e128c2098407082226444d781c322e6246408c811509ce142428391331d8920de93484148cff274c20a88371b7217744b3867f158626a24b3c9f30bf6286233fc3cf082a36e44288933126a3be444d81d515ae02ec7ab867e8a3f147c4f24837958607e40e3899c882b27cc20a884f263a27942ef845913a620dc4d785ff22e6) (q (ReplayFast.packedGroup 6 0x26ae31e86370c5e190454b8ad915c200a49338a74919f36e41eb88cf136e26ac4fa49b795364c4455148cf8b6a177c4db81930dce233c54d892b1545233e6dc85df136e0fbc3cd88cf1bb217842de85bb07ae26ac2018a87156629dc4738f25060e493c52d49b795262b144d5c5f507b626dc2da85bb0b7a177c2f089ab264e24ac4c786e711de064c9808401079629ca4d5cdb907de04ec1ed8a8d13562b2c55d8a7b0f360f2c1838f250802267452e49b787b64c4450049ab841a004c00d820b0f3a4b1c1cf8827013e247452149a187e626f24c9c3cf0bd2074a4aacef92595208e4fd838d138d1ed60d892608e7f0e4c1c68a6c818b03140638a5289bf0e6426f472984fe2b7c53443c18382239447388dd11360af496f42018f5e28c20dac8e51dfa3be421041138bf6389201ec20d041600f40da89a10782044c1cf8823053a0544538411393420f040f9803d070a27541d18db907e20fb439f8113145e2b844aa8d0e82270f044d081f3135627ec1e089a103e627540da803d074636e41eb83f107da1cfc524838507fe239477e8eeb0bfe078c02f88ed11c6239c4698ef90ef6080440b89db1a6a059c4e089b7132628044de925b0666444c42187b10f6a044c1848219042e1ca489849d5939e00f40da839913420f040f983850f5227541e689b693ab28a41ff89a591da238c4fd89ef13c226ac2ff914487830f044fd81b50ef600f41cf839d0f36273c4e089c7134a36ac4f04845838e385a1e0c3c103f1108610191c722b10f064e789a1082a00f41c289b7134a27bc4de83cd0bc60f6c67083ff212e276c47681670be2238c97589e7078216842ce89d5215e27821e0c1c7004a385c50041b593de371c4cb8e2d1b8e071c0da8f2907ae0844105834f02ce385c01e83991c1e273c1c283c1079a0ffc473889b1dda26920dac1b5007a0e8c4e78a491c1e371c01e8385041a08441f78db903fe105471784211d2e39d40d88c9f0706040c3d789b7137a280415383db1089108652483ef1b7238bc2108e751d2f178c4d24e75a5d6279a717c93f11de0ffc1ed89bc88430fbc106821103621082716c1f31329383e0da89fa94530f741ec8a289b8f273c0da8997007a0e144db89ab132a0f348dc88ed11c607e44f785ff1b7217d441d8e0f0c3228842f089e113b6371c38288569c1f27bc4fd820d041616842ce89d513c202746e3829d0d86215a6e3c3f10746233e108820b030e0d3a0dac1b5139d1056106820f07e63d9a0dac9a1007a0e7c1ce83850c7a18bc009801b0046371c0da81f913de29244e389ab07b2233c2ff88e503ee06744f38415032217d441d88551a6a1c4a20ac5ff0c6e083400d820b0bde14342d38e0f0a8628048da841494930f2c1e68a489b8f26dc01e884f073a0e1442a89ef079a486466383ff11ca3be44de89f5264e28024d0c995132f273c4cb813b007a04340ff8385041a082c2fa882703ba0a7405d840300fe23ac4448144932f04ec01e810d073e07f40ff839d1e76004c01181911c2e265c5418a8d0bfa064c6dc86e710aa0fcc543892b14c1265e09d8f3b007a04341cf81fd03fe385c009802303220e140c98db90dce215440a882907e6079c930840311ca23ac77c895d13421d2c4cb875d1401043601e810d1b8e273a1e0ca4b141229741ec83cf0f720ffc45b88e50b6a0f026e3c13b1e7607f470b83850806239477c89c71b8e280270dc1eb201d385e1fb8f2895432a845498db90bbe0fdc8c98aa2821b04344e7475787e20fb439fca2b1546138c531410d821a00f239cc0c90669043608683ef0cab04ec248cdb903fd07d61ef9025237d043609d81f51b720e141eb83f107da04343ab88e51dfa26ac5008f6f13790de677991be807b273c1bc8739211e476413489fb13aa122c24084911ce2082c1c683931c2e3a0471f8655007a0874456873f1ff23a1a70bc20d1cad339e7c191a095cb17d40ee4a3199ce0ffa1bcd08f23b21ce434c89cf13f626dc1e68a3113de168470b8ae50f5e0de44e3838d261a339e887880686f31ebc106821106f21f7c1eb8a0119ce4b2a70bd08f0026006c22b80a10296083c71686470362386c4de8e17135538b62d083cd138e37d49864e1b832a083410881b106f626ac1eb92a51dd5385e3ef84e314012b96106837f14ca271a518c9fb13ce1664009801b08ae02842d893168e734764408908f041a38bc0a9873924de271a39cce2f23b22044360881b211e054c0a58e171d9a18f431b820d041e0844105864706f6386c96383f10e7238b45728a6909c628c2716c20b1c7e39c474a8e97064e3bea70bc20d0422082c1bf834b1ce237666ec89c694e3004c01192fc94cb38b45388a651c2d29c61af8a711ca138b673e8a711c51268673a89a09b8f27ec87089ee9a9713c46a54dc59c5a35ea6b5c20d0416371c6b5826d1b893dd67228e5f04da36727b3c12905f138b61388e2c9ec738e46c8826d1ca13cee009801b0042071407b80389e33083c108821b07913bee3908a7a9d9b083400d8023042206dc7c481ba9ceb296c57288f314d138d61c384029c5f0834009801b041642348ec4e1b841a08441f781b10faa0e0a70ac39d0d8a20b250bca090192285a6a7c79b1a9d38462ef93149c1f18348e74dd993820e1c4e74db9838a3ca2511ce35080504361f883ef07da) (ReplayFast.packedGroup 6 0x9a410780a3104e0e9c0108aa703f10086051803d104e00e413486370846083c1d38023154e0e14009801b00422814906814b08061d5a0a5c0a3007a209c4d240a38072082c106891d02a6298a011c039007a09a41d28855007200f413483a5104e0834009820f0036082c48e809f0046054416b4023804600f401c8269074a209c0db814b041a291452d8a4b047a1c9472e4023803600e41348013041600f41d28827041a2474051809f102a207c41483a10c7a18dc317802304220aec1bd834f082a07cc0a981ef03ce06349068fe508a61c4a20ac03d007209a41d2837b104e06dc0a5884f07f10dee01c803d04d20e84009820f0036008450281f9038e3ca20a5c013003600e4134820b041a247404f82fd00720834105814b123906de01e803904d20e94413820d0026006c105891d013e293420a91f9007a00e413483a1136207e201ec9cf041a08440db837b0caa00f20dbc20d0072082c14086c91036273c13480130036008c963803d0caa0fbc1bf81b703fa07e424586bf014629a44e0448b841e082c98d86c9041a00e4140881b04d218f431b862f0026008c36592bb0e2634d46778190807b083401c820b05021b2440d8825139e09a4009801b149239cc71c8e511cfa028c24584812612115c736803d0a6e019c7f78ff0939f083401c820b05022044364c03913f61b241cb89ce8d9300e4134820d04160a0431b862f0d921d847384a69807208341058a491eea0c9c6e24a1f943e17548ce4a678e5636da531c039041a082c4e3ce911c7e09bc72b49b18026083c00d802107ea281232ac039138e273a01ec039041a082c71e8e5504d639ba01cc03903f2298c0e389b1007a083c10886551da60f22531c9b1007a083c10582d714c626c4106820b02a20a64413829c94c700e40ff4a618bc229761e592c48073082c10789b1007a4c6c01c4a598f9a34e2529c725023a23449404a4191c61012334ce2114823bf41d5866894a33bcc83b4a4d8c7a18dc39d49c78716271a524c20d04163d8a4a4c2231291290e2f8883a947f04b4095802713f2457a360c6c10542010c14d48b9862a458229fc68100ce14fc45c8901204e40044b447cb8f960c5c1be4a3d8686422247ac03111e928e6008800d037528de021908280a30b7c02884da84f309e471f4a3187da0ab417c8257146221e40e48d4494630fb4156821b1f2a2a42517c3cf1c4928ae1c988ce92f71c444bd8f2494531c1427a8eb286c70f2c1b14a2587e2341a50fc5eb1a95062e2fe818a88c3071c8f1445f88c2117a233c4671b65285e2f68d4e9423183c55c4a0d87ea36a2504c011155927662f892ee8cbb0efc4ec40b1899202c214bc65d052d280637e8c4e858f0f44163423f9a821f92102c205047d27d61f08d4c93df0ef47d049e7838a42a21b1c38706c5222e44e888a93c30f6c79049db84d23b0a4eac3bd1f9d26f61e58a5086c30f2c1b048c3871a230a4d5c0132469268630090d2932f183429e8caf15512656792871101ea3f8c4bdd0b305bd245e2a4897115c923ce156924c91a30f6c2da85b909da234448b83ab1635233e750861891532a3c49948858e2243d2422c0ed22d500e601c899490470fd41e441b5836a46e239fc387060e496a394c5fb1c3100e601c8f188c8317f449540f7879e425a01cc13b03fe47941f983ef07ae00e407b88570c82233c4d040398072195638392b48c832a0c07b8ae1005229d454b83cb070e0fec4728ef90e7d12461c28402821b0f2c70c40f7908a479201cc13b007221140fe4039892200e452c8a6711e62b8201cc13b0026008401c80f71b720f5c05d86550c82043232ac13b0026008401c80f71b720f5c32a888511123be4475872921aa297232ac13b0026008401c80f71b720f5c05d86550e52263c47790d5066a2912394c5fd132e04ec0098021007203dc6dc83d701761ca488988550f5e208c1f788a915be2892411c20d07f2079c56f83a514ca298239fcadf14cd195619a8a6a892304ec0098021007203dc81d8db888a710a46a9410d915228aa053c111110d00e609d8491014e00e48f283d707e60fdc7698453119e26f2053c03923ca19541fb89aa8073479401c820d04221c144288855014e48343208a49021a296453a8ae115ba181c47991bf15a20e4c4618a6711ca2b3c54183f31df206c44bd9112821b04ec24891e510a200e43828641014e483442a83d707e60fbc0f584530e7e04345724641952e293455189d511e636e41f98a62814f215401c85f10e0a21448f2813b014e083c108864100522a9c1e483d707e6114c4118a7d24e62a82411c0390e0a17c442888550c8200a4107813b014e08441e483d723ca0fcc2298ae503d62a9c411810c88a7114c2fe89d513b628244798a0c93b7178c95846418c5e19043d6883a93ab28448c48a4c88a729748c48a1e818b0f342ef92c4807304ec009801b132e027c4cb801b007204ec22985f50189114e4cb801b007204ec22981dd018b03140fd8d6b1e5221141eb89da88a7265c09d820d041627540ff81fd1b720f5c1fb81eb13b635ac48e8453027a36146bd826b021a209c0bb49db947e28e451b8a3d14860f342f092cc93ab04ec0ff813b209636e2086c13b003604342a689d486f30f2c1bc40c5818a285a39fc73f15120e1c53c49d5874a05da4dbc69f1461)))) (q (q (ReplayFast.packedGroup 6 0x37c0fe820d14ae299431691930b2228fc3d78385151a29244e4462d8bbe18b252bc9d110aa25c44fe8489138518b65358fe30c5a295a4b8c50d0bde27e43d4920d030e34dc4b8854a951302c495d49b39cce4aea2eec5dd13e1231e57285f5118e4aea2eeca7713fa26cc2ef85dd13c50dee306911507e21f7c0e2827b061e42741c183450d1e0bc47928fc906f517764d985e113ba2a2428689a7136617740e28a9f13b2280c30685db095612a43648a97152207f44e880eb1a6e2a344e183cb1d561872548ca9103f92a5e306850d07ee083469c81f124c22a4e2c585a521812a460f989ac936726cc4e849f98bea14343d481870b4a151a4d9ca891526280c5488385071a0e5c4d989c90fbe0fc454184df213a26b44fc929695272a34548c5fb147d2a361c989c2951309cc4f44a8787b2233a541c3f70fbe341253ec1b1135929ee205840d0bf613a253cc515035205f47ef4a77909e280a53ac50d0f36064c2d3916294e7102c2068a718bf613aa536c8ed11c61b52535ca69158217945574a698bbe17845554121824a04840104a658812103c6b688550ef62b242ef902d0c3109ce4d3827314c727f452dc84f10aa280c4e88921922a27da139c9f104e6177c4f1892114b6270c4e889f107264b0a52dc9f1120e27444e4838d258524864f882730bbe278c2f089dd135a24844e18a4d830e289e69a81fc924327c44e883dd07260f2c1ff88ed11c643c2139c9f10816103c5138dd3124224dc1394a2793e217e42a78a4d1406213c4fe87bd1392213c4fe89d113e228fc51383850726278c4e1830f1f7529364f885f9081e103441789d107be292e70c83ad20c1292618789f106fa0fbc4d6840f081a070c8304a3f881e103430c8a3f12660ebc1d68918948b1c447928541210928fe207840d119e0ed41db9060946f435452b45398bea1b6c572804f0a7210ec33092ba94630e6c8914367847a0d9a513c5df0bea146c204840f081a213c51085af126624d448d852d0a56059c3bd81dd2576399c6b18d611231286e25480229427101c4e44a0b86e61b1a4ffc7a91e49155e2ab87c693f7059c4c949f987b60f74513455f8f5e157a4f9c629095d27ae03780a093a71b9c4e7c77b257524561ef8914885b10b48cf49cb83621f7c93048a38f06228a48ad10d122a27024e2c167017632524e0c6070816103439084e882af1ef41f1819d02ad26fe30791029363075c92b8190934b04441ed85fb11a2386420283ab228e24ca4cdc2cf1a75265e22981f0920f0c3c0c38d37120e245a4acc329177d253669b8187209a0b3c1a4493d91122b0a497c77b1011241e69b830f0732446c55380af120e187c3fe4917a41a1ea47ed4907861e0e6488d8f2f004124161879123069e0e6485e48bf9fc612ba43fc2ad062a0b647938049004121e62f780a30a951d5e7e588368def1e6c95d8a15122d19f619485b915a919b6206840f11bd14961f691008a430e341c48bd288e32f841c38c0281f3011c07c818c870303ac2fa87051ada28a487784dd125a17548ba835988e2162a194c3e9052f1cac45a42498bc24b72123c315015905e61e692c480bb0174483881b104e209434286890fde091c7308e5f1cb239440bc8dfe848f0174483881b104e209443c86b30d6a1a1433687ef048e381c73e8ea31d521494135827120e6391c6cf8e2900860e02123c90700ba206c41388250fde091c0338e031ce639ec2929070848f0174483881b104e209443c86830cda1fbc135827106b21bdc12382491c82448c14b424980ce154c7f88905121224bc45f867d0c4609243b387231d4d091e6ce8d991ae605e6292832902f10176483881b104e209443c86b30d6a1a14344866d0fde01740338521048e09c41ac86f706fe4c2c6ce87571b31091e290890700ba206c413882510f21acc35a8627048e36447398e7b04da3eb471c89011ffa3d3443f8e6d1e4a3e42123c8270d661ad43428689048d148602e882710f21a1473e86b30d6a1a143448271048e367a02ec6850d123984483881b104e209443c86b30d6a1a1434486270fde394402e8247a6160dfc53286f680bb361402e893d1cbe3964123851b0a4215ac729493d84ee24f47194945928a369c1368e4a928b09ac1388d80927b017413b90711c6e146c2908e31009e10e2483c6870d1221e4413893d120e365249ec8791036209c35986b50d0a1a243438e6f1caa3a3413583591c7a1bdc14b837f061e4c2c1a649079cde09c472a46d187ea1b42457c12905f921e635a86b31725216e13f872112b11f4e3e085908eaf154c4838ff08def1acc5f346f5850e28da009c013147d1b860098a308db3004c4cb46cb80261b62364c01315511afe00989ca81af004c06b40e38026038a33fc0130cfd005600980148d57004c50d46558026284a321c013141518f60098f9c8c6f004c4ff462f80261b8230fc01313f114de00989f28917004c4cd4453802627aa20ac01313a50e8600986f686f7004c42d4211802624f2107c0130fa5083600989c48417004c4df41ef8026187a0dbc0130de9052e009894c8147004c457405b802621e201ec0130d5500e60098944804f004c32140238026016a010c013004d006e9098234802700f401c826904160834009801b0042027c48e8827074e008c1078aa703f90086011803d0072) (ReplayFast.packedGroup 6 0xcd45e34d0584923052678cc2d0342100c5ed839723862e6264ac819191f21446174c4f87e61dec0e282e50f2a1e9c1878aa713be0acc12c861f242a0e0c1c29252864323141e583db054e0c8492742c981de008210cc6eb04320b22562c21704322aca459c3150041001e003827290071a84884915d100518960b588670c4a1df428387b311652a4e48990fc903320646144a65820604b40958141014629924f4c2a502061c5454948c987be178c7774819985620645fe88c9185e375c5d848c983fe07f45fe8819158a30ac4278aff185a2ec41e685c1182a313c47288eb11da2574471861d080a16344198d7d159216ec2de8a9f085223245ed8c8f07ee07145f683d9060e26f446e8195054a168c1e484531cf227a2627c84f185a100c9868393072e2fb45ed8b9905ca313a647cc5708a631be28889e898af168c488d1cd0c3d23264a887a90a9117061e685e101921bb463788170b8212f448888ef1192315a637c3cd126a24fc46288ef18af310c1d990d4989f2a9c1cc88b1061e0acc89a8a1c9887032437682ca97cf1c947e345d387ea0ab40e283c9244a174c8678f870e1a14dc6944acb8bc6178462b481983fe30a456589f110322ff46158c15185e2b0e2f089fc90332b2c4f8884f17fa20645ed8ac3127e23bc201839318592b0e3168c1490330fd415681c5063a3c5c7c3881915852c6e1d18e7090330e9419c881915c31c3437d8022959f0e6410f830f159e2a9a56ec3cb11f12b0e5618bec95b3071c1cc821f061e09ec567c9631e5e4804157817d00412b2e5628c2895931ebc3fa8c8f1a712b166158aff17fa29cc5e34ac3985a0e345ed8ae71afa4b0a560c5fb02222aee39290fc935324fc1e589a895731bb43a54ab787a6075255ac74d2296200a559c86312512abe350839510112ab668c8d170f7233c2537c60721951a961ee8a6e84e709cc3524aab84e643aa554c2731aa90816139820490cf09cc433400b84e6002a494c2731251250e13989428c4b09cc312486384e6218a42ec27310b92a8e34f8806951b0fcc0e38709055a252c7938f8701e62a3212ec6af04ba1a5a550c4190a552a762cd8c1e95370c542294a93a07e34e2548c2ad07e6071c4a58f87244a2a3610890cf1a5129f6172830f0736448c89a8a090c6e114c8e64a7b929e3e3c1cc91d294ef03d48b54a738e4a2692537c3d918dd21c63509153072a21c2535c3a110fd29a639590ec94c718245314a6581762b92531c725023a3dec710489fa4da1bb406888950766227c91f49dd8dce20d44ee4a5b8cae483a47cc3df1dea23e252bc70d0a6d0dc61b88a4b82c228da524c3df226d28fe1ed8e18946f01dc0dd4a1384220bfa501c72b257127f639092b886470c3c1cc832293e30ab462149e982fe46724eec34f042602124e8ce8b102d231e1df905a881b1a7c774440b8bd6038c2188fc284e7103453188c7081a16344ee89e90816272c4f88a6304e6178c2fd861b127e23bc50989d0881727c42068a5b08151156348845493ef12a4255840f8d922a5a206c9d113ee09cc1e789f10bc60704207840d20c20edc71249f78bf627c24eec9dd140527a613989e3839a07e2463c8c713e1277613989f10bc6103c20685fd23464b5222acf5d08aa01d42d149d78fa21f2401149c98566187a4e1c8bb1ffd270618b85368fb30fc43ec884c9367144c80549ad8c1204745114773860e0e243b949a79a72143430885a315261612490c7df1419245639283e722b519b607481dc84e709cc4f844c98c1e08340f843799e361cfa139c9a706f209cc2fe882f13c6177c4e883df1c32186c1d684c884e7280c13983791229132633689348867132421989b315c92456427840a8cb3037c07880208caf196432b92ba86f30de453b837913a221544904409885213cc98384d886f327f4139891512e210242c689c3138227441ef8379135a17f442090e10f5e272453e9260938309cc2d089d70bfa20bc207840d038627044ee85e112323d1a4e0c1ef13ee44b4390898b10da29ea48ac9fd118f165c4f444098b1a102450189fd0b42165c4eb89e90c1a25c44e889c3151a0f2c46381fd135a17fc1ee91b903ee23b40ca88e31fca205c3ef89dd074610a42798eac918f280c2f789d1038a183428685db080623944768f4111c6231c21684ab0c5a2772463c5a3020629ca216c5ef035e0834051842c8c5b178420245dd8b4626fc03a80b508a604ca205c9e30b3a27f2139c27313d217744f889a70816274431689710c3a24cc49f8ef911de270c0d089fd04fe21544fb438189ea0e02316c61d02ce24d448d89e30812103c2ef852c8993013c3fb911d257511f640e92ba881717744f8847d08162a7430e89331e822702205c47d134e27c42ee883d122a102c82288c688173f8c1ef8ae50bea17f441781c50812103c206862d0c32418449a893f123623bc20592bb0ef614ac51b440b8812102c26a84c91ac215946af49158bba0f7c4f8847d0bfa20bc207840d122a29a452549158bba27c44d38971142e28fc2f08915156911f64d385dd13e221544e88a4908fa25c451f85e1156e12245374a3f8bba27c42fe8a3f151a27f223ec3df15ca17d42fe882f038a1024207840b081a29a429c9061222235846af87150b66159423b847d01621d8a524c9d115ca17f441780f11a6a)) (q (ReplayFast.packedGroup 6 0x15f664792430af926be007819082670d64099462f8a1a18bc4eb86a7885e4c0a237c1af03ca0834208c6751e550d667f180f50be607f430787111e4a08dc647846f0822215c35389af12aa16cc24184f10baa0d6426d49afa31e42b48498039193e297c7a149558c1e2552208cf250e22183c208880b12ab28442c28df121f511be7f181fd046e3c9438880f503523d3c16f42d3888a008a11bcf251fc617cc30781c50a1a1fac29d85db095612a410680a3004e112c4df413383fa367c11b850d03fa183c64981fd0c1e04cc0f88c9f038a08dc2f7850d0bb60b4c2f08d4b08de45043188691095e26fc06e8e6888df0fcc1eb92610b1a187449f88ef17f235348d58bd68267071411b85ef03fa183c28685db05a617843f581eb016a12bc31886fb056243948d392bb032641146c0813300ea26fc2c5858d0f5e1874499895517f10b4e11b87eb0bde07f430781c505a606c40d481af03ce0794106867501ba40fc1e4831b216e18cc2868da90b02150c7c189af08de32b26d4c5a51ee2369e27d8cac9b3f06a40d881c5046e1fac0d7867503ce079410680dd07920c6c31990b70c1e40fc2f7850d1a9621542d384fd0b02150c6cac9af19590b4e11b850d03fa183c1698c938b4e064c2c288418e1a1bec4eb42d3846e07f43078d9503e20fcc1eb8c9f0bfa352c3c982d30c3624cc77c88410f5e0ca49308ccd198216348c942d38a1a0b4c6cf8c930b09367e2fe858d0c3224fc4778329179a46ac5dd4d9583fa07ac11b87eb0bde143430781c50bb602d425786310df60ac487291a72576064c8228d81026601d416989589b031434307812d08a6368c18a82fb20f245043b192612052162a11bc2371ae7177c2f08c129abf06bc0d486750f1931c6077820c9027144c40985848f1b06a4106819101ba07742e580b88ef30ab48f042d38b1631c42c142379abe21540fe84fd0f1a35cc3c681fd0c1e07c41df8237002203bc4d88ae4846f365495d870d0df607f4307878d03e20ef46af89d70ef2008c42a82d307e60f5c1df84fd0a7217d40e2823705ae02c42ed85151ac6112c2c385a9104a029496c8d809b2b0b4c0fe860f0f1a07c41df88350c411e366af81fd03ca07ac3c68d951b3b4aec38686fb13ae21542fa860f038a199c39e92431ac601d4039858b0b0e144c412869700451e360f281eb0f1a3656007800d01de04cc6b5ca6515c9199e307812b0cce114a3c6cd6b10162074508845285a707f46af82d310aa13f43c68d73835206bc6b180ef1b2232b23c6c8550c1e07c41de83bf07e61cf43c68d729b2303bc6c2c04115c936062c384990b1a26448884d738bea071495d870d0df6275c63692bb0df61c3442a873d0ef2008c35a8d7323c2358a6b9c44b04aa1a5a3c6c81d0f1a1e6440588350b0e45d450886e50046112c6b180ef04420b726b1c1910042037457248bf95c24aea169c1e503d6358c92182d31ad64aea169c2d3191e15f681a819085a71bec2fa860f038a2b9406e88bf0afa0b4c09985db079201cc034851306360e7414c4d6b903a202c41a8587142201d40998fb701ba3d3c5724d6383d617d430781c5055a29948f08ae508a614542ed80b108fa4aec4058a109abf357c0fe89f312b11de628987789abf357c3ab8d619482100a6afc22303f931c62c687af0b21088e6a590ad0bea183c0e2822318db007c333c51521b1088e6a588570bea183c0e2870704460efc15882af095e1dbc3d68c6d0042195c33390c5099131b6077822105bd088e0e282d905b6088c06e87ad0c7212bc3b74a41948223b24f9c2ad07e6183c0e285f51a96357c1e490b70632007c28a87ad13e6176a27bcc6d09ee31c2164c0dd0591357e0e282ad07da3e5442b87071b464aec33387ac9aab30ec2ce8c269a2b177c68a4d4f843e368a6a6c67d1799352e95d870710ad351663a859d18f131f62ef85e118f934562f08d1493eb1ee44fa4d41a5f63c8a68cc447092d345e87087b90712439a687c675079134269688ade922717ec560891322892cf658a8b1d07ca1ffa534cb17167a29a459a4d078f5e342417e4d0592c6441c1a84cf1843e3c7416f883520793256127829c991f00640068190955b43845f64a65838a0ab40ba89b091ef130c27e48f3928a362c6e4813d1bc120660e2863720ea0abc1e44301860215f495d47f99afa30a23facc2d07262f6a377c701176112f652582f8884b109461444b9854a48fa212c1ff03fa20645fe842511e61bbc6478aff10aa12f41ef85fd097223944758ef911124b2c421871511ee43845568705257632bc013920d10aa18745328bed10661fe43fa917109e21abc1d38eb8955b35f430e48f790aa30b2377c81915fe1bbc64748f395fe206421288f303fd1a9e7928da30cce1c147938049055a071c54683f321120f2435387710422280401148f390a223cc61786ef8cfa2f1a369c3cd1c4910962128c9517fa341425ec3df127e23bc25cd0d5176110960ff81fd17fa32541ef85fd15fe206442a8d0512663be44218715259624e44448935121a1c1c95d81c5057620f43a18cf11b460ab479383f31522012484486671a5202ec17f86a707920bec9148fd90632040c83c8aad0f5a008c09f87630bc2146c36986e509f6128422b84bd0972109432686ef11ed33c6682893f11de24e44448cf10176) (q (ReplayFast.packedGroup 6 0x8c22284ff00d3136429a84dc805f07f440582d504aa183c0f3813314f200bc077826300d2352c3d38795193e037401080bb03d6087c51e91d704ce111c037844b09f61b3472d87e5124e35345d04267a3ae161c03e87af00fe18e46aa867d19aa121a0f5cd4b03fa183c0f883bf220d01a612a82d503fa04cc53c802f01ba03bc010860f03ce202c0e2810303d601d403480730b0e160c28985391a961e9c16787e50d0a126c27d87e50d0a359424d81c504ce266c10f8e5b1725099e3f2868501760a7413342cf861e1f8450c42678fca46041d2868504ce126c5cb425585aa07f40998a79005e037407780210c1e079c13181d70176202c2d98447059e327c0f883bd077e0f5c29c8d4b0f2a095410f85b3088e163430e8933127224fc77c888911de1234247807d1142162c2819181108220bc2fe88431026100c20083ad132e326c2729060932f0e5c6a64841866a2f3a409ccf912b112362c6848d00fe18e2246c07d21ba126212ac349074a025c03e825515c20b62167c2d5005e04cc0fe81c503d6352c24682cf067a0f22246c13305aa352c3d38795101614e40fe8a79005e0374077802100e601a40f585b3088e075c0e2881309fa123438382d11a0a1d647c78a19074a1f8434b481389321e9c3ca8857106a1abc1688a1885ab04cc0f3802f03b6075c0fe8a7901ba03bc010921b0f3a4c0438686fb15c20b544eb844b06a20df64148586805f2b94405837d005e16cc0fe813314f2204c0fe81eb038a14e46a58841067e3d3c3ca87a71432265c27e870705bd265e034807509321abc42b402f83fa079c0998a7906fa202c40981eb005d198621d90b10cb61984782402f838a14e46a58841067e3d3c3ca87a7068a01d403480731432161c342849b053e099c94784fb1b763b746b28eb71c7e00bc735481383fa183c0f381f1077e04cc53c837d1016352c7a782d686fb079c0fe837d02651a1e40e88290699121e4cb865e86fb486c53c860f0bea2b943ce930110aa060c38686fb15c2098c4eb84870b5220a4412850106fa07ac39e8c71089601cc34b437d83e20ef4882837c890f17d498086fb0e1a275c90d8ae115ca060c3ce8a790c1e0714243917508961a1c31b8675105a386c05c41e783fa04cc53c81af03ce20dc409884091e733348708cc0908307144208ae4902707f441b81e5026629e447981fd102616a441b81e5035e3e4c6d34c7190322b92544cdbd242e36b4762481383fa20dc0998a79035e079c0f28812932f0f7c4cb48f383ba172c45f822b11e5265e1f492e091e70b5c1e1929d12c522fe0d7820d0cea02e2409c1c515ca204c420c1831a9619d419f83c8906f037463848138bea4c0437d870d13ae486c570879d038a2b940c186370cea02e480790130d0e20b2405c97102670d6409947c997ea0e1c5f146918b92145495946319be2010424d45758d661ae4011437d814a32b2140c7c9101622fa131c3f3132d097e0e281a9035e079c1ba8d0e84471fac0d481af041a19d406e82da8267097c2c681330aea18c40fe82230c3a24fc47781c50c1e17d46a590ad18da0e9c8c789f304c620d434881dd01ba03bc25790890bb61dbc2b380230cae18841e183bf06fa07c47cc8281192e32446528cc723551a460eb8191009a15f416e83bf03e118e630e888d028918c60fe825f0bea183c0e2847d0df631b412f881d0b1a215430e8935121a11f437385f50aea07f413181330c1e18c40c88d9d03ba07c405d83f32332297a318c85509fa17d42ba81fd01de36440ee8cad03d629942be457583fa097c131858d0bea183c0e2850d0fd6169c2d285db1a9613ec29d879303ba037405889e7095e18c48228575004226e40b283151db515d630e893710d61dec09981fd0c1e15d42c587af0ec61a644008c3a8aeb01d464f85750d321d8a2bac61d126e30ec6028bf517c621ac1c3880884c717d40e281b1035206bc0f3856d04c6358c00784af0c720c6c8724263838a1fac2d386752172352a12fc5f5026607f430781c504be077406e80ef041a098c6a5824713e6088c85683a7211212bc2ed876f0a2a1eb46b186570aea161c8498c9f00e601a41338ba08aeb0e9c68a807b00de099c64b88371ac1091e06e80ef041a17d430781c50a1a49844df87a50f2626c44f3869100461f941f982ad048e4392131c5f503ba0374077820d0c1e285c42a8c931ac6121c03a82631d4a07c2243c58724aa202c3e888be84c70374077820d0bea183c0e2844b00ea07c41de83bf04c6202c544857484c745d44098ae125761b943cc848684bf17d409981fd038a075c12f88411a96215c7ab89b1191e088c8c78d550afa0e9c2a690b304c623ca4d8c60f0a1a49844df87930bb61a443f28027193e12b4668484184be07f44208c9313620fcc5324c938bea183c0e2801f0a2a28442ed880b095e1bec95d49b183fa183c12f88410afa07c41df89b090834984420819284bf075c09981fd0c1e06c40d481af03ce07946498d63001e36440268cfd055a336c11183a31aaa097c479c8f3106e356267ec5f5038a0f2416e831b0df6144c86c4cdb83fa06a40d78c931ac636440f2885509fa32b2649c1fd03ca079c0d781a9036217d430781c50a1a1fac2ed8675079240fc18d90b70b0218cc6a592bb0a86215447b8d9494bf33f468d8a7319b5) (ReplayFast.packedGroup 6 0x16a4412881d105213fc0ae861d12663d0403480f501de10d447d8a8915f101a6306815d0b1617542e484ff1a721c542d18103038a153c19e80691bce04f47c98a89167e0b3e2fd90fc81071f340418132857702ac058802f0b1a020c75a40ab805e2144055411f85b60b7c0268674815707f4167802f0c1a07141fb81a9106e06bc24780ab0ae615a469c85f50ada469c40c811e84ab3c7c581411f8322003c25789f11e4a463c39d40ab891e06bc0d88837035200bc1fb80b1059e0b540e2854f0156047c12a87d70fb60aec0c1867524062b8416e42bb838a3df40c8863121ca195c3644255836220dc0d483f70c1a071469c90130b0217242898255117e060c020804f063618c424b85370262121208fc1a90c1a07142bb857f088a34e42fa85db234e1cec4f88589135e12ba055c1df039a0aec27f89671baa09546dd802b1bee015c21980ab1da2034c43e8f8b1102047c17091d31cd60b8c77090411dae11744b4448f906e2b9218dc6270c5618a418d8f3c890713ec0ee444b8bfe49fa19ec60d03ba17240fe815d0b1502c605882cf909e00ba099c15d0b0d020e42987cd142234e41fb860d0d9a16142c385a30a261a3422382c903ba04cc27e8083059e013c1318660859f127c35c85750d9605de15882da81070b242a680410d2219d4131821f010504ce36681dd0b0a144c2c38133089625520aecd392182168a09ecd5700e64b22058c1fd005e0fdc0bb8237038a18342fa850d0bb625c43f5885109fa0b3c2c689cb06b20e8c09e80dd106e075c4f380b1152e13242ee89bf0a8a131c70587af248611d484882e11b4a3aec75c8c0117e22f7c2708362827b272c1fb8237038a18342fa850d0bb625c43f58ae51ba205fc05a85dd099237cc12f82af027a16041e48da502ba23ec23a8542859f00bc4288177046e13f41fb87eb091e08dc0e2860d0bea14342ed89710fd62b9405a8c9f06b20e8c6e88eb71be6169409e88fb1b4902d61fb860d03ca02d423889a7095e44547be90e482ef07f401783f7059e160c2fa860d038a05dc15689f118da1b920bbc33d24e6163401782cf0906168c64f88371abe0d641d18d9102ed120e081857d218607949218ae51ac602ec03a81410b0e22243ef88eb09050cf601783f7059e160c2fa860d038a0cf463684ad055a1b9637285a3193e1e3441b800f15ca013467e46e5825a13dc38745838df642b495d44f787ee2992256c61d127e23bc01782cf067a214427b8403070a0d6464e87df193e06c41bf8315218601cc6b1433d90a203d47f189f11e4a15f48c790ad0b46327c39d8d5f06b20e8c69c8d910ae63562167c2cf03f902b64f280ac859f00bc2c48a7907ee17d430681c5059e163493986d5134a1c5469c87d70fb62b8432a92bb0562439419e86e505ba175425680ef106e0b242c1807509911b565e6859d1789162653c860d0b1203bc41b82628b1307141fb82ad1f0e11842fa8ae508de123452b8d38859f00bc16780ef07ee123e06e84c902064c92167c02f10a2088c27e83f715ca0b3c0d78818859f07142fa83f715ca11bc69c87150a720b3c2d186d51e3e123c2c486e70c7e2fa236ac2cf10a22fc42c4c5a3038a17d41fb8ae508de0b3c8e9848f1cd63b8c1af8e2a891f14e424785b289ef2fec5fc8bbf1802244c601448f838a17d41fb8ae508de34e430684710aca176c289848f0932195c0988683091a2862247cae507ee355c40c44718dbe4912237c7d70fb62b8432a848d21c9088e53c83f70bea183407a8fe30e223c94172846f03ce1e9c2d182b102661b24111435986b211c2241c359080511c62388be486b311c45f9839317a10b3e1fb860d222a1f7c64f8ad90362091e4b284868447162c2c391a10baa120a017c02f160e00bc1ac87e5091e16246a582cf03fa16342c484f70bea0714383824704463c9c4d8458990aa13de4508588859f123c4b887eb0fca0d640178d4b10160b3c2f08b4509122c92167c3df0daa444427b893f0e2a23bc40989fd0e560b3c91490891b462d2c0d08b2890170d64017880b1143178457d480b891e25c43f5850d0fca00bc36a85910b1224fc38388ef1016204c5018c9f03620b3c095812d08a6028c43f816485031f441404841863618cc132448f8fca00bc1ac8b43091e21542c4c9fd1605123e01782d5091d13de2c886d506a61ee427b8b2b07961bf2247c1fd005e0d645a186d5127e23bc4998ef90b1227cc247481396660684591480b87be11c43dc83ff07962caa2c4c7e5005e0d6453c8b430b221ebc1ef9111038a16248c9880b193e0fbc0d88f17154e121c86180730ce9202e5a185fd166227f46848bf115222c522c4c5891522280c58f47e5805e2bda387c2c915c91bf61ef8933128224fa366c5c9210d123e2478adf059d14d638a911089f720dc0fe42d585aa2bf2247c5fd166e2cec6848b1688e31484238448d87862602243c30f07050d66243885703d60d62243cf251fc629dc1a3835888971c3c37e80228823104401042d58b3a2c12167cb1303422c7a133c5a7137d09560f281fc82673f8c0be82e5038a04ca0f3c7111e4a3d3c16e413380ea079c33a8f86805f07f40998a79005e09545238fe31e4a215c7a78a7684ab00bc09981eb8f3a3c920f3c2e51fc603d42f981c500ea18dc33a84ab24060b74384870f0dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a2c6e640898a9e07142d185f504d6115c2ee890910f6395c6cb808b1c7e022405080490602159424b408995ca091404489c32575099e94a86a91d1e25c42d94061803e07f40ff801910ae17d42d191d31da6071427e806108ae099c03f86b320721324134826b016e14e413880bb03ae028424a88731c7e381431c8e8120fe1b1a05bc5f50c1e071428689710b4a176c05b848e84e32b9413486b30bea071429c8fbd04e2124c2b680b72406403c14d427188ae12544398e3f1cae3a1c29f8e8084d7183c22285770afe176c69c86df0e75099e2fa85a30c1e071465682670142125c29c850d203e10b2050c573014215b2133c60f0aee15fc2ed80a19bb634e2030c6a912e216cc1384019909e006405086b30e7a13f403082459bd22af474a406189fa006439e84570fde3d6423a8481088e027c1348de91d2a395c7408e9100c219ec1718649048902862d484fd003e02843878f5908e21272050c5a909fa153c65680a10dca14e2050c497093e3d64413881110364b2200cc1ff03fa13f400f826b109e17d427b80a50d66028400b8019243a01ac2648ae504ce0df425681910f3a4b1c14a873d1d0e3a547408e9108b6264227bc84f04d613f427b8cad0db61b960eb8a168db713f465685f5109e1b6c39e8e9525b2264227bc73d09fa007c3878d971d0e3a54238899108c63a42135c01f1eb21b94387826b0d6627aa135c5f50e7a13f400f8cad243a075c7c18f65142e189c45d86db1d2611f495d930109ee3a3c40f8e77047209ac5cb470f8e7a13f46f48e571d2a0b8c5908b0b163a2c643768b3c8dcb168c52c81af20811b2e31b8ae48d8f18e40a2893d24e508e611c804d00922b92359c03f1b091aa61ac8b1a86fb20541be4691853641ec15041cb855a072a345d26b06dd162630691150fbe1622239c473158d1a062d28fe48cc306c43ef89a68cb7087c4a7865b053601b450e80dd09c1196e020896323f901ee03d903106d6161a326c045087518c62f093228c571114359862a8c5f1c8c329462b8fa21a5a1bac6570d8d020e1ba80828a8b17ac21785448bbb395c4b48e8684df37746f6826f1bbd160e15890808397095c2c181cb0791088630688470b15004600882211081175e41c86fb21b116fe64f81b10b130bdc1bf4583862e0964535456f8bc2177c68945698a1a2b322b3c5c71fd505de7ff81768acb27e429c454d8c1a4452291c49d092e196c7cd44ffa1624b4a27dc2db0ec60ac4345413f8c3a223409f44ad92ee1fdc41d417782ee1cea247d03f08e6160213bc1ab117109c674784ad022237a2136ce411cb209bc74d426b84da09c4247827704d635c42918d8884ef35fc2918d6e84e309dc1388e331bf638c2136c4fb09fe25141368da10a4635d227fce6509fe380227dc4fb1bf913fe2918e6289f7392c2918e4889ef348c33e8cdc8393175c2394175839205d2270c21f207a3c72256cbc50b362f02247c9451b15121616d866305ad120e2fe8b8688e71ddc1e444719eb2209440886891ed6161a237cbf5184e36ac5b54223887a088a22ec95918090d6e400835b101110de4548404867b1e7419e8ad2886b1254022849c88230d3419ed2331e110c6e30686fb0e1a2794364853c815706cc0d580aa85bb0f641ed8b1485a7143442b87a9241a17b430686fb0e1a150c2a386c921ae16044d982d2846f211c11b42c98f561a9a15dc50d0b0201e47f242758b7e451212fca7317e108fe2f88654846f280436442238bf6128c275413d820604f44df41338c1a04ca0edc5370db107662ce88ce82671f7c88a81330b0d05762fe85d9034104f621e8a7082671c5421e84ee82631834490411f8b4e1f4431740f38cfa23ca070c56f02b9014607991d500a1007e00f81fe816b178c058c3cf147d02ae20880e1004101d61d08023045a2662034c2ad104500be1ee91aa803f00bc42881fd005e01a442780b1003e25c43ed87d70fbe18340e2850d0bde176c3f5825f06b20e8c2d18237108e2b8405a84fd25761e94055919f047e11cc27e8074815742ac03acebb1605007e01783f700d2213c0e2860d0a1a17bc2ed87eb01622a5c4d38d39002e007c15780dd0956120c0d883c91a6e0d641d190c7216e0c6c31980750b4a404c2a19005074613f457d85e1124e2cec5958b3307b20f2c394407589fa3e0c21b897f1d823ac475f8eb90fe22d02034c02f10a201a40fe4073867e4aea034c0ab005e18340e283f70b4601a403a8073023e03740ed81310fae1f6c2b38ae10bb64aec2578133215904c601780ab0b4601a403a8073023e14e40ed80ef0b6613f41fb860d038a34e46ed8565229a0b241318d5709321a0c098873b2576160c099c2d121c9047e034802f0156168c03a80730b660fdc0e285f50a722b9408f813308de34e2099c02f0b122b942fa84fd07ee0714238856518e2355c24c86830262123478a4083a1ca1b2203acfe3044627c42be4073805e02ac03480830fb61f5c05882d50c1a071427e813301ba03bc0ed8539108e2b8495d8073004229e42c18c6c80e7168c6ab807500e6125c8528ed11dae39ac76e8edf1dce36ec7df864d0d0209d454086a8826700bc05580830b460fdc0e28ae503b211bc08fc4f70af9020e30681330b0e16145088445088e144c1648ae1023e2b92034c0ab005e02c43e682bb0106) (ReplayFast.packedGroup 6 0x16845e645319822166c613422f80b62b8416d82df056219d4117802289ef314444a8cb089bf052c80544c7a036303c2ce8c06895b0a6c5d64011801a004224fc52117c90976224825c881317ac204401b8cc6006a22ec5f908b9116e2ea845a80f701ec8eb40e18ae20382249c58f157d12461e1894c8903007c2124475855a191a145c28b14fd11c61f684de88db0fb435f40fd808e03f21e0c3d5078111762ef8a9483ef0f740fb401d8b1e007222dc5cb098d10b61f98d28883f1c1c41d441d8bbe1b4a20dc5e325190ffe1ec8bf08757101c5a7435f879a0f2c1e78bb917c60d7c5b542e39de64382080c5e3079e233a069c8671211020e5b588951771001604182e301a60eac00285ff1786178430d89331df2215405a400587fe20bc002808307560f742ff81c305c62f0c4dd8bcd0bc2057430d928125724a1c5dd8933126a19dc3d889711dfa243448d8bc503c2167402f84a30202142446f435f803e03a46a5870706bd0ffe17180d3179d001600281f887570b8c0028b708203178408a872706fa445c08086e701764aec572877b02ce14c21bec41f083a2aca1afd32d15c90d76013875325750d5e13b80d685c7020c069800506ae0b8c2f084e318390b8e0698083000a0b8c1abcb7b170e099e2f08a0281a7099c5e188510106034c133830194a63062133c3010106034c1ee85ff0bc2186c4998efd03c2213c0ca85e10c3624fc4778bcd23562eec2f0861b127e23bc13387df07e2124484e4267979a186c49f88ef04ce2ef2180c08301a61784171c11d2501034e0028b7b000a034c5b842dd927e23bc14d42d3879a28fa069c0830c1a00142a7885101a6213c88a85fb0e2a0d4c2f0861b127e23bc49c895d12663d0446583db17062e142518ee909d228fc20b869f075625f417340d38bf61784069426b855e0ac425740d38c3624fc477893912ba2dd45c18e350e4a28fc5b984030e960f3c1c686e7169e2e142fa9300816321f40694083977e00145fc8b7700a7178421b4005800a014c058808303e609ac5e18c1d149219f4587426b84d617840588083000a014c5e78179174509ae05881f30106001402985e10bf6280c30d8939111209aa14dc3db21a909ae5838739177102c6002805301622f0c5af8c1d0bc6280a058c00500a602c42f0826b0bf6186c49a889b04e32e8c44a8b5484d717845018bb919c22daa058c5e1000a014c2fd861b126624d449f889b11de09ac38380b116aa2f3c0e083cf1dda3b5441783df250e0ffc05d87af070a0b6c15288dd063e0d545dd8f31177909ae2f085fb0c3624cc77c80b1016b2f2c13f8bce816317842fd8a0301622daa002c26b0bf600140298bc3016a2d7a135c5e10bf6186c4998f41011224fc4778005109e014c1358b55177a101c5e6426b84d6099c0588b6884d702c45ac4267871a100a12fc3f701ca03640a484c88113183c88a8c9f0e2a0222002c60f038e07cc00f8005222a198464f90c301663ee413d857d15c90956113834e814f027453d408383e6007a029c053177e2fe42f080a71802214404140a78bc210144998f4103e62b0457b405397f217845df805301070ca46024053977e2d6c0538bf9094617ec2f0884f0c3624cc49a89391e82226c4ae889517522144600872521fa13a4081843d0b4606a40d7805b00a6327c12a4053977e3004392884f18060fdc0e3850d0bda097c2b982d300a61e94041425f8a1a071c563860f1a7216048d385a5095e2fdc157869f05b61b9c3a34255a3a62f945df80a7180617842fd861b127224d444d88951752300439289331e8243f408185a3035206bc02d890b07ee183c9398bfb0ee6095412f8bd31a72054c0bb83731f1e099a12fd1d317ca040c2d181a9035e016c5df8c010e4a300c1fb860f02aa01fc12a8d3902ee0dcc12f8bf7013a099e5c883a50d42276a12fc69f083611b212ac7d71f6615cc74f40a7803e2bdc0538ba8848b1bb43224135871a438477980f3879a3e5a050d19115bd022608182ce80c318543928a9280332f943dc8c02800b001400c801f0206018459a8b0d162e2cb42f085fb07c2186c534893310a2232c5f38b3880c30b742fd8afb0bc203ca002c019003e001403081350112474c42890c31f72040c27e8dcd1cae235c70e8245014224cc20285e117f1091665480c9199102867a088cb01422b040648cb6814333ec6598ced0e4a0a9c1ae82ea80c304d404491d310a213f472b88d71c3a01842f08c1914e62f0a030c405127e23bc201835704be2ef2002c855109e001427e873d1d2a11742f08cfb14be1c8c6644005803e00640028855198e13f439e8e9500c2178452f87210cfa335a030c5fb1c320f345dc89fd176900163f7813503be153c41e88530f9a474c27e8e571d32235c70e835f0c4625cc44b80048033007c00c806101422bdc16e85fb10a203cc2f08b47165e230c5a240f39c3202de1e68aee8143006400f806110a20222045cbcd071a2ef2044c089180a17f4079898d11c6186c12485b915aa3322044c0890b72178460e8ad519b2230c6614089998e17ec2028e19126624fc1e68ef911de100c5dc8adf194e2f32030c8550033007c2a784fd03fe07140fe801910ae3b4c8e985a30bea01846f4826708ae09ac2ee8e8712023d3404486b3099202dc273853905aa3a0474782550142)) (q (ReplayFast.packedGroup 6 0xfcc0948d2b035e327c1b78f1d225e1c548b782f90c1e07cc09d81df038e0b842a784f906b20e8c1e482d71e4e07242478d1100220a2437385d702aa068c2348747015219cc441405b8bc20bdc02d85fb102e24d444d817b13fa2dac4308bb8867700dc00283f3025234ac0d781a903e6327c42881950bc20bdc02d833b10aa0f342fd8817126a24fc44d88ef034b22540d2433b8bc22d4c5d38bb903820f3c1ec9169105e17f494388170e2a24d449f82ff11de0a94990835510b1016e1568f6100b60dbc17c87151e3a08ec95c8be306c22fd217bc5e1180a2f945ad85fb22d2205c38a89351ec2226c44a8ba88453327c0f285f507e6071c2a685890e660bcc17b866704f63e5435983a70a6e195c114829c84470f6470c41918c1e07c42c58103044504be0d88a4e81b31d4c32a404d80b63d5a01bc03716ee1784026801f15d62dbc0bc85c1170e21445c1404d81b204bc01b8b8316ee1784002819116de0f3437685fb0c36386449c83d912ba01345ba419196ee02b433d8b7316ea17ec4d48816825f214406cc037000a03645c18b7715862e1a06ccb870bfa2ddc2f0861b126624fc77c88ef01b221545c240d987be43845ba80d9019f43545b74037806e07f2026c54d0e2a1d2a01bc12f077a04ec002833b109e144c0268191109e144c2fa81cd0bc217fc30d893f11de24d448689331dfa033c9408eeb0206017c12a87330e6a19543739077136a00dc0cb8ba684ab17d442783f50c1a14f417f82550fb60f0c15a83a50aef052c91c40cf909e144c2f085ff0c3624e44ae8935121a24cc7a0854f139a300c6008be517520f8c452819b032e1bb4884844b1722040c067825587ea183429e82ff05fa466c3eb87db07860ad41268255004506462fa81c507ea18343ef854d04f61ccc15982f118da121c0d980d381ae1b2a026c005109e17842ff861b127e23bc49c895d126a243449988d91e8218342a78191139a300c6008bd317521bb40268be5060e127c1f188a50336065c22581030aee033e38a87470d3e1a6c25184e9022a466422180cf01a515de29e8de305f901362f085ff0c3624fc4778005109e064428985f5038a18343ef854d0e2a1ccc636804c83230f7483b8bb723562e92026c5130bc217fc30d893912ba24d44868933180630045d485770dda44243a3919917221a6434f80bb04962fdc57285a5013a0644026829c8a2717842ff861b127e23bc49a889b12663bf40ae851313a22ea4775841712ea2e242039281032a0e145d381031fc1144e5a9907716b50cee2f0812f0bfe186c49a890d000a19ec19d81f889f3300461b8bf1080e2d9a1dec851025d06960ae8b5b261a2d620aecbb7112a2da2097c1fd0bfe1784002812f180a205c940893f020623bc83b8bb90dc20ab45fa8e3517c63b1c5b580e91e3a19c45d0412f82ba06944998ef9025e44b41de4421870a497c5d343bd927e23bc1f58bb521aa30020bdcbb5112a2d9a097c15d034a24cc77c87c70f5e456438a8efd0406040c9088195127e23bc00282ad0f1e3d841de8857025e108407487271e4e05ec57084f9088a16a42c344219df244b4210412f8a2604ba210cb6718022fc43a8933285eb1bb464541a58bfe205a0aec1fd10aa05720bdcefd1df2069421082f502aa0a1c37a85a902f50d7e1e786fc82bb00142ff815d180a205c61d835f07ba24cc49f8efd11de3bac0f191b9261a06540818385072e2fd47f08ba082bb00140ae83eb0bfe178430d865f126607e413b8179003105763bb85e1176e2ea41f588b50cbe112c0ae87150f72040c5d28ba705fa11fc0fc477781b20c6c7ab80bb0bc217fc1f5861b0cbe24d400c889b1daa2da43dc8b588ee71cbc6a1473b81462b9237dc3df21a905ee77c8efd242210840ca817a896f0fb47d4447384b60bf219dc5f507ea18340e282ad01d23c9c05680690df61c9c39c847303922b9437388350d9212842578a65067612dc29e8017024618cc20c8f6905f2344498382212376055239cc2ad01d21212393c2ad26351c3e89e8ae48dcb0ec419646df88e248e236dd23d15c9061695d88570f261e9429b854c816306140bf8123024e008201bc5e1022a466488b8037001602c2369c92f2575095631b814b04a91b363668123024e190a366c2fd2336093432146c78496261432346bf8d7e0fb40e280e91e2e35aa35fc3ed038a0ab437083c90fd6048c09388b28d53082c32a447f838a0fb418783c905661f0c2fa825904ae19540a586cb0c6e1bfc482447787da071415680e91c9e3e54242803a86af082c95d431b81d23d5a13bcef90f8e1ebc8ac87151dfa48440ca8203020610841f6831b24be095c125919b074e18dc13b80d703ba17242e386cd0b1616cc23f847702a90c6e1f685ef1dfa3be40d284210566095c051835703b9086e1ec90d4815b0fd4867821b07ea0ab418d8f2705b2039411680ac8cf70fb4156854d0e6a1b84093821b00d23e5418a822e81b30fb41568f570dc2039406c8127004205d413b467792ba4422324c6ed2211188e6a09144847b0f8411e8fa28bbb2fcc1838be08b97168430a459b8bfa464441f457f976e16745d7457d8bf63d2440b45779e823bf40e184a309d210f42c085870a06065448c83b703c115ce3908bca8ae32e142d08b788adb1eac0c490e88acb02640aa453f9782) (q (ReplayFast.packedGroup 6 0xb6c152826b05d614cc08d82731b251c0e3a587150e4a023c5e446f590ae30c45ff8255182e2e040fc85f50cda03a40b38a631792175c35f8727060a41d45f7909904262f7471a83cb24c6239a12acc3117fe2ecc12a884f0aab375c61a425597fe30c45d98c17113e2d940f98b8114c6375c5e48c3518662ecc3768bff170241dc475895d1946302c47388c511ca3bf41ee889f16ca0fd4304874b0e9e44240f181e10e2a1a645cd8103013a0bfc17e82a5049602142aa825504260e8c151427f8c0e09fc39088f9130e32845e4889b0206023c1f98ed51e6602ec3a046dd8bd23b5236dc43d09d11b4e38689488d9f0e9c25b83a48d8328cc3394681a59e11ac6a8467b96b62fec0b88bd28ce71a34333cfe705f9034661d83971741022e0458bbe818f034406480c716a5034657480d115dd110e34d869f0885175e0e28068815f02bc07d42f5838a01a418a82f48b6b0fc44268a3b070516a690687a90dba0d2c9098f788b1317b43d492388ab31a643ad86d28a270acc01044f99dfe03ca0e5c3ef038e0ab40e5448f8c3e098a23bc3cd261d11d61f8836688d30e6490a43ffa4ee34da1bbc611141a1cc409488af06ee168a1dec3f7097a168a1aec5030bb609ac16d86e7106a0d7488b43a187ee071c15690cf02523c5c2d18a3705f10d9e18790e506750d86398808e81df003c00680ef0d950d7620c854a86ab0c3c0c38d371f760e6448b4299a3a20a6219dc30f07e20e6419d4247861e1ea4123834e845b087c11642478312060430f81210b4508b655382af07e20c3c0e390e5045a08ac20a861f1a72091c2d1433ba20a052c3ee82531dc90bde125864705fa1dcc15a835c85eb1de4229847485db03a41cc821f1e3a258c1578637012609448924185861e0fbc0e383c9055e43940c241c9873e0722171c0bb09661c3a170c3cb042a02141dc832c85af0c3c1cc911b0c3e1d92167c39d04961b04009864713923f82140c779002611d20e5c1cb1f2a1c0c1d0821123ed072e15683ef038a3c9c16c80dd03960f2417c812d10fd09de3ce8a3084bf16ac70a42298496341c823422387721b6a0e8c25701260a620e4c21f09c207441a8418587361e7486d9233041e187c84e4131905e128c3908f2d221a13a42ac83b511bd00de3de836680233e1c108400580222fe40028037044616e42f185df16be304c427885112e2306c60c8bd707264b0c201858d11ca23ac7a088d912ba06145f481c916f62b244988195026107260088bf9006e072457d82230bc62d7c2ef8c13109e306c4b88bd70726100c4728efd0d9d0616428884f0a9a3d540c2422380222fe40e4801f175a0f3457d8037000a4c3c5bd85fb231238645af83d9109e08a45f441c9800a00dc1fa860d00222fe40e485b50b7616f42f185df16be304c0f9884f038a25c45bd8c1b17ae0f741e58393235607dc47288ed032a3bf446c88e303c61874081858d1fca1ebc3ef884717d20c1c4f79064839300dc0088bf9000a07245af81c503e62dec2ff83dd2502186c081893f11de43545d6873908ee44bc5f489e51c6a2f5a0e4c01117f200141e7930f16f604a464f8be907b21ca201bc01117f2307401b801f175a0f340e4821b9dee30620e4c011183a00dc00f8bad15f62fe41e683df0802239c44d8ed916be17d40e288e51df24b2c3d780050392177c609850d10aa306c8708be903fa183c64f81b10bb604ac09686811372162a0e4c01117f200dc00f8bad02f2307201bc011183a17f45fc8037183207242f185df16be304c4b88bd70796086c3cd81930b4e1b9c3908dd710b6432c5d68699070a0a04416421b802207242f18b5f0bbe304c4b88bd7000a07cc5bd8bf9183606844728ef904ee43845f441c9802230644fe8bf8806f004460e8855000a00445fc8c1b03920c6c5d683cd0436004400281f316f6306c5fc83df04ee00dc47293132356304c4b88bd68393004460d8bf916be0f3c0e4821b81522fa20e4c005034b18ec0fc41a391ca435209ec0a3142d04c609e85a281530b8c986408984ee239202dc69f1d7100de49982ed127d00665d68afb230e2d7a008c019002200dc02d80a9026217ec40b8933127e3d044778089032217041ff90d48323086c57a413180b6004400c85e10bf6205c49a890d18020bd457b40a980b6006400885e1015205e458385c1187102a602d80190bf6205c49c895d180a30043908ab880b7004400c801f006e17845da8405126624fc77c8f4111de016c5dc8089174e2ea4201838d109e2eda02dc7210f3e0b3c8538ba68033214402d85e1003202a41e685fb02f2088c5fa40a98032016c008801f0bc22e9c5dc92870f72018e42a8bb68033016c2f08be5180a0f9432f88550031016e00880370bc2001464f81310206016c03185fb102e24e4444817919122c1a031c1b1003e0fcc2f08bb9049220bc2fe9287094624cc3d78f410322140c48c83ad2589016e01b8c9f020600140988011003e2bdc6028ba9049203248bf4011867600dc00283f3025234ac0d781a9032a07cc64f805b002217ec40b8935127e226c477817b109e057403180a9079a0692054cb53080e2e9a031cb5b10c22ea2008c005006e0fcc0948c9f03e634ac0ca81a9035e0cec02d912f0e2a17ec2518817126624e449f8f4112ba23bc16784e9109e018c21e82ad04be) (ReplayFast.packedGroup 6 0x5ac00588ad043a1ba43758205840a0c34312421d810a1d2434e821c901b226c0e08bdd1eb62354610866103960e8c6a346df8b3226da0e7c035039e213c3638c2917922e0461983db038e0fdc14d88e511d6232c46c891f12ba1b7c5f790990f7a18045f381030b46065444e83650ac60c1461083c9241a1be415c46df919618440e38bc90be209ec7e485db17ce040c2d181ad034e038c1fd86df0a311f661c28e4287f740343ec41cf815a31143638b65038200d46148bc917ba2e040e781cb17de0e1c4278c3307461c943de8d5b12de35720e7cbc907b62f7461481c1109e3d6c61983fb0412239447388eb1842232c0e7895d01761c947e386df8206213c6198c290b4606b436f84f3181616c47c291288dbf069c0d68bc90be21b7c405c4db09ba10c425580208dbf1c947a943218f3a0c3c10786de84670e4405d8232839f226c96f81cf0b760c823d2cbc911f230d22a3c5470df21c2c0ed86c90f2a26ca2a3c5f110762c9c11f87a70e6a1b622a2c50d0be2151c2a2879303b51a9e3d286a683972fbc5e481cb17b90b1e469889b03a6073c19683310b760b0c15e82c690131e543f885371dca32bc12c814a878b27642f887330e6a211c29b80270a1e3e7c4258a430a960f1426943c793b20fd42f88caf05fe0bf41e183c7049e277c013850f1f3e290c2a5884909a51fc64238caf08291b1e056904e86f71be4385841485e3273c199420187920bc41c140ad806a2ecc1e680ad03e62e045d983cd1a6a059c4278c3304022fbc98688e511ce23ac77e88d312ba2244614860d06f62f747818bc90d8e14f439a8733047e052c38589b303b51b1e3eb87db108e076c65786058e1608fa1bdc73f0ef61e0c5218c210dce33bc6518c0a84030fc45d983cd03e62e040758d35038a30cc83b88e51dfa1b1c1aa827b18421fc415986cb04ae080461481b306f508061ee86050b2607840ca921508d2121c1c2820117351fc60f987f117011b1e5d981f3170230cc83b88e51dfa0f745ee82390726202461487df0fe218240f181e1020606543638dc1173520265ee8393176607cc5c0907711d221ac47388d311ca3bf41ee8d3502ce181462581e1020606543f891cd101630844ec80a304ae202495d8b270f26105429b8f0e9013234c46286e70df20b8420a880890171e0c78391530f5e20263638b9a8fe32ecc7818bc88fcb171c0f842478cc6091a3e8cf5324191b1e1f686c6847317d48a182388f9b059c45b47b187861eae189803a84670c746df82331b951e3e3af87590caa0ad4327478d89461c0a27cc4f91c411de61ef8f0a8a5b20d46c3437d86fa14b23bbc3c3118d1a16342829c8ea30e1440342018d420802368c1710da11ce61c98f9680cb217403246d18f061cfa242c2ad07ea1b840a4812721463c9c2428f9515c214dc12c86d08e531c7438c8aaa8e4f0e4c93d470f9e7e33aa104c5050b26228a103c20704122372386c7c117e51c0e30091668deb18042518eae8d83262c466898911b627d2305cb590f822d8a2f4cbb70f6e2ec225acb690f6e2d8a22cc3ed04960e741079230889b1b042264255912a22641ef84591019088e417850511c2442a0e5c3db070e0c1c4ce80f2806b072c42a8034839709545ff8c33006a305c1118b0100522f741c984b510a230d41ef8ad10342338c61488e511d62d9477c888903962fbc3dc85338c0e444a0e5c1cb193e2ecc0818c88896b00d460b822303f90c8e61a9241034109565ff8c33182e00d41118b0100522f741e58bc907b60e4c1fd88e510a22b8a111c255044630cc5ff831b1eae2d9405d86dd1132226c77e88e706462e044288129186a1b8484c933286470c6c5b283cf06464c345f743238dc221440818203186909565ff8bb3044609544288129186a0f7c1919099101a09aa191cc3303e6327c5b28c29112a217c885425597fe2ecc1e68c3317020f7412a8bef2132214461a860b21c509565c0822303f202265ff8bb3079a214461a808917ba0c8c23f819f036902265ff8c3315a206840448c2884472ffc619822304aa2ecc4288c3503e62d941e7870717920b6c5ee872b15be181c8658987070a067c44d89fb14a90b6e5ff81a104ff472c472425597922ffc12a822284d707cc5b2425583e633845b2422397022f2427180a790a230d201acc3117fe029c580802917ba0f2c01a884f015b3bdc61a403597fe029c580802917ba0f2c0ff8c31182e07f442b8c331da618441c980ad176613f401a8bc904460bd458d422397fe2f74619839318622e6c1d386a114b63ae201ac393080623ac4ae888911ce234c47288cb07960f6c3928ee9066a0444655874b1e461a7c05d82eb006a088a056c40311d6257447388c50c221bb40648c430e9627a437140a797fe305c6188255014e02b40f98b650bd20f3c251884f186a0f7c13f40cd897a0f22056cbff170207e40748a631792213c7938c350dce44e2053cbff1866095442b86f503e62d9460b85e90c2230c40668bdd04d6029c05683a0814f2f243928ee91e461a6434f8b9b014e302a135c95b12c2226c4778ed5082e100c05d8b9b070a33c2066cc17186217a40e383930806239447388eb1196226c4ae8ed51326235405d80cd018205a461085ed0e061b9c25a883b04d63c9c5e4426b93da0f6c3928ee91e461a7c5cd8c0b013a)))) (q (q (ReplayFast.packedGroup 6 0x24fc1d783ad079a3be448d88ef175a2ebc88584030a0a2ee41c2838d20c20b8c5d3830f04f6373c14680ae8b6b48344838d370dce164e05d89e125e62e9a2bccbb718360f342f08e188a67178c2ef8c5e8a4b0f342ef8e188a3b0e2c3bc44d7a3162252234c7c10cbd0fbe1f784691776135c24081eb030a17e45e18bbd102e24cc77c875d109e2f3a26bcba3109e0f34259cef7179d11a61f7846909662bcc0f58afb0bc24c8c4278b06896729cc1f7446987de213c5398b0715de17f4215c3cd11f10d2610f8349220a059c3bd845c882b1e8c2bc43ef90aa2f7c5e583db07de306400285e1084a17e44278e1918720f349438bb50f8206145f843ef83d6213c5da8a4918710e9e2f18a2e82c3092c1f6839d0f9e393482391650a4a492c29b8123024e058435d802101320a8215ec2bd1b950c8e26d8f7f085e286a04dc09b012a00820adc15b1f4d04e61d385f10646211410f871109ea421487b82af01da3c9c7928a45191e1fdc09c8522874f26540fc43238cda07e216dc1c7079209ac157820c84d7059409081f0844742cc78482d905be0efc11140e581ca34fa111c14903e1072e53d837315c106f60f981c707de0d9c0cf88568357372c2f291551cda100c259851d0b89067e38385cd05620efc95b87072386087c1cc80e514aa40f4784814b04a611a2053c61f03e10226081861f0b45002e0058089107a029c383803501da3c9442a884521ee13d479383bf056242140cf92b72386052c1a1856b0d5e42fc27d87150d1e3b946198bc917362fbc3608ade833f029c00580350e0e03b4793885505b60222053c00b006a03b43888f27011220f405381eb17fe30c45ee860707961e92053c089107a215a044cbff001602240cf81f3014e00d40f580ed0e223c9479381930ef6213c6628d1f19ea318c3878ceb02e20f3c6e1873e814f067c0448035014e09ac1e7800b10ae1844792877b0e2203b479385f1186630c45e48bef21323e5c47388eb11d2234c4ae886b081a302c279908509ba199421584290baa12ac2548c2124921b446148bdd046e08342c58445047d067e0d58089006a002c07687111e4e2e045e49099135902260d58089006a029c005871101da07cc42b848516ca2f241e781bd1f2e067c8e18f5a837b002c42b8c31090a2f241ed85f10e2203b430883fb18663c941f781c711ca23ac465895d081a302c279908509ba1994214842b095612a43d690c90c3e105418782a50b6902260d581cb01120f3c0058d2d190e12141ee81bd19c9072e04487ef014e002c42b848517020f741e78bc9037b42547104089811206ae4278c348113002c0448c63187e214424283dd18c219a462640898016071461a8b810d7e21443048bc918621c9408e88ab14460a9413d8f5a80172ecc5ff808903e61b7c1e68b6503820f7c00581cb006a35b43bd85f10e0a4c0490684f5186630842f381ab185206cc5f787b9261a239477c853283672a9c64f81490252419a0d5c6030b2614148858223130e128448d8aa109ad02264f18bff0dbe072c00580350be21c1498083cd01122fbc6198b810f7206f498640898dbe2e045b280890dd5034e0d981ab01a508ce0138d6c8413048c8cd41cb97662f745ff8323046608240058b650396215461941cb97de0c1c1ec81c107a2214461a882f03421ee40e588e506c604a41f9913f11b90c8e0fc8233801621545ee800b041207cc5ff8c3317de2e04428832284132ffc5d9874917ba08241d3819f001600d45cd870509ea36fc11986c68e9321540054209801621545ff8809188a1d241258f5b04122034457871514dd082640487490496002c4288ceb1a5a318c4068129115e1dcc64f872d1a4e082468f85ed004e1d4c41d480d83f220263a48089801607cc42a808917011d2600588550dbe0b6e5ee8bc905b630ca375cbb314ce2f2236fc0a700151b1e43484da8c4b0e740e846019eda40f418145ab8f5248344ec859902520f1a2ccc059257a14da1e3c5470b4634e417e8947078d158e2d584088aab13cc26d445988b2008a291c09d09e60552238c5f108e20e641bd823d1075002e0058bfe8773183c53a400b9862002c5d943218252092c3239047115e0ad479a42cb8be220ec11f87a70e6a00520a7cfc90be2168c6a48149029e1be426e42c787360c82120d30110ad08f61fa87a7101108762cc8aa2815b1b9c042400b8aaa1b1c0568c45001600d44278b65170230cc09485a3032a08f42a38c290c0208745f7909908060f643de88e511ce1b7c46c891f118a302c1b2856309e60ee41828c21241a1b9c4ee82cb0a52414210ec0350a8e30a409485a3038e213c13d821d056616bc610861f0482248c4778403070a149c0cf42419866164c28286010252168c0ca85630ac21ebc21e843f1a7211c460584f30136148a11ec1290b4606540e0884f17ba3d6c20188e711362354610821d17de0f6418389bd058e1ebc0b383c51a71087609485a3109e30cc2f88c9f035a069c61480e3039e202c2798c0b0b62434489441cf8c221be4385837b002a14dc41a905880171b1c0568c45039e27b45b28bc917020f6c4278c3321aa239447388eb11962574406831d0e4a2f9c081811b022e327c5f7909900161f44610400b87b6435447288cb054e0b9c120823d11d6257447388c51136179c81081d30196) (ReplayFast.packedGroup 6 0xae41cc800f003506162cb8bc6816f048405b8bc68243048415d80e1178a16745de85fb07b20e9a070c60f038e038490684c3037d04863f78857179e17f41ef8705241a2f142ce83a681cb07cc5aa40b5811607cc03a8b5500ea039405a41138bc6417a05ac0af0bc602d42024101978a163c5e340e5909e2f3205ac9331df202d2057c855179901d604580af00e901862f08060815f02bc1fb81c70b6a039400281f316be06cc5b185e10bf2185449f88ef01e62d4c9788417071a2d441b38b5881cb16d408081f301ca2d9c5b185fb0e4a03cc5a980ed0e2248348e18b610c462d42079c2dd21e103960f985b5015e0aec0bb80e516b22d4c1c68df501e5038630883f7038e1ea490689d9037e044c67781850df212ac0c480e10d920482072c1f30b4203942798b5c8367165c5b14135912a2ec2089c5f10591040642880ae81cb07cc2c6859d030a2d82057c7ef10ae1fbc05781f3256e03940028c551afa04040898b6a82031fbc95b80051afa07cc62a83db022630bc2fc8101071a03440cf8bf482273a143db853481cb02bc38380e5256e07cc3f780ed0be23c9442284f521ee43bc26d84dd23863ce43ca822305a215ac1a183bf0562175401182db0d5e16bc27d8864815f02bc08985c5015e044c002853515be165c4c7813511de178425641358fde3a140f984b4822704d408985e4826b00143f7859724e2338460a41138bfa0912057c4f503e61c14057920d0be21fbc1ed85e3079e04d46aa8112826b178c3f78135036635f452481c8826b17f41ed83a70fde16742bf813517d507262f48e8480eb022c03a81f307b6213c1158005051a2da40e48c2c8457102c42781f307b63c943d481771afa17ec1d38b6882ef3c940768711238608ac3d3884f10a218441fb82bb046e0e940bb8d38845703b44bd417781da1c444cc822b110a05dc157868d0241102e42781f3254621441ed85151892319414d85fb0e4a23ac70c895d0fa214ca164c7a9241a14342698f5085770fdc64f854d15061f7c0d8848707322592122c3db074d061630881c7037e12ac254850d05921b2454b82bb1422062420540758116091403a83ef03e6061413343ef8be21c44120426787b6001460e8c2f16d617840e4c5f92561061603a824503e607245b485fd03d606140028b5f0c162d9c5b185e10e4619142cd86e70b1e48345b041c98bfa0f3c47c8c370bfa0f3c47c85e303d606143ce800517e230ac3ae851d130e2e7444d81c880eb091442a8c3b256e07cc42a853307b601d41338c1a80eb1c1c07292b710aa03b42f88f25108a13d487b90851e72470c877897b0f2a0b441a184dd077e0ac421c80750baa0b6c3578d7d07dd091612285b50b89179660e8ce1177109162f28603048a07cc2fe92a311f23192122c79d0cd207cc122466d8bfa19145da42458bfa2d7c5a9824516cd19a60f98a430dce0f6c3ff862d9492311a301c5e50bfa0f3c47c85e794922ed22f2c85514922eda2e6cbb719c2306a2e2c1f316d516d61e785158bc60d1a0c0c7a30a22060434387f282431324106858b0a2a04822c9c16701ed14d6002826718290fbe29a906a815f2d4c5248b6a811702bc0458bba875f1ea46b688568117022c0578af0811702bc1f7808b09022f342cb801f075e184442881ff039603bc2d790f109fa2f0c66a89331ad2359c3c68bc4875f2f34045848103fe352c3d483af0b6a03ba1d7ccd5179e1edc94340b78b2e19e44998ef903162f3a045cbcd016e18440e38851174607fc1e685f5179617ec2e08bc3075e2f142ef859d14423864961893507660e1404588c5061e2a0c55383fb23063f2495d85db02c61bcc28c43af92e2241c212808b25e102de05b8b5517462f3c4618179177a177c1aa8bc4816f2e8c4648bce815f02bc57980af016e21445398bde875b183c0e38a9f037e27644fb40b78cfa2f8a057c0af07de02da1a3c5fb147d02de05b801f084a17e40ff834701de2bec2f084a30c5a099c51f8933160e0ebc1d687030c22072c57e434790a24adc5828b071a122bf205bc3db03fe0d1c2c984250bf202dc2ef8afd241a34dc37380bb13c22bba2c9c9710b26177c57e459387b617ec05b42e387b60b8a246cb1114922d221a3c2d512e23fb2171c0b70bfa2c1a05bc0b71c49079e3db866e815f02bc00f83ef03fe0b8c07784fd10ae18440e580f58b5e35f474740ef81de17d40e387111e4a03d47f18a47132a09043ca87a71da605f42468345068e2b3c3088a1903ce474c1b98a990ce90b8e2408851256e164c249893305c63be456f8c3a8b6b1c1c07a85799fc60d268e1897a839703bc0e387a9241a2b9c4a889071a6e352c769922b069e0e9406e86ab0626355c0e542e3a56e0f6c499893f1df223bc88584170806309c5d0838523920d22146c5e30bc2316a057c3ef03fe0f6c05783ef03fe0a3417185790b6a177c5398c228b6b15e41f781ff051a0b8c1ed8a73176a308c1e6859d022515e61f781ff051a0b8c42885790bbe164e33e8c268af315e433e8bb88af3290414d42e3a41a25c44838d370dce164c212428d851a0b8c14d88ed11c610142ef8a730cfa34844288d2485c729cc33e8cbd10a232fa146c7a9241a34dc6b686e7017627845398cbc815f001421285f90af216d46b980050b5e10942cb85f9038e4bac7128933126a)) (q (ReplayFast.packedGroup 6 0x215403d810118fe32042ef85fb0c3224cc77c8adf10a2321203dc07b0e0a4834428928503d62e1c06785e30bbe30f2067c1fb0272033a0fdc01f0446033e53680ce83d707f4069c1c51ada21442f8870509ea28a409c80eb1a6a1fdc87784dd067e175425584a91af21b2c11f83f9088e1f84069858a80f71c14906885118ea31ec6a285df00f6194a08ec4191e8501ee428872b18f5019e03d8c2b00f6019c048807316fe17fc08e8bfd1d8e2d8a08ec79d109e4aec5fe8c2f0dce191203dc00500e60244033807b18022e0c146921b0f3a07ac4278a430e7a1c2c37c802313ae07ec08e82af07b6486c145859308290abe3168c66851b01cc033807b18022e0c6c6921b012201cc3ce884f14861c2c37c802313ae07f439e828b051a177c102428d89c6348a145c58d260a13cc22285750c56161c24e828b105901ee033809100e601ec0028a530f3a213c52186e7170e0f6c3ff4223961231047788c6a80f70014039809100ce2ddc427873d00f610dc2f184e318a501ee3ce8a430e16486c37c802313ae36340cc858d25c615d4315882d073e01ea0dec77d0a0e1ecc186876a823b088c0de811d18b217848b942238bc6081608e9172837b388408e8efd22e623942ef829b18ba27fc623406780e6024410281f900ce17fc0de8223051a30545fe8c2d102e24fc4778403082e0e345cc82ed17d90a9e08e899e84470a3400241bd80ce06f42ff8223054e30545d885e105a50a9e1f385ff1b6235f45298d1d0533177c71283cd1761088e65a8f031a0106f60de897107ce17fc5298a8f11ca24cc86a857f144232e20dec97124e6066654789330c39019e5bf80051a6a03ac03387110691019e002897101d64a1430e8939127e25744778067019f0f6c067406798f231dc63a872500ce1d3479181030d3e31a42918c72820321441d74091977601cc0fc81bd10aa01cc5b881bd0332213c5e78223000a2f1c080920701222ef2111c073037a213c5e78bcb177e29345e285df13f906665e58b710bfe070c5df89bb109e2f3c4178223000a2f0c5e385e1102e481c28f8ecf22e6164449a8bbd00be066438d87170ab61efc48d8277012241840b38bc5094a0df2111cb710bfe2efc52681eb178a12fc11142718bc620aa0dec073040a09c40028bbf178e2dc45e68bc30bf206f440b85e1127e147c477819d0446105c5de8b8b05da07e2138c27113fe1b541468bbf16e2106c5aa428d81da1c442bc427184e209ee6d881f884e31b5430e893f11de2efc5b88223a0ee2e8a102c07303f906f62a78185179901d63bd8f7280e701cc03a8bbe80e701cc03a8bd2836704440334177887e3b5a0b5c455202e34e208bc9350925038621f8cdf13421c542e1855f1a71019e39285fb0b3a4514499893911963d044ae8abb09de3c7c1748f230e9a13b4033869d0d3e110c253897d12020f844a98be70de101ce0d9807500e6213c60181f316b6178c2fd80e1022e2ff4116816b17f2185c4998939126e3d044ae886b10a230043928abb0dea3c8c0818bf71722168c04e81bd043e29ec8e98be505321a643de875082d7213c0708c0303e62d6c2f180ed10a23004202872512721c444ae91c31e462e4208bc177000903862fd884f03e62d6c2f18ba901c22ff4116811709ae2fe208bcbfd045a2ea41ea8c030bc6214460084050e4a088c49a89390dce226c48d895d241a290c0ea874d17f61dec05d869f0a0a14ac5fb84190aa903860f98b5b17520f54153884f1806178c4e6800505762f941f08851180210143928933126a24e407088cb113625745fd8be705ce074c0ea874d0e3e1d2c08b811b006605ac34e86e9040908de5fb86a30e99088e3928f1e8397054c8ef417b822213b2077c17b183101ce0d98075044607fc428861100e6072c0778af71802300c5fc891317f501ce0398af68457040c264407383fe21442fa861107ee071c088822b084a08b48c080bb15ca34dc0be85af1d1e37ac27e927d0a32176c6bc88f700e508ae0ff811110a218440e382bb0456187449988cb17ca2ea460083e117cd08b62cb8c02845700142c69273030e469422d81be8447213c0d941e78b2e079a0d9c0750366088c0f98b5a816b2ea41f480b51801088e0d9807516b630141118c03045617f40028bf9084a17842cb9191240908ae60282230bfa0ebc9398bfb0bbe0282111c5f5260221543738641180106ce2f1807503661e7442a8c0515be2634471898b10da261c39585fb0bc61854111800517f22ff40e4c4a30391088e6008c0514861b9c49541b38bf6300c6028adf131a238c0d983af24e618620e4d1a30aa213a20d9c00525d22ff20a7c5fb0b9504963ae8be48117163c6134075811601d45dd408b8b6a022a090c431085e103a072c5970f6e166a05bc85517c102d62fe87230dda3cda045c075011607cc5ab4075811601d405a80e5016e07340e38005030a2f1c5e18679126624d449b893f1df2226c43588ef031609c47768407179e059c5de83f7061e08b4872905d069e0cec42883850ef62e2c8ab8bca816f07cc05b8b548227049455840b78bc60f3c09080b7030a044c49a893f113623bc0ea8eed080e02ec0b381b3029e1c445de822d05bd053e2f888510c22071c5de83fb04f6053c7e481a7241106ce1fb81c70f52483479286f9177a0c3c13d9123069e) (q (ReplayFast.packedGroup 6 0xa342d58950851b067c2a7831d0006215c018847107e60b240e387c305960d34294889d147216bc6be828d03e64aec50e86e703ae01dc7ec91f105420b4e38a86990c3a24e44ae874716050b2e3d38795029614dc6a1428d83fe3c24834828c8063215c30881c7063a000c01882d3074a1b3c15a82f305961c2c00a42d3825a04ac09481ff05ca26543658a0f244d08f62f8830f047a48e2018c31d0006215c30884b1033e153c0e385a3054e0b4c1c283a520221b3c78b830f034e0dac0d68d3905660ad401087150e6a0b2c172814b08461b9c0e785af1afa0bb4136834f02b60104967803085db010c43b849b259e187449f88ef08063c7c67b42d390ae168c2f883f305a61ea490689d913fe48e40e78a4b05cd0b4e42b85a307e616bc6be82d303e609dc14682d1061e14b2169c5a30c220fcc0ff82e5132a315c81c82c9244e0b7416942e9844a48bc4b142e787860c4c29b82fa85c70fcc0e387c302960d3216ed2ab241d0b4e13e91f115d90b4651c923705930f0c25e41218a1a071c2f58ac70952048209bc12d02560fcc0e382a305920a82018cd991d063904018813685930bbc1128a0683d72d4457688871711067e18e8003033e07ac1648005182a0aec5fe8c2f0bc20f7c95c8715011e07cc5d8926d16c50b2618e8003033e07ac09482b8857704a430883771b5e1cc450685a307860bf44a3869300ee1db41a7836906990ae627a87051ada1e9c3ca8211195e0bf43b1868902950ac609483f30af622bc145c2f91e66260c346865c84ef04a41f981c7055a023c0768f870e81088e81e82f883d707ac18e8003033e04a41118277182a2b2c5fe8b631856227c5d886e1011e0e845f6871522d230ba13bc857063a000c0cf82230252168c13b82a70b1a1fe441987a909e61024214846484ef088c18e8003033e04a41f985a3074209dc3d4920d13b216640e78d39147216ac1d291510c0109de111819f063a000c0f585af04ee0a3437388350e161be41458c2d185617ec60f8c0914424bec651428d8be220ec59387a70f2a052c29b828c855f0e947f44045808a1362145c28b0e6a0a3669c8693115d0a2e09485a3054e18441f981c700460a34189828a854f01e40b5428d81ce15949078fd685173c241a7834d00360a4c148849c84ef16bc18e80030252168c0a984f3089a302430885f107e6071c128883b164e058c0a5837309824b3a128c70b099a282c9674223863a000c00282058a8e215a0fdc2b31e5507ae0f9819f863a000c212800502fb05f40ff41999b062da20c7c50d23e505f61f98a7905ca114c8e684c88203153c6be85b70bc215bc0ab8be8810f4bac40b8c1a80cf021c5be400380ce215400140678202000c033809100e6063c0cc817d033e30ec9038bf3256e0ebc1aa85cd16d1067e048806700060404039818f0332165c0be81eb075e178c2f080f306aa2d7a0bec54f1afa05f46128c3b0bbe124c9038fcd1d0a49e449992c117e60f3c1e68b05070a2da42f4819f0eee17d420f80e924c905f62a78d7d03d6178c2f085df16c2304c613817d0f6e23c457e41eb87b617e493c81e70c320b34583893f033a23bc5fa829b082e2ee45d0819f85da067a0ccc8510005063e1ed8b8510a22e1c0f385e30bc2177c5a78b7b149a2df2080c09100e62ddc1f3800300ce00de42a803681a72f949038c04806f300c01b8bfb10a20ebc6028bf9016b17840f340378bbe079c4288c048007000c033809100e600dc0fc405596ee22445f2403787fe00dc1f380551846177c2c782a680ab0ffc01b8a530a9e1dd40cc403787fe2ddc5c18b7d038a177c249858f127e18bc4778b870806213c5c28397071a2db423a8b74800701cc0fc800300ce17e4048803700aa034c1aa81010b1e02d2080cc2718462ebc2158bfa816b0e6c2fa8241061e14b41f386e70bbe124c166899f127e065408188ef020202d486a866d177102d65fc80b5180904061cd879d061e0d2c3318a0904ee1be4107909d06fe0efc12886370cb23caa069c09100aa0f9c001806700e6034c0438a4d00a603ce5f492071839034e2ef858f0011021e5f59207184d0156033809100e607ac2fc80d30b1e2df201bc857000701cc00181f8805b205c60940098bf21864166893f033a23bc5f29077174d000e0398067109e02440808003109e0d542a78d7d0331000e03980670a9e07f409d81cd012206e40798891033a229c77e88db1266124c0fd87a91a6e061c3fe8e2702a237e406b8d7700060154016888f001221d44b58087031e0e3c01b41fb9afa16bc70f40f397ca2e9c0798bf28203213c08081eba41a34dc37380bb16ee27845b741018a9e17e46be80d396ee2dbc5be83db083901ee2f1843680cf01ec048807300ce014c5bf406780f6019c60a407b800a019e033885501a601ec033809100e607ac212810102fa2144102417d9ada17c438284f51a6a03ac2d7817d09ba24b425584a901361b2c11f84490d5e12720f5c0d300f6019c048885109c6340a069c06710aa07ac03d8067012201cc42883af03f6034c102c1390516088c102428b8bc6177c5b041fb803e07ec111c57f14ce35520fdc3e703f6177c481848c83f749e417141eb80f602440f583e7075e07ec2ef82a70b3a138c68641fb89c633fa0f5c85100cd033e1df90f7090101ee033809100e6) (ReplayFast.packedGroup 6 0x153c6be85af07e61f9c2fa853901fe052c7718e2b0aba3b5c22686c31aa5052e3af87590caa0ad417f40ff8bea1dcc54883f3038e0b2444e888b0f861b2c32a87531fb1012e007819f0a9e35f42d78031047e17e418e800307e631540ff861902520aec49f87730fce23bc0ee804b041203fc0f885c709461e3c7718e2b1ace35a42ad906081ff353c094877307e6071c164889d1e121f0c07f814b069e0a14148863505f908260cf854f063a000c01882bb0fce04a46be85af07e6003451c81f11eba171c3c780999dc638ac2ae8ed6809700c418e8003033e153c15d87e702521dcc6be85af07e6012c04c81f10b8e1e3c12341dd96be306c5f4840717f102661f982c91e120b8a025c19f0a9e0c74001803105761f9c0948d7d0b5e28e404c822505461d84123400f833e153c6be85af006208fc18e800300962a440f9800f025604b442883a5041217d436582b71f72012413e8925253d003e0f98031063a000c54883a5033e153c1f985f5001e0a34157921d03ba0b2c1688313067e0d5a168c3f3038e1f0c2bb42cb8e5e11ca157c36f07860acc9138642851b0fcc0e381e9059222743e1852d095e058a104cc9b171e2e848c98b9e801f003c006818306de1b2c1e1906c8097067c2a78d7d0b5e00c411f85f9063a000c1f981c718aa07fc30c8129126a226c02582ad1296023c17c8f870e5a192a025c129074a0fcc118804b03e2171c146828b041247d41e182b505260abc296865524761abc80c429387860ad429686550e5e1d8a104c15504fa03fc3aa820885171d84145428d801a0dbc1e182b50a5a26ac39782fd0d121d8c145c15304f908fe11f8293120e0a3211fc31d00060a2c096812b0252067c2a78d7d0b5e00c41f981c703ca0a342f982e50c86283c3e18a05047e0bbc14982d71f82121c15b82cb10a21c146b68fdd0ec50b2e2788761099e187422692cf126e21ac6b68c4f068609b464c4293863a000c14583f3025a04ac14682e5140a0bbc01881c7141e1f0c11f86370be604a40cf854f151a0abc14988510e0a35b432a87e706861ac434b8763053a11ec226429385ca287441a814b0d621d8c2788690851b0c740018ecb051700c418e800305160ae40ff428b863a000c01891cd05ca2a341f98d6d0f4e1e5410882ff05fa0f0c32e847f0ee6096c1d286371fd108fe3978753047d091e3a1854f1bee3adc7158ee300be157476b857b089a39ac22b86c30d5a3b72118cb51172a22545c441bb87aa178c0e941ad87323f820b5c6b70d7a008a07ac24b0c8e06b41cc81a705660ba401040ef8af60a2c17e404b874a0b42018c0ef0062067c2a7831d000606ec42b85d303e608c4095812d05ae05ac31b86cb09fa051c07d804b01ea1ea490688790a9222ec28785b10fd2126480a8d38846307cc2e983f3038e168c0b287c307920b2c15992bb05ae1c4c4458657044e2b94365852900ee0a720ddc0ef0062067c2a7831d0006215c76583f3038e168c0b284610f860f24165815b073208c44af834f037647fc91d80771fb20a7480a920c84630e641658227050a1c4c17e883b169a1cd429b85c909bd056e2d4841081df00c418e800301de04a427e812d0256067c2a781c710ae07fc31b86cb02b60e9478b830f11623f4c07d415b81ea1ea457392ac81df215c2d1819f0a9e0c7400183f3038e05943e183c905660a341d29011035a187c69c8735029603bc31b8fd30d9503be18e8003038e0fcc0cf854f10ae05943e185a3051a404469c873502960e941e482b303fe03bc90682470b3103be42b831d0006168c14690111a721cd438a83f3033e153c0b281c707920acc1d2861f06d6069c01887c3095e118430885af1afa187449a893911362574077815b10721c4c3e285da82b7071c1f987c30296118432a85c909be277c118834f02b60104335929f0d322e545c486ed0e8d0a36018831d0006215c2d181c707e6067c2a781650f860f2415984af08c2184429682dd0b1216bc6be861d126a226c0b182d101de28948f741638bea058c95d416587860c3c1de4031863a000c1498129006207943fe81ff05ca114a018c31d0006215c0cf854f052604b4095812902060a3401884710c2217c41f981c70b5e35f40f281ff05ca190c31b8263141e281c05d816505e60bbc28b8d390fd20dcc169830d10750b4e2a78d7d0b5e20d41a191ef053a01fc1764293863a000c42b803108e217c40cf854f07e6071c2d182c90f860b2c41d870b052616641e342938be20c7400188570062071c1f9819f0a9e11c42d182c90f860b2c41d86e7051a16bc6be829303e60cec0eb8de50a52334c8f880771fb20b4c14e433b8be220ec572830d89a23a3a149c19f0a9e35f42f8831d0006215c01881c707e611c42d182c90f860b2c41d870b1472065414683850bf207fc784834f05260a1414888af169a1cd429b84df0a061874499893f061a247c47785611afa16bc6cc8e9b1d1e100c23184f319ed0c362f8831d0006071c1f9819f0a9e11c42d182c90f860b2c41d81ff115e1c546be86e71e3d0a3618e800310ae00c4308819f0a9e0fcc0e3828d0b46040c094812b025a07fc31b82e50c8628745078a0701761ea441a82e305e616bc6be8373026e01fc8f782ed827e2c0a146c1e5033e153c18e800310ae00c423883f3038e0b243e182cb069a))))) (q (q (q (ReplayFast.packedGroup 6 0xc1f9801709fa01ac0968d3120de010404f928b024a20a44138434813f003c40f801880d747ec27e83f323ea168c0f882b501de171c0ff82b700da0bf479989830aea19344148494802f0114002800f00320c7400183f3038e005c095812d09fa207c035809f1a761aac0ff409f800a13f440f8103055a0bbc414918d21621aac8be81ea80d701ac092882710521272035c06b10524632035c3c32162054200bc00f00320e6c0228005063a000c1f981c709fa207c035806f05fe0be469d836f19961a3c00b85a303e207fc39b85c7201e160c646406f800a10942fc82ad056603ec6568b4315ee2bbc2ec819080d70fcc0068a3906de07c41e185c703fe060c8d4834e8033011400280190a0216b4052842480330114007831d000601ac095812d09fa17ec0378a0f0f3a28747d884610032031c6e6406f863a000c035812d001e01bc022831d000601ac27e812d000a003c1f981af02ba027c8c68125104a1262092cf812039027e85892a680d70114007831d00060fcc09281fb1e1a027c130806b00da0ab415a81f105fa1cdc2e388bb260107ee007800d00df1e740374125808a0014007831d00060fcc0fd84fd044a049417f82f90af6090441286b90876125a120c4fd093210ec4278982824b0ab41598125207a03ec8588cad09322bb42bd8e5a844b1e843c892d7044a0be42bd8820844b0ab415982b5046a03ec2ba8cad04f22bb20fdc045000a0c7400183f3038e003427e81af02ba132c17f836f195a1c5478b8afb16062bfc57e8aef0dda163c78f41af8f3a003a0d4c855001d011600788550089038e09483f31a5606bc0d484c901c607ea0cfc2fd05f21a0c32e4125878604920aec3c324650496955900280df41bc8f64045801e0c74001806f008a213c1cd830f04ee17c412083210a5901669199236808b0114427800e808b01bc2f882410e160c74001800f0f3a09dc0f9812907e61ec409282b100b20e14414839f104e067c11f81f10ba20114123817d044a0574604424790ee44740a8c04f069d01160a98151008a447a11fca391e1208d41a7419f863a000c13b81f309e6408c0a88a35069e059c98b87750446163c045819f16c1088e6178b63033f178c45b4059863a000c03785f1024a0ac41f982410e1604a43d886f9001e1e7413b81f30a5a2b4c1a59233031a067c2d6911d041220b43d78059115e0a1c1118225a59e165454e42239812301c00e8c108413204435a92230045067e27986c5013a11442914125863a000c1f9806f038e17c4120870b02521ec41e482b30df21b9c00781f3243634ac4eb84c90cba06a419e80e7070a20a441381250ce6404c0228155099a05f429892e3260a0f7c3ff417da59e2d745fb80251821011607381530089049604d8445204501be007831d000601bc0ff879d14f903fe5d3875d177103660928c0480df003c427806e814b0574747406f801e0c7400183f301b2153c03785ad03fe17cc172879d26020fbc3858097239a1ec40ae80a5073e28745698fd903ae1c540a680ff23e105365838afd15ea177c8b440a5863a000c3d880a501ea08d41c2834f03ae05320aec58f0b2a301a0a6d1f115ee2c1c5778afd15ea0f3470840ff81fe0164416414b844a47b207fc28f052a088a037c0d9001e0c7400181ff0be60b943ce930107de1c2c0378097825604b450e86ab073e08d2037c00f0be64c0438583ef0f3a0b942a7831d00060fcc8e6809710520e7c4138815046a1aac07f91fb00de05342c787750116051e6118dd7175d03fe1f980ef2045025e3ce8a1d01ea093404b902e81eb08d4296903d0f55036618e800302fa1092008c3f3038e0ab44a58011011d010e7da870d187500c607a81ac801f003c1878031047e067c2a7831d00060fcc0e38043152207cc48387c3096e0acc06c812d03da079417784af090e1b2c94c92bf229d03660e383f3061e1f0c54885f508fe0362021c00f061e0c7400181ff0252010c07a83990ec9010e18e8003001e07fc018819f0a9e071c25b82b302521b8411f85f901fe051c1b5861f05fa1d4c90685af1afa315430c8043126a226c1184147838e0fcc18787c3025207c42e785c7028e0db406cc2fd0e5e03620a3c48704b2137c354404385fa1d643aa826d008642ea07fc31d0006003c0ff8031033e153c15d81c7096e0acc09486e1061e08fc2fc92930a5a16242d78d7d18aa186449a889b04620a2c0aa91dd008213fc30f863f12ae307460987af0039003e11f8031033e153c18e800307e6071c00780ff02ba2a442f78d3703e6222c0a5812b03da3ee40a38225041228348d98f45095e18f41b98c9484131f9c90687970eb63254105414b8ee6168c0a5415d81fe003c018819f0a9e0c7400181ff02520aec3b9814b8fce48343cb820a81ff003c11f8031063a000c1f980ff152234dc0f983a5243a12441b787a9255903fe18e80031d96003c018819f0a9e0c7400183f3074a07fc15d87e7241a17b495b87970dfe1d7c3ad8293007502660ae8c1a8097144c1b7400f806208fc0cf854f063a000c2d78d7d001e012c0f980ff03ca2144096812b1522153c1f981c70fce1b2c7dc803f0092026409b829d05de093c7c3820b067102662a787611b36026207fc54f07e61dcc07f86110e6228342d18fd905fa466c3b68a39143a0a1435540ff8ee6) (ReplayFast.packedGroup 6 0x7e200cc5f9010d00260068019001207e41aa806d063a000c42b81fd00de01c41c283990bf200b45d492f1176d00b60028d7d00fa100c1e688ed1f9a238c2ef802c80fb2fe45c88c011806205c37680798cee24e2038c1c5096e0acc1878a2500e21b2c0a48527244d01be006801900120d5403685f9063a000c18783ed038a00142d78d7d16f62ddc5c18b8516de205c37683cd126a3a7497888c5106a1f62036c0051afa2dfc5fe8c1f0bfe0f7414c4009801a006400281b9063a000c0fe81f9001233cc0364009800a35f4004406da41a34dc0c387a90ffa052406b90070e26198c1a8928b08f20e92004c06d00de0404004406f96ee2dd49798b84801300241ee83e317c901b60028b7f17fa307c2ff86a5053101ae022800525b6186449989351dfa3be444d804b00b2010c07988910f8e13da02cc005182a04d45b1404b96f62d3c44a8b6e8033003c00c800d04f5010615981230956036c05c401b89e6388a00cc019063a000c1028d7c80330c740018857003611c400d800f063a000c42b83f5003216bc0068011047a07e43f881c505ca03ac69a84b7046a0d141598a430d56049c12b84871d7a01e41fa929f05fa055442584f304a22e4a00dc00f063a000c42b8019001a06e400d83f5002207e40e282e501d61b3429b8f87056602cc3658523089a011a00dc00f063a000c42b8019001a0fd42d785f1002207e41d282e501d6010490f801b0246049c1778a0480373d2c07582e503720abc036827d02aa13cc219801b172501060e283f505ce48e41e48795056614dc365812705f9006618e82050005004631386290c09003e0fe800d801e006418e8003001a012c00280410252004404781c71e2e0ab402c4041838e0ab43d183f3008204ac096806b1a7607fc3f586aa80d704b409581ff0fd62872020c1c7055a0fcc17c82ff0d1e01ac1cf8d3d216a01042d18f7680d72b9c0ff404b863a000c00c800d148e09dc0ff40478126093403e401983520062022c5e30bc22d7a00cc00f109e006418e8003001e011400681290f460fcc90685ed200e22ec3898f770cc6193c457903d073e20a485a91db235900ee3c5893480374b3c340846b08be4cba00cc00f00760e7c1cd831d00060034022809703e604a43d183f3038e483442789d90df220a40378815104e03bc3d8893b00961e5c1e4801b00464a2c12d81670bf6006403e8153012a271c5c98b990b2a3a3a00cc38523fe408c00c84d509a2359448e8b928033408c0aa84cd02fa011c2ca8b5d1726178c30d89331df2006407f404784462ff201dc31d0006003c006804507e61e8c094803b038e483442789d900de1ec407a83c9056600840498fd900d63dda01dc5eb086206242b6815d008e152c287803a812f169c0c780e280df0c440c040478862062426591ea808b0034007884f241a1e8c18e800303fe34dc0c3804511764afc7bb8047073e3f4424582b50859011e4ea8916808b061c90687a307e6276417286f7012e1ec434340318bda071c1dc4017913e2ec2006c00f10aa0c740018017008a003c00681c7055a04a40478f17000a0162006c31d0006005c09480470c9e0114002800f001a00c402cc3f305f21a3c0e383c91496059402c400d802e0c7400180470c9e04a41f982f90d1e003c00690b50b4601660f887370b8e401c980400d863a000c00b8047008a06bc002864f02520fcc0e38aa707920dbc1888165001a07cc0c6898315b5011e18e8003056a005c0948045001e0fcc023839f0f3a40f411387130786071c98092bb0b8e056c0f84047801e213c0078017008e01140d78005063a000c0f9839b02520fcc02c8627130622bc13290b5001a48ec0f8928b0b8e45449804059856a0f0c09483f30e264c042e3823f03e1011e0d7831d000604a41f983c31b0e4aec91c80590fc9005e0078855008a003c00b839f063a000c1f9804700de0ab410f8f1d05b2098483e86c5106a1e2432d80f880df011c0228005001e005c1cf831d00060fcc0378261035e052c04f80a507e60be432385a3050e14a41a8409f801e005c1cf804700de06bc0a5831d00060fcc130809f014b04ac50e81fe813f005c007831d00060fcc023806f073e06bc0a582ff05f23ccc4c1828700760d4495d8175031901be023804509fa003c00b839f063a000c1e182b3056a06bc0a5903d069a089c14a8713013e01bc6ab863703fd027e05980971d262c0c5da918916cd01be18e8003056a011400b800f073e00140d7903d044e1c4c023828707860d341f982fd0e6e11b429481f10b8e4c02023c045001e005c1cf831d00061e7403782ad043e13843c4809f01f20374023812d0d5501be022831d0006003c00b879d073e01bc04f92ad025a04ac36581fe813f0c7400183f3001e011400280170f3a0bfc17c8647049a027c2d1889d147228140ff409f863a000c00291af0e2a13f41cf82690fda027c362844f051216b40a683511c7e3a046568e8f08ce03f204fc2a3105a42c473f406f863a000c0078045002e13f43ce839f056a057481e822700de114c104813680df0c74001800f002e0e7c03582b5008a1e7481e822708b20574037406b849e1ad41504041952207fa00cc5f90c3624fc47789331df20364338817917e9005e0d48045000a109400b85010b5a029200bc045000a003c00c839b063a)) (q (ReplayFast.packedGroup 6 0x2f3a023c04500120014050804717a62d5c5eb8bdb00922e9444a889910a23be45f1818b016d0126004808f06c21c5495c8be2808f2144023804901f501365d88bb915a22eda024c0490bf6011430d893511360164026889501963072026cbb915a2018a024c04516a605e45b54047801200141f98129055a0be42bd81c71b461b8423080cd1eae01240ba86d3008e284c18c804c814302840d440fb97f22ea407d8b5a8143214442a80050bf6011430d893f11de06ac0508bfd185e068461640a1808a02846028b6b18760f3c0ce41ab978e2efc5e78ad1179902965e58c39008a17ec60c80a516cd028602280a10356165c5b44061845a01820d6c2671809033615686e1019906ae05085fb0b2e029460d40a18bf60282052c72b0142029456f41a9800601cc5b940a5930e262c43680a4833b0f6c0a4419b886e333a0cbc3d30bc6052208cc5ff07ba1c9a08ac4e50232045448c88670ab61da428541918e1203b4793418f886e1c94093c5b9024d05de2ca8176824b0854092400d8b1e00320bdc5fb02f506360028bfc831317ac40541278c122a12023c127008d061e0028c14807f00fc0e5418387961ce20c0c4c70b3d03f61ee80fc82fb35cc01a4003863a000a0bac3c30d15001e0158006818f16842fc8979018d056e1e9815a82cb0c9c192845c82bb177c2fc8ff71bdd056e2ef8171007717fc01d861882af085472041098c3a24e44ae8935121a231406486ed0c9212ec8c086390432328c02b88f4820b0414084827282a71e0c284816d11f905463c19250823b17f408e40bf87ba17fc05f414d86f2268a0a4c5f90291052e1c882e08293165c515413787be184a09ac7830b3a177c1e885ff126e21ac49a88d312663bf447183e3071222940de81e3245a20140cd8197022a1ebc3dd853d158a1c5415486e9094e1b5a092c3950505048e1258e76823b0f7c467410187b203a2056c77b064e02b495d40fd87d60f9c66740cb8bc605e205fc39303b1017e2f185ff0c3224d444d81bb02d24b7c05f80cb126e21ac49c895d07c622941c4844b00be0d6c4038aa910c61e043bf87bb0e5224a4374874681f715f444a40f99dfa3be42ab9210805b0e1c01640f58a9a1f7c38a80f38db6161a074c39307960c1c46e82a501d21c543a5874d05820afc3fd880e81d30fd429e83030f5e08ec1b140db872a1d348db880681af0fc41c140d381762ada068d0fb1ebd031e1c487bd043902e68c281d28167178c6b040a58bf2072204fd02b1bdd026646a889b126a167413a88a2810f1e0c04340978eba3bcc71a40958e42166a043c3892491020e3e5916506fe259412c8caf00461e648bc40798dce02ec08e4071845a2ff2037c6ed00f21852025c597009501ae1e68fcc80cf0fac0f3404b87c606740ab85b7059900b60ce81f6802317fc241400d8bbe124c282902c8013002418e8003001a004434a81f88023002418e8003001e0034008831b03f10046004831d0006003c1568885001a0044427879d005a071407483ff263614e495d8f1d15ca35cc373920306820f5c03580670b1e124c4998efd1df20154025889117e244345fa406b800a4b6c5bf8c1517fa2fb46178c1f1732070c417838b035500b6002804500d601c4037802d033a2292038c06b008a2e1c5bb8b7507be11a2035c00525b62dfc60a8bfd17da30bc5b1835f102d0046004831d0006003c156888510ae17ec00880e90bae41d4572401180d6002418e8003055a0034022861b126624d449f8efd113623bc02a81dd002222445f98b59082e1b745528b8e80d70014004831d0006003c156800d16fe30546168bfd17da0e3440b893f11de25d420b8b631a662e62025cb870fa62dd2016cec716b100465c283ab16e900260048851001221540088005009649c40388009001a0c74001802d00d60d540418597170a306c61d825516d1020e0028b7f182a2d8c12a8c2e80d700240088071000a003418e80030fce06e43cb87fd010607e2025c06b00e20d54025406b80220014006807100120c74001806b0fce06e43cb87fd010734dc90681fd0416035c0a482ca80e30024428807110aa0022038c011000a003496d80091ae60c740018d7d005a1864499893f1dfa23bc0388b87185e2ee41ee9173059a22441e68103032a2fd48dc81ad01a101c60048011063a000c00680051afa00b402592db1ae60f7c038808308fe4444337899f22420b32041c005010e178430c866f1266010c77c8aad185901c60028b8516fe31f40f3404b8022001400692db0012011430c893511360164025802d07ba02640f38083183901b65bf859516f100de5be858f16fd00b60068b7717fa00dc1f58c048023002418e8003001a00b4513800f00820ae4093863680130c74001800d00120044016884f00da001496d809500e101b63ce92bb038a0fb4187839b06961f0c331806c812b00140378087102e24cc49f8ef911de41dc07f8bb0810f00140798c1480e32dec5bb8b6f170e17840bc406d88da0e6c187879d08b2400a008c0090f3a0c74001884f0be2004452186f9058e00b403685ff001a2934043807117e22ed461c8c23079a177c37e861a80e30f742ff80711772149461340719bae01c45d740879802301403ecbfb00e3177c415406d801a01b2037c0d317f901b65bb8b8316de375c5c3402d801a) (q (ReplayFast.packedGroup 6 0x10405040498176013400b8c0118061c947918b9100921c4416f8f25013a084c3bd914917c9012605d8c03009a300418e801700923c7c90586e705862fdc2798a2c813b044c1fb86110e22475444286750786069c288826a80df153c00b806f0bc619e449a893f113623bc55b92e711aa38d405d8167013a020409485a3008230945f980a1839e044c30f81a70862062406884f30b6102762da8bcd072602ca040c393080501be97c8b6880b303b402ac7111e4d00960f98059063a005c2f88025180a2dac037858d0b2a022c02a8c1080df01342fc8679127e23bc71a8bf5048a17dc5e783211741009600b85f1063a153c012858d0b2a163c0378c8317ee01563cd805480df0f2c04b83df009a01bc09480810bc627f400b8c23181a1e6c047c593142901be02685f9002e01942f189fd18462f2c8f485e6804b005c026802516b630042f186790c5e24cc49a8939177e3be444d895d01b24b9c46a832102ce2fec3908b910f36285411b4025812e0f7c1e5882f009a01bc09480810382178c33c8025222224d447187151136193c97382a5063e0eea040cb6716b2375c3708b5280df0f7c2fc80650bc619e48888933239615ca032cb6711f22d5202cc04d10ad01562048429142a039c0af8542809b0134004805510a22f8a02ac04d00aa005c07580090e0a28a495d8ae508321dec2a0800d17b10156026800917a60f7c5ab85e303ce02da026c85510a20134004854f002e1c1409c804500aa03ac51492bb04722b9404085411afa4a0a02ac1f9009b214442a80170e0a153c00b804d03220114094804107e607cc27a805518062d6c602822d0132178c8c98bfb17ca016422685b102ee2fda02ac129002e01041f984f50a9e01540658c3b00a602641ec8c2717ea016422685b102ee304202cc4f5197610a40738567014d01565b58ad116d10136428885503e6153c0d5804d18062d6c602822d0f6e178c742404d87b60134029cb6b032e30ea026cad116d2178c1944049975206745db4045809a2ea200bc045109e0024022805917f22f4c00b85ff009230040ef818d102e24cc77e805500a62efc2428ba913a22d6c11c81c50dda0fc449c895d126a246c48685e1000a300c116806f1722092c89d80bb15ca059c6f78bfb0162191c17e83c30e2a211c10087471d7a45b2029c05917f2014c00b4059811e005c1ee80090bfe001402c8bd717b6178440b8477089624cc5d281031dfa1b844488bd080b30114002805900ca3052047c017000a023c5e38053030d023e00b8009011e02440298bd6811f012400b808f06022f0a047c3cb002e0f7402285ff0bc2052442780618bc228fc5e6404990a2011600b8009008a30746028be30bc20122022c017008a2fe42f0806100c720ac6004061808a005c1f58bf90bc206340f3885518050116004804517ae0f2c10d804500122f5c0028c1515a2215460d4045802e00242f0804500b220ac5ef40598bc2005c024c3cb261d011e90380f9023a01ac2104045808e011418d8017000a01245d885e108ed012600b85e107d620bc2ff81c30c36197c4998efd01f23bac2ad84a320c1011e00b8047183a014c5e74047802e03f400485ff008e018c0248bc317ae2b7460c4049802e138c2f080170bfe04340484047802e138c002809110aa06aa022d04f002d00ce40b893512663d0477c85e10261005e0048005002e00cc5bd8b7f16ee2dcc2fc804516e2205c49f88ef1c6a2dd435f8b6f026e17dc97c8b8716da05845c24045801200cc5b98b77079600145bf85f916f6178451f403383e6005e0fc8045001200140e3804700660fcc094801717a62d5c5ef8bd7113e2e940478715019a4ae42d18be2802f04a41f98005002e2fe40c68b5b0bf2205c4e8893317521b842308ef90592168c06c4017800a012402c8b631856005c0c340598092018402c8065a5f2213c60d40598c2201640e085f90252071c022881713a224cc49a893f113623bc46a8e35175e2e9c2f6884f176e46ac20b83b70462191c15982b5094612bc789891880c3012402c812900c2307460c8dd7175901862fc8005102e24cc49a893f1df2226c47788951772013407f83df0452104c5c44059808a2d4c97c817916d2213c5b5404982520fcc0e38005009203342d14049811e0fcc09482ad05f21a3c38a81c7008a001437080cd10ae07c47bb85c72572064c41d877b08dd00ce02381a9006601245fc8ba9177e30043808b5a809300cc00283cb014201245e38c2b0dde061a024c3cb014200cc02285f9147e2f0c4e88ba28033002400c8757258100ce022804900b22fe40c68b5b0bf207041e9861b126a226c0ea81d3006603040b48009180217e44278c030c3624e44ae893311b23d045df89cd0276018439284a30206046c37a84e91e46168c032886317ee2e440ca88bd013a03ec1f085211e2103ee5c88441109e08b42fc861117ca409c08983fb034e08bc3ee82531b1e34bc83140a1808a00145b18b550bf228fa02cc3cb008a17ec30d8935113601640e081d503a6235405d81670bf6186c49f88ef126a2434499884f014a02845e140a5879628fa050c5fb0c22071c5e68bc52356128c2f683b706ba246202cca3f16a9012602c804900c72fe45df8631180101261e5804880b306b45e74049808a00142fd8049014a30aa024ca3f13fa) (ReplayFast.packedGroup 6 0xc7457b8c01003e2ea402d83ad153e27642fd84250b2e43c44998939126e3d0448f888912ba21ac0688b9100d22efc02b8385093e01de62b824b0fe23f1202bc021001a17b457b88511802146c00f8ba900b60eb42fd84250b2e43c44998f41123e24e4444895d00d22efc1fb893710d618440688b91153e0c7411c8057010e075c0bf826308a6473462b80a3074647fc03b83371ab2426c14f408793b20eb43088ae5078a02ec6578d390282005422a83a31c12139c7064057804200342f688511802146c02d85fb0b2e43c44998f41123e24e4444895d00d22efc1fb893710d618440688935118a276418e816715ca0f1405d8caf1a72050410c8639002a1ebc02b83a3043a20145fb88f5065610a472440698c22071c06080e108522fda02dc18d17f2165c084401f80422bdc4288c01001a17b430881c7090243c449989391e8222244ae801f1e4a27c47f1854101822efa00fc02117f2178457b8851180212048788939111224d448689331e8200343f5801f0bda0c745608bbf00b6071c03482ad0fd60fdc3088ae502fe098c229837105f1016e0e380690c2202ec06e913b0282036c3738103107649642d1404b838e1534125804b0e660a7418b816a801b008400681f300b60e4c20188ed11c618740f980b31b05016e5fd809916b500360ff800d0726214402d8c230bf64b048a2405b80422144006839325f2120402d84250bea184420188e511ce23ac47488ed1e822314469895d10d6238c30e858d0b3a0b542bf8ac90bf6101440185b90b7616f402f8beb02020d8c081886f0dc613ac01588fe80bf06c464f81030265016e20188ed11c618742ce82d5184629cc5e2400d80b6008442883f7063a2bdc9398bfb18021e0c30e8935127224dc469888910d62abc5c8800d084a12045d483d103662efc02f8be506b20c1c198816715ca01d605d80f101be08ac0a0405f87a2187449c895d126a234c1fb81c70362327c3ef854d040245940818715060a0e148c0874b05860cba006c8511802187449b886b1272257444489331e821e0c2fa8611038e00340ae80870832059c5f280c115ca2efc05d80f10282040c62b405b800a109497c802110a20014212817d019a24dc4358939111224d448d8d7d15ee2fe45fd8c010f0605740a88173010e054c557816717ca2e4457280bb00b60bd45d486ed014d016e4e68af7177e0504082863880970fd43ef82010a9900860fc804b00420e4c0fe8017038a016c02f8b7f0c1a100c6b088ed0bbe238c5be861d037e15c425584f30135017e00b8851038a0e4c1e585ff005e07dc47281951e82017c4ec807518562ed4306850d09f206fc5e584a10db21c5436d82208037006c255809a80eb005c4288d3500be276401788ed11c623ac4ae88e711a623141c985ff079607dc0ca8119020623941ee81c301d6186c30e85bb0b1a294c03a80410146027c05080ab8c1a3f943eb81da8143005c5d8883317da006c2e880e8813f1fc412b80d680eb163400b81850a7e18347f284f30fb61f5c050832280bf17fc01788ed11c64514475895d11ce234c46288e51e820e4c1e581f7032a046408183dd03862ebc6118c1f0c1a358427c861d0b7216ec5e2858d01d203d45f5405b83fa005c69a816710a203ac025802107961c447928f270ef6016c5bf8b8316e218342fd8a3f0e4a05342ef88d116ea2df408187df153e143429d80ab0b09016e0fe80171e4a1dec38880eb1a6a059c0108393079600bc47388d30666084c16f404ba5f200860fe801716ee27340768ba900422ff40258b5b0bc602645fd885118023c0c2028bbf126a226c9738167234a15145fb858d0d3e017c5f283c50a99012e3068017063a07144288c011e062efc02581bf13b212a40ed86c90c661e4c95d8cef20b2130c1ba8bf707460d6402d404b802e21446008d351e062efc0b380eb0c1a17fc4e6927317f618742ef8783026a24cc49a887117ca3d0448d8b910fbe153429787150b86140c27684e9020610f429185b30b0100860fe81f916ee012c5f2804d0a9e03b42ff80171a6a059c04f8bfb21e234d40bf89d9153e059c18e823907e22ea45bb8933126a3bf446588d300ea2efc02087f10162008412b80d7032a3af40f083b102260e141ca81d11721044e1e8832d066208543bd8b9120b2067c14e40d79e1e270406b409f8bbe027c8a240ed96ee005c09c80ed0e223004793818f177d031e36980c6813746942d2842918de026c68c80a281c3044407040fd984a198461640fb97f619845fe40db862a123a068c6a101b503362fc861a818f48a4125867e81831c9419a817b0e9602ec25086e721f6176a05bc1b709e21372007c00f15e5029e0028bf9190603242f09199121e417a050c70b0df21b2204ec78725cd01d66008915175101be0f9802500122d5c012800917a600940398009002e178c0268bdf0252153c1e7840513fa24d449f8be3113623bc2d1884f03a607541538be102ce02ec20b8407171a2f44291809d17aa16b4894402583e60094024c84f002e153c024858d045a165c6be883316d213cc2f18405126a226c77689c5156d012600b831d009a153c0378b5b1802300c2f183d30cf2026449a8939126e2fec44d88d312ba21ac55b92e70176059c0248bbf013a0d645f280c70f7a2fdc40284f3085201d204ec1290b46)))) (q (q (ReplayFast.packedGroup 6 0x5400b804500d2215a022c31d0006005c02c823901d6003402980390e0a01146be85af2505014e006885680a32ddc03e8c0080332fec5688c24802b014400c801509022bfc57b8b0515de00146eb8b0303de4a54244405180322bdc57e8b0505aa0f2c1c985df0239005600a8018807b1c1c20f82ad2452188200ac05315ed000e00a800d179e2efc03b8b5500be005401e805717962f1c002806509ea000c3078073063a033c384805100f2143452282db0786221203cc015000601cc02b8bcb00ee2d545e28099015d01de00181f300cb005401e8057179600345e78bbf07be2f1c0028481174643540bc88ed0bbe238c5e2885503de14fc30e4057800601cc00a8bbf07960034259403d8006153c00a8073001a2f3c5df81ab07963bdc42a8bca802b000c0398015007a01dc2fe80650bc6015c30d40658796019442a872b03ea2da203bc3e900ee2d6a02bc3cb07d2384a01ec0150cfa00f2025cbf9016a300a01ec015000600f40f98481009500f600a800300e601bc01e8af710aa014e5688b0480972bbc5248af6807b00542fe800300e62bdc56e8b02802b012c0018073001a00f45b585e3002a30141ed805317723bbc14d8b0711da03dc01288e302ce30bc8d28a171822053c61d4053801a30145b585e3000601cc79291e9208a30ec02991ab185e23b40f785fb11c64abc30c402180422352025c00300e6003400a803d03e62c1c02a83cb14e6412461c88eb11da2154382888911c60cd430e80bb19764aba01ec00d000601cc00b8005084a17e460e85e1014a301200ac00300e6003402a83cb184e177c1a34003802a2dc401e801503fa000c5b9804b07d2015c5a780778bc60a5a02bc5fd002e01a45bb8add1705012e5be8b7300962d3c46a91cb1131012e5b985fd002e2ddc1e588f91706013401c8b7e807b012c00ac015007a07f400b805716aa178c4158bcb02722efc02fc0cb1745015e04885ff002e2efc1e58057178a01a45e585731bae432c5d1839323d22f3202bc091177e0f2c2ef80bf179a21544fe8bca802b005401ec07b09c600f4027c00d16d500f62718056807313d40758705145221545728d6d191e013c8c790ad007a00e41c0405783fa005c0068057009a01dc02f406989ea03ac3828a2915ca32ec034407789ea03ac617870514522b940f78069898a3dfa02fc057000601540068be3184e0f2c42a85df017e30ea02bc05700bd006e07584f30035017e0068d0b0e4a049c0cd4057801a294c61c4055801a3012025c00d170d007e1e59048803300345834015979e00364288009002a01540348019003e213c0068b7316ae04a42f185fb0c3624fc4778403070a0d642938756803f00347638b568033005400681f316e6213c0068be1002a015400b805900d200345d283cd20ee4c3c47288ed0bbe3bf44718bd91dd6187487889d9032a16340558bda802b07fc0068bdf00aa00644f88239109e01a4006805f00ee2dcc00a8425075a2f842fd800d17b2177c8a28d61126624e41ac87571e8222240254015801a213c5f0800d109e184411c90f125e224cc49c893f174a0e141ac8757111225744778015003e092c86a8a4317b239341da83b70f5a177c38186570cca128414f8f430d66015a02fc00d15e500660068bdf00d2003400c8ba515e617045eb401980aa213c002842500d200345eb8be10bc24bc400c8385018e0d62025cc9f0362017c08185b3028601fc025407783be07f2034c00d17a5015600681a900060034048805514a62f7a030c5e117ad0156006800317a5012660f81b117d50036427800c803f2a7c62b8057025604b439d40158dce1c2c37c874b0e2a0052006c00d063a007c601805516d2178c0308d611d8e0d645c2804901f90186006805516d2178c46a889b126a101202ac00d003e300c1e58017063a07cc0758d3510a22e140b38c37038617fc1ee806113b2294c5e680410162028c02a8bb720ee386447288e70b763bf44698eeb032a027c2ee83a306b20cb415e88dc80c307cc5c28c03184a177c987401f83fe007c0fe8611001a0c744288c03160a30dc1e58061153e27641d685fb084a29cc5e6806925863584201858d106616e44728c6f1e8223641318453032a315c2ee8bf307b20d943d785531d1234e2034c38506b201dc3ab4061960a300c61b8005183610942f085c10bf2386400c8bb700c20f6417a8bf2803f007c0ff40219136045a00fc1fd001a0c744288c03184a0f2c2ef801f00422edc02d84250bf6300c70c861b147e0f6449f8bcd17e623bc3ef854d08060e142df405b8bbe0f2c2fc858f0926141470c92c3126a0ecc1da83b702ca231448d80ad11be0214162852b094201e2010cc03090227c42fc80a51799007e61285df186e300c5828005183610946be85c10bf200649618bb700c20bd41ac400d8042003400f805b002e07cc024808111da238c30e858d00d218440e3850d037e1a9c25484ab0d92048469c9013260e1a34013406996c617ec994405b801a007c00b802103e621442f6851b0c22071c18e804916b630045fe80fb0bf6178c0df83590c3612ac49a89370242226c43592e702ce467c7a8856917ee1dec2c691bc803f007c0ff40578176037c0448140803f0084006801f0726015c1d692f90849015e00292f10849007e0108851001a17b428d83f70c22) (ReplayFast.packedGroup 6 0x6c00e803310aa2f8404b8bf2806700b4009800f02760014212801d003617d442a83df0012000c60d85e102f222d45db8715007900761ef800915a201840f3401b802600b4004801b0bc22f5c9338c188037002452e801593fa2f7a009c02d0012003c09d8013002a35b442a8bd30ef6300c00d8be51a2e08b493985a10066109200dc00f0026005442a8c031ada000c09d89f1005a0074212801b24e61684019c1ef17ed006e001801b001e04ec0168013002a27c46b68855003a109464f812b0362183c601800917a62ea411c861d127224dc460886b00662e4410a81251c7e13c45fb40338ef608e412580330f5e201440083850d3239da019c24b07da0e0c1bf80db070a1acc2ac829c803b300c3bd800917a6000c11687b721e224dc435880510020e141ca869902462e4200ac01310aa003c0168bf9049224d446285e102760014212801500122f4c00985f5000608b4601804b01ca019c1d983a90e2a2ddc01e82391752032400e801900662e4410a82c48067000c1f680050bea071400682f704960bec081812b03ca07b41e182b5027e12bc2ed838300fe143c34287e2803b1edc00e40139802000c007813b006627c40168009038a004c00d83f300a62f4c5f28ba907ca0f44028842500622fec2ef8721116901460048bd317ca0c1c1f2882f001a03643e08987131a197c47185bd0bbe2b5c30e885917f62fdc2c682a50f3610a40284045976e2e9c2bf92a9175d004e0048bd300060fb40078009027600cc4f882390bea00b42fe8ba907a2014c00d80130bbe186c0228933126a24e42128ef911a622243ea8c9f036204bc03a808317222b941c28215221a059c37240138fde27c45d484b117f62a7c4ec879b03261be410780131722085471f8e451c8e134426687671b6a38ec06186510f0a109a009c39d002624448b2404580a600b402281930dce4bfa022c54f17f614143ba802d0bfa186c49c895d0036014c001803313e22ea40048239008a2e440ab8215105211f471f8e390dce422c7808d7a808b1dd401685fd0c3624cc77c8935000620bc0e292ff221a025437383b50f5e237c76484a103d2058a019c0331801005600680d9002a2fe2020cb77240e2f92019c00f02760014212802d0bfa00cc5fc402d808200340048be3001e04ec02a802d10aa30ec1c9840325e223b421288e30c3a35540f792ae805b0034007813b008201540048be3005a2e1c022842500ae2fd471a88ed11c6215c0188c270bbe101202bc00f02760114212800d00aa000c02085f3005a2e1c1f9800917c6327c0d8812d0256015c09e87d5184e020c2ef83851ac1015e0068c3b07264b0c6aa92af01464692022c00d000601044f88bb900aa00245f183d1005a2e1c1f981c50bf24be402d8c3b184e1e6c0228bf50f920f6471a830725860434472858d0b2a16ec2de8c1111ba10a41528051a48e4c0a022c041001a003c61c800313e22ee402a800917c64be461d805b184e064c37c879b13b22a7c2a78239005a2e1c1f9820f20b2008c12c804515ae1874608805d0b1a097c6378ba108a6085413780ef1c8e042c8388e3c808b00340048be3000624fc47785f71742004c8234041801a30140068c1d0bc2003c09d80050bf6186c49f88ef084a00b45c3800917c6000c71a8bf5008230e42fb92f917420b3c61d4041801a30742f0800f027600142fd861b127e23bc0048be31c6a2fd4212802d170e000c2e0840325f22ee41c88c3b05022e82016c1df00374794007401591260922007c01b001e005c00a800310aa01640f98051008a003c0048003002e016411c80eb15ca005442a802d0082015c3cd8193014602c40348bdf176a30ac28685a72606133471f821500c901a600d80511bae003c00b800300a2002402c801b24ce2e92032c15501262e7202bc0510006003c00b8059002a215400d805700bf177c0a3405780a2000c007801700b2005442a805708ee2ed202bc01b13fa0146007801703e6005442a802d003617f45bb8c0117fa0fac02881930b4e20ac88687210df216e44c59119023e21b40ca80f2805b003c026806f0036005c0018059005a2ddc022cb6f1bae2e0a016c00f0012000c00b8059009a006c00a83eb005a064c373804500ae2f7c6eb8ba480af003c00b80eb0036000c02c802d002a0134004823907d6481c0208ae50146064c37380450796499c5f8862504ae2e741c881b4808b1ffc600403987d6005c2c6859501f210240d18baa805b006c007801700060164026802d0bbe051c5fd402d801200b4022858f007201ac023c3cb174901161f58baf00d603e40d140398006124c0238932805b013403780508037003c0068c05000600b461781f3170e0f742ff800917c60f2c00b80eb002a215402c8ae518722ee486a8e1911ca23ac2ef8efd12ba309c775801b0326169c05881950dce1be43a5811f0e2a199c2c3402d801e00342fc800917c630141e5806f170e00b45fa83dd002e03ac0018041002a01645728bb90472059c86a88e711da231446988e30926309c0c980a30dce18940a58ba0801f003400a8b0715ee003c57788551bae2c0a007caf7001e0034583800313e2298457d40158006003400a8045002e00245f18be100b207cc5b98bd3174a015c5ed8dd717be01a401c4057801a00245f18a5125d901160078015801a)) (q (ReplayFast.packedGroup 6 0x74006884f0036004c01383cb004a02ec572816700121d2c170874f0e2a1c7438c80150d3234e4003877b0f064aec016837b01460e8c82a4007817a0cc419983090616001c562810b0285002605d8ae502ce00da000c005004e00a41e5800d0962073400883db007a007400f88e511d6232c444895d007e0084427800b00360444392803b00120bac0a186e31e460aac01580010486035201fcef7003900f60148005004e0f2c42888550042002c13f8f9680332a7c00c403b87b60a6c4b68be6804700a4013802307b2214442a8021003638d43dc88e51df24712001c003002100e6373874523624aea01bc6e705860bc201ad20b0e9a1a84139403387be0ff2002c0050021002e014801b00220e4c00280268007000c005403180062eca017c003179100b60018c208053000c5ff402780062f72012c00313d9008e0018bee8043000c61a401d800630c200dc0031865005e0018c0a802b000c5cd401180062c02006c003006900262068ffb0305001601480038012003400180110042005c00a804d005e006c0028bd317b621541e7863b17c202a45e8401b825213d4674870501c6039c01f8154802b0044002801b0bc600545e94005802200145ab401b801a2f8a008c011000600740128021002e0164013801b10aa00b401185e3006200dc50b8167116e0e1c0198bf0806f178c1ef83cb105e00cc5da8bf118460c1c71a838702e20f0404e402d8006005c02c80050b1e025c5ac8beb0f3600b200dc01d004e0f2c01080250bfa00441ac932111da238c029804d2652006a013c021004a00742fe8011000a2d6c2f183d3004e215401b803b00722ff201dc5e3000a19ec0e988991df22f943cf8c00806f01bc0204027802e49cc038805303de300c2d08bf6804b00742fe80110006008c2f183d30042005c02c8025004e00dc42a879b005a00c401cca1702ce02e2016c3df002e153c037802d011e01b2016c5e301f200b401c4037804e0094011801d0042005c00180590022001401b804d0e0a06942f1858d10661fd43e68a1e806f00cc0658bb48067178c4fe40319762375c6154027804a008c00e83df000600840088005004e215401881a5183e05c407b40318a9e163c0378c2304e200da013c005000606946be40258042008c00e8011004a009c42a879b0bc6000c600803117fa18ec4158b768063005c2f1801100de16545bb8bf701f2158c016c89901a5009e2f1822d002e000c6018bfd0b4218ec5fb8b7703de018a012c005000606943ba4023803a004400280030042005c02c8023003621545ad8b531bae2d9a00dc01b000a2d6c001801700b200145a98b6316d216845ae8dd703de2d9a00dc003002e0164002819910aa2d9c5ad8005003500760088021002e009c00e8025003a178c0068c0517ea30bc71a88e711364b9c46a8167184e469450b92ae804f000c00e8025001a3014617863b1d8e2e1a012c017001a165c03785950116301461d8b8718221e6c1ee808e8023009c2f180250bfa186449a889b25ce059c46a893f11de24cc77c8011004200b48c9875d1c6a300c5fd8a1717f900b6001801700b217f42f18619127e23bc5f286fb174d009e0108027004b004400e83d30bc600345fa85fb180a1f2454340118006008400885fd005a07042f183d30c3224cc49a889b11aa4b9c0b78169006224fc477801700b2000c01980250c762ff437d8bb080672ddc37d8b6e80633be477e882f07d6080c90891590f8e081c08a402f800a07e2016c0210022009e0028b5b000a005c001805916a6375c5b3885509122da2011c00516b600140268b670006005c02c801b9bae2d4a008c0230042007400d800307a6178c0068c2f0c762e1c008803b0c32059c49f8a1711de30ec0178c048047008400e8017000601640068679177201bc49f8b8711de41dc602401b8006006c0068c27185e056c31d8b868037003400d4021800a07fa00ec005009d006e0108c2680330fcc30f82591e1e2a6c1c1401382564732007d0ff1f29001601685fd0012003c09d8003001a004c00289f10032006c42a801d11ca23b477e8ef911c6444c3d78043084a008c54f81ef021e18742c6857124c2284422991cd0419008e004801d11da238c2fe861b008a177c1e68beb0152309200dc01b002600b4001800f027600144f8801900a6008c212803103f9008e00483df0066239477c800d0eba03fc6eb8bf08033000c00289f1002600b4004802310aa006400ec3df21aa2edc0d08ba4803300140118d6d0032000c4ec8793042232bc01388550e0a004c01685fd001e23944768efd1df2238c889861d0f5e163400e8833021e1ed42b8401d9976097463786588033000c00289f1002600b4004801d000a008c42a80091ada463c00183ed06a6003c09d89f1005a004c1ef85f50bfa07140198a5d11ca23ac47685df1dfa3be444488e30032444c30e84250f5e16340c0810f250a0124307807522ea1dbc05b4023800600144f8802d00260f7c00480230067435402384008047000c00280530036064c37c89d90f36083c82c802304b22a7c007813b005a004c1ef85fd11ca23b477c88e31086187438a858d0dee05fc0fe845305f9006e0098003000a27c40168009003600765d280c517b1006e0098003000a27c4016805f14b90016009802d0012003c09d8005084a) (q (ReplayFast.packedGroup 3 0x327c0d887af195e04b40078009003208ca004c60f1ada21548c787ad0012339a007c771001d002627887050cae1d8a003c029000a009c1e5801d000e3bdc010400780220074014800d000200bc4f88031000a08e4427800b0036100c47588e912ba21ac003869f1946274c55a40078052100c474886b11d6257444488e711a62314472801d001a213c00d861107e600940138007028a1b8c10c8103020e042c004874b0e9a1b9c374869b0d424aec3bd880f042e00d4046830910ea496c4a1816702da0564418802d0f5e0f1429e40098c221c5469c87af207e00e425c4007802e00a420188eb12ba222447388d3118a) (ReplayFast.packedGroup 1 0xc09d91e503fe071c0028027001a00a41e58001005e0fcc009800710a221540118d6d0042002c00d8ad10c0e29bc21280330e2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35628 : (runProg 6 (evenMask 217) (s35628,get4 s35628 0) p35628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h24 h39 h40 h64 h76 h80 h88 h94 h96 h103 h112 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3073 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z830,(R (R Z4118 u12 12) u76 76),Z830,Z830⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5008 u12 12) u76 76) u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7216,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z147,Z3382,Z147,Z147⟩,⟨(R Z1011 u24 24),Z4492,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1854,Z5295,Z1854,Z1854⟩,⟨(R u49 Z2591 49),(R (R (R Z7644 u24 24) u40 40) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z299,Z3644,Z299,Z299⟩,⟨(R Z1199 u88 88),(R (R (R Z4746 u12 12) u76 76) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2082 u112 112),(R Z5739 u96 96),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z2772⟩,⟨⟨Z495,Z3875,Z495,Z495⟩,⟨Z1411,(R (R (R Z4932 u12 12) u76 76) u112 112),Z1411,Z1411⟩,⟨Z2236,Z6799,Z2236,Z2236⟩,Z2961⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3092,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z921,Z4188,Z921,Z921⟩,⟨Z1734,(R (R (R Z5037 u12 12) u76 76) u112 112),Z1734,Z1734⟩,⟨(R u49 Z2492 49),(R (R Z7337 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3456,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1040 u88 88),(R Z4542 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1871,(R Z5409 u112 112),Z1871,Z1871⟩,⟨Z2646,(R (R Z7670 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨Z328,Z3719,Z328,Z328⟩,⟨Z1315,Z4825,Z1315,Z1315⟩,⟨Z2150,Z5847,Z2150,Z2150⟩,(R u39 Z2795 39)⟩,⟨⟨(R Z535 u12 12),Z4034,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z4951 u12 12) u76 76),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨Z2259,Z6829,Z2259,Z2259⟩,Z2987⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3234 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,(R Z4296 u112 112),Z954,Z954⟩,⟨(R u39 Z1782 39),Z5072,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2519 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z256,Z3512,Z256,Z256⟩,⟨Z1105,(R Z4655 u112 112),Z1105,Z1105⟩,⟨Z1951,(R Z5521 u96 96),Z1951,Z1951⟩,⟨Z2672,(R Z7710 u40 40),Z2672,Z2672⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3765,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1347,Z4865,Z1347,Z1347⟩,⟨Z2182,(R (R Z6402 u24 24) u88 88),Z2182,Z2182⟩,(R Z2839 u103 103)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4070 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z6865,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3324,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z984,Z4374,Z984,Z984⟩,⟨Z1827,(R Z5183 u112 112),Z1827,Z1827⟩,⟨(R u113 Z2554 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z3595,Z283,Z283⟩,⟨Z1148,(R Z4706 u112 112),Z1148,Z1148⟩,⟨Z1976,Z5576,Z1976,Z1976⟩,⟨(R u113 Z2720 113),(R Z7799 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3832,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R (R Z4914 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2211,Z6541,Z2211,Z2211⟩,(R u128 Z2883 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z4094 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z4988 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z7100,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3078 u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4130,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5015 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7239,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3395,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1019,Z4502,Z1019,Z1019⟩,⟨Z1858,Z5326,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z306,Z3651,Z306,Z306⟩,⟨(R u29 Z1260 29),Z4783,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2090 45),(R (R Z5746 u96 96) u112 112),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2776⟩,⟨⟨Z505,Z3883,Z505,Z505⟩,⟨Z1417,(R (R Z4937 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2240,Z6808,Z2240,Z2240⟩,Z2970⟩⟩,⟨⟨⟨Z35,(R u128 Z3097 128),Z35,Z35⟩,⟨Z925,Z4206,Z925,Z925⟩,⟨Z1749,(R (R (R Z5042 u12 12) u76 76) u112 112),Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3464,Z194,Z194⟩,⟨(R u29 Z1051 29),Z4564,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1905 109),(R Z5420 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2651,(R (R Z7685 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z334,Z3733,Z334,Z334⟩,⟨Z1323,Z4834,Z1323,Z1323⟩,⟨Z2156,Z5859,Z2156,Z2156⟩,Z2802⟩,⟨⟨Z551,(R (R Z4052 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1468 29),(R (R (R Z4955 u12 12) u76 76) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2276,Z6833,Z2276,Z2276⟩,(R u126 Z2991 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3243 128),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z962,Z4318,Z962,Z962⟩,⟨Z1801,Z5099,Z1801,Z1801⟩,⟨(R u49 Z2525 49),Z7512,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3534,Z263,Z263⟩,⟨(R Z1118 u24 24),Z4663,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1960,(R Z5533 u96 96),Z1960,Z1960⟩,⟨Z2676,Z7735,Z2676,Z2676⟩⟩,⟨⟨(R u80 Z381 80),Z3793,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1354 u94 94),Z4888,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2186,(R (R Z6454 u24 24) u88 88),Z2186,Z2186⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4075 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R Z4974 u12 12) u76 76) u112 112),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u109 Z2314 109),Z6964,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3028⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3328,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z4406,Z989,Z989⟩,⟨Z1834,(R Z5197 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z7588,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z287,Z3616,Z287,Z287⟩,⟨(R Z1171 u24 24),(R (R Z4733 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5642,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z2738⟩,⟨⟨Z465,Z3847,Z465,Z465⟩,⟨Z1385,(R (R Z4918 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2219,(R Z6603 u40 40),Z2219,Z2219⟩,(R u49 Z2907 49)⟩,⟨⟨(R u80 Z757 80),(R (R Z4099 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1568 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),(R (R (R Z7110 u24 24) u40 40) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3083 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4146 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5020 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2424 109),(R Z7268 u40 40),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z167 u12 12),Z3417,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1029,(R Z4520 u96 96),Z1029,Z1029⟩,⟨Z1863,Z5351,Z1863,Z1863⟩,⟨(R u113 Z2615 113),(R (R (R Z7661 u24 24) u40 40) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3679,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1286 93),Z4806,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5785,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u126 Z2780 126)⟩,⟨⟨(R Z509 u76 76),(R (R Z3898 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1424,(R (R (R Z4941 u12 12) u76 76) u96 96),Z1424,Z1424⟩,⟨Z2244,(R (R Z6818 u24 24) u88 88),Z2244,Z2244⟩,Z2976⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 (R u29 Z3124 29) 45),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z929,Z4238,Z929,Z929⟩,⟨Z1756,(R (R (R Z5047 u12 12) u76 76) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z7491,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3493,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R Z4604 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z5453,Z1924,Z1924⟩,⟨Z2661,(R Z7697 u40 40),Z2661,Z2661⟩⟩,⟨⟨(R Z348 u103 103),Z3756,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1330,Z4842,Z1330,Z1330⟩,⟨Z2162,(R (R Z5982 u24 24) u88 88),Z2162,Z2162⟩,Z2822⟩,⟨⟨Z557,(R (R Z4058 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1473 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6842,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3000⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 (R u126 Z3292 126) 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,Z4332,Z970,Z970⟩,⟨(R Z1814 u103 103),Z5137,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3543,Z267,Z267⟩,⟨Z1128,(R Z4676 u112 112),Z1128,Z1128⟩,⟨Z1966,Z5547,Z1966,Z1966⟩,⟨Z2680,(R Z7741 u40 40),Z2680,Z2680⟩⟩,⟨⟨(R u80 Z390 80),Z3803,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1359 u94 94),(R (R Z4905 u12 12) u76 76),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2191,(R (R Z6470 u24 24) u88 88),Z2191,Z2191⟩,Z2867⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4079 u12 12) u76 76) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R Z6984 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3033⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3339,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,Z4436,Z997,Z997⟩,⟨Z1846,Z5255,Z1846,Z1846⟩,⟨(R u49 Z2577 49),(R (R (R Z7635 u24 24) u40 40) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z291,Z3620,Z291,Z291⟩,⟨Z1187,(R (R Z4737 u12 12) u76 76),Z1187,Z1187⟩,⟨Z2068,Z5674,Z2068,Z2068⟩,(R Z2759 u62 62)⟩,⟨⟨Z478,Z3856,Z478,Z478⟩,⟨Z1400,(R (R Z4923 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2224,Z6751,Z2224,Z2224⟩,(R u113 Z2928 113)⟩,⟨⟨Z776,(R (R (R Z4103 u12 12) u76 76) u112 112),Z776,Z776⟩,⟨(R u93 Z1592 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7116 u24 24) u88 88),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3088,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z901,Z4156,Z901,Z901⟩,⟨Z1712,(R (R Z5025 u12 12) u76 76),Z1712,Z1712⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7333 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3451,Z179,Z179⟩,⟨(R Z1036 u88 88),(R (R Z4536 u96 96) u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1867,Z5379,Z1867,Z1867⟩,⟨Z2628,(R (R (R Z7665 u24 24) u40 40) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u39 Z318 39),Z3706,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1299 93),Z4817,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z5806,Z2133,Z2133⟩,(R u39 Z2790 39)⟩,⟨⟨Z525,Z3986,Z525,Z525⟩,⟨Z1441,(R (R Z4946 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2250,(R (R Z6822 u24 24) u88 88),Z2250,Z2250⟩,(R u126 Z2983 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R u126 Z3198 126) 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,(R Z4270 u96 96),Z934,Z934⟩,⟨Z1762,(R (R Z5053 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u113 Z2515 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3500,Z244,Z244⟩,⟨Z1091,Z4612,Z1091,Z1091⟩,⟨(R Z1946 u40 40),Z5490,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2668,(R Z7706 u40 40),Z2668,Z2668⟩⟩,⟨⟨(R Z352 u103 103),Z3761,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1337,(R Z4855 u96 96),Z1337,Z1337⟩,⟨Z2177,(R (R Z6122 u24 24) u88 88),Z2177,Z2177⟩,Z2835⟩,⟨⟨(R Z561 u76 76),(R (R Z4064 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6853,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3006⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,(R Z4350 u112 112),Z980,Z980⟩,⟨Z1820,Z5161,Z1820,Z1820⟩,⟨(R u113 Z2550 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z276,Z3572,Z276,Z276⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4694 u112 112),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1972,Z5556,Z1972,Z1972⟩,⟨(R u113 Z2708 113),(R Z7770 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3826,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R (R Z4909 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2203,(R (R Z6486 u24 24) u88 88),Z2203,Z2203⟩,(R u128 Z2874 128)⟩,⟨⟨(R u80 Z710 80),(R (R Z4084 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1554 29),(R (R Z4984 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),(R Z7045 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3038⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,Z4458,Z1004,Z1004⟩,⟨Z1850,(R Z5265 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2587 49),(R (R Z7639 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z295,Z3637,Z295,Z295⟩,⟨(R Z1195 u88 88),(R (R Z4741 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5718 u96 96),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R u126 Z2768 126)⟩,⟨⟨(R Z483 u12 12),Z3863,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1407,(R (R Z4927 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2231,Z6793,Z2231,Z2231⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R (R u80 (R Z826 u76 76) 80) u96 96) u112 112),(R (R Z4108 u12 12) u76 76),(R (R (R u80 (R Z826 u76 76) 80) u96 96) u112 112),(R (R (R u80 (R Z826 u76 76) 80) u96 96) u112 112)⟩,⟨(R Z1604 u96 96),(R (R (R Z5003 u12 12) u76 76) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2383 45),(R (R Z7176 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3074 u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4119 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5009 u12 12) u76 76) u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2394 45),(R (R Z7227 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z148,Z3385,Z148,Z148⟩,⟨(R Z1015 u24 24),(R Z4494 u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1855,Z5300,Z1855,Z1855⟩,⟨(R u113 Z2602 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3645,Z300,Z300⟩,⟨Z1200,(R (R Z4747 u12 12) u76 76),Z1200,Z1200⟩,⟨Z2083,(R Z5742 u96 96),Z2083,Z2083⟩,Z2773⟩,⟨⟨Z502,Z3880,Z502,Z502⟩,⟨Z1412,(R (R Z4933 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2237,Z6800,Z2237,Z2237⟩,Z2962⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3093,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z4194,Z922,Z922⟩,⟨Z1735,(R (R Z5038 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u49 Z2496 49),(R (R Z7338 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3458,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1041 u88 88),(R Z4550 u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5411 u112 112),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2647,(R (R Z7671 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z329,Z3724,Z329,Z329⟩,⟨Z1316,Z4826,Z1316,Z1316⟩,⟨Z2151,Z5849,Z2151,Z2151⟩,Z2796⟩,⟨⟨(R Z536 u12 12),Z4040,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R Z4952 u12 12) u76 76),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R Z2266 u12 12),Z6830,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z2988⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3235 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,Z4310,Z958,Z958⟩,⟨Z1789,Z5073,Z1789,Z1789⟩,⟨(R u113 Z2521 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z259,Z3527,Z259,Z259⟩,⟨Z1114,(R Z4656 u112 112),Z1114,Z1114⟩,⟨Z1953,Z5523,Z1953,Z1953⟩,⟨Z2673,Z7719,Z2673,Z2673⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3767,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1348,Z4869,Z1348,Z1348⟩,⟨Z2183,(R (R Z6449 u24 24) u88 88),Z2183,Z2183⟩,Z2840⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4071 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6866,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3022⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3325,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,(R Z4378 u96 96),Z985,Z985⟩,⟨Z1828,(R Z5186 u112 112),Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z7578,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z284,Z3613,Z284,Z284⟩,⟨Z1167,(R Z4708 u112 112),Z1167,Z1167⟩,⟨(R u39 Z1989 39),(R Z5577 u112 112),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2726 113),(R Z7801 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3833,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R (R Z4915 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2212,Z6543,Z2212,Z2212⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z748 u16 16),(R (R Z4095 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),(R (R Z7107 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3079 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4132,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5016 u12 12) u76 76) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2398 45),(R Z7240 u40 40),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z164,Z3397,Z164,Z164⟩,⟨Z1023,Z4504,Z1023,Z1023⟩,⟨Z1860,Z5333,Z1860,Z1860⟩,⟨(R u113 Z2612 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z307 39),Z3656,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u29 Z1261 29),Z4799,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2107,(R Z5749 u96 96),Z2107,Z2107⟩,(R u126 Z2777 126)⟩,⟨⟨(R Z506 u76 76),Z3884,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1418,(R (R Z4938 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2241,Z6811,Z2241,Z2241⟩,(R Z2972 u62 62)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3098,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z4210 u96 96),Z926,Z926⟩,⟨Z1751,(R (R Z5043 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u113 Z2508 113),(R Z7370 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3465,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1056 29),Z4595,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1906 109),Z5424,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2652,Z7688,Z2652,Z2652⟩⟩,⟨⟨Z340,Z3735,Z340,Z340⟩,⟨Z1327,Z4835,Z1327,Z1327⟩,⟨Z2157,(R Z5863 u112 112),Z2157,Z2157⟩,(R u39 Z2807 39)⟩,⟨⟨Z554,(R (R Z4054 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1470 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2282,Z6839,Z2282,Z2282⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3245 128),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,Z4322,Z967,Z967⟩,⟨Z1811,Z5108,Z1811,Z1811⟩,⟨(R u49 Z2526 49),Z7515,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z264,Z3536,Z264,Z264⟩,⟨(R Z1119 u24 24),Z4670,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1961,(R (R Z5537 u96 96) u112 112),Z1961,Z1961⟩,⟨Z2677,Z7737,Z2677,Z2677⟩⟩,⟨⟨(R u80 Z384 80),Z3794,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1355 u94 94),Z4898,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2187,(R (R Z6458 u24 24) u88 88),Z2187,Z2187⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4076 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),(R (R Z6971 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3029⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3333,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,Z4418,Z991,Z991⟩,⟨Z1838,Z5221,Z1838,Z1838⟩,⟨Z2574,(R Z7605 u40 40),Z2574,Z2574⟩⟩,⟨⟨Z288,Z3617,Z288,Z288⟩,⟨(R Z1172 u24 24),(R (R Z4734 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z5646 u112 112),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,Z2747⟩,⟨⟨Z466,Z3848,Z466,Z466⟩,⟨Z1394,(R (R Z4920 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2220,(R (R Z6719 u24 24) u88 88),Z2220,Z2220⟩,Z2916⟩,⟨⟨(R u80 Z758 80),(R (R Z4100 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1569 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2360 109),(R (R Z7111 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3084 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,(R Z4148 u96 96),Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5022 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z7308 u24 24) u88 88),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩⟩,⟨⟨Z173,Z3418,Z173,Z173⟩,⟨Z1030,(R Z4526 u96 96),Z1030,Z1030⟩,⟨Z1864,(R Z5358 u112 112),Z1864,Z1864⟩,⟨(R u113 Z2616 113),(R (R (R Z7662 u24 24) u40 40) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z3680,Z314,Z314⟩,⟨(R u93 Z1287 93),Z4813,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5799,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2783⟩,⟨⟨(R Z511 u76 76),(R (R Z3899 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1426,(R (R Z4942 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2245,(R (R Z6819 u24 24) u88 88),Z2245,Z2245⟩,(R u126 Z2978 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 (R u29 Z3125 29) 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,Z4244,Z930,Z930⟩,⟨Z1759,(R (R (R Z5048 u12 12) u76 76) u112 112),Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z7494,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3495,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z4606,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,(R Z5455 u96 96),Z1931,Z1931⟩,⟨Z2662,Z7698,Z2662,Z2662⟩⟩,⟨⟨(R Z349 u103 103),Z3758,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1333,Z4846,Z1333,Z1333⟩,⟨Z2170,Z6001,Z2170,Z2170⟩,Z2828⟩,⟨⟨Z558,(R (R Z4059 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1474 29),(R (R (R Z4961 u12 12) u76 76) u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6848 u40 40),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3003⟩⟩,⟨⟨⟨Z87,(R u128 Z3295 128),Z87,Z87⟩,⟨Z971,Z4334,Z971,Z971⟩,⟨Z1815,(R Z5147 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R (R Z7568 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z268,Z3564,Z268,Z268⟩,⟨Z1131,Z4680,Z1131,Z1131⟩,⟨Z1967,Z5550,Z1967,Z1967⟩,⟨Z2681,(R Z7742 u40 40),Z2681,Z2681⟩⟩,⟨⟨(R u80 Z397 80),Z3811,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1360,(R (R Z4906 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2197,(R (R Z6474 u24 24) u88 88),Z2197,Z2197⟩,(R u128 Z2868 128)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4080 u12 12) u76 76) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z4980 u12 12) u76 76) u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),Z6985,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3034⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,Z4442,Z998,Z998⟩,⟨Z1847,(R Z5258 u96 96),Z1847,Z1847⟩,⟨(R u49 Z2578 49),(R (R Z7636 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z292,Z3632,Z292,Z292⟩,⟨Z1190,(R (R Z4738 u12 12) u76 76),Z1190,Z1190⟩,⟨Z2069,(R Z5698 u112 112),Z2069,Z2069⟩,(R u126 Z2762 126)⟩,⟨⟨Z479,Z3857,Z479,Z479⟩,⟨Z1401,(R (R Z4924 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2225,(R (R Z6752 u24 24) u88 88),Z2225,Z2225⟩,(R u113 Z2933 113)⟩,⟨⟨(R u80 Z805 80),(R (R (R Z4104 u12 12) u76 76) u112 112),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1593 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),(R Z7120 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3089 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,Z4164,Z906,Z906⟩,⟨Z1723,(R (R Z5026 u12 12) u76 76),Z1723,Z1723⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7334 u24 24) u88 88),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z180,Z3452,Z180,Z180⟩,⟨(R Z1037 u88 88),(R Z4538 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1868,Z5383,Z1868,Z1868⟩,⟨Z2633,(R (R Z7667 u24 24) u88 88),Z2633,Z2633⟩⟩,⟨⟨(R u39 Z319 39),Z3708,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1304,Z4819,Z1304,Z1304⟩,⟨Z2136,Z5813,Z2136,Z2136⟩,Z2792⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,⟨Z1443,(R (R (R Z4947 u12 12) u76 76) u112 112),Z1443,Z1443⟩,⟨Z2253,(R (R Z6823 u24 24) u88 88),Z2253,Z2253⟩,(R u126 Z2984 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z4274,Z936,Z936⟩,⟨Z1763,(R (R Z5055 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3503,Z247,Z247⟩,⟨Z1095,Z4618,Z1095,Z1095⟩,⟨(R Z1947 u40 40),(R Z5499 u112 112),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2669,(R Z7707 u40 40),Z2669,Z2669⟩⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,⟨Z1341,(R Z4856 u96 96),Z1341,Z1341⟩,⟨Z2178,(R (R Z6186 u24 24) u88 88),Z2178,Z2178⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z562 u76 76),(R (R Z4065 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2300 45),(R Z6856 u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3008⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z981,Z4354,Z981,Z981⟩,⟨Z1821,Z5162,Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,Z3575,Z277,Z277⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4696 u112 112),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1973,Z5558,Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z7776,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R (R (R Z4910 u12 12) u76 76) u96 96),Z1370,Z1370⟩,⟨Z2205,Z6519,Z2205,Z2205⟩,(R u128 Z2877 128)⟩,⟨⟨(R u80 Z712 80),(R (R Z4086 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1555 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7056 u24 24) u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3042⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z4466,Z1005,Z1005⟩,⟨Z1851,(R Z5267 u96 96),Z1851,Z1851⟩,⟨(R u49 Z2588 49),(R (R Z7640 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,Z3639,Z296,Z296⟩,⟨(R Z1196 u88 88),(R (R Z4742 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5721 u96 96),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u126 Z2769 126)⟩,⟨⟨(R Z485 u12 12),Z3864,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1408,(R (R Z4928 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2232,(R (R Z6794 u24 24) u88 88),Z2232,Z2232⟩,Z2946⟩,⟨⟨(R (R (R u80 Z827 80) u96 96) u112 112),(R (R Z4110 u12 12) u76 76),(R (R (R u80 Z827 80) u96 96) u112 112),(R (R (R u80 Z827 80) u96 96) u112 112)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5005 u12 12) u76 76) u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7202,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3075 u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4120 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5011 u12 12) u76 76) u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),(R (R (R Z7230 u24 24) u40 40) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z160,Z3392,Z160,Z160⟩,⟨Z1017,(R Z4496 u112 112),Z1017,Z1017⟩,⟨Z1856,Z5302,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z303,Z3647,Z303,Z303⟩,⟨Z1254,(R (R Z4748 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R (R Z5743 u96 96) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u126 Z2774 126)⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,⟨Z1413,(R (R Z4934 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2238,(R (R Z6806 u24 24) u88 88),Z2238,Z2238⟩,(R Z2967 u62 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3095 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,Z4198,Z923,Z923⟩,⟨Z1736,(R (R Z5039 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u49 Z2505 49),(R (R Z7339 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3460,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1042,(R Z4552 u96 96),Z1042,Z1042⟩,⟨(R u45 Z1880 45),Z5416,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2648,(R (R Z7676 u24 24) u88 88),Z2648,Z2648⟩⟩,⟨⟨Z331,Z3726,Z331,Z331⟩,⟨Z1321,Z4829,Z1321,Z1321⟩,⟨Z2152,Z5851,Z2152,Z2152⟩,(R u39 Z2797 39)⟩,⟨⟨(R Z537 u12 12),(R (R Z4050 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z4953 u12 12) u76 76),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z2270,(R Z6831 u40 40),Z2270,Z2270⟩,(R u126 Z2989 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3237,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z959,Z4314,Z959,Z959⟩,⟨Z1799,(R Z5097 u112 112),Z1799,Z1799⟩,⟨Z2522,(R (R Z7509 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z261,Z3528,Z261,Z261⟩,⟨(R Z1116 u24 24),Z4658,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1956,(R Z5527 u112 112),Z1956,Z1956⟩,⟨Z2674,(R Z7733 u40 40),Z2674,Z2674⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3773,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1349,Z4873,Z1349,Z1349⟩,⟨Z2184,(R (R Z6450 u24 24) u88 88),Z2184,Z2184⟩,Z2841⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4072 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),(R (R Z6947 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3023⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3326,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z986,(R Z4380 u96 96),Z986,Z986⟩,⟨Z1832,Z5187,Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z7581,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3614,Z285,Z285⟩,⟨(R Z1169 u24 24),Z4718,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1993 39),(R Z5578 u112 112),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2731 u125 125),(R Z7806 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z455,Z3835,Z455,Z455⟩,⟨Z1383,(R (R (R Z4916 u12 12) u76 76) u112 112),Z1383,Z1383⟩,⟨Z2217,(R Z6569 u40 40),Z2217,Z2217⟩,Z2893⟩,⟨⟨(R u80 Z755 80),(R (R Z4096 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),(R (R (R Z4991 u12 12) u76 76) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),(R (R Z7108 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4134,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5017 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2420 109),Z7244,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z165 u12 12),Z3399,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1024,Z4510,Z1024,Z1024⟩,⟨Z1861,(R Z5335 u112 112),Z1861,Z1861⟩,⟨(R u113 Z2613 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z3672,Z308,Z308⟩,⟨(R u29 Z1267 29),(R Z4802 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2110 109),(R Z5751 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u126 Z2778 126)⟩,⟨⟨(R Z507 u76 76),Z3885,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1420,(R (R Z4939 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2242,Z6812,Z2242,Z2242⟩,(R u126 Z2973 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3102,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R Z4212 u96 96),Z927,Z927⟩,⟨Z1753,(R (R Z5044 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3488,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z4596,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),(R Z5426 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2653,(R Z7689 u40 40),Z2653,Z2653⟩⟩,⟨⟨Z343,Z3739,Z343,Z343⟩,⟨Z1328,(R Z4838 u96 96),Z1328,Z1328⟩,⟨Z2158,(R Z5867 u112 112),Z2158,Z2158⟩,Z2817⟩,⟨⟨Z555,(R (R Z4055 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1471 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6840 u40 40),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z2996⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3263 u125 125),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z968,(R Z4326 u96 96),Z968,Z968⟩,⟨(R Z1812 u103 103),(R Z5110 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),Z7516,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z265,Z3540,Z265,Z265⟩,⟨(R Z1121 u24 24),Z4672,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1962,(R Z5539 u96 96),Z1962,Z1962⟩,⟨Z2678,Z7738,Z2678,Z2678⟩⟩,⟨⟨Z386,Z3799,Z386,Z386⟩,⟨(R Z1356 u94 94),Z4902,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2188,(R (R (R Z6462 u24 24) u40 40) u88 88),Z2188,Z2188⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨Z671,(R (R (R Z4077 u12 12) u76 76) u96 96),Z671,Z671⟩,⟨(R u29 Z1502 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z6974 u24 24) u40 40) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3031⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3335,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z4422,Z992,Z992⟩,⟨(R Z1844 u40 40),Z5244,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2575,(R (R Z7633 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z289,Z3618,Z289,Z289⟩,⟨(R Z1173 u24 24),(R (R Z4735 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z5654 u96 96),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z2750⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,⟨Z1395,(R (R Z4921 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2222,(R (R Z6736 u24 24) u88 88),Z2222,Z2222⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4101 u12 12) u76 76) u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1590 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7112 u24 24) u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3085 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z4152,Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5023 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7320 u24 24) u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z174,Z3427,Z174,Z174⟩,⟨Z1031,(R Z4532 u96 96),Z1031,Z1031⟩,⟨Z1865,(R (R Z5368 u96 96) u112 112),Z1865,Z1865⟩,⟨(R u113 Z2617 113),(R (R (R Z7663 u24 24) u40 40) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3684,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1292 93),Z4814,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z5801,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2787⟩,⟨⟨Z512,(R (R Z3974 u12 12) u76 76),Z512,Z512⟩,⟨Z1428,(R (R Z4943 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2247,(R (R Z6820 u24 24) u88 88),Z2247,Z2247⟩,(R u126 Z2979 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R u126 Z3195 126) 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z4252,Z932,Z932⟩,⟨Z1760,(R (R (R Z5050 u12 12) u76 76) u112 112),Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z7495,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3496,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z4607,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,(R Z5458 u96 96),Z1943,Z1943⟩,⟨Z2663,Z7699,Z2663,Z2663⟩⟩,⟨⟨(R Z350 u103 103),Z3759,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1335,(R Z4850 u96 96),Z1335,Z1335⟩,⟨Z2171,Z6003,Z2171,Z2171⟩,Z2831⟩,⟨⟨(R Z559 u76 76),(R (R Z4061 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z4962 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),Z6849,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3004⟩⟩,⟨⟨⟨Z88,(R u128 (R u126 Z3301 126) 128),Z88,Z88⟩,⟨Z972,Z4336,Z972,Z972⟩,⟨(R Z1817 u103 103),Z5158,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z7569 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z272,Z3566,Z272,Z272⟩,⟨Z1140,Z4684,Z1140,Z1140⟩,⟨Z1969,Z5552,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z7748,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3813,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1364,(R (R Z4907 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2198,(R (R Z6478 u24 24) u88 88),Z2198,Z2198⟩,(R u128 Z2871 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z4082 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R Z7009 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3035⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R Z4450 u112 112),Z999,Z999⟩,⟨Z1848,(R Z5261 u96 96),Z1848,Z1848⟩,⟨(R u49 Z2579 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z293,Z3633,Z293,Z293⟩,⟨Z1191,(R (R Z4739 u12 12) u76 76),Z1191,Z1191⟩,⟨Z2072,(R Z5701 u112 112),Z2072,Z2072⟩,Z2763⟩,⟨⟨(R Z481 u12 12),Z3860,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1402,(R (R Z4925 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2229,Z6753,Z2229,Z2229⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R Z4106 u12 12) u76 76),(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R u93 Z1594 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7121,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3090 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z4180,Z907,Z907⟩,⟨Z1729,(R (R Z5028 u12 12) u76 76),Z1729,Z1729⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z7335 u24 24) u40 40) u88 88),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z186,Z3454,Z186,Z186⟩,⟨(R Z1038 u88 88),(R Z4539 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1869,(R Z5398 u112 112),Z1869,Z1869⟩,⟨Z2639,(R (R Z7668 u24 24) u88 88),Z2639,Z2639⟩⟩,⟨⟨(R u39 Z320 39),Z3715,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1307,Z4822,Z1307,Z1307⟩,⟨Z2144,Z5839,Z2144,Z2144⟩,(R u39 Z2793 39)⟩,⟨⟨Z531,Z4012,Z531,Z531⟩,⟨Z1448,(R (R Z4948 u12 12) u76 76),Z1448,Z1448⟩,⟨Z2254,(R (R Z6826 u24 24) u88 88),Z2254,Z2254⟩,(R u126 Z2985 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3211,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,Z4278,Z941,Z941⟩,⟨Z1765,Z5066,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z250,Z3505,Z250,Z250⟩,⟨Z1101,Z4620,Z1101,Z1101⟩,⟨(R Z1948 u40 40),Z5503,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2670,(R Z7708 u40 40),Z2670,Z2670⟩⟩,⟨⟨Z354,Z3763,Z354,Z354⟩,⟨Z1342,(R Z4858 u96 96),Z1342,Z1342⟩,⟨Z2179,(R (R Z6246 u24 24) u88 88),Z2179,Z2179⟩,(R Z2837 u103 103)⟩,⟨⟨(R Z563 u76 76),(R (R Z4066 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),(R Z6857 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3009⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z982,Z4366,Z982,Z982⟩,⟨Z1822,Z5174,Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z281,Z3589,Z281,Z281⟩,⟨(R Z1146 u94 94),(R Z4698 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1974,Z5568,Z1974,Z1974⟩,⟨(R u113 Z2714 113),(R Z7797 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R (R Z4911 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2209,Z6527,Z2209,Z2209⟩,Z2878⟩,⟨⟨(R Z722 u94 94),(R (R Z4087 u12 12) u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1556 29),(R (R (R Z4986 u12 12) u76 76) u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,(R (R Z7083 u24 24) u88 88),Z2329,Z2329⟩,Z3043⟩⟩,⟨⟨⟨Z139,Z3372,Z139,Z139⟩,⟨Z1009,(R Z4470 u96 96),Z1009,Z1009⟩,⟨Z1852,Z5278,Z1852,Z1852⟩,⟨(R u49 Z2589 49),(R (R Z7641 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z297,Z3641,Z297,Z297⟩,⟨(R Z1197 u88 88),(R (R Z4744 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5724 u96 96),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z2770⟩,⟨⟨Z491,Z3866,Z491,Z491⟩,⟨Z1409,(R (R Z4930 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2233,Z6795,Z2233,Z2233⟩,Z2949⟩,⟨⟨(R (R (R u80 (R Z828 u76 76) 80) u96 96) u112 112),(R (R Z4111 u12 12) u76 76),(R (R (R u80 (R Z828 u76 76) 80) u96 96) u112 112),(R (R (R u80 (R Z828 u76 76) 80) u96 96) u112 112)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5006 u12 12) u76 76) u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2385 45),Z7204,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3077 u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4126,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,(R (R Z5014 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7236 u24 24) u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z162 u12 12),Z3393,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1018,Z4498,Z1018,Z1018⟩,⟨Z1857,(R Z5304 u112 112),Z1857,Z1857⟩,⟨(R u113 Z2604 113),(R (R (R Z7652 u24 24) u40 40) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u39 Z304 39),Z3649,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u29 Z1255 29),(R (R Z4750 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2089 45),(R (R Z5744 u96 96) u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u126 Z2775 126)⟩,⟨⟨Z504,Z3882,Z504,Z504⟩,⟨Z1414,(R (R Z4936 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2239,Z6807,Z2239,Z2239⟩,(R Z2969 u62 62)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3096 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,Z4199,Z924,Z924⟩,⟨Z1737,(R (R Z5041 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2506 113),(R (R Z7340 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3463,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u29 Z1044 29),Z4556,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5419,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2650,(R (R Z7682 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z332,Z3729,Z332,Z332⟩,⟨Z1322,Z4831,Z1322,Z1322⟩,⟨Z2153,(R Z5856 u112 112),Z2153,Z2153⟩,(R u39 Z2801 39)⟩,⟨⟨Z550,(R (R Z4051 u12 12) u76 76),Z550,Z550⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R Z4954 u12 12) u76 76),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨Z2271,Z6832,Z2271,Z2271⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3242 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,Z4316,Z960,Z960⟩,⟨Z1800,Z5098,Z1800,Z1800⟩,⟨(R u49 Z2524 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3531,Z262,Z262⟩,⟨(R Z1117 u24 24),Z4660,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1957,Z5531,Z1957,Z1957⟩,⟨Z2675,Z7734,Z2675,Z2675⟩⟩,⟨⟨Z380,Z3774,Z380,Z380⟩,⟨Z1353,Z4875,Z1353,Z1353⟩,⟨Z2185,(R (R Z6451 u24 24) u88 88),Z2185,Z2185⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4074 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),(R (R Z6959 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3024⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,(R Z4402 u112 112),Z988,Z988⟩,⟨Z1833,Z5189,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z7582,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z286,Z3615,Z286,Z286⟩,⟨(R Z1170 u24 24),Z4728,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1996 39),(R Z5580 u112 112),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2734⟩,⟨⟨Z459,Z3840,Z459,Z459⟩,⟨Z1384,(R (R Z4917 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2218,(R Z6601 u40 40),Z2218,Z2218⟩,(R u49 Z2895 49)⟩,⟨⟨(R u80 Z756 80),(R (R Z4098 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),(R (R Z7109 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3082,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4136,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5018 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),(R Z7257 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z166 u12 12),Z3413,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1025,Z4512,Z1025,Z1025⟩,⟨Z1862,Z5345,Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R (R (R Z7660 u24 24) u40 40) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3675,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1281 93),Z4804,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z5768,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2779⟩,⟨⟨(R Z508 u76 76),Z3886,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1422,(R (R Z4940 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2243,Z6816,Z2243,Z2243⟩,Z2975⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 (R u29 Z3121 29) 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,(R Z4234 u112 112),Z928,Z928⟩,⟨Z1755,(R (R Z5046 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z7490,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3489,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R Z4603 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),Z5436,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2660,Z7691,Z2660,Z2660⟩⟩,⟨⟨Z347,Z3741,Z347,Z347⟩,⟨Z1329,Z4840,Z1329,Z1329⟩,⟨Z2159,Z5979,Z2159,Z2159⟩,Z2820⟩,⟨⟨Z556,(R (R Z4056 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1472 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6841,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 (R u126 Z3291 126) 128),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z4328 u96 96),Z969,Z969⟩,⟨(R Z1813 u103 103),Z5120,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),Z7522,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z266,Z3542,Z266,Z266⟩,⟨Z1127,(R Z4674 u112 112),Z1127,Z1127⟩,⟨Z1963,(R Z5541 u96 96),Z1963,Z1963⟩,⟨Z2679,Z7739,Z2679,Z2679⟩⟩,⟨⟨(R u80 Z388 80),Z3800,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1358 u94 94),(R (R Z4904 u12 12) u76 76),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2189,(R (R Z6466 u24 24) u88 88),Z2189,Z2189⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4078 u12 12) u76 76) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),(R (R Z6975 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3032⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3337,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z4435,Z993,Z993⟩,⟨Z1845,Z5252,Z1845,Z1845⟩,⟨(R u49 Z2576 49),(R (R Z7634 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z290,Z3619,Z290,Z290⟩,⟨Z1186,(R (R Z4736 u12 12) u76 76),Z1186,Z1186⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z5658 u96 96) u112 112),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R Z2756 u62 62)⟩,⟨⟨Z476,Z3855,Z476,Z476⟩,⟨Z1396,(R (R Z4922 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2223,Z6750,Z2223,Z2223⟩,(R u113 Z2927 113)⟩,⟨⟨(R u80 Z760 80),(R (R (R Z4102 u12 12) u76 76) u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z4997 u12 12) u76 76) u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),(R (R Z7115 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3087,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z900,Z4154,Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7332 u24 24) u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z177,Z3430,Z177,Z177⟩,⟨Z1035,(R (R Z4534 u96 96) u112 112),Z1035,Z1035⟩,⟨Z1866,(R Z5372 u96 96),Z1866,Z1866⟩,⟨Z2626,(R (R (R Z7664 u24 24) u40 40) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u39 Z316 39),Z3688,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1293 93),(R Z4815 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z5804,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2789⟩,⟨⟨Z524,(R (R Z3976 u12 12) u76 76),Z524,Z524⟩,⟨Z1431,(R (R Z4945 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2248,(R (R (R Z6821 u24 24) u40 40) u88 88),Z2248,Z2248⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R u126 Z3196 126) 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,Z4254,Z933,Z933⟩,⟨Z1761,(R (R Z5051 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z7498,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3498,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1088 93),Z4611,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1945 u40 40),(R Z5460 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2664,(R Z7705 u40 40),Z2664,Z2664⟩⟩,⟨⟨(R Z351 u103 103),Z3760,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1336,(R Z4852 u96 96),Z1336,Z1336⟩,⟨Z2176,(R (R Z6054 u24 24) u88 88),Z2176,Z2176⟩,(R Z2834 u103 103)⟩,⟨⟨(R Z560 u76 76),(R (R Z4062 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),Z6850,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3005⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,Z4343,Z979,Z979⟩,⟨Z1818,Z5159,Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R (R (R Z7570 u24 24) u40 40) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z275,Z3570,Z275,Z275⟩,⟨(R (R Z1142 u88 88) u94 94),Z4692,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1971,Z5555,Z1971,Z1971⟩,⟨Z2705,(R Z7769 u40 40),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z408 1),Z3823,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R (R Z4908 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2199,(R (R Z6482 u24 24) u88 88),Z2199,Z2199⟩,Z2872⟩,⟨⟨(R u80 Z708 80),(R (R Z4083 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,(R (R Z4982 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2324 109),(R (R Z7041 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,Z4454,Z1003,Z1003⟩,⟨Z1849,(R Z5264 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2586 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z294,Z3635,Z294,Z294⟩,⟨Z1193,(R (R (R Z4740 u12 12) u76 76) u96 96),Z1193,Z1193⟩,⟨Z2075,(R Z5713 u96 96),Z2075,Z2075⟩,Z2764⟩,⟨⟨(R Z482 u12 12),Z3861,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1406,(R (R (R Z4926 u12 12) u76 76) u96 96),Z1406,Z1406⟩,⟨Z2230,(R (R Z6767 u24 24) u88 88),Z2230,Z2230⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R Z4107 u12 12) u76 76),(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨(R u93 Z1595 93),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2382,(R Z7145 u40 40),Z2382,Z2382⟩,Z3061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3091 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z920,Z4186,Z920,Z920⟩,⟨Z1730,(R (R Z5036 u12 12) u76 76),Z1730,Z1730⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7336 u24 24) u88 88),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R Z188 u76 76),Z3455,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1039,(R Z4540 u96 96),Z1039,Z1039⟩,⟨Z1870,(R Z5408 u112 112),Z1870,Z1870⟩,⟨Z2645,(R (R Z7669 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨Z321,Z3716,Z321,Z321⟩,⟨Z1310,Z4823,Z1310,Z1310⟩,⟨Z2145,(R Z5846 u112 112),Z2145,Z2145⟩,Z2794⟩,⟨⟨(R Z534 u12 12),Z4016,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1454,(R (R Z4949 u12 12) u76 76),Z1454,Z1454⟩,⟨Z2256,(R (R Z6827 u24 24) u88 88),Z2256,Z2256⟩,Z2986⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3232 u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z953,(R Z4294 u112 112),Z953,Z953⟩,⟨(R u39 Z1770 39),(R Z5068 u112 112),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2518 113),(R (R (R Z7504 u24 24) u40 40) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z255,Z3506,Z255,Z255⟩,⟨Z1102,Z4652,Z1102,Z1102⟩,⟨(R Z1950 u40 40),Z5507,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2671,(R Z7709 u40 40),Z2671,Z2671⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3764,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1343,Z4859,Z1343,Z1343⟩,⟨Z2180,(R (R Z6354 u24 24) u88 88),Z2180,Z2180⟩,(R Z2838 u103 103)⟩,⟨⟨Z564,(R (R Z4068 u12 12) u76 76),Z564,Z564⟩,⟨(R u93 Z1490 93),(R (R (R Z4968 u12 12) u76 76) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z6863,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3011⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3320,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z983,Z4368,Z983,Z983⟩,⟨Z1826,Z5175,Z1826,Z1826⟩,⟨(R u113 Z2553 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z282,Z3591,Z282,Z282⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4700 u112 112),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1975,Z5573,Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R Z7798 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,(R (R Z4912 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2210,Z6533,Z2210,Z2210⟩,(R u128 Z2880 128)⟩,⟨⟨Z724,(R (R Z4088 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1557 29),(R (R Z4987 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),(R (R Z7095 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3044⟩⟩,⟨⟨⟨Z141,Z3375,Z141,Z141⟩,⟨(R Z1010 u24 24),(R Z4472 u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1853,Z5292,Z1853,Z1853⟩,⟨(R u49 Z2590 49),(R (R Z7643 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z298,Z3642,Z298,Z298⟩,⟨(R Z1198 u88 88),(R (R Z4745 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5737 u96 96),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R u126 Z2771 126)⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,⟨Z1410,(R (R Z4931 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2235,Z6796,Z2235,Z2235⟩,Z2950⟩,⟨⟨(R (R (R u80 (R Z829 u76 76) 80) u96 96) u112 112),(R (R Z4112 u12 12) u76 76),(R (R (R u80 (R Z829 u76 76) 80) u96 96) u112 112),(R (R (R u80 (R Z829 u76 76) 80) u96 96) u112 112)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R (R Z5007 u12 12) u76 76) u96 96) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2386 45),(R (R Z7215 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35628 ok35628)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s35051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050849) (lf 107761535320076) (lf 57349)) (node (lf 88859811120685952352403462) (lf 13087604776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 963857190132301854) (lf 614467) (lf 614467)) (node (lf 6510321741) (lf 1130522262853320712) (lf 6510321741) (lf 6510321741))) (node (node (lf 13355901063) (lf 3522861) (lf 7231862348601457147924) (lf 13355901063)) (node (lf 12684992677) (lf 1135007169977540662) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147913) (lf 810742499382820908) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990885) (lf 1130531059885998102) (lf 1990885) (lf 1990885))) (node (node (lf 1225023080049508360) (lf 3490139) (lf 130855037943876) (lf 1225023080049508360)) (node (lf 9002839869819446395028) (lf 138549404876924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12322920488879407054862) (lf 1135002772065714222) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15638257865) (lf 1130512370469748792) (lf 15638257865) (lf 15638257865))) (node (node (lf 118757323341960) (lf 810737553593761820) (lf 8781587028970692018232) (lf 118757323341960)) (node (lf 1564827) (lf 116558702215196) (lf 1564827) (lf 1564827)) (node (lf 103367511432038389123694614) (lf 954868682575216704) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 8559928836122088685576) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1335431) (lf 3482023) (lf 7969930265536739541004) (lf 1335431)) (node (lf 31338833174537) (lf 963864889196724268) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 6715425583125804515368) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353229) (lf 1130511268005314572) (lf 16980353229) (lf 16980353229))) (node (node (lf 2885804043) (lf 3522875) (lf 114359276273686) (lf 2885804043)) (node (lf 16040452263) (lf 105564056043584) (lf 16040452263) (lf 16040452263)) (node (lf 1663051) (lf 900814491930394668) (lf 1663051) (lf 1663051)) (node (lf 7047258181) (lf 13288128539) (lf 7047258181) (lf 7047258181))) (node (node (lf 10182981046450943836164) (lf 3228009) (lf 134154378182736) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 7527028272577902870556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206733) (lf 112162266251316) (lf 15101206733) (lf 15101206733)) (node (lf 13429788191944845590572) (lf 1130537660042870852) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 85837127663780156267462668) (lf 1134992876326379548) (lf 9003056050843736145988) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 8264898036627138740254) (lf 8389107765) (lf 8389107765)) (node (lf 9076798001593970114710) (lf 138551887888456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980628) (lf 17180983304) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483200005) (lf 3326229) (lf 114358739402766) (lf 2483200005)) (node (lf 12416524453) (lf 963865983540813870) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575395639430) (lf 7896107275837910876200) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 14967038111) (lf 1130504671069667342) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3211591) (lf 114360215797796) (lf 112710479093899)) (node (lf 1466419) (lf 1008918477656555596) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 1135001672554086444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547813) (lf 16375832692) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 3277173) (lf 135256305746036) (lf 1237015)) (node (lf 35737953558581) (lf 7084333436405832597532) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 8265006136212335362102) (lf 64327135043605) (lf 64327135043605)) (node (lf 1957999) (lf 1130533262801600592) (lf 1957999) (lf 1957999))) (node (node (lf 999903581552459926) (lf 900827138461597726) (lf 1153056758496673872) (lf 999903581552459926)) (node (lf 4362592311) (lf 7822203200455068467230) (lf 4362592311) (lf 4362592311)) (node (lf 14564384969) (lf 1135019264740130892) (lf 14564384969) (lf 14564384969)) (node (lf 135805928259798) (lf 1153022668803866632) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 7969885230639977381902) (lf 2617319431)) (node (lf 15772000427) (lf 1008905283517022260) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 1008898683964227624) (lf 48933166948361) (lf 48933166948361)) (node (lf 1013431976714764496) (lf 1130517865612050452) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 253967) (lf 3391829) (lf 135251071254566) (lf 253967)) (node (lf 93089501971846011145191444) (lf 14362632278) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132676) (lf 7896107279136445759534) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257831) (lf 1130534359360454692) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615985488019) (lf 3539325) (lf 9076897052742051069988) (lf 100615985488019)) (node (lf 499755) (lf 7822284264148849655836) (lf 499755) (lf 499755)) (node (lf 8117540287063797563540) (lf 1008906380545622070) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248919785) (lf 140754334580840) (lf 17248919785) (lf 17248919785))) (node (node (lf 88255274378863047984037892) (lf 783718705078321192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864796144030826654) (lf 8265006123018195828766) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1827037) (lf 138004682096667) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 9076842994153359736840) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 155655) (lf 141304157438144) (lf 127552744914956) (lf 155655)) (node (lf 127005875314855) (lf 810742501865848876) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 10604232734) (lf 1663171) (lf 1663171)) (node (lf 8389369941) (lf 1130534357481406472) (lf 8389369941) (lf 8389369941))) (node (node (lf 4899020807) (lf 3506479) (lf 7231952420594004721684) (lf 4899020807)) (node (lf 130303739076749) (lf 918839888039215168) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 8264961094718503436332) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990887) (lf 1130538756467507222) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3408225) (lf 114362497499206) (lf 1204243)) (node (lf 31339772796967) (lf 6346391615862070296604) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448841) (lf 819754096684089396) (lf 5436448841) (lf 5436448841)) (node (lf 7315742763) (lf 1130533261190987832) (lf 7315742763) (lf 7315742763))) (node (node (lf 118759605043336) (lf 900805692213452828) (lf 1153049060304551992) (lf 118759605043336)) (node (lf 2056371) (lf 117658213859356) (lf 2056371) (lf 2056371)) (node (lf 119311441649815) (lf 9298167925027583557696) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 7305586267904576503816) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 3211529) (lf 1153040261258608652) (lf 1597579)) (node (lf 57728185999397) (lf 11543273516) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 8264952085320225423400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338135) (lf 1130522263121756172) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624254603) (lf 3440961) (lf 135249997512726) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 954873077803057219) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 918828890439909420) (lf 13758980235) (lf 13758980235)) (node (lf 7315693605) (lf 13959913552) (lf 7315693605) (lf 7315693605))) (node (node (lf 14295408787) (lf 3195245) (lf 129756868477016) (lf 14295408787)) (node (lf 101717107859607) (lf 756690507761254428) (lf 101717107859607) (lf 101717107859607)) (node (lf 7718215763) (lf 116560312827956) (lf 7718215763) (lf 7718215763)) (node (lf 16980484331) (lf 1130517868967493702) (lf 16980484331) (lf 16980484331))) (node (node (lf 990878240020267148) (lf 756694358199435294) (lf 9076734941847163109446) (lf 990878240020267148)) (node (lf 12953559221) (lf 6420241643651337650206) (lf 12953559221) (lf 12953559221)) (node (lf 53332287348809) (lf 8265096220299510841420) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298262528114529304756) (lf 9002749773083725561864) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 130851414065166) (lf 10000343173)) (node (lf 128104447385737) (lf 11678277678) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 900812292907139112) (lf 57729259987013) (lf 57729259987013)) (node (lf 1585320401457348696) (lf 1130531059349127182) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552966797) (lf 3375437) (lf 130852890460196) (lf 112711552966797)) (node (lf 12148170899) (lf 13691805772) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 7527091332868290822190) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944167) (lf 16509788278) (lf 7449944167) (lf 7449944167))) (node (node (lf 10256777044239291965458) (lf 3252619) (lf 7305658340891777351716) (lf 10256777044239291965458)) (node (lf 11511056563710617616424) (lf 95667980976156) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 102762974708232082422267924) (lf 8265042165009354391606) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523735143) (lf 140754334384208) (lf 8523735143) (lf 8523735143))) (node (node (lf 303139) (lf 963857187447791646) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 783713205037154334) (lf 4228309039) (lf 4228309039)) (node (lf 15101272265) (lf 138552693194836) (lf 15101272265) (lf 15101272265)) (node (lf 1112522164304265398) (lf 8560172030501967134728) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 9076770939857856561166) (lf 4764852231)) (node (lf 1417261) (lf 12080144436) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 7822203208151649861676) (lf 57729796874249) (lf 57729796874249)) (node (lf 1153045214430691536) (lf 1130534358286712852) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 96217938911371) (lf 3408215) (lf 114361557975096) (lf 96217938911371)) (node (lf 134702591025331) (lf 117656200593475) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854107422429315212) (lf 8265060175009817395246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781959) (lf 1130504672680280102) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551422750854) (lf 3441023) (lf 8560181054193896308774) (lf 7896026205551422750854)) (node (lf 1007679) (lf 9298023790048298139676) (lf 1007679) (lf 1007679)) (node (lf 9003002018649834291348) (lf 7896107289032050409536) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105581) (lf 1130537662861443182) (lf 2105581) (lf 2105581))) (node (node (lf 125906229469349) (lf 900812289282998307) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 8265042151815214858270) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810587) (lf 1130485978969063432) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 6124958620587021942796) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 135249326424076) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 864785697394393132) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 55531042086981) (lf 7527046293573482151976) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389369885) (lf 1130481581190922252) (lf 8389369885) (lf 8389369885))) (node (node (lf 13490004103) (lf 3424567) (lf 8560117993903508357140) (lf 13490004103)) (node (lf 61026049777679) (lf 963875879145439267) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 7822284272944942678060) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925315) (lf 16845668388) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 3539297) (lf 130855172161606) (lf 12013707411)) (node (lf 65424767508503) (lf 7895918118056491204636) (lf 65424767508503) (lf 65424767508503)) (node (lf 663625) (lf 105565196386356) (lf 663625) (lf 663625)) (node (lf 9224444023324234301610) (lf 1107986671658254392) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1286299) (lf 918841536836894748) (lf 8560181070686570725444) (lf 1286299)) (node (lf 9224227824150015983770) (lf 138548935098396) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804653068487) (lf 1135012667670364224) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101522781798452) (lf 107761266884616) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1089541) (lf 3408145) (lf 7969669057857863204878) (lf 1089541)) (node (lf 11342766245) (lf 1135014320024813612) (lf 11342766245) (lf 11342766245)) (node (lf 5839069255) (lf 819747499614322728) (lf 5839069255) (lf 5839069255)) (node (lf 778327) (lf 1130537656284774412) (lf 778327) (lf 778327))) (node (node (lf 1155085) (lf 3547567) (lf 7969885235038023893014) (lf 1155085)) (node (lf 12953444521) (lf 1135017065582231619) (lf 12953444521) (lf 12953444521)) (node (lf 59928820162629) (lf 954857687458938924) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906709733) (lf 14496522328) (lf 15906709733) (lf 15906709733))) (node (node (lf 12147990677) (lf 3162479) (lf 17181638744) (lf 12147990677)) (node (lf 135801968320663) (lf 7379472334386467536924) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 1008905281033994292) (lf 14295916691) (lf 14295916691)) (node (lf 16980484325) (lf 1130534361642156102) (lf 16980484325) (lf 16980484325))) (node (node (lf 1302559) (lf 810737553727979550) (lf 9076770970644182138950) (lf 1302559)) (node (lf 12685058221) (lf 7895981169550786134046) (lf 12685058221) (lf 12685058221)) (node (lf 1549287205854937160) (lf 8265105227498765598796) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 69826975260727) (lf 8560036922513145774088) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 6125057700878335901710) (lf 11074117765)) (node (lf 128105521160329) (lf 95668451393582) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 918826691416653864) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025179345) (lf 140747018821646) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918828892453707914) (lf 3490125) (lf 101166210285606) (lf 918828892453707914)) (node (lf 8929043885775664726162) (lf 963886874261880899) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871693) (lf 9297978763947629002798) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986864231) (lf 2097403) (lf 7986864231) (lf 7986864231))) (node (node (lf 12282159251) (lf 3187075) (lf 8560118002699601379364) (lf 12282159251)) (node (lf 12416639157) (lf 8264952078723155656732) (lf 12416639157) (lf 12416639157)) (node (lf 121510599237829) (lf 8265060179407863906358) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040911023) (lf 1130534362850115672) (lf 16040911023) (lf 16040911023))) (node (node (lf 1351843) (lf 10603749406) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 7379517371482252951582) (lf 8523341871) (lf 8523341871)) (node (lf 761931) (lf 138552827412566) (lf 761931) (lf 761931)) (node (lf 1007731) (lf 9076689871766028861448) (lf 1007731) (lf 1007731)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 108861583835156) (lf 9597689991)) (node (lf 59926403915789) (lf 864791188308672547) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 6715425585324827770924) (lf 119310502125765) (lf 119310502125765)) (node (lf 876647) (lf 16845553686) (lf 876647) (lf 876647))) (node (node (lf 95667109314694) (lf 3211609) (lf 134152767569976) (lf 95667109314694)) (node (lf 101716973625493) (lf 1135030259721961539) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449747527) (lf 954858786970566702) (lf 7449747527) (lf 7449747527)) (node (lf 1908841) (lf 1130522264866586662) (lf 1908841) (lf 1908841))) (node (node (lf 12416376969) (lf 1335363) (lf 7305793459875714990136) (lf 12416376969)) (node (lf 94905178124558540946620442) (lf 9298059818845317169180) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 65426915254343) (lf 7896125303430559924288) (lf 65426915254343) (lf 65426915254343)) (node (lf 1908945) (lf 1130538762775740532) (lf 1908945) (lf 1908945))) (node (node (lf 8412526037914533249156) (lf 918826688060915747) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575609) (lf 8265060166213724373022) (lf 12953575609) (lf 12953575609)) (node (lf 1826971) (lf 1130493675550572552) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 8781289767206029213708) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 7674593209172499939340) (lf 1335429)) (node (lf 1384489) (lf 900827139401121836) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 7379481348182792060968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304989) (lf 9396248588) (lf 15101304989) (lf 15101304989))) (node (node (lf 900812293645844612) (lf 3359035) (lf 90170020102166) (lf 900812293645844612)) (node (lf 11142328850567594819598) (lf 12886237248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560226109437932765320) (lf 9298023798844391161900) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8929278100447367282850) (lf 16845832248) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004465171) (lf 3309923) (lf 118761215164496) (lf 29139004465171)) (node (lf 65425170161703) (lf 6346436651858344083484) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510223437) (lf 109963242962996) (lf 6510223437) (lf 6510223437)) (node (lf 59930564993069) (lf 1130522266879852612) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1286173) (lf 1008895937198424092) (lf 9002947964452679057476) (lf 1286173)) (node (lf 4362575901) (lf 6420223629252828135454) (lf 4362575901) (lf 4362575901)) (node (lf 8191327264458147414166) (lf 9298122893429356281928) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706483601589) (lf 127552476479496) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630585349) (lf 3522835) (lf 91268994875406) (lf 4630585349)) (node (lf 11342766217) (lf 864786796906020910) (lf 11342766217) (lf 11342766217)) (node (lf 1035945575462789314) (lf 105564391079976) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 778271) (lf 10403037198) (lf 778271) (lf 778271))) (node (node (lf 5167751181) (lf 3260741) (lf 91270471270436) (lf 5167751181)) (node (lf 1417385) (lf 954875282128011340) (lf 1417385) (lf 1417385)) (node (lf 59929625468997) (lf 123156845821996) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443613413) (lf 16846225512) (lf 16443613413) (lf 16443613413))) (node (node (lf 14295670933) (lf 3539315) (lf 17181769832) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 94568469331996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 7379562420672666271798) (lf 1744981) (lf 1744981)) (node (lf 16980484269) (lf 972891879123910736) (lf 16980484269) (lf 16980484269))) (node (node (lf 10551960982613777399822) (lf 864780749256523806) (lf 9002983999846767853648) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 774706005782396958) (lf 16980091053) (lf 16980091053)) (node (lf 119311441764553) (lf 9298167931624653324364) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798732086116386390070) (lf 7305739390291907379208) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 1153011674090078222) (lf 13221798021)) (node (lf 7181033515) (lf 900818886352986164) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852101) (lf 8265105207707556298792) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345474265) (lf 1130494775867523092) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 2080497675) (lf 3457359) (lf 118758396592166) (lf 2080497675)) (node (lf 31339638464533) (lf 14227767363) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323533) (lf 8265006131814288850990) (lf 130306155323533) (lf 130306155323533)) (node (lf 6912794663) (lf 891802896575283236) (lf 6912794663) (lf 6912794663))) (node (node (lf 14429708439) (lf 3416479) (lf 8781532974780047196196) (lf 14429708439)) (node (lf 12416622761) (lf 7822239228152575868956) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771093) (lf 116560447045686) (lf 134704738771093) (lf 134704738771093)) (node (lf 1958121) (lf 1130533264412213352) (lf 1958121) (lf 1958121))) (node (node (lf 1351717) (lf 89620801896478) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 819742002056183838) (lf 12953575583) (lf 12953575583)) (node (lf 778315) (lf 1135030259856408672) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 1153035862943596552) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 130851816718356) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 1008906383028650038) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 7896017206044386557996) (lf 128107132035271) (lf 128107132035271)) (node (lf 942147) (lf 1130511268676403222) (lf 942147) (lf 942147))) (node (node (lf 5435940877) (lf 3359067) (lf 114362363281476) (lf 5435940877)) (node (lf 134702322458773) (lf 16913031292) (lf 134702322458773) (lf 134702322458773)) (node (lf 7449665551) (lf 123156980039726) (lf 7449665551) (lf 7449665551)) (node (lf 13282128667113555558440) (lf 1130537658029604902) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14563844233) (lf 756694358065217564) (lf 7674737348549831868472) (lf 14563844233)) (node (lf 1548443) (lf 112160655638556) (lf 1548443) (lf 1548443)) (node (lf 65426781003799) (lf 918839885556187200) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913395) (lf 78074452492296) (lf 7986913395) (lf 7986913395))) (node (node (lf 30239724199943) (lf 954870334661230632) (lf 30239724199943) (lf 30239724199943)) (node (lf 17248559289) (lf 116558836432926) (lf 17248559289) (lf 17248559289)) (node (lf 1663131) (lf 1130512367248523272) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529086) (lf 82472767504396) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 155653) (lf 17249050817) (lf 108861046964236) (lf 155653)) (node (lf 100617059377319) (lf 1134999476013858856) (lf 100617059377319) (lf 100617059377319)) (node (lf 680003) (lf 123155906297886) (lf 680003) (lf 680003)) (node (lf 8389402717) (lf 1044920334828765192) (lf 8389402717) (lf 8389402717))) (node (node (lf 13356032135) (lf 3359023) (lf 7969732111551181389844) (lf 13356032135)) (node (lf 11611185293) (lf 1135014320695902262) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013061) (lf 7084369473998944649260) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876163) (lf 1130533258909286422) (lf 1876163) (lf 1876163))) (node (node (lf 149538950201356) (lf 3539291) (lf 134153572876356) (lf 149538950201356)) (node (lf 9002857884217955877012) (lf 138546921832515) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12322920488879407022094) (lf 7379517383576880857140) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15638012073) (lf 1130517868027969592) (lf 15638012073) (lf 15638012073))) (node (node (lf 118759605059732) (lf 819744752848519196) (lf 9002947957855609290808) (lf 118759605059732)) (node (lf 2056383) (lf 9298113862040845713436) (lf 2056383) (lf 2056383)) (node (lf 119311441748167) (lf 117660629778496) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 1152999579059339272) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597575) (lf 3514795) (lf 8560226075896518934540) (lf 1597575)) (node (lf 57728185999399) (lf 1008900885470511148) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377247941) (lf 7379508369780556333096) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832738461) (lf 1130512367516958732) (lf 14832738461) (lf 14832738461))) (node (node (lf 5033287691) (lf 3350935) (lf 118757322850326) (lf 5033287691)) (node (lf 12819226767) (lf 105561572532288) (lf 12819226767) (lf 12819226767)) (node (lf 630859) (lf 7896125292435443646508) (lf 630859) (lf 630859)) (node (lf 7047258149) (lf 13288824902) (lf 7047258149) (lf 7047258149))) (node (node (lf 10182981059645083369476) (lf 3260777) (lf 135253889826896) (lf 10182981059645083369476)) (node (lf 93696104730988573316399126) (lf 8264898035527627112476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101206729) (lf 9298077846437966217268) (lf 15101206729) (lf 15101206729)) (node (lf 13429720636300764741676) (lf 1107993268392067099) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 103914386137229) (lf 89620667678748) (lf 7969930297422576746566) (lf 103914386137229)) (node (lf 4094009373) (lf 92369580261406) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 13422805064) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 6125057697579801018376) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630683653) (lf 3162391) (lf 118756785979406) (lf 4630683653)) (node (lf 11342749833) (lf 1008901984982138926) (lf 11342749833) (lf 11342749833)) (node (lf 1646665) (lf 8265042157312772997160) (lf 1646665) (lf 1646665)) (node (lf 1843297) (lf 1130511268139532302) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835723) (lf 3260743) (lf 118758262374436) (lf 112711552835723)) (node (lf 3691421747) (lf 1008918473160097859) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 8264952088618760306734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15369543845) (lf 16846323828) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830836371475) (lf 3309941) (lf 17181868148) (lf 47830836371475)) (node (lf 31339772813353) (lf 7822203199355556839452) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632900) (lf 105565330604086) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735147) (lf 1130534362313244752) (lf 8523735147) (lf 8523735147))) (node (node (lf 999903581552459918) (lf 918823944785068062) (lf 9003056061838852423768) (lf 999903581552459918)) (node (lf 4362592303) (lf 7895990176750040891422) (lf 4362592303) (lf 4362592303)) (node (lf 123709622493385) (lf 117661971955796) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805928259766) (lf 7305793433487435923464) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 9076689875064563744782) (lf 4764803079)) (node (lf 11745452171) (lf 1008905279020490804) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 138549740404776) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153045214564942040) (lf 1130522263658627092) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 385039) (lf 3424597) (lf 17181229094) (lf 385039)) (node (lf 93091568025198314593337364) (lf 14362001475) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 8265042160611307880494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577847527) (lf 1098968476816801819) (lf 16577847527) (lf 16577847527))) (node (node (lf 118208171532435) (lf 3359103) (lf 8560118003799113007142) (lf 118208171532435)) (node (lf 516147) (lf 7896071240443822080028) (lf 516147) (lf 516147)) (node (lf 9003002018649834406036) (lf 138550679928886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15906709713) (lf 1130534364192292972) (lf 15906709713) (lf 15906709713))) (node (node (lf 88255274414891845003001860) (lf 810740302842593320) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 105563719991326) (lf 1581121) (lf 1581121)) (node (lf 1810643) (lf 1130480481410842632) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 1153049057083326472) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 129751768203276) (lf 286727)) (node (lf 100617059360903) (lf 810742495423397932) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 1134993975972691998) (lf 1728707) (lf 1728707)) (node (lf 6241820701) (lf 1130537656016338952) (lf 6241820701) (lf 6241820701))) (node (node (lf 4899282953) (lf 3522863) (lf 7305739396888977145876) (lf 4899282953)) (node (lf 8707709974640019669132) (lf 918839882200670272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 100067101294636) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892547) (lf 140754333909014) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3473761) (lf 118760544075846) (lf 1543675923)) (node (lf 34638441930791) (lf 7084261378811794538524) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223437) (lf 7379562419573154644020) (lf 6510223437) (lf 6510223437)) (node (lf 7449960523) (lf 1130534360702631992) (lf 7449960523) (lf 7449960523))) (node (node (lf 237595) (lf 900827138327379996) (lf 9076897063737167347768) (lf 237595)) (node (lf 1400987) (lf 963856090620674076) (lf 1400987) (lf 1400987)) (node (lf 135804250415255) (lf 1008911878103760960) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 90169080578056) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1335443) (lf 3293449) (lf 81373390077966) (lf 1335443)) (node (lf 57727112224777) (lf 13087637548) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 7379517376979811090472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 794719) (lf 1130531059214909452) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3473729) (lf 17181098006) (lf 11476787339)) (node (lf 11745468585) (lf 13423108168) (lf 11745468585) (lf 11745468585)) (node (lf 1053954476615417994) (lf 7896161321232462676012) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7852564549) (lf 16846028880) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626131) (lf 3244397) (lf 130856380121176) (lf 99516339626131)) (node (lf 135802102669479) (lf 6641602571436743295004) (lf 135802102669479) (lf 135802102669479)) (node (lf 7718232147) (lf 8265105214304626065460) (lf 7718232147) (lf 7718232147)) (node (lf 15906726093) (lf 1130522267014070342) (lf 15906726093) (lf 15906726093))) (node (node (lf 990895282651873428) (lf 774708756708950046) (lf 1153035867104346182) (lf 990895282651873428)) (node (lf 12953559213) (lf 6715389548831227346974) (lf 12953559213) (lf 12953559213)) (node (lf 53332287332425) (lf 116561923440716) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041811574325428) (lf 1153011673687425032) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 134149948997646) (lf 11074084997)) (node (lf 12416524425) (lf 11677491246) (lf 12416524425) (lf 12416524425)) (node (lf 40136939708425) (lf 7822338313941447966760) (lf 40136939708425) (lf 40136939708425)) (node (lf 1585320401457348688) (lf 1130534357884059662) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 774704907278172292) (lf 3391821) (lf 134151425392676) (lf 774704907278172292)) (node (lf 16308936883) (lf 1135019264605519939) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082829) (lf 7822239238048180518958) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986815079) (lf 16846340214) (lf 7986815079) (lf 7986815079))) (node (node (lf 10256777044238822162438) (lf 3277175) (lf 8560036937906308562980) (lf 10256777044238822162438)) (node (lf 1405154423445291048) (lf 9297942725255005323292) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 102762974726248130400518164) (lf 109963377180726) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523735087) (lf 1044953871208480856) (lf 8523735087) (lf 8523735087))) (node (node (lf 319523) (lf 1008895937332641822) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 8264952079822667284510) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627905638600) (lf 14228111444) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056315) (lf 7674737322161552801800) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617434119) (lf 3326245) (lf 90169885884436) (lf 2617434119)) (node (lf 24741897609229) (lf 13087703092) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 7895990184446622285868) (lf 57730333745161) (lf 57730333745161)) (node (lf 843877) (lf 1130537656821645332) (lf 843877) (lf 843877))) (node (node (lf 96217938911367) (lf 3424599) (lf 118759604551736) (lf 96217938911367)) (node (lf 134702322573461) (lf 15033720928) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898083468) (lf 112161863598126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781927) (lf 1130511269750145062) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659209) (lf 3473791) (lf 9003056034351061729318) (lf 10134659209)) (node (lf 417835) (lf 864776898818342940) (lf 417835) (lf 417835)) (node (lf 1761367) (lf 8265042170506912530496) (lf 1761367) (lf 1761367)) (node (lf 1941713) (lf 1130538762373087342) (lf 1941713) (lf 1941713))) (node (node (lf 6641602578041397330052) (lf 900812295390167080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028284) (lf 109961766567966) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827027) (lf 9127026696) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 7305550241306580729868) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1106053) (lf 3260675) (lf 17181016076) (lf 1106053)) (node (lf 8486285992611741450374) (lf 864785690951942188) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412128261) (lf 8264916056523206393896) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305045) (lf 1130484879725854732) (lf 15101305045) (lf 15101305045))) (node (node (lf 11342520453) (lf 3178809) (lf 7969885233938512265236) (lf 11342520453)) (node (lf 11142112669538808283150) (lf 963877535526600768) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906121) (lf 7896071249239915102252) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925283) (lf 11140382747) (lf 1925283) (lf 1925283))) (node (node (lf 14161207443) (lf 3162467) (lf 134153707094086) (lf 14161207443)) (node (lf 30239992635415) (lf 8264852999531353325596) (lf 30239992635415) (lf 30239992635415)) (node (lf 794705) (lf 9298023803242437673012) (lf 794705) (lf 794705)) (node (lf 1941613) (lf 1130538758749208632) (lf 1941613) (lf 1941613))) (node (node (lf 1302683) (lf 954848888547205148) (lf 7969930296323065118788) (lf 1302683)) (node (lf 1548349) (lf 10470015004) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 112163608428616) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724904574675183108148) (lf 108860778528776) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 872488965) (lf 3457297) (lf 9076473702282449567758) (lf 872488965)) (node (lf 101716168335525) (lf 94568939765804) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217821732469624815622) (lf 7379562412976084877352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523604055) (lf 1130538755796418572) (lf 8523604055) (lf 8523604055))) (node (node (lf 3020005381) (lf 3178821) (lf 7969930271034297679894) (lf 3020005381)) (node (lf 1433769) (lf 1135017070347386952) (lf 1433769) (lf 1433769)) (node (lf 44535388872717) (lf 8265105209906579554348) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443580645) (lf 16846094424) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295474325) (lf 3285391) (lf 129757942218856) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 7822194192156302082076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 138550545711156) (lf 16309215443) (lf 16309215443)) (node (lf 15906676941) (lf 1130537660177088582) (lf 15906676941) (lf 15906676941))) (node (node (lf 10551816850382935736334) (lf 810734798842003486) (lf 9076843028238220197958) (lf 10551816850382935736334)) (node (lf 12685058205) (lf 8264916051025648255006) (lf 12685058205) (lf 12685058205)) (node (lf 1549291054346977352) (lf 117661435084876) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 65428660084791) (lf 9002758780282980319240) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 6789140487533087719438) (lf 13221601413)) (node (lf 8560118005452542083208) (lf 819754099167117364) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745223) (lf 7896161319033439420456) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345490649) (lf 9932333076) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7527046286980775231620) (lf 3539277) (lf 107763280150566) (lf 7527046286980775231620)) (node (lf 1482805) (lf 1008922871206674499) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 819750798149206062) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927719) (lf 1130494776941264932) (lf 7449927719) (lf 7449927719))) (node (node (lf 14429642899) (lf 3219847) (lf 8781478931584518651940) (lf 14429642899)) (node (lf 12953526455) (lf 98966515908636) (lf 12953526455) (lf 12953526455)) (node (lf 134705007239381) (lf 112162400469046) (lf 134705007239381) (lf 134705007239381)) (node (lf 131407344877742) (lf 1130537661385048152) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1368227) (lf 13087522846) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 8264961087021922041886) (lf 8523341855) (lf 8523341855)) (node (lf 1007709) (lf 14362329174) (lf 1007709) (lf 1007709)) (node (lf 2072827) (lf 7969930263337716285448) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 114359142055956) (lf 10134560903)) (node (lf 11068316684945203691532) (lf 864791194952532022) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 7084360466799689891884) (lf 128106595147973) (lf 128106595147973)) (node (lf 942183) (lf 1130493676490096662) (lf 942183) (lf 942183))) (node (node (lf 95668115988618) (lf 3277145) (lf 135252279214136) (lf 95668115988618)) (node (lf 134702591025317) (lf 123156242088032) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436399631) (lf 8265105211006091182126) (lf 5436399631) (lf 5436399631)) (node (lf 57731139051561) (lf 1130531060959739942) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14563860617) (lf 734173611149213724) (lf 7969876246530466807864) (lf 14563860617)) (node (lf 1564861) (lf 7822338307344378200092) (lf 1564861) (lf 1564861)) (node (lf 48934106488855) (lf 8265060184905422045248) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105553) (lf 140754334679156) (lf 2105553) (lf 2105553))) (node (node (lf 8412526040113556504708) (lf 918826693899681832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559295) (lf 112160789856286) (lf 17248559295) (lf 17248559295)) (node (lf 1728715) (lf 1130494775062216712) (lf 1728715) (lf 1728715)) (node (lf 69826975227999) (lf 81373255860236) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8781397853597086302220) (lf 1597573)) (node (lf 31338833174565) (lf 918828892922937388) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 7822203205952626606120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832804045) (lf 16845471756) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 3391803) (lf 91269531746326) (lf 1138699)) (node (lf 11745452199) (lf 12885450816) (lf 11745452199) (lf 11745452199)) (node (lf 8560262138234951729288) (lf 864785694911365164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1876069) (lf 13153894427) (lf 1876069) (lf 1876069))) (node (node (lf 46732801122323) (lf 3342691) (lf 127557308317776) (lf 46732801122323)) (node (lf 65424633159703) (lf 6715371533333206204444) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223433) (lf 9298059832039456702516) (lf 6510223433) (lf 6510223433)) (node (lf 59930162339885) (lf 1130531062973005892) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10478020865789331144716) (lf 10940022812) (lf 1153035866970128452) (lf 10478020865789331144716)) (node (lf 8389140541) (lf 6715371534432717832222) (lf 8389140541) (lf 8389140541)) (node (lf 9076798002144061571222) (lf 963880279876485192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461525) (lf 129751499767816) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 101164599672846) (lf 1409392645)) (node (lf 15637749927) (lf 918829992434565166) (lf 15637749927) (lf 15637749927)) (node (lf 963880284776317062) (lf 864783495888109608) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523603999) (lf 9530466318) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957888517) (lf 3293509) (lf 101166076067876) (lf 24740957888517)) (node (lf 1581229) (lf 954875276826345539) (lf 1581229) (lf 1581229)) (node (lf 59928551661581) (lf 1008900882987483180) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676933) (lf 16846258284) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339626117) (lf 3178869) (lf 134156257230956) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 9297933718055750565916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 7527136373262611120182) (lf 64327403610181) (lf 64327403610181)) (node (lf 15906480301) (lf 1130522267685158992) (lf 15906480301) (lf 15906480301))) (node (node (lf 86441664369572064459407374) (lf 864777994370547742) (lf 9076770976141740277840) (lf 86441664369572064459407374)) (node (lf 16980091037) (lf 6715398556030482104350) (lf 16980091037) (lf 16980091037)) (node (lf 14564384981) (lf 1008918475173527628) (lf 14564384981) (lf 14564384981)) (node (lf 13798700558169410289718) (lf 7674674271766769500168) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1105927) (lf 3473695) (lf 8560036925811680657422) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 918833290969448500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 117659019165736) (lf 57729796874309) (lf 57729796874309)) (node (lf 141302345474257) (lf 1130504671472320532) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 3154239499) (lf 3490127) (lf 127554489745446) (lf 3154239499)) (node (lf 64325255864357) (lf 14228676692) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629957) (lf 105564793733166) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927463) (lf 1130512369127571492) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282159239) (lf 3441021) (lf 8781695104366632828964) (lf 12282159239)) (node (lf 12953526441) (lf 8264961085922410414108) (lf 12953526441) (lf 12953526441)) (node (lf 121510330671253) (lf 8265105215404137693238) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248936145) (lf 1130534363923857512) (lf 17248936145) (lf 17248936145))) (node (node (lf 29140078370853) (lf 86869874860062) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 7527136360068471586846) (lf 12819292335) (lf 12819292335)) (node (lf 1007711) (lf 16912466044) (lf 1007711) (lf 1007711)) (node (lf 68727329366077) (lf 8560262102494514708488) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 134150351650836) (lf 11208351879)) (node (lf 11068532865973856010252) (lf 12215148598) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614601) (lf 8264952087519248678956) (lf 114912455614601) (lf 114912455614601)) (node (lf 106994141370981130044981282) (lf 1130512368188047382) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5435940873) (lf 3391835) (lf 118760409858116) (lf 5435940873)) (node (lf 6936804533563976614036) (lf 1335422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12322920488879407054918) (lf 1008901982499110958) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13282128667113555558440) (lf 1130538757541249062) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14564139157) (lf 774708756574732316) (lf 8560181064089500958776) (lf 14564139157)) (node (lf 2056381) (lf 9298077833243826683932) (lf 2056381) (lf 2056381)) (node (lf 65426780905495) (lf 7896161332227578953792) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896947) (lf 6051171642093026263048) (lf 7986896947) (lf 7986896947))) (node (node (lf 88859811120685952419553314) (lf 1008898686447255592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231151800) (lf 9298113863140357341214) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224371956932425629850) (lf 936833943771676680) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902398014) (lf 90169349013516) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 286725) (lf 141304224555201) (lf 114358605185036) (lf 286725)) (node (lf 127005338443943) (lf 92369916510248) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 1008893186406088734) (lf 1614019) (lf 1614019)) (node (lf 6510321693) (lf 1130531058946473992) (lf 6510321693) (lf 6510321693))) (node (node (lf 1122313) (lf 3408175) (lf 8560027921910960783380) (lf 1122313)) (node (lf 15906218149) (lf 100064014393398) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 7379517379178834346028) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876131) (lf 1130534358420930582) (lf 1876131) (lf 1876131))) (node (node (lf 149538950201352) (lf 3318163) (lf 135253084520516) (lf 149538950201352)) (node (lf 9002857885867424645268) (lf 138551552360572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12322920488879004368910) (lf 8264961099116549947444) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1049465172316979368) (lf 1130522266074546232) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 972878684649324680) (lf 864780749122306076) (lf 8560262128882793775160) (lf 972878684649324680)) (node (lf 1466539) (lf 954848891365916700) (lf 1466539) (lf 1466539)) (node (lf 122610110881991) (lf 963875881829974080) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 81372987424776) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1204363) (lf 3547567) (lf 8707800028486463782924) (lf 1204363)) (node (lf 57727112241161) (lf 1008913530458210348) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 7527082322370501181480) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353181) (lf 1130517865075179532) (lf 16980353181) (lf 16980353181))) (node (node (lf 9597722763) (lf 3375425) (lf 127553416003606) (lf 9597722763)) (node (lf 16040452239) (lf 918844280247222339) (lf 16040452239) (lf 16040452239)) (node (lf 614411) (lf 8265060173910305767468) (lf 614411) (lf 614411)) (node (lf 7852630117) (lf 16845946950) (lf 7852630117) (lf 7852630117))) (node (node (lf 10537312403) (lf 3309929) (lf 17181573200) (lf 10537312403)) (node (lf 101717107957927) (lf 92369446043676) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159329734856) (lf 918833288486420532) (lf 123159329734856) (lf 123159329734856)) (node (lf 13429788191944845393964) (lf 1130538759554515012) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 121506572181645) (lf 85770363232284) (lf 8560226107782356140102) (lf 121506572181645)) (node (lf 8389107757) (lf 9297915704756752678942) (lf 8389107757) (lf 8389107757)) (node (lf 53332287348821) (lf 1135017065716875336) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513849524) (lf 6789140484234552836104) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630814725) (lf 3211543) (lf 127552879132686) (lf 4630814725)) (node (lf 15637749925) (lf 1008913530592428078) (lf 15637749925) (lf 15637749925)) (node (lf 44535120453701) (lf 109962437656616) (lf 44535120453701) (lf 44535120453701)) (node (lf 12986944728738600517712) (lf 1130512367651176462) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049477) (lf 3293511) (lf 127554355527716) (lf 95118293049477)) (node (lf 7717953587) (lf 1008918479804039244) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939107644646129676) (lf 98967723868206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9003074085041038983332) (lf 16509747227) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47830836371463) (lf 3342709) (lf 17181884534) (lf 47830836371463)) (node (lf 35737953558569) (lf 7895990175650529263644) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762089264516544363790356) (lf 9298023804341949300790) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438324271) (lf 1130537660848177232) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8191210140077751713934) (lf 918821190502998046) (lf 9076843038133824847960) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 8264925058224903012382) (lf 4362592287) (lf 4362592287)) (node (lf 15101272277) (lf 123159530176596) (lf 15101272277) (lf 15101272277)) (node (lf 135805928128694) (lf 7674728314962298044424) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 8560226076996030562318) (lf 1543626759)) (node (lf 15772016811) (lf 1008913530995081268) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 11275321384) (lf 57730333810761) (lf 57730333810761)) (node (lf 1153045214564942032) (lf 1130531059751780372) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 25840603750411) (lf 3473749) (lf 107764488110136) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 14362894422) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707800064226900869260) (lf 109962840309806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911047) (lf 1130537657895387172) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985488007) (lf 3383707) (lf 1153022670817132582) (lf 100615985488007)) (node (lf 516139) (lf 8265006121918684200988) (lf 516139) (lf 516139)) (node (lf 9002984002601856041108) (lf 12214845494) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941737) (lf 1130537662727225452) (lf 1941737) (lf 1941737))) (node (node (lf 99517413531813) (lf 819747502097350696) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 9298023791147809767454) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810635) (lf 1130481580922486792) (lf 1810635) (lf 1810635)) (node (lf 141304224719037) (lf 5534662810227242549260) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 130851279847436) (lf 548871)) (node (lf 127005875364007) (lf 819749701120606252) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 6641602578033813061672) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 1130538755527983112) (lf 8389369933) (lf 8389369933))) (node (node (lf 9740205152082650513412) (lf 3391797) (lf 7674674278363839266836) (lf 9740205152082650513412)) (node (lf 1433647) (lf 918841539252813888) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 819749698637578284) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892515) (lf 11006148635) (lf 1892515) (lf 1892515))) (node (node (lf 82814444134824463330082835) (lf 3490145) (lf 127556637229126) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 7526983236581629083676) (lf 31339772698647) (lf 31339772698647)) (node (lf 663629) (lf 7527136372163099492404) (lf 663629) (lf 663629)) (node (lf 7449960491) (lf 1130537659237564472) (lf 7449960491) (lf 7449960491))) (node (node (lf 253979) (lf 918823944650850332) (lf 7674737355146901635140) (lf 253979)) (node (lf 2056363) (lf 123155772080156) (lf 2056363) (lf 2056363)) (node (lf 135804116164807) (lf 138551351017536) (lf 135804116164807) (lf 135804116164807)) (node (lf 64329148440629) (lf 91268592222216) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1597587) (lf 3326217) (lf 82472901722126) (lf 1597587)) (node (lf 57728185999369) (lf 1135001675037114412) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 8264961092519480180776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523620447) (lf 1130533258238197772) (lf 8523620447) (lf 8523620447))) (node (node (lf 13624270987) (lf 3506497) (lf 7305658333195195957270) (lf 13624270987)) (node (lf 12953444525) (lf 13422362691) (lf 12953444525) (lf 12953444525)) (node (lf 1679437) (lf 8265096202707324796972) (lf 1679437) (lf 1679437)) (node (lf 7852564517) (lf 14496235547) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136283283) (lf 3260781) (lf 134154915053656) (lf 117110136283283)) (node (lf 135802102669463) (lf 6715389547731715719196) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 117659824472116) (lf 14430150867) (lf 14430150867)) (node (lf 15906726061) (lf 1130531063107223622) (lf 15906726061) (lf 15906726061))) (node (node (lf 990895282651873420) (lf 774706001822973982) (lf 8560262136579375169606) (lf 990895282651873420)) (node (lf 12953559197) (lf 7084324430306089467934) (lf 12953559197) (lf 12953559197)) (node (lf 12691792317210438565960) (lf 9298113888429124780108) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023543) (lf 6789149491433807593480) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 135249460641806) (lf 13221568645)) (node (lf 15637881001) (lf 13087653934) (lf 15637881001) (lf 15637881001)) (node (lf 48933703852103) (lf 8265060171711282511912) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401457315920) (lf 1130537656418992142) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918820095354028164) (lf 3440973) (lf 135250937036836) (lf 918820095354028164)) (node (lf 12282388627) (lf 1135019269370642508) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871749) (lf 8264961095818015064110) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274567) (lf 2097179) (lf 7047274567) (lf 7047274567))) (node (node (lf 10256777044239291965446) (lf 3342711) (lf 9002758795676143108132) (lf 10256777044239291965446)) (node (lf 1405158271937314856) (lf 783712105525526556) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 134704738771155) (lf 900819989488533558) (lf 134704738771155) (lf 134704738771155)) (node (lf 13503584176538450182190) (lf 1130531064315183192) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 352291) (lf 10603487262) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 98966650126366) (lf 8523341879) (lf 8523341879)) (node (lf 778333) (lf 1135023662786642004) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 7969885227341442498568) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764917767) (lf 3162407) (lf 91269397528596) (lf 4764917767)) (node (lf 59926403964965) (lf 1135006070465912884) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135164195684672269221896) (lf 8264925065921484406828) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 876645) (lf 1130538756333289492) (lf 876645) (lf 876645))) (node (node (lf 783713206178758790) (lf 3473751) (lf 127555697705016) (lf 783713206178758790)) (node (lf 103916265447589) (lf 15033172035) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436432455) (lf 116559910174766) (lf 5436432455) (lf 5436432455)) (node (lf 15503777959) (lf 1130512369261789222) (lf 15503777959) (lf 15503777959))) (node (node (lf 12416376981) (lf 3506559) (lf 1153049059096592422) (lf 12416376981)) (node (lf 352283) (lf 7822320292945868685340) (lf 352283) (lf 352283)) (node (lf 48934106587159) (lf 109964048269376) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248886993) (lf 140754334629998) (lf 17248886993) (lf 17248886993))) (node (node (lf 8412526040113757855906) (lf 900812289283219496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028280) (lf 7822338308443889827870) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827019) (lf 10402988040) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 7674485122781442850828) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 1153011673955860492) (lf 1138821)) (node (lf 8486322021408760414342) (lf 900814494413422636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943860034904130) (lf 94569274638376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305037) (lf 1130485979237498892) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490004101) (lf 3211577) (lf 7969930269934786052116) (lf 13490004101)) (node (lf 11142328842320922066958) (lf 1008911880586788928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262142083443769540) (lf 8265006130714777223212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990851) (lf 11141341222) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3195235) (lf 135253218738246) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 86871887822876) (lf 65424633258023) (lf 65424633258023)) (node (lf 53331750395977) (lf 864790092957876276) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792478797) (lf 1130512371275055172) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1269907) (lf 954870333855924252) (lf 8560226106682844512324) (lf 1269907)) (node (lf 4362575925) (lf 1134992876461064220) (lf 4362575925) (lf 4362575925)) (node (lf 135804116066455) (lf 116561655005256) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 114358336749576) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 1153003977508569102) (lf 1409359877)) (node (lf 92919941079177) (lf 810743601377476654) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 7822284270745919422504) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376054815) (lf 140754333827084) (lf 6376054815) (lf 6376054815))) (node (node (lf 3020136461) (lf 3195205) (lf 9076734915458884042774) (lf 3020136461)) (node (lf 1581231) (lf 109959619084355) (lf 1581231) (lf 1581231)) (node (lf 59929625501773) (lf 117659287601196) (lf 59929625501773) (lf 59929625501773)) (node (lf 15638241477) (lf 15570108443) (lf 15638241477) (lf 15638241477))) (node (node (lf 12147925125) (lf 3482023) (lf 134155988795496) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 7895981168451274506268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 12080627764) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 1130538759688732742) (lf 15906676909) (lf 15906676909))) (node (node (lf 10551960965571011592206) (lf 819744752982736926) (lf 9076897071433748742214) (lf 10551960965571011592206)) (node (lf 16980091061) (lf 94568603549726) (lf 16980091061) (lf 16980091061)) (node (lf 1549291054346960968) (lf 963882478899740748) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 69826975162455) (lf 1153012773199069192) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 8560027918612425900046) (lf 11074183301)) (node (lf 3154485291) (lf 864790095440904244) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 8265096200508301541416) (lf 48933166964745) (lf 48933166964745)) (node (lf 141302345490641) (lf 16845537300) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 918828892453707908) (lf 3359055) (lf 108862791794726) (lf 918828892453707908)) (node (lf 29140480991253) (lf 1008922877850550356) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323589) (lf 7527136368864564609070) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798663) (lf 1130504672546062372) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671546503) (lf 3375485) (lf 9076626836764408348708) (lf 10671546503)) (node (lf 12416639145) (lf 810733703289798684) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771141) (lf 9298077847537477845046) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040960233) (lf 1130538760896692312) (lf 16040960233) (lf 16040960233))) (node (node (lf 1400995) (lf 1134993975838007326) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 100066161770526) (lf 12953575607) (lf 12953575607)) (node (lf 761883) (lf 138553498501216) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 8560226073697495678984) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208302727) (lf 3375401) (lf 118757188632596) (lf 11208302727)) (node (lf 11068532865973856059428) (lf 878307492667850806) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 7379508371979579588652) (lf 110514274869385) (lf 110514274869385)) (node (lf 942187) (lf 1130494776001740822) (lf 942187) (lf 942187))) (node (node (lf 95668115988614) (lf 3293529) (lf 17181376568) (lf 95668115988614)) (node (lf 103915996881045) (lf 16912769148) (lf 103915996881045) (lf 103915996881045)) (node (lf 7449747471) (lf 117659421818926) (lf 7449747471) (lf 7449747471)) (node (lf 1621353597059760200) (lf 1130533259983028262) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14564139159) (lf 711654507528044572) (lf 8560172056890246201400) (lf 14564139159)) (node (lf 1548467) (lf 7896125283639350624284) (lf 1548467) (lf 1548467)) (node (lf 65426915254295) (lf 112163071557696) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153052362330144976) (lf 140754334695542) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1368103) (lf 918841537642201128) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 9298077834343338311710) (lf 12953559225) (lf 12953559225)) (node (lf 2056403) (lf 1130504670667014152) (lf 2056403) (lf 2056403)) (node (lf 69826975227967) (lf 7231790286609372577804) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 9076626823570268815372) (lf 1138823)) (node (lf 22542605918217) (lf 954857689941966892) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 8264925063722461151272) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 1130494775330652172) (lf 16980353237) (lf 16980353237))) (node (node (lf 1006739467) (lf 3440955) (lf 107762206408726) (lf 1006739467)) (node (lf 12819226791) (lf 13087801408) (lf 12819226791) (lf 12819226791)) (node (lf 8560262142083443769480) (lf 8265042159511796252716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315726437) (lf 13154607172) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004465157) (lf 3178857) (lf 129756331606096) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 7084306414808068325404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556937) (lf 900818889976905780) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792233005) (lf 1130533261996294212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10478164998020038606868) (lf 10469531676) (lf 8560262135479863541828) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 7084306415907579953182) (lf 4094074925) (lf 4094074925)) (node (lf 9076770979996205891734) (lf 123158724870216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 134149546344456) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 107761669537806) (lf 2483134469)) (node (lf 101716168335497) (lf 918829986596020270) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035937878814244998) (lf 7527172394363048755240) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101321431) (lf 16845488142) (lf 15101321431) (lf 15101321431))) (node (node (lf 42334217805837) (lf 3342661) (lf 107763145932836) (lf 42334217805837)) (node (lf 1581225) (lf 954875284275494988) (lf 1581225) (lf 1581225)) (node (lf 100344827939109294114947140) (lf 138550008840236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676901) (lf 16846274670) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136348821) (lf 3195253) (lf 135255768875116) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 774704906270769180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 7822284278442500816950) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127393965) (lf 1044949473161969744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 855771350710796430) (lf 878307491057238046) (lf 8707908152260916215888) (lf 855771350710796430)) (node (lf 9298023808193998979228) (lf 7084333437505344225310) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709622509769) (lf 138552156323916) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805995245751) (lf 8560117987306438590472) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 7674674275065304383502) (lf 1006706695)) (node (lf 11745468587) (lf 918833285130903604) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 963862687690440744) (lf 44535120437257) (lf 44535120437257)) (node (lf 141302345441489) (lf 1130511268542185492) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 2080497671) (lf 3539279) (lf 129753513033766) (lf 2080497671)) (node (lf 64325255864341) (lf 1135023662652096579) (lf 64325255864341) (lf 64325255864341)) (node (lf 121509793800333) (lf 9298023799943902789678) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 1130522264732368932) (lf 16577798375) (lf 16577798375))) (node (node (lf 14429642887) (lf 3473789) (lf 9003056033251550101540) (lf 14429642887)) (node (lf 864792845495992488) (lf 100066027552796) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 134704470204565) (lf 963870384271835190) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105583) (lf 1130537662458789992) (lf 2105583) (lf 2105583))) (node (node (lf 29140078338053) (lf 774711497837576227) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 7822284265248361283614) (lf 12819292319) (lf 12819292319)) (node (lf 680011) (lf 137997836312584) (lf 680011) (lf 680011)) (node (lf 14020088513050675216444) (lf 9076770936559321677832) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355835527) (lf 3440941) (lf 135249863294996) (lf 13355835527)) (node (lf 11611234469) (lf 12214362166) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906183) (lf 98967589650476) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892581) (lf 1130517865746268182) (lf 1892581) (lf 1892581))) (node (node (lf 5435924489) (lf 3440987) (lf 127556503011396) (lf 5435924489)) (node (lf 9002857885867424759972) (lf 1032259) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12322848423588385046542) (lf 138550143057966) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1621353597059530792) (lf 140754334040102) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 14564139145) (lf 774704902311346204) (lf 7969930289725995352120) (lf 14564139145)) (node (lf 1564851) (lf 918820094346887196) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215151174) (lf 116561118134336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395719213236274) (lf 6124958618387998687240) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88859811084653856798556166) (lf 11275624488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 8265105202209998159902) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 1130517864806744072) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 91268860657676) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 548869) (lf 17248821441) (lf 118756651761676) (lf 548869)) (node (lf 100616656707719) (lf 783720904101576748) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 138549069316126) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 1130533257969762312) (lf 6241820749) (lf 6241820749))) (node (node (lf 2751537159) (lf 3457327) (lf 7305658332095684329492) (lf 2751537159)) (node (lf 15906218125) (lf 900825483422752832) (lf 15906218125) (lf 15906218125)) (node (lf 114912455598217) (lf 7822239236948668891180) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925351) (lf 1130537656955863062) (lf 1925351) (lf 1925351))) (node (node (lf 149538950184968) (lf 3375457) (lf 17181474884) (lf 149538950184968)) (node (lf 1499191) (lf 6198817663272125448220) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 100067638165556) (lf 1712209) (lf 1712209)) (node (lf 7449976939) (lf 1130531062167699512) (lf 7449976939) (lf 7449976939))) (node (node (lf 118759605059720) (lf 878307490923020316) (lf 9003056044246666379320) (lf 118759605059720)) (node (lf 1466523) (lf 8265105201110486532124) (lf 1466523) (lf 1466523)) (node (lf 135804250415303) (lf 123158187999296) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 6124994647185017716744) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335435) (lf 3178761) (lf 1153035863212032012) (lf 1335435)) (node (lf 31338833158153) (lf 11544059948) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 7896017203845363302440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 972862741059141644) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3408193) (lf 134150485868566) (lf 11476770955)) (node (lf 131403384938639) (lf 918844288233209928) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 112161729380396) (lf 15772262603) (lf 15772262603)) (node (lf 7315693637) (lf 13959299099) (lf 7315693637) (lf 7315693637))) (node (node (lf 12147925139) (lf 3342697) (lf 127557845188696) (lf 12147925139)) (node (lf 105015777091751) (lf 9297915703657241051164) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 8265096207105371308084) (lf 5839167571) (lf 5839167571)) (node (lf 13429788191944442740780) (lf 140754334285892) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 846763051944411276) (lf 107212853723164) (lf 8707800060372300988486) (lf 846763051944411276)) (node (lf 8389107741) (lf 756691607272882206) (lf 8389107741) (lf 8389107741)) (node (lf 48934106603593) (lf 7896161338824648720460) (lf 48934106603593) (lf 48934106603593)) (node (lf 1103514964915290292) (lf 8560027915313891016712) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 3277079) (lf 129751902421006) (lf 9463472261)) (node (lf 101716168319113) (lf 11677319203) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 9298059825442386935848) (lf 48933166964805) (lf 48933166964805)) (node (lf 12986944728738600517712) (lf 1130517865209397262) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479093893) (lf 3375433) (lf 129753378816036) (lf 112710479093893)) (node (lf 12282405043) (lf 13690830915) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 7084369475098456277038) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1892455) (lf 16510050422) (lf 1892455) (lf 1892455))) (node (node (lf 47832447049751) (lf 3162487) (lf 6789149506826970382372) (lf 47832447049751)) (node (lf 35737953542185) (lf 8264925057125391384604) (lf 35737953542185) (lf 35737953542185)) (node (lf 102762974726248130400632852) (lf 864791192469504054) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449960495) (lf 1130538760359821392) (lf 7449960495) (lf 7449960495))) (node (node (lf 1335331) (lf 954849988058832926) (lf 9076897081329353392216) (lf 1335331)) (node (lf 8523358271) (lf 95668115193886) (lf 8523358271) (lf 8523358271)) (node (lf 14564368585) (lf 1008922873220038740) (lf 14564368585) (lf 14564368585)) (node (lf 135805122822326) (lf 7969876220142187741192) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 1153035863346249742) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 12080930868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 1134999473530830888) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153045214564909264) (lf 1130533258775068692) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 3154370575) (lf 3359063) (lf 108863999754296) (lf 3154370575)) (node (lf 101716973740197) (lf 1135024762163740739) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 7822338317239982850094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911015) (lf 1130538757407031332) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782210711) (lf 3408255) (lf 7969885243834116915238) (lf 118209782210711)) (node (lf 516123) (lf 105563585773596) (lf 516123) (lf 516123)) (node (lf 9003002017000365523092) (lf 1135007170112225334) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248919761) (lf 140754334613612) (lf 17248919761) (lf 17248919761))) (node (node (lf 99517145063557) (lf 864783498371137576) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 864777998329970718) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056413) (lf 1130484879457419272) (lf 2056413) (lf 2056413)) (node (lf 139104664527037) (lf 78074720927756) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548883) (lf 3195139) (lf 134149814779916) (lf 548883)) (node (lf 6715398561535624495238) (lf 864785690750451747) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412161093) (lf 7379472340983537303592) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 140754333794312) (lf 6241755165) (lf 6241755165))) (node (node (lf 11342520455) (lf 3424565) (lf 7969822183543728963604) (lf 11342520455)) (node (lf 61026049810471) (lf 954868679756505152) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013001) (lf 7527136367765052981292) (lf 119311039013001) (lf 119311039013001)) (node (lf 1990891) (lf 11006861348) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3514795) (lf 129755660517446) (lf 10134659219)) (node (lf 65424767508519) (lf 7822131141761518780444) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223433) (lf 8265006135112823734324) (lf 6510223433) (lf 6510223433)) (node (lf 15906726091) (lf 1107986671322202139) (lf 15906726091) (lf 15906726091))) (node (node (lf 221203) (lf 918820090991370268) (lf 7969885260326791331908) (lf 221203)) (node (lf 2056347) (lf 1008892086894460956) (lf 2056347) (lf 2056347)) (node (lf 118211661586583) (lf 12885934144) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329169461) (lf 101164197019656) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 7305586271203111387150) (lf 7158066364012550996100)) (node (lf 10920724715757726105608) (lf 1135001672419401772) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1630279) (lf 100066832859176) (lf 1630279) (lf 1630279)) (node (lf 6510338079) (lf 1130534357749841932) (lf 6510338079) (lf 6510338079))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7674737329858134196246) (lf 7453250302387237781643)) (node (lf 1433773) (lf 13423370312) (lf 1433773) (lf 1433773)) (node (lf 59928551710789) (lf 116559775957036) (lf 59928551710789) (lf 59928551710789)) (node (lf 6778560549) (lf 14496784472) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537312389) (lf 3342701) (lf 135254426697816) (lf 10537312389)) (node (lf 135801968418983) (lf 7084324429206577840156) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309199059) (lf 123157382692916) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639725) (lf 1130533262130511942) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 8117414155484147122316) (lf 783715955963707422) (lf 9002983994349209714758) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 7527046288075924013086) (lf 16980123837) (lf 16980123837)) (node (lf 1549291054346977364) (lf 954875279644983372) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 69826975260759) (lf 7305658325498614562824) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 17181032462) (lf 10000375941)) (node (lf 15637749897) (lf 1135002771931029550) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874311) (lf 112161460944936) (lf 57729796874311) (lf 57729796874311)) (node (lf 1585320401323098192) (lf 1130538755930636302) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 918828891447050372) (lf 3457357) (lf 17181212708) (lf 918828891447050372)) (node (lf 16308953267) (lf 112158642372675) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 100067235512366) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274535) (lf 2097307) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671546515) (lf 3449251) (lf 1153012775078117412) (lf 10671546515)) (node (lf 106115288719541) (lf 7379508363183486566428) (lf 106115288719541) (lf 106115288719541)) (node (lf 117112149942421) (lf 7822338321638029361206) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040943791) (lf 1130533263338471512) (lf 16040943791) (lf 16040943791))) (node (node (lf 417827) (lf 10940039198) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 810734802801426462) (lf 4228243487) (lf 4228243487)) (node (lf 761939) (lf 123159664394326) (lf 761939) (lf 761939)) (node (lf 1040507) (lf 8560181037701221892104) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4765048839) (lf 3260711) (lf 107762072190996) (lf 4765048839)) (node (lf 59927477723173) (lf 98966986276916) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 95669054717996) (lf 114912455614661) (lf 114912455614661)) (node (lf 942181) (lf 10403102742) (lf 942181) (lf 942181))) (node (node (lf 86871016292486) (lf 3178841) (lf 129754720993336) (lf 86871016292486)) (node (lf 134702859493557) (lf 15033983072) (lf 134702859493557) (lf 134702859493557)) (node (lf 7449747531) (lf 9298113871936450363438) (lf 7449747531) (lf 7449747531)) (node (lf 9076870068535266164902) (lf 1130517866820010022) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14563860629) (lf 3539327) (lf 9076897053841562697766) (lf 14563860629)) (node (lf 1007659) (lf 109961632350236) (lf 1007659) (lf 1007659)) (node (lf 52232775720983) (lf 900825487046672448) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105577) (lf 1108019656671526939) (lf 2105577) (lf 2105577))) (node (node (lf 8412490009117514285188) (lf 900827139132686376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223011896) (lf 7896125284738862252062) (lf 175926223011896) (lf 175926223011896)) (node (lf 2056415) (lf 16845438984) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 7969633027961332547596) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 7305658327697637818380) (lf 1204357)) (node (lf 8486322024707295297670) (lf 900814488306475052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 7084333443002902364200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980386013) (lf 10403020812) (lf 16980386013) (lf 16980386013))) (node (node (lf 13490266249) (lf 3277113) (lf 9002947938064399990804) (lf 13490266249)) (node (lf 11142328850567594852366) (lf 12885426211) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7969930299079227113608) (lf 105564659515436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990819) (lf 16845684774) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3228003) (lf 17181491270) (lf 1220629)) (node (lf 34638307581975) (lf 711654511487467548) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436448841) (lf 7896107282434980642868) (lf 5436448841) (lf 5436448841)) (node (lf 68726792478765) (lf 1130517868833275972) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1269899) (lf 963856087936163868) (lf 8707800059272789360708) (lf 1269899)) (node (lf 4362575917) (lf 6346436652957855711262) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571270) (lf 117661166649416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 118756383326216) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483101701) (lf 3522833) (lf 90169483231246) (lf 2483101701)) (node (lf 12416524455) (lf 819750800632234030) (lf 12416524455) (lf 12416524455)) (node (lf 118210990497927) (lf 8265006128515753967656) (lf 118210990497927) (lf 118210990497927)) (node (lf 1040479) (lf 1130484879860072462) (lf 1040479) (lf 1040479))) (node (node (lf 5167620109) (lf 3227973) (lf 9076897045045469675542) (lf 5167620109)) (node (lf 12953428137) (lf 109964250038344) (lf 12953428137) (lf 12953428137)) (node (lf 59928820162573) (lf 963864886713696300) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241445) (lf 15570526312) (lf 15638241445) (lf 15638241445))) (node (node (lf 14295408773) (lf 3424627) (lf 135255500439656) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 8264916049926136627228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 1135006070600597556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980484301) (lf 140754334302278) (lf 16980484301) (lf 16980484301))) (node (node (lf 10551960982613777399830) (lf 819741998096760862) (lf 8560262142076933308496) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 9297933719155262193694) (lf 12684992669) (lf 12684992669)) (node (lf 123709622509781) (lf 123158993305676) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975031351) (lf 7231952413996934955016) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 9002749776382260445198) (lf 13221666949)) (node (lf 7181017131) (lf 864790088998453300) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 116559507521576) (lf 57729259986953) (lf 57729259986953)) (node (lf 123709890961617) (lf 1130493676355878932) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1171471) (lf 3408207) (lf 114360350015526) (lf 1171471)) (node (lf 64324987412517) (lf 14228414548) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724033677) (lf 7822284274044454305838) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798631) (lf 1130511269615927332) (lf 7986798631) (lf 7986798631))) (node (node (lf 12282224791) (lf 3391869) (lf 1153022670682914852) (lf 12282224791)) (node (lf 12953526453) (lf 7084369465202851627036) (lf 12953526453) (lf 12953526453)) (node (lf 119311307415701) (lf 918834387998048310) (lf 119311307415701) (lf 119311307415701)) (node (lf 1958125) (lf 140754334449752) (lf 1958125) (lf 1958125))) (node (node (lf 1466531) (lf 1135014319085289502) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 9297978755151535980574) (lf 12953575599) (lf 12953575599)) (node (lf 778323) (lf 15033417824) (lf 778323) (lf 778323)) (node (lf 2056427) (lf 8707800026287440527368) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 127553281785876) (lf 13355786375)) (node (lf 11068532857727317475340) (lf 900819985864613942) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013063) (lf 7822230229749414133804) (lf 119311039013063) (lf 119311039013063)) (node (lf 876611) (lf 1130504671606538262) (lf 876611) (lf 876611))) (node (node (lf 1006739465) (lf 3342681) (lf 108864805060676) (lf 1006739465)) (node (lf 134702859460757) (lf 16912449603) (lf 134702859460757) (lf 134702859460757)) (node (lf 7449698375) (lf 963865986225324078) (lf 7449698375) (lf 7449698375)) (node (lf 1621353597059760168) (lf 1130534359494672422) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 12416360585) (lf 878288799225069596) (lf 9002893914660080746552) (lf 12416360585)) (node (lf 1548459) (lf 8265060165114212745244) (lf 1548459) (lf 1548459)) (node (lf 65426781003847) (lf 9298077853035035983936) (lf 65426781003847) (lf 65426781003847)) (node (lf 1990771) (lf 76974940848136) (lf 1990771) (lf 1990771))) (node (node (lf 30239724216359) (lf 954855490918711336) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559293) (lf 918821193858514974) (lf 17248559293) (lf 17248559293)) (node (lf 2056395) (lf 1130511267736879112) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529118) (lf 7305577262904345001996) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 7969885229540465754124) (lf 1204359)) (node (lf 57727112241189) (lf 954857684640227372) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 9297942731852075089960) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 1130504670935449612) (lf 14832803997) (lf 14832803997))) (node (node (lf 2885787659) (lf 3506491) (lf 108861718052886) (lf 2885787659)) (node (lf 11745419407) (lf 1135012667535679552) (lf 11745419407) (lf 11745419407)) (node (lf 8560262142083443753096) (lf 109962706092076) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852597349) (lf 16845930564) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801187861) (lf 3211625) (lf 130855843250256) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 7379454319987958022172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432137) (lf 8265060178308352278580) (lf 14027432137) (lf 14027432137)) (node (lf 13429788191944845590604) (lf 1130534361507938372) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10478164998020038606860) (lf 13087506460) (lf 9002983993249698086980) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 7379454321087469649950) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061472918) (lf 1008916276150272072) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664330421) (lf 135249057988616) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 108861181181966) (lf 4630618117)) (node (lf 128105521160359) (lf 954858784151855150) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 7822320299542938452008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321375) (lf 1130494775464869902) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049483) (lf 3162439) (lf 108862657576996) (lf 95118293049483)) (node (lf 105564794618024) (lf 963882476215304259) (lf 105564794618024) (lf 105564794618024)) (node (lf 100344237589254090412032012) (lf 11543756844) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547845) (lf 16375513115) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957683957892) (lf 3228021) (lf 135255903092846) (lf 7822230220957683957892)) (node (lf 1515577) (lf 6715398554930970476572) (lf 1515577) (lf 1515577)) (node (lf 64327403610133) (lf 7896071254737473241142) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298226494919463764140) (lf 1130531063778312272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 999886538786652302) (lf 900806791725080606) (lf 9003056057440805912656) (lf 999886538786652302)) (node (lf 1564735) (lf 7379481342685233922078) (lf 1564735) (lf 1564735)) (node (lf 15101272279) (lf 13691240524) (lf 15101272279) (lf 15101272279)) (node (lf 135805189939383) (lf 9076626821371245559816) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 8560117990604973473806) (lf 1543577607)) (node (lf 11611234443) (lf 954862082686738484) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 123156577386536) (lf 57730333745221) (lf 57730333745221)) (node (lf 9445746397716005191888) (lf 1130512368053829652) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 3154370575) (lf 3375445) (lf 130853024677926) (lf 3154370575)) (node (lf 64324987297813) (lf 116556688949315) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 864786794422992942) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257863) (lf 1130533259848810532) (lf 15638257863) (lf 15638257863))) (node (node (lf 14429905047) (lf 3506557) (lf 9076870031144286797860) (lf 14429905047)) (node (lf 516157) (lf 7527136358968959959068) (lf 516157) (lf 516157)) (node (lf 9003002018649834406084) (lf 123157516910646) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1958097) (lf 1130538761970434152) (lf 1958097) (lf 1958097))) (node (node (lf 55528894341157) (lf 774711505823563816) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 7896071241543333707806) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608356753915930) (lf 138002668584987) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 9003056017858387312648) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 17181081620) (lf 11208417415)) (node (lf 11611234445) (lf 13087719478) (lf 11611234445) (lf 11611234445)) (node (lf 119310502125705) (lf 9297969755648862617644) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925349) (lf 1130522263792844822) (lf 1925349) (lf 1925349))) (node (node (lf 149534520999944) (lf 3473755) (lf 129755526299716) (lf 149534520999944)) (node (lf 9002857885867424759956) (lf 1597566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12322920481182422974478) (lf 11677974574) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1621353596925313064) (lf 1130511270958104632) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 101165137297544) (lf 783715955829489692) (lf 8560226100085774745656) (lf 101165137297544)) (node (lf 1564843) (lf 8265096193911231774748) (lf 1564843) (lf 1564843)) (node (lf 103366625961301253300994070) (lf 9298113881832055013440) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 6789041405042750504968) (lf 16577896691) (lf 16577896691))) (node (node (lf 88859811120682653817520134) (lf 11274838056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 117658348077086) (lf 581699) (lf 581699)) (node (lf 6510321749) (lf 972862740790706184) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 101164465455116) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p35051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9407752a188d2113c6fc529f9e1a0b64735529d8a864a6e4ad88e3929e238a94cc4050916013421547858d321f543c285faa51b0dc445289651131255e1e183e6903b255c40e928b9212192220bc3fd082d3fd601e80451fe949e64a888bea4ef07240f047818faa1e02938c3fd0d42116c20b47818f0217ea92ac2d90d4601040f148938d42117c37d486d869621b44a8889281ab1e7c3f640d181a2005406a522b8a32040a8ffc3dd23fd20464088648a1bf186c20e84e2a1bb06341e780e703711e6e1e1928c8f2b1e6c3ca8698a1370e9438e87dea0570e6c30186291cdf192c408c3eb098f243448788ac8383064c0e044c18982174426347ef8c421fba407c7d30fda1fbc3bf86b90d31091e0e8804b0d820bcc12381f08997015c2134479804a007c32080ee88830044408880e847f02a426580ce81130204044423b8c961ff407ac963120d022620385950dd21102043c6b50849016e0e98329047e0852005c05f00c2018c02e8089010e03f411d9109207e427c86a805b053e074c23c86c7001603d4107486b8d46078207ac15701e9002e02d9295221a002c0008231251511e602d9295221a074c00580010426085c1188331217e445435186cb24f108ee02f806100ba016c203823b1cde40b484d829f0dda03d422092570c820f740e0423b880e03f4030805d00b608ec435904121ae11e4376929924ad21ae11d80870112018402e805b08f221ac86f86e521ba49b423790d290d7016c94d875f209111e623c9039054a437a23cc2a1053e412211dc40701fa021c04480b100c2017402d800b000208ec82090d71d520a7c0e986ed252a495c109911b065208c436490e921821a8c43586fb21f2247c408886303c6078416982d905b609c48399121223a043c02b855d027e1afc941922b0f5508ee030805d00b640ac23c823b252a4a6c8224479a4ee436a11dc1d30dda0a7c822823b24aa11e2815c407010e0224030805d00b649c4815903921ba03d4869846f02b210ea815c05b0dda40ac94dd2570dda101c94cc0f502ce1102938c0870112018402e92710ee6438a938c29f0dda016c815d02b24d949560af8214a057074c23b846f208640f4435925524e240dc25d902b0462411c02a82850d7a07ba94bc6e104294a560e986e10476084a949c2cf07214a4630d84e688f3101c23c86df087d4a3e1638334a51b0e6c1f54895a4f622528e7d1cf16f202e459c48979266225a945d0bf0d4649e637d891f1022218c0f082710ed6443a919c40724f1437602d927721b6101c91984410dd24372919c05b24ee436c2ca90dda1c248cc25d876b21b94a26237926ca50f10140e88059005d4a1629685faa5071aec26d842c92874a0c37d483d92a620f2498c9511261205e40b8942a50749ec48f52818d860164214527f920a22ea93ec8f124f7254c43152798b1211dc21d527788f249d636f926c90d71b24350800b0002495437d80b9124e078440dc81b10d5210640d8840815f065c05752718a7a49c2939c29d05360e42938c00d00021a8436486fb245e1062479c93311e523ae05680ee90ab23ac42a526f880e10ea936c407087949a62039268904b217c32588251221497e92f8854a4d713f48fbc82110b523668fb88d8a4671b2c91952698dda10f2933c6eb042949960e98216a4c7147433051db8c32476a930c3b70355235646a925f92ca241a09bc129026e00ba0d5c61f0355497630d8560a4b7101c2205259880e1bb422052418322490292bc1d30dda085a92ac6c9246548fe0c8923ea4a7259446a4949824622e441fc933107d24ae4a4892aa4a31dfc3d0524f8c2a138a926c7d30fdd492e4a988b4a4931bb410a52479256252445b48e792ca239a922c84b1211208641088d890f7256443d5243a3d62422475c96512a9207e40f88eaa46b064491a52418c4648fe1d681aca47b22ec4828868a47716c491cc8b512a623c28eec62323b948de0ac8186a46b18949155233801a0004350841724631bec917c8b512a6247a916c193032e03ba915c3bb035948a6447894f12b5489e33e87c2a44b21444af522383aa075c1c8522182be060290fc4a90bf548763e983b90e7a1fc2901c7cd2405486e10f90cca43301c404c801501dd485e410883302054856453884b92b2212a909d20b07cd20d645681031047208c41a488d914e256444652118812102c2fd520f858e09741d88390a41b062c308819ca41747ac45352098766481e09883eea40b0d540c352038c221f72900c139031147fe0c98157038147f635f842aa3f7254443640f381e6007407a491392de0f9c457c825115d222e412888a901b2034489867aa3f347cc3fe51f7926a25aa8fac15b030d47ce4b58887926a221a441c965110547c6087802ea3df064c0e151ed8a5a158a8f5c95912ad47a60c683c507d606e48f3c8a523cb259442a51e392da2176487885c92c725944b151e18cf624744a88912a3bf258c4b288a4a3bb064406491db876e06b28ecc3c323af0e640c583eb016a22b40cf8851904621428eac18b016a067c8e9c10323a3212c4ac8830a39f02d405b8ca6a39b18ac32551cb8d1e19fc1dd862507de06ac3f881310f4d06ae0c8813303550fbe0c881aa87db0fbc1af83eca393062c30283990339193e0c6862f078a06da326c0970311173632785cd0c99) (ReplayFast.packedGroup 6 0x8460e982108957102425541a78322069a0d4c191035106be0c881ae83e707440f941f183a207c20f6c1d103d907be0e881ee841f074c1074427880a109a216c40508591c463eb87108fdb1f4c3f647eb8fa61faa3f4c7d30fd110fe203843e85a3075c1684537881614da0f5c1d103d506fe0c981be838b064c0e241bd832606f23f8c7d30fe1480e1d39202885310142144425880a1092933c07f24cd4d9e374936680b701fc02d534380f64d0a92bc08324ad4a062029280a43b188490e539f8d9e20f29cec4d708514e6e017868b04254e6600a829f01e14e5e29685969143053c01748938472026241ec45f112507fe36781cb254e07fa2dac2eb072116c648f883d024515be03a81d304720a7c109456d88fe49b218bc39f06260c5c1b888a11162240c2d885b50ade15b430285de913f177c1b8889f120110ee203856b08754c260219308a72b01dc9c9c6e524d94e4623f84070b0e0cea99ec6bb2679483e1ed920e913f243c44f538f9212191a439c8a310e54d36111934ca71b178c2cb4325864a0e42055c0ed057e4b2c055938b8ed20a2a449c043112648bc984423b8c5a08ea97bc22325ed4e2611192b5254f4a9c37d526783a60cc4933444188822302461c31111854e1e2f985a0842b074c10a8213064a49ca9c2c54327072424470c95911c14c261fe86a126114e061298c44a6ff08dc924537d80c21bec9679370a6f748541f2536f87fe4dba089c7810bf6044c29b5259853e4b322adc08324b1153e2ad854e88330ff420c53798d3e1bea9bbc1cb03fd4d360e586cf26994dd61da8390a6e70a3496652c780fe074c19892c68fc71ae43f1524983a649229b8c03501194dbe2b98432a4930ca4924536d80fa496a9b5c69f25c14da691792e0a59f4b3c41653398b224ce29b3c4070102165421f52f580d64bd29b2c61b0ac54d8e36f843d880e01dc21e494d8442018436b894c92a70b749af492992a624a29b0c6ab0a821e4a9afc221061e21b495a53258d6a155c992489992ca22641b8535d8572032a9adc10b0a7a010c091535987620c0a9abc28d057d4d563bf87c091df0c3499348bf917e254447785b0a6a7101c36f848108794a5e0e99248929b4ad43bc87bb129a21ca2b4c1d3252d15962b285e30ad14d2e037934a8857101421553518c3e06a29a7c04701314cc6246933090872544421534d861a07fa99ec40500a64cf29a5c6d526364ad60e592b4916b22d429e895311e216d29a4c7070e454d1e2b587c4a68b042c0a55343853e4a529a0c28d01e14cfe1ff831b260a4c9c98dd31b11894cf626f8428a677137426785faa67316342fd533782be061a99ac0630da94cce3c18390929b228c4a6491592a6245433d48bb83a6085240bc8171175251e4a88946a6631ad4382532f8396018495ac6d725694cb61fe803908314c9620293248fc71dfc3f187a08b27164c2fd532b9096215a954d2a911694ca601c859ea64b015c992532783961b640ff405b8dc2016a992c48908551b561ff86d50ae210ca991c7790f754c8649286fa924f249c43952f7861a0b7443692f6a63f004c01186bf0aaa10aa98ec6cf061a4bdc9539314a63724144385311918a4c4437a53198bda138298bc28709be033a98ac69d0df54c4e37187c90d1e1d4a988c90512494c3e34787a08b3f0ff4355853b083116762ce85eb0b3d49a60419268a61b16ec985c52d0b354c2629e841891870ff403684490af64c14461814aa5331afc2aa9298a3fb10148fe400380be052c001808ca60f0c6c97b49279146249c37b48c3908e230a982c6d50af610ca981d2e100c64c0649292ff811a20ae482882a86771ba403b843e86730ce41be833aa5fb011c96452fb8d661c1292ac1c924a90b2e3d082cb0f494bde0e592f6a5f3072c187822303fe4a9c37e52ab839608840fe92ab01194bde367806b03fd10e62038438a5eb072c085830d03fe052c43788479266211a182c07d08790c06182837506014bce30992f18c7a1982924c08324914bbe0ac86410b354bb6099861f0ac531fe1cd8395072e31fa975d2eb25da431411390eca5db08ac11690baa5d73e647c782291f151ee6365869f0ef21bd448e8951128e1ee2974c1d100a207aa973c3c50c5e20423d5c6130b8619823d2c7ab0d021e92972c8010cc94b8e3e6860d0172426c38e827912ba21fe49a887e910322c444052e18d9a1bea96fc255052d4b7636181f28a9f153c2fd52db814a032a96cc77f0f454b5e3bf86bf0f45070e1bc83730c7e070a812c0b92049085e1ee83df042d4b5620286c303e604ac09e802f018210b2969c3db06654b46465895911ad47e614b87cf23f14b3e451892683c3072401e827103c14b3605280f0a597029407652c9814a033a3e3c7d310111f163e286890f8d4af60c985e125794b1e3758216a58b03c412f80a5051519a620286130c2a10b2333c6690bc2199a4b7c96f06e222c4450432186424b0e4b48891929e2242960c4050d7e10b430f855d07dd4afe3e187c106621662196c32d0b314af607881c2835b06440d652bb8c7e198249ec95312794ae605280eea56f075412f802ea56b0c3c0ff52b380421a62958c3ff00de10ca4a0c93312814abe1638390a55b074c3738698a55747ec413486390c64aa64a98828a54f47ec48e52a5917e254441352a3803e)) (q (ReplayFast.packedGroup 6 0xf24a24c813110a0a5aa23c07d27254f2e2a093caa88b1b0c2418932854f01ec153544390562494a20c6cf0df550fe2b58438a87b226443c827889bb014c26e8428a7d300d423093e8a87701440f7543988e210aa3c1c3f307211616361858485a31e0c1685437809e10142ae802f085a030409f5435912e0d2a907c6c300b2483aa19c0550d820be40f8543191d215f2a17c053084d4f2623893c8a85b00d44a9542b8d860164216542980720232a13c68f0cfe1e9a924c233249150962c4847123a9508e12082f303e1161602c842a8b0716142c185fa907f20fc0f1532190564c82a10c29126b525464a880caa83f1ad42428932a74f015c9d3493380a624caa0ec4c32837233c44e541985e207c2a09c2db2825505e0409274a82b1abc20b54138d5a078aa08c4a70e21503e1638336a58b01e49624895912a0d2a41fc83f024511f636f847d0e095036a0582150cfa07c40f782e704fa49cc1c88327041d502e14082ed03d550263768212a80f09f41c85231a462105aa02c071014a4d02a01c30d185d500602182d903c54ffe035830d26ed4ff647188f8a7df011422493ef03c54fee16383db066d4fe62f0859aa7ef19f40f753f5827247b29f9c15302294fc635b81eea7df49ec48f92e0a7db17ac33053eb808a1abc9f482d9103722f440d81e2a7d314f420c45938b1e164a907c8bb042607c490781eea7cf1b0c0f853e5809a121c04c53e38d8607ba9f0c28303dd22fe8af8573117d1106085809d00760ffc220915ea7bf012c0f553dd8d9e250e92a86a312854f6e03b848101314d4e03b9352907f20fc43353d9809a123404c53d782620ecc9dec62307dd4ed602286a30df2247c925927b082e49dc256826925f94dbe35186faa6d30a94966535b8d9e08940fe44eb80c208949b844e589ca179427553418db201bc8fd934103f94aae350936926090a9e15392aa82c300bc0b080eca67f4cfc982534d923e492c28692708143028481b53038d420c5c982515f80da4dba8adc64922b320e44845153858e0bea864c6eb042542663dd89011245099613286989d1f247c37a47e58fca1e9245cc55d08591bfe05382668143028403a90c104724afc27a90c8862f48bc37a4201896249c2050d037277a4ed40508481217d0286050903682431a7c37a40db8d3a1bd2050d3032172028481b40a380d64d32050d3b508fe1bfc8619153276a05c40bb90c508861b3c1fe8067039642647478e8d20d6010c458853d021622cc45c880b23f620fc47980a30142036c9ad8121062e08028a9d3b508ea42f245ac8b511611bfe86093b5088611d403b806709ea456c92d86e90dca457c8ac86ff22a54f563098560a7a70c1c0ff53d18c2a13828adc4f524b61b948ad53cf8d4207fa9e6c12d02294c1601f9304a7971aac20c53c98aae10aa9e3c37306794f1635a8428a787139c9e0c5ed0cc94efe36e8704912701d444953bd89e643029ddc3ad07dd4ee61ec81bca76b4ed481b53b7859204529dad3a526074c0c86053b3859a04529d8c62303514ebe2b085f309c54eb62f68660a75708e403a92be8dff1a844a646fd8852109c35f85628cd71bfc33586fca75318fc0df53a78aba47f29d2c07724dd4e7603b91caa71312a40574ed99db23b6c2fd535fa06e03e47fd533fa45e4c6a98ed31b0d42010c48f924b08314c6e35086f8a6134c6c9935305896649c2981c4f3217d4be635d8428a5c718fc8f752d58c3206a295fc2a125571b9c1094011907e00428eac6ed087d472e36f843e82274844089509b8dd64afa10ac2370429259636792f892b30184955495388ae4c0a4a8c1d125a9253e1d191d4929b1b3c9c4494b80c24d7a49cc223263924de1d292e2926b1f5c8e54933880a4e7248dc07b11252466229936a922f0c3c4a6490f80c2254a486c06f267d24161ff930491df01bc477486b839221aa481c7cd213503563e980d4833b062c0ce41b3831a06ca0dcc18d03711f863e687e083c707240f1419f8316067a0d0c18b0341066e0c5819a882b0ff420a441b87fa106a0ddc18d037506de0c681b6836b06340da420183960802219c3ff086507f60e581fc83f7072c0fd47f98f9e1fe23ffc7cf0ffd1fee3e787fa8fef1f3c3fb47dd8f9a1f723efc7cd0fbd1ff63e787fc9163117c984410d9162043242fc8b110bd214e4588852906f22c441b4877921e21da46dc90f1219234648788da9147243c468425b9146096a40cc8a3103120b6451882c902b241440a48f5920a23d2462c9051189233e49a88ce906724d441948ff929e23fa447c94f111d20e64ac88389027256440948cb92b2232a44dc96511352406499894a90172544405477d92721df247fc9370ef919ee48d867a91fb246433d48fb922e19ea2efc9030bbd23e647e85de913b23fc2ef489b91f2177a43bc9010bbd20e647d85de86e322741b8481391360dc212dc87704b5043641c810c8023204c008480b9016004240ac8150021206640c8010a6a306449a853a38c324aea979c5b725e54c9e03793268677101c19d533588aa4cd2182c4070609085e0e98216a5bb074496e41e18d5207827fac0411fe91fbe3e987eea74318e486e525584524952265c405099548ce0409232a50710149414087880a021a8edc19123b504560ca81148f0f1f543c3426783aa099a109c1d30425) (q (ReplayFast.packedGroup 6 0x365aad2c04b0486533a26dc4cd09b617eaad1c0390d42254aad0c63924d606d210bc6ed24b6190410b81c091db18c429388ed0afd567e01b86a312a5044608882d0a6b701849ad48b980ae22e29b1c48d26c5567602286af08314f3e11193ceab370b7c0f1555f8d76557aaccc01324d9565e12082feab2b4a9c0fe5593861a07faac8ce9d1d5e111c7515277808a1abc93b52b380464aca97fd40125fe21a2a00c6af2801052e43088430295563e3508416aab311bcaac558d88de1354940428980a20a22ac5c055299d562602c94cea6c325043c94817902e4d82ac3c15f03050a2635e828903dd4cc636e9330a99f0a14a6754238d82508aac2c55d2ab520fe35682df107d560e4bf80b5140d56064319254aabb1afcaae557f8aaa1e9a152c2a501e555f62fc81910bd2065c06880cb00a61382abdc6d308b6087c99f55798652083aabbd42303e255d61788562aae717242df8438aae318ec0dc556b8d3a089437c522daad61dacab88ded00e248b2ab8cea901fa385aab7c611074e1f7aab6d1e707d155ae3b58ea91c7203e470b540981065022ab4c8a707c9559e43f88aa802300440915565a45e4de2952c5732549554e35d804d090e554aaa2d5451d39558e23a9446aabb120caae552f80aa54baab0c82b124a4c6aaafc48309aa55762aa8424aab70be409f55598d76554aaabc6cb0df5555635d84832aa71354214555180c6553e113808caa9b0884046554b8d0e1cfaaa4c30f184154fea9f81e0aa8f11dc9c955459d46112475b5543888619aaaa0c4bb08c6105aa9fc8691056002aa9ec62f2a1d4d162b5830700be4d12a9dc3c507d154e693d891f0ded035630e83b501a9483e3768083241d1cce05e819e8e571cac3998698aa6f102c2038598915322444545535a46a013ca7755338c5a1f3c0c58605107154c629685b90ac154be17c94fea3c3101420484e08e371cc439486988e331c6c38c91e0a3f3095407191f8aa5b0f743208167038154ae344867d0f4d54a6302950aaa4f0f740ab81bcaa4b19040ac81be91db13f441088ecaa4719040ac81c0a3f30f443a591f882cb0f740b281bcaa431cdc274551f8c0a542c9228648aa3b144c315951b8c0a542ca8cd2450c95545e07085130372497c2e65515906e2442a89c08b020d544635f93a70856031c0d7550f837209ee92f864884ef09ec1b08276aa1b16eca7b550b874602d40cf55098c5a18bc5f35507a32a3f5422591a4aa0b081c19c51e1a3c21be2a81c3bb0fd952e631294b8a9df1894a7742cb85960beaa80c131060152ee1cb94baa9ff1b040f954f18c4a53c29a8c13326a153461d994d092071804a428902a9fb1cdc27054fb8a4e226aa7cc02f0d2612aaa7bc1330ac153d60ae8186a9e7186490454f1826253be1dd83ee89b30eec91a84d90fdd0a5e3a58296a9db477c3fd54eb919e216aa74c63d0b7e1982a66c6172999539e441829290fb21f413954e58dd60842a71c0b1034d538612a8936a9bf012404c54dd875e201485654db875e4932a65c63b07a61edca6554d987520d5c1fd54d780f6083a4add36723aa0cd239ac73512b553561e9863b0ff9534e0588272a9a304c40d354cf8d7a07ba445c29711161402a47c117291d5336402924ca997051c3ff91e30375530ea618296a9930e74161834303b60b8443e827aa98f1af40f654c591220dc2a61c85d111153060fb8292a97f0ea485654678c26519aa5ec6c10d7a1fc2a5dc25504f152e61dd924ca96f1834481547d8e6208fca3e54b5877606aa43ec88f10f948a63c792288987128c261473591c6151a105c20b25a51cb639a872d0d3152ce1e387faa9630d1c4ab54af87421e3c3ee54878772521aa56c34707cd52ae16382fea95317b427354a7a4161f72a52c6bb0855528e90987dca943482c3ef549f8c32476c1f7804f017e04940175229874248a43ee549d91222162a43c617290d526e35f8428a933258c3fe54978a620452a43c801290d525635e81f0850f48d431282872499524e09882fea92314b42cc548f8f120bfa18fc1f7063d523631e85bf0cc5522e9d684e6a91304e417f54878e724932a42c95f11b619128fbd1f70a01520e31f91fe92df1f3c3db82c312dd2efe1e883d3177d52061e987fb11bb478c0dc457981ce18e43e7874b0a02235c46e88211072217c4b581bb0af21ffaa3fc637094651daa3ec7810f4d51ee3a587fca8f318e40a3843124d606ea914d22905c551de3fe88d90a0151d643b896ca8e7238c2a1496f92de1ffa2a6c54d0bf551c630c93baa8df1edc3fd546d85862262a33c63d28cd51aea0d84bca8d3519425f41a1823e0682a33c5b70cc5222e44588dca8cb233c42754638dd210f2a30c7ad0ff5228e451895ea8bf1b040f6545d895617eaa2dc95d119e130aa2cc05503d5515e0a087ad066d515641084fca8a7186491f54518c3206b2915c08124dd42b61ea835307f53ebe05c80df037248ac7c4c83310b53e1e8568f8900de01b47c34f89a15a3ebc0358f88a15b017c030806321594a9603084550db202349528432a89f1adca24c04b03dd4e76240939ca47b504c16d88948b3f0114a09923d0b3d0696027813f032206942fd430b861651228f8c07923e1513636c81fca6eb1e9c3d082c726e9227e293889e8017002c046544b8d9e01849ad93770586) (ReplayFast.packedGroup 6 0x1f7412a82730bfa208a0f4c3c707360fac45291e52c12229c425966d07360f1c1f588a512c60b1c1ee95b302ae07d40e983370f5a1bac3fd87f90c4e18cc3a081c501ae01eca73821319661ef40f448a1873633ec65d879b126e09544538dbb109621ecb1283b30262534a04fc1b3058e027c98b8789076204c4064839b11420f1c1f588a723d61f74a08c5fd241122861cd8cfb1b761e6c30694a6813f0e6c4508cfb168e0f1c04f83ea914306cc1e183b1058e0e6c1f588a5114e47944b1948f171e58a4a0888a0ac530b1c1ee8157066e1eb43a587f8862706348f288832c5222620d9c3132c1a0e6c1f588a7109606cc636cc6d126e578c67493d7168d06ceb06831307360fac45391eb2c96481cb02960d07360fac45291e5036655c48fc8bb283670e6c1f588a523ca1f346b08cbb03663012903c3b327ae534490385e10bfa1f743c493172a020df4b2f56098c765822b25c3132c95589665d95e3171d584e1a2808b07ca17e408248a1aae22c4a12dc1551141027e30883b104d2229cb30884b23d656c4ad592030fbe027c352825a86270ae418955db80e20262189c7d91012593c87a41b3831a06cc12a831329cd03260649624a8232c4c06f8b46944b0f0c14c95db0f3507a61cd83c329ce1e6c59b88a5114e1844441884b23d6523cb098293033a1f743ef8377194a045c3c4871328220c040f48a24a9a70bec31181d929a606bab37c1b90a22485e90b885a86270c4c44c566d9766578c5895651aca23222b35c14f292d59a6288843109f9599e0c49665830601cc04c56638b7614b4976492f81c633e212dc70904b624bc3914d499a921444082808b057230b2b30c8a7114a1f340c5948f05822262b2fd1ef00a24b22b18c611074e595c0ce432385260dac19140eb81d658c2b2ed4b71146130ab2dc0df079e57d2b2cc1f721a1595e9129202acab21fc42752c7a58e094ab29d64d29a15946af18b5aac9f317c1a28d5e9aa32d6cad58d50948b2d1cad58ce8944b289434c8255148959368f780a52c05539e1e1879b04aa539c452564b99f232e45c6861123b159263d082fea48f491c3915647825604ec0175645855e590e65c839b1abe2e341e095e32c8348541f5563f8ed2139ab1ed5ef180558ee20e84e4ac730c049f18564ac6f479c0dc44c38c1a1c7426156358a824c72b19c4a92c050e161c2837707160992b18c0e9005d58be093802e902f205c9e5562d80aa07ba512ca23144a1a62b15c2c9005d579630d841d2bca157aa61d3a1079e530ab14c293062606cab13c3a50c22578c91287deac4b188c0d7557d9096578a411c0b1035d17e641188ac8bd317a42fc957d09cd588e88d90c1043e435ab10d039206e087c822561987de58640d64265a44609941c8561f878a0f045e9561d80a24fc2b06c3c32c19586e65c89371b6d586602780ceac2f06b41f7804f2591585690a83ecac2747ac42594b72b562cdab08c1f72071583e81b90450456087c7bc95ff207158361e08cccac1710142038494ac13037c0dc4da9828e06ca5bfcb7f2b5636a2b03c92b10c94b160e092c523dd003e0078122ac0b038c0708bc4ac0707048f7807901e1501e1d882e7280d5806029842cabff01d410755fd883a1382afdc0e10c7206e2afcc41d0b8e1592afbc2e70721130e05c850d0985577638e95dca9ef171ca7b55f58c6a06e2af9c3c5037157c642595aaabdf18e4af6c0e123d124de1cd94b7126e25841b295eb915e0faaaf4c2610e214f8602893e0abcf051c31a81b6abcb17cc270413d876204f406481aeabc71844a8555e1870a0a2aaefc78b122909de0ec8276abbb02e413c55db910622923a8c3b307dd1d3e3a787510d3151e61e594789f5f0f3c7d754378d7e50daa06c2332819254602c895084771f3c11d556b8d9e55aaa8bc62b2a2d53e620494f8aa9b0184aa6555188aa5542a9fc03d2a7d4fbe35793eea557113c955533f88b64cfa45ac45f11694f3e22f93ceaa231afca8842178106085aacdc6c901b5548634f9556aa1b1ab4acd54938a5a54328fcc63723f152063109520a84318eca4053178766524a143c3b9050d002e019800a89d711ac27548ff80c250820c7c053262d04360c7810c8fa31f4447f477d8fa21df212dc1cd04b51cce1d18732ab9f18ecae7546f879a51baad8c3a72b61496603d9258a82b0114a0a544d80de5132a57c609295d57662309328a797010c9e553c980ae4f22a05c241281550960409424920b01b4482550387b24b8a175c3ad03550446175811091731afc45c53e380b24f8aa66c3af2999513e312950284930924a2751d58106475296ec05925b9575e1ec95228e67183c39955d58c7e171433155d38c1e0fa490a8732aba306b4a9a80ceab9f0f4c3fd548f874e184442591eb033a523c90155cd876a04e43cf82fea8df18cca3755cb8c2a148432f55c9872e0f92a88c4250c465442ae3c60b2a15571631d91e512c606dc18887faab57183cad555c38c5a1922a4fc3b7293d57062f381ae9c5318a430286489c4f38a471385faab7f0d141f655bd83723e2408255bb876606aa008c09d00760042adcc63f100e1992adbc64901ea1feaadac4a30c0e177aad9c15707ba0ccaad8c611033d40c62b89030ab5f188c0d655ad8e7a1fbaad5c0b7033d15de2bb8838ab531f1c7a455a78f6e)))) (q (q (ReplayFast.packedGroup 6 0x5b8e6af96e19bae5b7e3db8dce84eb0e5c13a5597ab2e0c0ab6ec39704f15b6e00e8013019d5b66305894eadaf00a400d80caadab18ec1e981b6ada70ed43cf861d0fe15b460238892aae30f4cab856cf8c3613a42f98566a8770ecca1d56cdad86012c17d568781c2413aa1dc1312876534204fd687013d130626088a3914652dab65c80921e95a1e15a96869f6b088c7da538984c603049c456c987820f92b63c6b70d660c02b62c41d24b9527648987fc863b527418e48dda9aa0f4c31d88dcad870becb5781eead831edc3ff45b98a5a16e430d841d0abd5afe1e595faad7b013c0288300a50b186c9424f8d9f323e3410f8f8aad77004c07855398d9e1a8c01b953903c55ae6425950aad6f1dfc91387a0ad6b0e5c1f54ac583ea0cca560cac1158a00baa1dd6af28760beab59cc9523f2362ab43d68719f25ac665c91f91bad515e31d83d323ca258ca2b56af85f61b0417f4837906e041ab56c7ad0b415aae1e880e30e9618dc28684a311155aa67c480fead4f188439b87f0ad4b595413c56a3878e0faab50c25504e55a7e32081c4ad3b482c901429787a2038c14b541589625052b4dc61b09c15a66320816703895a5e37487c2acaf595caf1431386262122b4ad65504e51f8642987e09f6302d48e8421384260cda7d6c3cf07a230127d1cfad1f4608a47d856938bea179c2b0560fac1e3e3c868822521d95a46286968f81c6040ab46d119224214ec87c568b8a1a51faa3bc63728ed24864958920ad13087c86856878576027e04f8d868417056c105568587b20fea0d9c1b310915a0e2f680bf015d5a061d395aaacff1d2c824567d874e4832b08c0df2c2159ee2f38750acf311247e55677858e0ccaae6c0b12b991f864b087e0aceb038c826567392aa258ca3756718bd60702b36d2cd037957063d082fca80f0ec4a03828305e2570209ec61f02793dfe7bd8f7f04523e02109c6eb00f6084ab27c6dd0f8558f603892cca3a356c48e880fea94f18d41e9946f028e529ab12d625044e088485c56259f1a086c7c5560fac1e088c1108f98ac1f436c1168f8cac0b45947da8227229d57ae11490b8ab9b2144ad854e580f601fc81654bb80ea4322a30c07511754e2e22186faa58b57ac4b04d5185820c0a6a4c39b078e33361f588a512c62912656c60d096e1f7a59bd4e524ae083c03f859c8e4f045c393479d87361f7213bc7c71da1027ea5d809e84c322941f6409f813e09846eb83c704ee0cfc6a488a710963544a30809f1bae09dc19f8621078e3524453884b076a1cdc3f8879f0f3909de6eb9461013e2cdc13083c707d6229c13b8b8c966f09841da83c70c421cdc3f8879f07d6229c425879c925f1eb4ae7479dac4a2e3213bc84b04c232b413b426187320e5c59b409f813e0cfc6eb83c72c9e518439c809f06a20d641da95ad0c424874179879f055e0cfc1f688a7109658f462f8261016224ba130c2610ede03ccb02960e84c34e2c1bf877309ce17b4962409f9bae027c09c83c7022e2e341cc83eb242a0982393c0b1033509865c68dc50c16067204fc2af28c20ed466682c705f6079417f879d0f2e57343e98dd7013e098439c966d0e4e56b2b36c3c7171a33e46db8c0307322dfcb04472784d212b4b0280f3208e1dcc3b7875d050619b42729045209224a42c2869d0d92247c392c4430de919b6393866d0e49333615782b91999593e5c68db72c530e64b14492f971a24bc6e24ccd9bae593c1f688a512c60f1c6668cf907da038c4528883078e317c0fb874b053159860ac8182acbf04e4180565186a2561ab25c71304f15916afd964381c2485aa5dc131013e53bc6ea45dbaace52ea189d1e501be0c4c2ed81b8ac7b0e645c6561bac8256aa5bfd32b2b5509de425961b073256ac43d83b516fe32943cf80b504ed32b608b8139033a066c30580b5195958a69bd95aaac4b32e4ae38dc4ac37188430e8b7e84ef1fc4180871304ed584e3cf95f8a3d3037c8f4547b86fe0a2aa30c09f1ba909860c981572b660f741c883370dd6098495982129a930f94ae48399166d2dfe1cc8b7f2b56571c65247ef8e6e1fba512c3992b5524be305819e813f24bc04f82af2c25027e6eb809f067e0d441ac839b078e0fa44528963078e317c5128ccd999a291631b947a944b589467c492f813e375c3ec8809125e0d44b22492f867e0d441ac8a4507360f1c1f488ab1066229c4258c5f125e5184512965118be0e6ca308a251a9135465c695ab1b6d29161ac833f07360f1c1f488a710960d4462f961b1aa22914b12c0e31449586e1ac833f07360f1c1f488a710960d4462f851f19f22e34ad8961b01f24492b0dcd5f144b07dc3a58a24ac274f5cb0d560d80e201e40c054e782ea0702a30d60d183a3334a308ce2a9a74794903c3c52bf531b645281b3a3ca57ea04fcdd7013e06cc1e3839b07d6229c8f592072c791fe60ae84370b39027e0d9809f0736375c1e38c6d058e1fe41f554a7a3c606da3fcc3db114a229c8f2896310961fe4b36863b28af573ca2b81b68ff322944b183db02ae1fe2a30c5112c2531b60d996429143075cb154823868a29e23fcc3370c6e51820f4d2252b6106ce157809f8366027c163839b11420f1c1f588a7109631b41cd83c707d6229c8f5887b114a4794163960903d20ecc0989317240e0bec3c48bb303b2) (ReplayFast.packedGroup 6 0x480abe1d67d265606da14cc29907d95f06163835129115efe1d788030fdd1b7e36f84388e6b52bc3c78734ad0b0e7c0ce505387a606ea7bfcf7f20a5584e09c9612a9ef187ca7b559f8456567aaa8c0372aa136a61e58da8acd70eb4b4255d5825259aa522c3d11489543630995d4a8970104a86496f844a512a2bcc3cd12dd11061e9857880d301a4220416180f205824adc08112b559ee0c882f12cf6452a663c3cd198d5ede1cc97b6a93318b4a4c864899a70f1c1e183c119a55ef67e3845b1fb55eee1d287dcaf730e8c0cf539b83a64e6aad3d5a71a955ede9bd819ea7e7049c9f9579b8d6a5e6abdac62d0c5e18a460057b38aaa0bfaba4c0df2e915ec691294b6af5f020421f57ad803a004c0655765aeca192abd5c6ed0d31580626f9600a4cf499c2cb4fb79f6e11247dc5175a2ea112c8bd5793af225e4abd4c62d1cdd5e4e7e397931fb55d56baa896ca933526448357a786fa0dcc17e57a58c5a0f1c73757a38c4a1fc2bd0c3c704752dc6301860516e10b2629882c8af3f118c8c9579d8e725b4abcdc05308555e66b038720af2f102c34a868b0f861682bcac399033d5e46bc8919d089646b2bc9c4491f995e4622b8463231d339e30085ff19cd5e3ea8f8b0aad470e6cb51578d8d7a1cfab5ed6bd25914fce29a93f2ae8f146cba3578b8c4a48d405295d0a61f1ae4987873eaf131ad421557878c0617fc6bf57858f6e360abc1d1e72d695e061cc839716715dfe1e3879c96e7181430085ff16e55df65fc85a517fd5dee30085ff1579574e1d195d2aef3374c2d28dcaab6f18b4adb5647861e30ba09dc3b30276014c0d348a18766228417f82fd03a2591ab44c62309c1552e0e881d304a54f361e08810961302dc58442c985924f329f9c2c927e509ee33e954a836b18bc13d81b496f7180c302860116f5154eb4490ba8a9b154c2a652a9a5525532bbbc6030c0a17fc5c157759aea325c3998b66aee70e641cd8b90aee3449c86c822321d55dbe8d191b708ae3f4abb6c6bb0849580635d960085970ec4165562f809258baba5cbe32e962e8abb5c399072e0e6c59d5769a07643a407c8ffeabef57dcbb4900501ee3e52bb4c0f901f63ddabb3c07700960262bb2d25f036d57de8208fe701fa3de28b1c62f04f606da586c0b9016a2c328a8c3c52c6d452e17695f6a28f320ca8f8b569f4f01acac94fa582d607027d1cfa7228e3e9410f822b1f45451e7d3822d04463e8a7d2cfa5044a451a7d3cfa72296086c1138fa2a297458c10e8fbc9f4f45448a582211f4d5d8e1e1879cae8b5d146c157618ec21262bafc2c9024e0452baec1590b821662badc0df14715d6630186011aed5d5e1d981912c57488cb158390aeab236c32557538d1219f43d055c183a2075cae052c58f121e761cd92c50f39570634b86852b815d4631783c52e9f192c92f81b8ae9b35f42d58d6cae970d145ea5749879e54f2369c6d325e92ede1e1879b2d6a2edaba3c51918790c7e1e4831e9b5b180c30085ff1b595d162d28d7caa1f18bc1e2950eae870bfc3bf9649ad5e5922ba0c51b0a32364ab9fc6290af95cf600f8013027d5cee39992152d695ce634a86830f4d5cde1e383c518095cd69f194c725d21392b99d2e928b2069a197c32f24e55cc636087a2a927187ca4952ff80724bfa82fc36b20be1a62b97d2dd03e61af42704d419a8230b46148341186d5cb6062812f034d5aee00a96baae3305c40e056f9802a004c077505fa56600a40764f7f9efe08b4b7c5053a0a6417c1158f7ea58718dc0719718829b0f343db814d25860c7a0d0c39f03415c76a7781252e3a549ab95c1db186d068630581a0ae53062c0c68b128353188c09781a8a417244ca3751f387360d04a57920b12ad0a568f98294ae4f0574038818681930edc0645725868e361aadec0df2b7958261e89608a8bf517ca6392e925ba5164b675723a8be531c3f55721853e549a171c39505c506a606381a8ae3f0e541cb8c7aae3b54d407547858dd21e12b19c5ed2c655c6e12a839d10255c663a58500ae2f095465c45d58baa1f7aad6c3b92b592dfe5bf95faae2b0d04ab656f39032215a906d6f324192b1635f87a686d7009c01080ec85270dac1608ac505255c26012801f01e1497692e92d70ac551b61e4946cadbf361cb848d5ea93b0f1ca4e56c1adbe357ab0dc025002e03320a6c6332d8105261cc961a801305340048148999b0e646665713ade24894a575711a42a5bc2b87c9210e451406251850d0a015c36166833685330a64452570b8e6e1fa2b84c3411a5d5bd61e083c71ac120d641a83ecadaf4794b7a5481880a1024b6b9480ae0f1dfc3e1570581a25c0e0798fe6ae031b7c34c569987ba5a62b7fc77f2a561f0a447c2552d550dc64478370adfb221414b42d585aa09cab7ac8a52b9120661d396f486430f04ae4411d879a1edc190946e8233046408e88188427549c0ab82132b655bee35b81f085334794ab8429585320d9414a563b8a3e58eab7cc22720a95bdeb6285f321bd5bd642591eb241a0b7490156f385be480ab78c39f0c16047c0ce52298c22047c91455e78796579ab77c67d0f455bb6425819ca7cf01649f356eb8d661e8a6a0d6eb1a0a0d1c6a056eb86860d1468747e18c220e9c3f095b0add311ec2cc56e7804e00640665689ad1243b2b72c21f2011)) (q (ReplayFast.packedGroup 6 0x21c62f786c303a210142f387d70bee0e3c3c2837b07124f2423885850aaa565c96e82851dea23bc89e458b84323a64001858b010221c4c0386e50bde1b0c0e884050bce1f5c2fb838f0f0a020434e86c7124e243c74b49278d3a601c3638efb1ed63d54030846b262a565449282911056393c275800b1cda2544719458b8d3a086474c98070d8e000c7768061121e3cd43718f31124e247449291fb10564ddc47f83071c8a01e42c58f2b08d613ac0058e5f1c46254614180a512a1162e2c587c4924f601c3639828921f249c99748ef9cce243c7b248718b1211c493746d78b2a1ba43e040038486086412280031bea3ba47838e7700c21b3c36b8f1310e223bc77f931b124a20ac7c348ef848637d41228f0710e21b3c10c87d70bee0e3c2f785e703a2101436198070f0a1b8c7808f0b11de247449292791056457c78284f100163c0ca228e1e91df090c6fa82451e0e21c410c87d50fa639d478688ef03ca5cc273ac6cf26f123be96e85ef03a210142f387d70bee0e3c36187851e020dec3e983892a5e396c01a92a51e0a1554ba1487188c6115c77f8f010dd2601a36bc243000637d477480611cee0914783821906f60e24983887123f620ac48e82b90dae110c235846308ae3c1477f8f0127924b74bd985848daf5484786952f26e2396a337c0330d3a550221dc4bb082d000e12282430432000c33788ef1de63a0403086d7265e21c44158e751e3600e404684432ffe252c169843b057253fc0f98f5d0cfa50fc48b443b80260154732843b25e939d61228ef3057239d2744c5550f4123be00186cb0cde086415c88ef0cd61bdc234846308ae1a744808e751e2e1dcc7934e75a5ba0b4c4a549019dde3bac776958d1de923be48e8923124a47ec44b882b265e39d402f831106963e1c16992dd1dd5230677b875d1df921be1418e2c8cdf09141218e051be637a410c930723f62474437890100d60c3c367824312ca1bdc221866f0d421a7c3dd8df71c1615d42c285551c01000e122838907060ccc12182190faa000c46096971c19230620387d70bee1f541c785ef0bce07444608ef31cea3bec02f86e90f0a601c3e486c11dd6161c77c8f871de223bc41448c180c2230436386e91ebe3a24051887123f620ac48e8f871e4a3dc4221846b0b0a3d542ab855530353e1e23194289183018420387d70faa0744c0386990d361b044608f87301e1f242c39802b01f564c74458038faa17bc2fa87c30b353e1e46087d51ebe3c6c7ae87c9007202342c388291e9a23be92595d891831f544608f5f1e361f2423085871e9923063ea846b08c63c9478c88478b0e1f22001c24507120e0c199824304321f54460980700066094c1197ff30421f24c01856b108e115c2318f14908f090cc168df880073e1c3ea80030f863832001c8470006603a423c7d50f863a22001c30d000623bc0518f2c80071f544378871108e20ac001808d0ad600e43e48f24b01f1f54c0748c184863e1c122838907060ccc10c86c711823bcc6f98e751dda3bec22b86e31dee60ac4139279268e10cac15c4570016023470e8039006a0a0c7758e592a5e3be49bc84f1123a3bbc93c944522be3bc2460c6c704863e1c122821911821b8c7af8e0d1d123cd422b80a310e247ec415891d1ee3002c04693791c6600d47b882832a5e39b2460c2431f0e09141c4838306660864377982b061a37a474087c51cf6115c33e86c70faa17bc3e985f50ad6166421988c1118a492c49293791d0e1e842aa85391cf21a84996582b8d8e091412182190bde17d49bb886f10e2211c41588c50f8a15ac2cc982f1e5a39ec6fc92f51cbe000c221846330563c52c17c243043210cc221982d08ae3a04bff92f50b0a155c732582d8886090c10c8e051bd2112497a8df71bce60ae2ab8584b0531a7437b58279e9a115c70058259c1a3cd42258f24b04737cc776844b1dd56086c108e011e56112c78c5821b04237dc22a8f14b043111c2308df8b03f16643e2581d9e0a114c780581b9cda4bdc7b858199d66119475553c98d864f22c0bc58924556056c0a844f08b63c52c0acf2908923c5ac09d8130892114c78c58139e56117c78a58118d821e82c07c7c31df5603637485950f91602e33087c6b01319f43e058078fae1f540e884050d861a62c02c6a50a7612c420a58038d9a1b3c77658019e9e554c79d57ff9e5a3c6c2258e04af8f0ebcbe3423d80ea08f404c57fd80ea012c11a8098aff71afc8f657f9a9b204fabfbc6a108924b82bfac3ad034d5fce38382710e455fc617892e8ab2b1b3caca57ef9f1a08ac11290b8afdb34640ed8c9eab87570c26396c8afd70f143178e6eaea303842899750afd318fc1ec81c0afcf00e43538418afcb123c9a7486390c6504a1c3c38707020ccab02c6730f2521b64369326952b5814110821b1f55208e4fd882315295f8e4f289e70682278abf0c24525615f7e14193e2a5630a0cb0e46d98db24ac2beec30728c15f6e8609183211b0b7c84650d1a176434410e8f8e9f3709c47cd51c9ac824722becc5a51c5153b61e3863329da5a8abaad75529655c46b8883e4afaf184c2af57d58be617942af57d38c7a5242be8d7ad269d5f3e30d855eaf9b0ea4bd383faaf97185498c865e8fd70ebc3f557c9a706191abe3c8050fd947b630985b723d95f1630886452486) (q (ReplayFast.packedGroup 6 0x17dc1c786c30f0a563489e8f4f260e48cc741469b92023bdc383970f30510c6e0018f171e321a6c790831b1dd64a5c04191d5060e4e4c2b585871e3e3c9436486f30ef2426218dc6cf00c21bcc48e91fb26ee0c1c91988471cf20c6c79246f3b05224fa34dc407085e000c3eb85f7071e17bc1c185e707120744360809b0dae1e1426f83351dfe591c775467991de101c21784430fae17dc1c785ef0bce074434d86f30d3a1b5c3c289010cf23c5c49fc76b1e3919e6001838307124f9c2c281e505e6155419a8f052c8e3d5233bc8ef004a110c0018e051bee4f8c94086770d3a1cec703467791de37dc22185850a724a04256800327ce0b4c9f18269004a381473486770cf225946fe84651c0215547058793127e24ac3918e3692cb39a433c88ef1bee601c0e886c30dae37cc22185850a721b1c00193e705a600947028965125a24a44a0891f0dee088c3c98df505e6382a734c1d111de37dc36186d71be6072cc0386e51c1217bc20385e70fae17dc1c787851c1a1b1c00193e705a6110c02c80251c0a39a46fe958d12ca381c496892b0e0e225c47d87791c16508c6fa822306970c3c1a54e698396110c2c28539300e1b1c00193e705a6119470085551c161de43c9893b101a1c1c71bd5891c0d2596c0386e51c124a04256800327c609a4ac693491c0d23be47784630886116c33d8dfd12a31dcc707467b80065d9a08cc1190cf523be001802511de38142219766804b074435b802491df117479f87731ec1211e3ea86e9108d21c602f8f868fa348bc9e547478072080236bc7d70faa101cbd5466f9252577c38f40038462000a2c5c5850aae5eca295d7f7048b48bc12243318faa1bac19887c880070904001427b8faa09ea219c7d52d2d105e6fe84651c0109ee37485870f81091635084632659079634e869f1eca3d14ac68f3281371f543e982f32e6101be3ea87c10f8615ac183806e8007000c1228eb880df4c2436c40258fae1f54203970080073a64001824304320e0c1c4827b03ca37cc6fb86cf0d4201bc6fc809b0002019c6f28089066a383418786f70486383435086cf039608643ea87d3123e247492591fb128e07ec14680250ad616243dd8e010ef2117c41e8e0b0832379c3608e36804b0204350824306f6179c92d86e51c12105c6fe922b24664b340d680f1088623bc00a80250832062429c955a882f090c10c933f24e2378c0f3c4ad021b014414192c88137090c0378df90d9e08643ea809b123a47ec95a93771c1a0c1cc06409b8d421b3c10c86f680df090c10c97f70d421124037894d1c1a0ff436781cb1bba05043e5891f123a249492591fb24f207f49bb8433051a0c1c184856b0c624c4c70484f909ee1d1c6f2891500f24b349a0852b1bc6026c01f88150832105c30395b511f204349e587d083cb09ec10c81e52b463a7a0f2c27b1d32000c10c81d103ca3bac78a806103ce2594234846b1e2e48cc78c41e79e2a1f5479284df0b2a1ba49b3869b0f92110c9e941e58432000c74c81e503ce118c350858b10562494a20866e8b1708640018e9903ca079c2c5866f8faa3bb436b8efa83cf118c35086cb0df6247c48e924b23f64cbc77c95d927963bc40b78e5883cb118c350803904321f5c3ea87d30d8221c436586fb123e2474492924b23f620ac9968417265e14e425687a903ce079439f8ef50cde023470e805d259238fa438c6c108c61a843eb85f70faa0e3c2f785e703a2254420386990f0a1b1c37d8925105621c271bc53905f21ea24a8c4630d421f543e98eed2882247c925932d0a721e82438cefb0b1701847c344df8fae17dc1c785ef0bce3c9478a84070f0909ee74c858b10e2254426f8e3708ae0864734827b00664bd4aa644df9c6e15747ba427b9cee601c3e9869d0d3e38c47b2828309be09ea73bc2191d321bc42c5887112a238dc734845700c610bcc0386c7000625340ff9441060e24748fd927903fa10cc071856b0f8a1bbc7198e4f00f24da2734d8071de239a40198e1d05064b74a978ef91232247493c93351df61b8c77b84f909e238fc77784d72d7939a67858953050a1a7ca978ef89c6f115c03182191c6e396497a93709c6f115c0319807043238dc98a8457006a398c730934b1cda1b8c2788e689c6f115cc038059285200d473b8e630506135c9a592c91cda38dc37184f91cd150a622b934780c64c5604692f5905624943354f758d863dc63ea87d30f413c2e77a8e818d3a254a73bc033006a384a4a8c00306f60e244a882b925ba05bc17f49518d861f543e98e8890e3162c36182431d321f543e98df312a23a24c03824306f60e24705869f1cee16142ab88709cef01bc2218483129a37f470684f10dc638224a8c06f0486601c36382191c02114c9a58e0d0cd624748fd9279264e10cc1839346924f0164ac2458b8d8610141218e990fae17dc1c785ef0bce07442c58df31bf21e14706830f1c1e601c363824304320ae43b492dd1c0e0b4cc149435124523be70682191c161a7c3bc8a7d1aca1bdc159891f199e1d1448a4871ab2e0ae496e458bb00e1f4c2c588711e5e0a1413d876b09be3ca407e8e2290e3162c74c98070d86103420287d70bee0e3c2f785e70fa607443c2887111de0a1496e827b0ed20b4c26f892712963dd2493c90101fa3872477cef5227a3d3c030846b12c9) (ReplayFast.packedGroup 6 0x39f44828f4690df018c04647d1822e1f5c3ea85e70bea159c7a28c450a8227e47ba4245838a01b402181171c6a240400780030bce17d43e886c10ace21bc36682452c6a3d12122c201245e0912437cf3f1eba12c42a08c4a8fa3071403680431c6a2404007800327c21f4461e8f3e8fa31a9c36686f9123e492c100843b1c4907160368e35001e000c3ea87d303a207147a086bd0fa23cfc366931d0a7215043d08f448fa31f5c3ea8f0b188907163e881c500da045c3e896931c6a10bc007800310de1bc424a8c3f0a7a15047a9486f80da045c3e896931c6a2404217800f000638549198541187e27e424a8eed1ebd1f460368e351202003c001886f13ea1f4470a92330a8230fc4fc8eed1ebe3d62776c0030fae1f540e882890d7a3dd47154e15800612cc62585411eca3bec3aa8f5c8fa301b443789f5001e4aacbfb87d1246527d63ea87d3302121be71a89010006313c001800f0a1614ae62285c318bd01b671a8901000627d403684b3189d01b64fa80031dda385471a8901187a01b2122c6cd263501b6001806d12960bc435e886f28b101b6001943324663c1c7ab853900da0914703852b1eb1091600780030512378c1228e2aa467000c7b282891c613d5e35086ab1eb93c1e02a8f07000630f62588c4e93eb000c77680551c6a240400781d11eae3cfc35b92331e8227d425d93e11c4927d63eb87d5187a27d47bac7010d313d5e0018eed286638d47a285f50bce38542af800f0d9a3d5c7a092a11c4a05e47ba52a18d56559421d4245848a4daa919c003299d3c2e3808f0a9eeb38d4480842f001e000c3e993e105061adc24c8c47187a1c746074e159c2a3bb402a8e351202000c7ba8e25050607ac84cc13101a13dd670a8e351dda3d5c7a084bb1de510ee01f843a9eaf000cac54e159dda3bcc25884b31eae38527afc6b700064f847164f5780aa3c1e00186b727c23c1a785ca010d313c1e00194cf1c59385625984b10006003c7838c3f08263854715934d2fed38560018e1480db000c007816b00da38561448eba80db387c715806d1c293c1e71a842f092a05e424c406d80da564c2788f071c3a0a9c7174f0789e6384277dc4f11ed13bce0018e351202313a776ce351cc23bb44808003189d3bb600184b10966399c1448e129d0b3a5c1118e989d0713dc44d4e7b80c64dc2477c0030bee17bc2f385f50ed623ba73bc00f0de939a618b93ca9ccb247cacd48ef9e9e4f8447741c58d82071271bc7b1122938d63b98ed09737089477e4965850638d24a5c055283124b6110932e838b000c3ea87d328660712477c4bb1c4d1d8e7938f5726523dca0e2d6930f41003e0e284430ec64a0400788ef0ee224b4228844b1e2d24b66fe84451bed003e0e284430ec64a0400788ef1bf23c5422e8f290eda3cda3b1c8ef000624b49f182830ec524b64778901000617dc2f3876b256213a2480c0030bee179c271828909c11d8e00185f70bce24049f184e30ec613a2480c5f70bce1cec3b884e691df3ae400781c51d4a115c6f74679a54237f422b8f28838b003c001804b11de19e4b7d93e712023cb4c09807500e639ec77680711c8a17bc1c1838902fa07147804901801e000c33c93e700965bec477807100e601d448084491d7124062f7838307123c6c7758e431cf2604c0be81c51dfd19e64778071001e110c480892d128a19e43ac894b088a391c27c8f429297390c27c8f1e928b21049404679b02a19e2496c901001e24b435b86c3302a3cb2496c00f11de01c472289011e52012c00181ef050603e47114901801e2404496893f8ee23cb2496c8ef00e6003c73d80751dda01c472280030bde0e0c1c481c51e0205f449641c5838a0cfc111830d066603845cd490191de0b4c03980751202114c2248945067e25944a5837b071239fc49f8e7892cb0dec1c48ef11dd624fe0bc893e92970c34111886c928b0dec1c4892d02fa05e477f893fa5320bfa496c00f0886179c2fa9813303a1614123957492031dc475c48ef8096110c00180988de73cb433ccf1b088a3cfa33bcf2b1e9a113cc00400f8886000c00797670ced003e4778025080e110c00187d70bee0e3c2f785e703a219e478d86c327ce4a0436b87851de63d7cac488411eb2003c35286f31eb9210600185f70bce5624bef84e6801f19e401288ef1e3617bc20381d10bce1f5c2fb838f0d861e147af86d71de6000c221858525024f9c00786f310823d72379c2d305e61bca420c2d30bea1e249b282f10de7252c783400f8cf200944778f1b0d86110c4998e2b0066601c3728f5b2b1a3d64383800303a21b5c77981cb0bde101c2f387d70bee0e3c3c28f5f0b0a14e436393e705a64f242aa8e651eba1de43c9893b128a2034420800e8cf323bc221846908d619e418d822d044a1bcc9348eea8de7101c21780030fae17dc1c785ef0bce074402c93e30d864f9cc0392810b0a09a436b878505a61b94256853912023ba477d8ef728464d2477c892d0ef24d8234dc0832a8d0c6e203842f00061f5c2fb838f0bde179c0e8831b27c61b0c9f398072502161413486d70f0a0b4c36386e5095a14e434d86f31e863d447b585551ed21de43c9893b23f64c1c9198e848de7601c36386f7250212b400193e304d2247c48e892923f64d2400186f3108f56247a046f38bde101c0e885e70fae))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c258843b116e24ac9a487591e61001603680051d490bc627a8e44800b00140e2c09b0a0e24042498eba800b0cac0028eb91d3e026c03b85071202000c1c185e7071217d40e884b105e24a5c36b86c10ada157c95f8f69038a3d422b6d39102e605f419b44b98ce66012178cebd013612c434e8e970136141c48080030d9e0bc423bc223189d0bc60e887d50fae101c37286990d82026c00782f1062e49c2178c00f00860bc418b800f082a11dc29d8e6b02ee1d8a23bcf0502ee398a178c00308fe5d9a002c32b080e026c2838901001e000c3eb87d503a238147048df70d3a1b941fe84b10d321b0470584b91bc611dc06d891f123a492c49e8947040260149e58415000a38046f3866f0cea15b46f9828325d20b4c17887911bea088c38a456d8dca4a5c041830724b615ac2c387bb1c1911de23b8e0489731a74982924b123e1bd423bc6cf1be6020c95f432b8136003c1958e051bee1b2423b8de30ce64c1223bc09b0a0e240408684f51bc90cae25c867d087a3a7c00784b90d820cac364847f08ee003c04d856d0e4212c434e804b0a0e240400183891252492c9a49305116209a47188e6b03d605dc98b80d08e431e14c02456d813612c4364869d001e3d4c2b684150ce7492c23b456d89620ff4364869d0e0e003cacd891f249619bc002820089730cac025800303de0a0c025800303de09a434e809b001e12e471084b709bf566c49093488973012c00181ef04d21b2434e809b001e12c49a4892908ef247c06d432b8096026c383800f00063c6c35384b1065607bc9f08269105a38aa195c0770cfa1b042b68f5d01363c6c25885071202179c2fa8f4d0abe071629d8daa8137026c0e2806d127e026c0128eb88137026c0e2875f1d79079e11280612b29026e0e2809b0f721c8436484b90d3a003c00187d312a2079c925832b09be168c23b8e99045a311c3b9831b007210ecac7871d12ca303a26fc4b90d3a01b400781d10ec608b437c891d124a47ec41586731e421b0436b84df125a3baa339c69d001e00e421d958f0ce63d4c36088ee8ce7003c01c958f095a08b4458954d1f0e01743398e31021a3932339c00303a21b04a1986728ec7000c77f8f051e1a22c4a198e5a8657071425c872112a2079c007832b0f12492c3b987628657071425c87b901361b24390895103ce492c383869d001e000c3e985a308ee3a64116831b188e27a44f695df2fcd079e364869d001e3a3a04dc7b90e421b2425c869d001e000c3ed891f123a492c8fd809b0656079c6fb8e0b08764f2c6f187f31bcd079e04d924b09721a74007800303ce23fc7758ef908764f2c70e8e590fe70a0cbf841e789721d0492581e701361b2434e800f0006203444f81cb044a01849ad9377060e1fca44fceeb1c7e10ec03e92cd1c39079e34e800f071a0e0c14682a926b63bac21d80391c3a079cac7480d8d3a3be44068817851a4d6a406cf211c9a10ec03e92cd1c611fce14686c90e0e10cc925869d0fe61de44ff89148fe73c94727843b00fa4b3471947db89721a7473b47b980da3a92390c06d0e421dcc79b4785a4963992390c003095d0cae00185ef0bea1bb494b808324920cac936925b08ee166a339c6d71cb112e63b58eba895f11ecbb341c5920207142498f40838b19cc78b806d1e52009479f86a1001e243c339806d1e52009479f84af1e0622f478b86a1001e071433544af80da3ca40128f3f0f0a3d1433982691e2e377c00780030f962034777929701060c1c1958f47095e4afc7a144af8d961de435083fd0e0e566c3dc891f123a1fd43f98929249624544a393490e42073400281cf0f7612bc25c87db113e1062406c06d1e521e147a286731e2e205c406490f9e860714acd4817804a3cfc350800f102e071648f924b0876071240bd441044a05dc6fe480d804a3cfc36786a1001e39a4730478580da3ca40128f3f080e3c5c00780030fae17dc3ea838f0bde179c0e886c128661b5c3c286991cc21b1c04d8f471dde1a841c183891e060cd4111830f121e30ac41e8dfd08fe3cea339c06d1e52009479f8901001e19cc7128817101a3d0245ec22d044637f49d58eee902f1f5c3e9978c901b3c5c350843b2496247cacd8f430eba3d22339c06d1e52009479f8f17001e000c02892e903de0b4c3608f45101a0bc43398e60901b240445e4715902e30444ee87151019205e38b871d13e22032339c6a12796205c92586731d1d22f6001805103de4ba41bd838921325aba416d247087507161418e2480db01b471a8eaa80db1f443ac87d10eba07143e8806d1c6a240421780030fae24147b084f3117a043470e82250446378c4168e1e917b000c1c683831c7e384411182831c824ba4b3d80d0838b1f443ae8f61038a003c45e490585421b9c3a948bd8d9a4c0a437c0fd1c5d1f462788ebc838b38d478b81c50fa21d6478d44938fae1f4c249482d809601c404c817d09291f4671a8f1700da000c2f7838309e213cc78f8e43054e3bac11182251dfe37dcb8c82a48f671d4c78f406d80da38d478b8f270eba0712249c6bd050a1cfa122d27923f60ffc0e593270db21ecc3db880d18ce1c5462841c589e23c7a036ce351202000c0e28c3d048a1adc0e286a700da010c08b8e35001e000c0e887d11ee214e4b498419116622f493c882d10de37f42498173277e) (ReplayFast.packedGroup 6 0x162e32c8653242112ce259858b0b922bba2c5c50b0b16141c8f5956f080a212c38a95b08b1724242c584b30b46184457787638c5619222c5c5070cf62b22259c4b30b151d1e1e383e88967006c0cc80290a0e19ec0668ac9080a02dc25990008b17162c577467b8c2a19ea390c09f14c9162e28384050c56162c484884b23d61c84ad8956f0e2b02c438984e51591162e38a85070e8e162c56d4747afb22b9238ac6110c92141c2028407092e1f6434186950e2a1bbc33d85e12a6e1e8456d840502d60792390c3a7109647ac65695b08e2b141c2c5c58b0ddf142c56444b3896612c40f446e5a44a55ba36dc84b23d659f42a092028daf101420586130dae15843c481172c611b5e202840b2fad1b2e32e8ecf0d6f197432886571da2484233dc409080a478427187130ceb02c40f4c1e92add19ce29d853d2c6119be20291068b171024202840b0c36157cb4d84e30f121c4c05887e08b0f101c202846708aa46322b6d2b301e10c9e982845b062d0c9619383248a57247c494893d0e4619d43c944df80be00dcaa744858c324ae423bc63f0cc50e3e3cf97c086371a9c21d409b8136449c88c844f221507fe0ff909f0aea44520ffc5730ae242a20f2c1e520de14ec83d41e58a7e14f4881413d8ac2526c2b1409b8136446c229910881371194226910c80db184c33040259396039c521400f808a1062002c6172f8d000e0128eab027a01b4001800500b2003c2f7809b090e161c04c858500e652443b98d971e6e15cc745409b800600149f3809b05e650cc0368188827b04f4290831a827b026c001800527ce07943c4802527c6003c18d813d03fd0c6e001809b286601b4731800527ce0bcc782800f2502121c242846f1c023d347958245806a08b49a341ff8fa610745b78d9d1b46368431697c483cb000c00293e701360bcca1987d506f61f4c1c49648813701b400180050d86179c2fa809b1296158c0e2409b800a026c0e2c5850a3e50aa04dc003000a4f9c1bd8389291101b6001800527ce0dec1c4809b00da120c2c5409b804a001400186c3080a003c3eb87d503ca4ab40ff809b1e860714acd8846838b026c0128003000a4f9c1798f4503fe601c0f286eb1e8e1a7c3bc82d3123e24f43c985390389026e00281e50fae10143ea86c3255a1dcc7b6800f000600149f382f300b255542418773250212b40ff93e304d2026a0ffc005300e07943708eb883cb11dc001800527ce0bcc26f8eb9048a1dcc0f2817d1c1d0796001800527ce0bcc23b84df1d7209143b984830b460094c03840d03fe1bbc21781e517360c6a0ffc003000a4f9c179847709be3ae412287732b123d9c001800527ce0bcc23b84df1d7209143b98efd00c2137c75c869d0e82000c00284830b0a4f9c1c7838327c6501c2d1800f0fa608946238c49163e184429581ff079a5262122c003000a562401298070d8e4f9c169800f0fa63d14777894510823d047a3869f0ef2122c238942b1bfa3ca429c82250f26091449d44df800a12243b8894488ef0014c0386dd1d72000c0029589300e1b8c03687731eda0014241928100064f9c17993e304d2003c256809b9ee63d9c34f84de80db000c00293e3128a2104a1585c301350096002850708ee00942458944804b0014c03806d0dc61ba401280032b1219ba036c005300e000c00785ef0bea15b40368c5b188a10d42cb406d8006001423b80250a0e01b44a2958908ea19be79784f11ec509261d392132add01b6124806d004a0014c0380030dce562477a82231e1115b62b6856b0ce619ba2b6c003000a0094ac48f4e849315b423b80050d86000c2f385f5048e0922339c477000a11d49d2466f804a001400195891e5e15c489e456d8a0e0714002406d88ee0094002800300da12342b64587800a11d433d456dab123d6223bc025000a000cbef95891c0e03f4716432b8f6e3192086c4f309e2392a012c10d0a0e0014c0389450656123401286db1bf213c4704432b800a141c4a2810d0656122c6f7432b800600149f182bb0a0e1c4c3eb85ef0bce0cac482856c8657141c002800327c60aec389980706561b8c3ba85ef0bce602a195c0050a0e2104a15832b000611dcbef9807001e17dc2f785e70bea1bbc3ae865f0b0e12dc7118e2b1c3a38cc7138e1f04464d2a2c3c5131b6d11de0028507108250ac00197df128a043436181d10dae11c423a8df30656378c7028df5096e11da086c7130a0e0014c03800327c617bc2f38085021a251415d8701093a1b942b6d80b0ee9124e4a593648657001436180590006179c2fa95768493252c2b1410d800a01b4283810d0b860716420942a821b001400193e301370aec13b406d8a0e2514002c00f0006074404d8507000a02143dc8025038a01b4a0486ed252e020c36b83070d824afc14f926924b6127c2b58587021a092407d8e4284931d1c459924b128e247c1248f6909ea3932124c24909ea3dac36593228493566c725410d9eb613d4724406d80da1ee401280050136141c48080fb01fa39240868e2a80db0714002809b0a0e240400780030fae1a740368eeb044a55ac0f3891d051a47ec77984b71c424f84086867d1c8623fc3d9406d81360714002800f0e8e492c48f956b01b61b244604005800a01b40128df9049209a478a86b70136141c480800f0006124c9f08f2f1c46)) (q (ReplayFast.packedGroup 6 0x269c31687db133e181401f823b0c960d7c1e983cd121225dc541884b033e02c427185e123fd1f6e289875b0a3e38843ed898a9c4300fc3ed8ab29c3f0f14b5a4e1dab3e433a4ebc3c307d525de4eb8976960b57c448449a7960a00fc4d34e15a42e06e2708c39907d5383e30283992fd51f6e20287db220d265630285ff1329275e01f89d68f23101c20287912a0e112422b8fc48f23101c202918d0f2246926efd1590c8d230e203840522124284874911b21f2448c839810b1185314626383e8946354a45184c47ab5a520261fc9d32742293261eca0114d6076c515494f8c0a253a615c21d2181303e39b94b8959b180c3008acc9737038c2804b1fa02e3fa480c84f90ebe406a56ad25f0c8d2b061a783fa932318143008990957b0f3cade4ab7900652e439c89e9af7e18941dd89e894cb1a0c34a89ff8f4656ec3d049f9880e19040ac952d2f2d27d6a2787690fe127c631283bb29721fbc4f847f38c421fca4f8c7392ba127a601495d0928b25148ba8fbc93bb095407394c29397079483a49c18c3a259640183718e72536a170c37105c1254640180d492930eec3d14947877606ba2b3c61f0acd24161d4890485ff0ed417f49459f6e115c2319170927f112c7cc493d8736528a49dc3a1242652ba496c6412eb92486202840b0c3a1582487d21503392416163834f05fd240628589028fb7101c88b87db089244e2477c98b154e02f450c48c1878e204245ecfa1043a438a45bc50124a6212244fd131220e14f483f4853ac4a4342423c90923d652ba420c5190c9520b631694b2901b1fec07ac0f50c891fce204840529f91f8639085230cce20043e8c48515f11b5e30b87d30812102c36b44418946143422044b389662be236bc1930dad1ee6011802901de1214b4389d68f6707fc85147938c7a1662390c587155d1c5631f86e58c32198a2c3c6e50b0e1dc438a84070e42117c8864721880e101487b4715880a111c22990fc8dcb161c3728407088e116488446e5880e10142c390f9089a43da36dc6170c7a197a36bc63f0bf51ade1ef95228cdf17841f745878d6e19bc2c3824f224d1ade35b8449080a43ea35bc407221519be00d8023088602642c34655af22115423584612321162e22384531f91161e202858b0caa1154223858708a61dc47e4465988be3f3a32ac58b0b0e1954203840508d611843b891908cab101c202858b0b0e3f0c22f87711f9d162e203840521f6442c2258f968a9b18bc1e59764896700fc4cf4485807e121430c899e890b12142c58667224a101c88b854d007e106c2598409081617ec31f85c9156e270427984f111b9162e01f84b3090a15342c546538c2a47822c5c58b08361dbcb058aae8a9b12142038ed11d4a3aac3ae87d0890b00fc20d84b30a46262c2908aa72cba28648ed8e350836186435b80230812102c32a85fb090a18fc82780e1138112ce0c8899e8837101c202841a807f101c20284b3007e106e20d86530a9a564475184450ce5194e2038ea5089211143ed8eb88a9b153420d84090816195433786530cb217ea337c4070f721f6c04d46558812102c32a865b0bf5153620d8407222e1c5422386732261106e3378407080a3a7c88390f71d3a11342c590fa807f12cc22184070046006c20287b30fb600fc87b90fd08ae3e4404c8405007e101c87b84b30f661f6c87e845308361734484884b2cfa115c7c890fb23d6480c0be90e502e6427497b823921a5106e390803f080a101c87b84b30f661f6c87e845321f6115c7c887d902f241bc20d817d21c9106e16986830d2a101416e87a3220500fe25987b30fb6153422584470892449c7cc817d21da00fc05895b102f2212c4299077121225842e6920305ba1c8201fc4b30a9a11243d987db2236111c893844b1f3205f48769139005a008c00d8029201200fc36b817902e641dc852810b083624242e6872115820b4cb8986e515a9106e36d8819129247ac36d92030d56106a36bc4bb0ece44ca2a6c4b3080e1ecc3ed910d08be442c75284052a8a1f6434184090d2a1b5c3c487a10a9a189cbe28aee8daf12cc20387b30fb6443422f8aef0b9a242442586db0f2656c456d8ac901621b5a3edc76f0ee244923dcc459088a442a3d9c4b30f661dbc38a47b3880e10143d990f7089e43f23d9c44508b6443238ac407080a441c22291168b0f161c20384050e291e4623196788e2b1c547e1844d1f891c5622c84471f95161e23085868dcb1f6434186950f461b5e20484050816186c2b384e9022e1c4c372967c8cf75ec439945c3839a073c40944b38f222bbc25985c30ce71b2c7548eab0b1644922e1caaf0cf6170c38a84b30332006c01480cd0dae1ee433987b28f73446432d91308daf1b5c3dc47bb81c255c23dcc01b033200a4557867b019a170c25987b3957a02dc29190048daf006c0cc8029155e19ec0668715096619cc36b80b715911b5e204840b1c4e408432a90288b872abc3d985c30dad1ece5778791896618448e6879115922abc2028909109647acad8956f01621c4c28f84e48f231c543c889090f27212c8f595b1097655ba3c8c4b30c2247323c2c0b728d11c56259840521f21c54259866f15de1844ad8884b1212473238ac0b7155e147c564466f8e2a19bc20286550cb63a7c74e92108e2b101487c467b8a3a19ea259c4b3155d) (q (ReplayFast.packedGroup 6 0x1844bdb46738bce17d437e45b79dde119477845a18a721e922b3cb9f1892143c60c45018ede3b42271c30f1a0d12ce48f94408817144c8e64409878a0e643029641033d101e29685b70abd034e3cd91e72c1100a6b008ac50fe1008e1a383ec8037008c204801b09c614042b387ad096600a43488aff078e034c577840708162b6c2ff916302821684904401b89c614042b387ad09661a4457f83c701a62bbc00d862b132a19248b18907122205048f288af187e267c27b87472b8a29fa2b3c0290046159a280c029004614042b3c5bb0e4114063d6850115fe034c577869114fe2b6c53585ff072a0d04ae1450f948a478c9d045018052101c0af859d0b7612cc011869101a62bbc5578adb14d617fc28783952fd513de1a893fa8053006c01489d289c72bfc0698aef0d2218aca59896d080b236c28985cc80532b9401180d315de2abc2d4869115fe0f1c069951715dd008e202801b004600a40778672880b147c202869101a62bbcba884b2880b034c577840508165deca7b89908967006c4e944858af6442a20dc3952959034e3e4841b155d006e00d80d315de17143f040d395fe12143e981930036187490886270d22138c1cc860501a62302242c4850965138e242899e81a71214069899e890b159c00d40d38b460664259869100362bfc1e383991242045c8e4401b80362bfa016c3dd02ae0d44a07401b803612144fc899f15de265434883c7005a1d8c48888af1c21006e00d848515de27e420380d3005a442a069c9f915ca1214577801b15b618ac27185ff0b4a149c8958eb11d5a13dc8ad401b890a27e42e5801b29de05e41dd862529e2101c2029739289e1fc43b39760803712144fc801b0d161a0c34a87c110121e848a291430a02034c1638351262d12163e484850dae106c55947d191c623323e4c5c90fc1159eadd86830d2a06ac4a485668f7318cc3e785270bfe1914483896311ce1fec3fb857d06ce3a0a3c8c3c52a2d1dd61cd92e68e8f0e643a347418d420c9a377c22725fd1a4600d8a9c869f0f541a74587a1c244fc148904c80370aec00d45778c5a2102197c32f25a510262d18720869f0d3ca0742ad917a433a01fd6b9121100b656d85a515c9006e01f95d700361a0c15e81ef0d16008c34a802d01ae4ee4a9388bb0f92140450090cd21c2086c10e90f302e23e7a016c03f2bae006c34182bd03de00b43458695055a1f0420485770a0243348708a01043e1dc489b457786a6055c19c44098d16008cb9088ba855b575c34580230d2a00a407895270f921404826403f80361a0c15e81ef005a00fc17589e914ca0ab4069877322850ab61ab9500807f267c1568aef005a141c01f82b51006311c5648a2b15fe29344e9862d1f5d00fe4d3862d0c0a00fca8c8a30875705f40b8859c81a72be4535878f15b500b601680d32f7e12ca069c0d307560ab4577802d0d06006c311920903e6144c54143ab880e101438180970931034e1d58aaf005a006c2028029019613941568aef0046006c28d874101a50eae0168aaf08121014b4483ad0c46161c1568aef07de05e428d80d3880e10143c8876112ed00b61568aef01a629d4069868b0d0600b4382802d049e10141d58577232e101c8d380d31fae112c37745778eca00b606986910d0600b4011801b00521dd439f82bd056a2adca6780cf01324e6c860879113de23bc2bb47758756034c2038405234e465c8de84490ddf2a9c50c801b0052033c81243ab89c61c4c37783ab10061dd21d5c6ef01a6008c00d83ab057a02643c846ef81a61a2c34182bd0e09034e377868b080e1a5420287d1075e200c0698495093242b40be817902e61f0c46140d38eca1c0c3e888030046536c3f5861d2e720ad494a802900460ad407887b90dde138c203835701a646048bc84f920b9034e00d868303de430401480d3080e2b245158a010172086c58f47d189661ee600d8029019e1bbc34182bd03de4304a688c3c8ddf0ab43778aee8eb73a9471e84f91d791b2e1e8874b01c651da1d5caa714321c7455942ad855a20143e842ad89c61f8436586570c2a185c348868b0d060af43ad86cb055a185c1d583fb07b21ee2156c6cb0c2e008c01483f10fb60ab495e87b88fb70af427187e10d96195c30a86170d221a2c341875b8e7e1dd42e487048d971b2c31e87d129ba1a2c34a87c10a024512365c6650d961f823a0c2bd013119ce33984e3080e442481f84f5222119ce271867309e613c48244673a082138c27c911e8ca713e4723450194fe2bfc3db8ae489c7138c57785010a421d5c3294577a032087c81145018a02138c57787e10b922b2428b8aae8a03138c57786730fc1138e3a084e315fe262c28089912f421d042718aff13161d6c2808991151a261c316823b0c960d7c582450189c614043ed8acc8a03138c3ad874115fe262c31697a10476192c4de8a8d0fe6241c2bb969924a6035c28049bdaf4208ec1e989bc8fb72adc4c584e30e821f6a541cc3d218129d628c851b154d262e27186ee92ef466c8d5844b1fb11fce1e383cd14e915de3e78741120e24244b192530ffa1fdc1b383c7151a2a4c251857709f516862f085a08fb72b2454e8aff0c025e822b3c405081604cc2b3475b8d221a2c15a875289c7102420284e30ebe1d5cb4444e389c61fcc3ad8c4689c7144c3a08409080a) (ReplayFast.packedGroup 6 0x1f543e9924b24f6003c0f1853905a61ea435c8f2f04021dcc79445a18d461f4c6fc8e0b27de4b84169891f24961684007443b88763a922b3c91f2aae426c79a443b84524fac2cf86a30d9a4fbc97082d3123e24749259279001e457c29c85672da210ea2b3c16b1ce110ee3ea87d31cd6384c3d4843b0d72399a18ad26904790b7611e82d705ba02ac16b823d062a000c2b38edd045249a433b46918d921a5233bc6f11e561b34c1386770d221a5693d891f30511a4679586f1304e000c76e85f70bde179c2fa81e12da2389a2b3c315000611ac229846524d23b6c6fc8f290452554c797875f1e621b24c14891f24f60784b688e22862b49a4c0e42dda4d2604a11ec2d70de202ac7688003071a0dec1c48e850ace094c348823d062a1a5416e86d91be23804705845f1bee1afc9d3876712660bec6f38e071bc60a2c36b46d980060e342fb837b0bde179c1c485f508d6118c76e8f531e321afc9d3876712660bec7318f4f0516389c36bc2d904e2303234acf0508d637d218acdf308d63bc216ec00307120dec3c482fd0de2094c742838305ba37c470082db08a60c546fc9367066637a41868c2085bb000c1c4837b0f120bf4742846b08ae3b747958037096a504c16e886126ce47ec0518e7e8d230b5c37880ab0006159c12986739d0a31122b3c5e70bee3b443b987690d2a0ae436c80ab05ae1b5c34886f709ce1bf433985668dfb01342b346f786f6179c02383ef25b51a460b586908db33b4405582d70dae1d7474280031d223a5c75e8e3d0d460bc236bc77330311a56768877305ae606476880ab05ae1dcc3b485ef0bce19847428c431d0a17dc2f38eab0d225d1c0b5868b09c1159e0018eb31d223a5c72a8e9f0ace4e7a348ce711d2e3a6449c8eba8d170134b32467986825b22329d4630b3110ce2f785f50866607a2eac7a525ae15822dbc2ab0131159e114821f1dd114063b78eb8896b3c1416d8f5289673a6416d8ec2882f3ccc16d8f008633000c7868ee504363be216ec38907060cd47828ef105ba3d5218ace0d000637c46fa8383071237cc19a82dd8436552213dc0031d2107ee00181fb1daa3b9416e8e5683f74a7c16d82df1cb507e60018ee705b239b20b3d3a70d7e0bec3d141618b2e365a055ced10ee602aa086c29f2af102ae768800305ae02ac351869d03f502ae055810d04f60b5c0b381611d2e0184183800303f2510448e892524f220ac18a82571dcd0c56030800308661f142b586d91db6095e01b808c83f30b5c086827b0156059c74b84b3062a07e416b810d1d2e1b3c0e5927b04ae245218aced1021a09ec16b80ab02ce058474b83190d9e0cfc3e98ab515620fe437d8a87123a0e6c1f391fb114a4d6c12cc963148907e6086827b05ae02ac0b381f902c1095e768810d0eba09ec16b80ab02ce058474b831506320cfc3e587d304b2369462483f91ade0e6c1f388a5114e47ac12b82b91941095e12b87170baa226212cc6cf00061f2c37d891d23f64d6c3a282591e863b846f0803703c621ac07d839d12dd07e63d88da282cf000c112822b1da5058605582d704f63b44086875d0006059c7708ef70d9e01840b0416781560b5c13d8ed100061b240fc806126ee059c8fd891d2ad607ee3b48ede83f3043474b41678d9205869bb91fb123a4dba055c01b01560b5c13d8ed1021a1d7419f80030f9637f46f98e091be237741fc81cb0d9e1a8c10f936f09e2247c48e8df9249649ec8fd893105e2379403e84170162029425a800d000201ac0f1886b1bd20e749b38e0d03f207ec1478501051a4b2c0b38769087e381c346941502c2014c6fb45018f96353469c87f50e8a0f9c48a88a50ef622620fcc39d001a072c0fc83190586140471b874c8a031c34383943c896b000c6f8821f0d9e4dbc48f927b082e01f435193732b29105e0018df11bc607843b48e0681570b5c13d8ed1021a1d74001838d0bde0e0c05582a904963a5c74891ef043e159a178c29100ce5652055c00306f617bc1c1807102e20fe41258e7103823a5c748806b01561a8c10f828d2b290b5e2808eb884f7140475c810d04f63bbc2db846902fa37ca13dced107f21d7400185ef07061b3c13d90c11e861a8c10f95a905e21da437b8f41123e247493d91fb03c238940be86791bfa23fc9ad8e47051a01f4a7392ca84f73b4428083f90f8e0bc416b827b02fa1a2a16bced107f21f1c178846905ae05f470642f18bde179c33042d79da20fe43e9876908b611a419f80030bee179c16b878905e2138478e8df71dae092c10f8c3918ca318c62783c7096a24f2178c7d50fa61afc74442d79da20fe43b4875d067e0bc40be8e0b0ef21b3c0e580030f961f4c7048df11bba381c10f87073052247c48e927b122a47ec003800d15fa2a6c57b886b03c607f43fa839b07ce0b5cb8d88a685e3000c351869f1dc908f620b846908d63cea086ced10eba140475c850124d208dc11e8003021a43047948f4305e208ac6fe86910ca50bc6624874b09f2306414f8e46821b14049348237047a0bc434a86d724b20432379c0031dc208ac70446d789e221bc7044695800617dc2f785e70bea37e476c8f31045631243a584f518320a7c72242f18d2204341788f308d2301d49cc891a847b08f493498150de508f6934868b009a08f2345c6791e7e38142288f2c8d07)))) (q (q (ReplayFast.packedGroup 6 0x2ae421681e521850ef601081d10a3e4ec41de89810e6e18840ed84e7218223ac9af47f383a607447c68f8b0eca3e6a3f5c7d713561f843e343f587ea488a3f0c35106a6282450883c5072a1f6e63683e48faf0f74a96868d03a61a5c0eb87cb82ae1f0419e47c983a6075c19f95b30432006401081d103a6589404c80b1004e1f2410c8019004207440e996250132009c10d822921b6124486b80f901de40e23e4d0b90446431424890c101de4d7a3e3c2190162074c00c802103a2009c2a990d10132124407797688f63277c05a89788f33266c05a8a268f2b1e7c9fa478d820a5454325477b8b163f0a3b3c01d002603323b1d56d036d1d6e3e6860910711d3e25f85dd0a891d361e1973a8e6b0f7c971472d916e56aa395c6310a2210c42814721abf6144cb21471b8c021464bf5401b87be006a38bc6b324a11c3e3dd870da4be102a220c18d08811bde1d6861928a21bdc1f746fd8c52159a263c4c70c9113b63e784ed09e220e44b387f68def5fa402795028de70e6ca5083ea8dcf18b4371c5ff103a52ba36cd3830a8d1b5e1cc890f0e8d1b5608b884b2cf90a6607082988d5717e4083401b8c7e4b8c00d81c08d330f1cadb430ba64e0c2ca264695812a024401746778d42018411294431f0d013e052804f003519ce18093e32d9d17d6b0a950a8b63185c31f83bb07de5144a9a92e30382029400d45ad80fa49ba2d0d123209a03ec7cf459f89ca4b7486045678bfe1922008d67d002256c2271c5270c5215fa266c0e109461434ad044b58c7a4e5a259c08d259e5482257c6ab07fa49dc0f1878d0e31124e37382a1064a084221dc0532c0210b435f87f0882f1c3c05484aa8037006c8f84389803622821c2c01b2c550e0e00d975684b7006c12d437b80365c72075c01b01d5099600d82648663006c1c243158036527a179c01b0e590b7600d874e826f006c09b42d780361c6a164c01b0e550ade00d92b684b3006c3ca423d8036203a104c01b0d3100be00d802e840b1b3c030822703f700dc046812d8d464c82084c20902124a0425484c9099e16149f381fb025a4a1c11e92810992133c12c41fb8212161494085f327ce4d9417992008213006c94084a70952132426684cf0be6161429c93e705a6016436181d1040a07ec017962f02120b249f9936524561e64801910f01364434838869900761b1c2d880da83f701d403981fb00ee435484f910f013624e48864205a5021324267805926c64424801809900e20812104d28109521324267858527ce0adc0b982c904124a1a15bc585250212a426484cf27ce08f4c0b82c9250e096603e95f6847b442480180fd1f25082603b80712212400c102c0f9207d07ee03b90e7048e124a0fcc69f2c0a4de2055c231241d01be12184ae800301bc0fc800105ae02ac768800306f60e0c1c487731d2e3a4474c82051d5611a422d8def1d3e4a649c882fd09660cd42718eca80df07e400082d70de202ac7688003041207ec129806f057a1f1a037ce85000619747558e971d223a6471e86a300ce253476593911d4a13c403786e31d79082605582d703f23a1437880032702021406b80ab05ae07e4742800100060dec2f387d3071205e417d82091d2e3a4474c83ef1caa1b3c92a82d924f6346c68e8b4f1a16247c30893792efd0826001838906f60bec2f387d31d223a641f78e5505b2346c6118b4f056e3ec463a41fb81560b5c33981f983f602ac0008383071207e416b926900063a94748959f1bdd07e603a823902e607e2102cea5089e3aaa0fdd26905420a7c3ad41678c121cd2007c04d084d000600780ab00061f541bd87d30712059c16e8da3000208f416b80ab00061f541bd85ef07060e242fa82fd1a3207ec934909b0b2e365c1048337040908266d182190de2000c2fb85ef0bce17d403f816b257e1bcc3a58ce5055e0a7cbf68f7f09f23b62102cd4b0f6e0d0c78941f9a1920cdc1074001847a49a40004161806e017c0464001847a0c5400085f50bee000c2f785e71db207e416e82050f5a0582102c23d000217d400185ef0faa426c77341f9800615ac2b885731dce0cc47394001803602ac16b823d001e0b740e980030fae1f541bd85ef071217d435184170d7e4e9c34c82fb0d8e1bac37d8597123e49ec0008c231a3a345c0f182090082340c3db8e6c8003006c16b86a3015608f416e87d50fae074c00784170d7e1a6436386fb124623cc48e9279123e49ec3e9800307120dec9d382fb0f5214e42fa85ef0dd6165c3c4831503f210ec36a8571000231046cd8d990b5a21ac10286032f76338412c895488773c0416c8e5e83f307e4789441781560b5c351831505ba10ec20b81fb0d9a4b8448e892524f220ac8af8e9905b65544743816b1c1510ee001838906f602ac17e82dd1a310c5600782dd047a0b5c055800306f60e2476e8f050d4608a418a8f2b25c2247c93d92551cc64e9c17e8f53096a504c611803704723802007c2dd047a0b5c0558ed108763c6493480031dba011478282290d461f543e98f2b27de4b8416984b5123e492c00785390f521ae47a782010ee63cea21dc2dd047a0b5c0558ed1062a09ec351843b1dfe3c5411486cd25c2247c48e892524f649e4415925522be554472e8e7902d637da21dce990d461f542f785f50452167c21d85a12b463ccc2b380450d46) (ReplayFast.packedGroup 6 0x74c0e890cf21c6087c3b891388fc3212c8f58819241a42ea39dc73b09cd1f5e346802125111f2e16192288f8f3e8c4f141a3831a18e40d1473f92f602e44c6464d8032009c06595ad2dcd17a6b6b95fa8a03185cae585210e6e52a219dc343068e29ca0d1c4a3283903fe40995688167074c0eb81d10a02068c3c480ff01660ccc19d816b06010cee19d8a6681670cec07f808503461e2428080b303a20f741ed97a714de26c41c48a352d5258222acc1910fa60eec911433b8a02074c01081d7004e56cc077850103ae074c0d195b303a20cec07089ce8833038c07089ae867740ec16d903681ff03fc28081d103a6094c38181d103a6094c3b882b315561a4c34686850d2e009c2b68a490a22038c82041a38a0203fc059830703460cec1ee83db0831033e00c802701964ef4067441986d60dcc1c184190ab2157434281d300321a5c0e880270c9a094c2f487710f4657dcadd80ca8c9b074c00c8027035619322acc36b06e60e0c20c868503a6006434b80270f421e9c2ac842b0bd204c4326c16b01963fe47fe8fff200e400403593cf049e40222f4c1d30032074401382530ee21d943b795f72972032a2acc1d303a2025c381825288331a1400c8697004e15643d3841901964f5c067441983a607440bc82530ee257da1c1c36b0d0a006434b81d703a2009c17d87a329de032c7fd8fff1fce3fcc16c83888677068c28080ff043202cc34281d30032075434b81d703a2009c183833506660e0c0658e1b1ff63ff470b8fff26ea14e419d85590aaa3fcc8008ff50d5e5004430886923f649fc99384192006110c9b3433b8166006401381a30706032c70b81d50d2e1a1470d830701fe14040eb81d3066a0ccc9ba8fff1ffa07447fd8219200e17a47f982d902be19340c4833b10da400a2f4c5390aba40040b580450d5e3ddc23092a92659138616c889524a90e0e0e9850103ae0cd4342869707061f4c4ff438383221a1400c81d50042075c013838307220eec96c41a38032009c059900f0196033c270802700321404059900f01963b0c39f85e903460f6c1b5904b0f8e5d6c4dc47c795ea2bec4e780d314910e264d880df1469068e013801900420e2476181d1219643c476081d503ae068a2f4c027003200841c48ec303a2432c8788ec103aa075c1ee81a38722068c83d82d914cd14061aa80fe89c30eecb5344c7898e0fb207fc0b301fe138419f87d70fc226aa270c9df03a600640ea802103a2009c1de80cb019e188c2808e990aa643442f4873f0ee24f643b282bf09c20f6c3ac88eb0551140600c80270196033c31189df0a0228449eb834714111cfe0c887c681ff03fc4fe45018322074c0eb81d107aa0eb41fd93bb0666488c0b58e911d2e00046f78443040a140207fc0ff0166074c00c81d703a2009c1de80cb019e0644311873f07aa0eb49dd8333244605acb128e988e7f006401380cf03a600840eb81d1057e4b4c39f90bb2c4a0264ad9815f0a3e03bc050473f8032009c06580cf0c46076c9048a66877b074c0e88ffb1ffa086c7ff40ff8166074c00c81d101fe3fec7fe89fd043e08748048f7727b61dc43ac9003200a13c480640ff93fa006401380cb01fe0ecc1dd81a3019e1a14010869703a20ef4835873f1f1602640be90c30f46432cafc853f15ad1cfe0e881d321720894862876f219d0ef600c8027019603fc1d981db14cd03fe00c802701960d4c067862303221a3434281d30d2e075c0e883ef01fe0afc1ed82651d223a5c10e81771bdd03fe1a98191077a02cc346868503a6075434b81d703a2279c4f083db04ca1f4c7488e97140a280cb518ed1000222ac3b4875d0ede110c4198ebb05523ae435480d703ce03fa1dec35326ad02ce1de89fd0e7e1fd40d8836b144e02d405c80b30162210481d80f701be3e3c51d87cb12fd210639f87f5144e06c41b580b103a2092cafb876b101e037c524481d8d261a343a9836b0fd6268cb3f897e8feb1cfc51380b5017202cc0588021004e1fd4078881d0326580c97185e10bde189c91183930f3202c491a923f10822a848fc8a389083008401380f110822c045288af30786144c3018e6e9083074c0eb83c707ca22944b187fb0f5a0cd4404904f049603dc7d0481d935e47e44ec47f586e60f744b995af13851cfe1de8a27017220743fa82b3144e02e405983bd01621ec439f89e7140a280c1d983c713c624ec9a889f6903b02c491a82b30f61203e81b8271208d1fd615887b1075a1cfa3f9d15107d902ce0598a268fd703844b9473f81621ec4ad789f281671e6419f83bd016248d439f8af501624d44a68833f03a6075cad980b3017200840e88027060e48f43f587cb1f1603dc07790368fd7296c3c78ab88f97074c0eb8623276206b40b587c986e60cca39fc0b129a21a1434b923526a21ea434981d303ae0744865827122761cfc31193b10ed606b4890837301fa0ccc0b58f9c877b1f241de47c787aa0eb491143bd8d1a074c34b81d7077a54b41ee87ca8bd3074c0eb95b2877b1fac3e380b50172086405881d303a20d441a982bf07b60ef43f980fd0bd21dc43b597ef226609c486245e983a6074461590d6877b086400c81d50042075c0e8809902ee05f43fa851f27620ef44c081db0bd23a441c845e9a45a17a23fac68500321a5c0e8898d14b64d4491a81db0f52)) (q (ReplayFast.packedGroup 6 0x447c860911d0d4e49dc4f08a050e8a5e62033c025246a02c42ac83bf00ce477419a8a332d6a22ac4198930866b00942ac91dd077e289cb5a88a512c629145244321804a15641ef89ce8553212c151c90908150a2e28983c1023318ac73740f987320f143178e0f07d603e4b1b411380ce2baa012c0cd00ce1f4c00c81d503ae009c01282af01960a2c15181131c2e0acc08c83b507220efc1ef82a90a32270c4c6840915110aa60e88ffb03a63ff480282a90ee25b92151c025055e1e6400c8027004a0abc06587370c42019c066828b0fa607540eb8e17056604641da924d07221dcc1df82a307be1b542f890051fce18b43f5411983a2006401380cb1ff63864059811906ba0ef208cc9e712f2277c4f289e32fc60e6430283c105860464190428b8032009c06581d11332027c5308a23016a3fec15981db13f5009606680670fa6074c00c81d503ae009c0128193051602c4065864d066a0ee41c8876f0ee60f741b58a43013e29e44fd882306ba59621b5cafb03a607444b889e10a26588a145c0cd00ce0a2c059836b06e218ac0718a3912fe28dc1e087e68ea718148eb437181c6290a1b5c28b0042009c1b5811301e23f9a1b5c28b0d261a3401081d1004e1cdc0789047206e3f9c1388753146659fc50340258fb207441b5802504320cd41458371022612b439b8419206e411c40781e12c0e19b21b8c025066a0dac20c8fe6866b0064013935c804b03340338335016219343b78773004a279c4d483c5103900961b581d303a25884b11851300490cd606682bf051707540e883b90e720a2a066c0670fa600640ea81d7004e0ebc44a97bf056a0dac1b882bb019a044c15e8e171fce0e4419a83f1077a27ec4f0894f13510a460e981d11ff63ff47f39009201a0a4410f89e086e3200cbdf83af0c4a0dc4b0c4949816e25224b8ca4512d621b6419886c929f14644a4493195e62944436c5132d1d20764fd872113511fa6071894e8fcf18141cc873f8a2639ba36ac9852a3a28422f8ca332a3a268a1c4c983016a28321c1c3bb0c4a27d21c0c39f2b550cee19d8a55068a294a154c9fb13ce277c4f98a05072e1804bd44067804e185c03383bb290e20043f795d082271b5439f40ef8a6e5172076c5bf2cc1019e0768801290e21b430b86850032008401581d1004e044c1c180670fd21cdc3b586650cce53a431f85c90b8a03bc214813f2bee0e043ab876502fa028440e89312ed21b5416c83891fcd019e43680ed02260e0c40094870c2e1f4c34280190d2e1e9c2e2950d0cc6199c28085f10a4610a491187e70042009c07781d303aa07443af87710552207415f86d504323ff4805900d1ff63f9c8009009200e0a4403386a908be56521c1c8010c2e1f4c00c81d50042009c1da8385249a17c43b586648227521c05988010c2e1f4c3498021004e0dcc92687ed0fde12ac08983df01de1dac33286670703006401086510b9257dc159809882270e04010802701e20f849d495250c7e543408940ed9002521c43686170fa6008401383af2f7e533415a8005112a1dac07686650cce17c491183f1103a57dc36a8179070525361f8903a912b064c3e9889490db0064013948701951fae3f5839907d622948f2896310da13d43fe49499186037c90b493183a60744836907920d641dc7f990732af641ba490c3990c1e06723ebc3a70c0647243d0c2df0f391e0e0e981d503ae3a548718e970f0512d61fc90e284d70e9c1f588a7109656c445688db23d6180c3ce87892392045c51086291c525f641248e6f0b46287450a8cad0aca107450d42498b5238a204ec09d13361a3434b85bf04d61f5c1a882490c2614b409c85610f86184c2df894d0969092656b86850d2e1e8404e826b13361f5c1a88921067e0e6430583e9114e212c0ce811705f609248eb8a2c84931a1434b87a11336027413587d70732182c19f835112420fa4453884b033a045c17d97b70b7e07444a382490a7e289c13890c292430efca9189308faf1a1434b87a30fae252457a47d78b7e18f4309840723da05b4a4887d700d909ae135809d1242266a4a4cad72e26299a490caf512420efc1e283c72a462762490c6110d0a1a5c3d1839907d61e7445388bd10962482135caf5133607441358afa838f18441cc83eb038e1e723e0c76b05151b5605a80b714350cd651d80df13850bee0eb81d126b109ae308977f2d46071e3c488a70daa0c0208cc18b114a229c44c884b04d65ee204ec99b0d1a1a5c3e0897b15f60f1c570863305f618cc57a861112e20f1c1cc81c72906273ca9d87630492251c36b97b7114a05040a286a523ca258c4a481b92b9e5354533809d0f6a1ebc383811885f72bd40e981d7067e0ce419a814106e60f7417d89cf14ce5bcc0db42fb83ae074417d497b95f62bd45708a7b0f6e53b24bbc5232575257630a92ba929b1f5ca74494983a6075c0e883512cee0dcc17dc2fb027257024a3d69d07d124e60a0857e92630f141e089b4924359f408b91ec923718b43fe48ff8c061e72477c625128d23ae3a580e72995230e31790dc9183147cafe48bd95ea22864508a66916f116c91848a18f1e2b5a44ac3d911291f1e0e981d12a961f1a44ac3af244521be4ae896110fe22bcb6e836507cd21b6afd89d890d31854a454841afde3e3486d821d218904760a0811c8feb) (q (ReplayFast.packedGroup 6 0x4f84808803b088616142a8817d1f3e115c88a81090b0616b4090c0f7209900ee01a8079226e00ec112806880770164361824127c24044a119141006a01e489b907d007601a60be8f9e80771a7c030803b26021bea01ac079226e41f4763912f00d23e7c2358035222a048487982a7096e433402c942301564504870869f044a4df225bc079226e00d488a812121e60a9c89780691f3e11ac83e86a3045612dc9be90e0896f01a401a9115024243cc9bf8180854f1b3c36490e1227e020c122c237257d048601a911500f244dc89780691f3e11ac83e822d02424334102894309c243843648307227e0a8492b412180f244dc89780691f3e08b401a911508d641f476380ab21c24bd42754035a0fa44bc0348f9f00f244dc2358035048a43ca01ac079226e1b3483e912f00d23e7c23580351d8e567c86680592846450434f853f12a622fc11290a921c201fc36a4069a25e01a486682a7222a01e489b86cd02421a8c83e830b21e64c4403c91370d9a0d368af817121510c2e1148942854f44bc03490cd024201e489b907d054e086411c824b21c24f7487942a7a25e01a48668079226e048423a8c45043e091e93490e08243013403c913720fa110c2298465222a448c03b955306c644f404c913f0432092c879869124a901a68978079226e01a42298465222a01bc8914069a25e01a488a806f08ea1aa2034d5a5227a1b0c12193e1202212dc02681f105a607bc1348079226e1a7483e86cd00d2448c15390f3048e450429f852b02410a9e366869d1d8a3b2437a891f123a248c49491fb112e1c8c336934909e61c2489f904d054e43841119327069a0c241cd830a8d53569489186c304864f8494088690a263672034c079226e1b34361824327c24044026907d090e576cbfe8099209a438403981cb00d242a225bc4ad096e4a04243912289f311bc18244dd8aaa1612267d2692229122607d904c80f301e482680fd1f3e4d8c3ac911508f313e489f41e7810a168207ec079209a021407b9011283e168203cc1e700e201ec7cf90e100f203f4866426f8ede45120f3c26f219a079c7cf80fdafc2404407e847884df09bc9a190e084df09bc23cc771224501e60f38f9f043a00dc35a801300f201f48549115254a44bc2449325263e10ac83e91410a72042c41f426f831e44dc0f38f9f043a09bc12690f308f2110c2288467222a44bc8e59447264a16242b5913f20fa1b4c8544479831e44dc0f38f9f04de0934879821d006e01840468829104e49eca09914108f241f49d38473222a4d0405284ce88f3063c89b826f049a43cc0f38f9f006e018410e808d105249ec16c81e30d521d9489e426f831e44dc137847308f24452267c4f1202244fca9f8755227911e60c7913709e21d6489f426f831e44dc0f38f9f043a09bc01b80610d6a3b1c76589eb01fa404402980a509ba10ac214802f099e14c42fd8479239644549a08827011911f6a25914084df1ad42288467222a11f489741e780e2093c9ec418f92e24044029818f1f3e01c40f3844308ca0264897824b253205cc0bc899921e5079e0388053043e1b3c35186f9123e247493d91fb280a445423a8099049643cc92a93ff1301063e4b89011014a063c89e821f0d46035c7628ec9006e11a4ab581e7123e2474146927b23f621ac0f1826f04da25bc278911500fa4b324b8c97101fa3e7a4b8c971222a267e278913f0eba45124ccd14121524bdc83e4971809a01c410f86cf0d46558c23a913f013225c4125913d21e652944cc912f08ca250c7d38980933311d42dd85ac932b08b47cf4987a75644fc8798987132311fc247898da22a13c4891498784524334ad2913d08864eac89f82390972121cbef93e32b36448c8088269123e12dc4948930897344bc221910509724454366856f21c24eac89f898721e608a486695a5227a566c48f891d249649e4458915f1301262e0b590a8930f1b340b88177215222fc29e907c8adf1b3410f8223219a43cc1238171228242a429d88be8973110c23d91230ade4384367821f0446433487995a5048e44f425c91408adf4eac376913f0ade261627a904c907b1b34bfb883d123a41f493c898382d6457c8544981a15205ac83e47278bda17ac86f87272d8925fe009926e89831c74260497b87765e8a4bcc3530f8925c625b86a903c2581cbf9494f8732204240ec22d285901ae035881c8fd3144c3f448c18c362302271c5a509c5140640085008f2b16ec3ca40ab800602aa2c5c4550b1521c6116887092631a749a4433b86765f8a44ac4593009208e36498288b6318bc7d745598ab216c2203c613080d0e3e1da838e89a31acc96c437f8c76414a198c37f0661105e268841686c711ec9ca429386c60a4a191c3c90645207611195928af318cc2bc47eb8c6259a23a2c3a52bb91b56001940c871b000c8a54331871a0cc2353c2cf0f0d19363008c4f0bfe315c1b597bf0c9a04cc47780b118720f14390464d8c0a2c922f8c13301910dc661c8e1f18290dae3018c62866b31443244321859a054496941e9816e07a2089c09d153103361e297152bcd00960668a99004a044a033c34105860b8a012c0250ab20efc91a80b10e420c842898066850f486c8704067804a0eec31287d903a600640e8802700ce586413482870e721fc4960876f0eba1dcc15c90f92c46) (ReplayFast.packedGroup 6 0x122c897806b2152457c46289251232036c10c9589227901ae0198f9f02d600d2034c0331f3e4d8c23a803b226d00ce01980fd226d00ce01990e100d24454035959f219901ae035803b0186120c897803321c201a488a86cd088602aca15807f0a7222fc85440c38186448a035c03321c2021403580ab00f61682061c03321c203ec826807b015501ae01d844309ae1354808913d00d64334115953e80d700ec241841f0066438404280350156030c03f8186806700ec22180350d9e00cc086882724f201ac241846f225e44548af816d215101ae01d810f083e00cc01a818f00d64332087c10d10562494112803b088600d445c8e752281043603082250076110c086825721990436019810d006901ae120894a8067089401d8443006a43cc10290cd03a2043c019901105064b74a9791410d3e01ac854804f03ce135ca1595bb01a1043e367803b088600d4413882b23f6249405193792152450408788b92a5e477449340338066110caa64069810601a2061c233129502ae01a80571d8e02ac116822b21e61b5486640ab80d2445401a959f219a1b0c11893e12b16404489e80331d0101a60e9803b088600d4763846f224601a489f86c901564334115936f124a20ac07d904d053e502411b90f309be002c854804f202101a60348219257d01a6034824521e501a601d81d3088600d476380ab0542433492b86a3006e0c1c91e91410eae44f4a9f866b2022247c492927b1056078c26f82d32152043ca1b403b806a015c9d391410d3e01a4090812d00763e7c06190cd006e504c93d891f0296529489e8823227e0584970911501064e4a0b0c46b08ae11a489791150d36448a0a5c0c3219a048401a93a7228201a401d8f9f006e504c93d891f10ce250416d85390aae07e4235912e818700ec7cf812d03a600d49d3914100d21a7c02b8585250214e42ab9269225e445423586cd117e254c8548033025204e403f9011005e030c96e403b825a00d402b814b219a1b0c2c282350075052e0a5912f025a04840348035274e45040b08035274e4504a09803d2da240420b0d27b123e2464267414b82f200d2096c035025a155c2c290cd21c2048403493a72282052c7cf8037282605bc43090a923f6028a0a5c03502f204b68708035024201a4897812d08d6114c2328f9f222a448caa98363227a44fc411891d23f6028c4c5412d82421bc401a93a721c21b3c8a080690d3e4de40358925215220ac096816b1f3d04b619f8035188a0214129800b0b0a404409c828325b9048601a90f302424334086c241021904868798121025a08dc870412d825a43ca090c1211f3e04b4870814b08ae133a0a5c069188904b60908f9f006e01a401a93a722821a7c030817b225e11ac9809440824305dc01a4069806a086403490f3021a433411581771f3d0436361894a80d3086401a8057045243343618585007704e40f8403580f244dc01a803b21e604b40348219045a08a41118f9f219a438402692990d8616140f781f100ea0a042db97c12bfd01a60349115025a04348548121007643cc03c913720fa052c8a0881d25ee3e7c870804d1125052e0968069222a00ec879803500f244dc83e92990aaa3e7c2c284571cf65604866412d80d2445401a8483133e448a086c10d024300d403c91370d461a7c86684dd2281043601d90f300f244dc83e8069222a00d440e81731f3d01a601d90f3006a01e489b907d1d8e11c403490cd01561614870855522824bdc084d817215101a601a803b21e601e489b907d008208a40348f9f253245040b990a925ee438491e86ed04725f72034c069007643cc03c9137021a43840848204821b00d4238926880d300ec879803500f244dc83e8ec70d9a1b3c364911521c244fc23880ab284a47549d582a1219a42a42b58f9f24ae495402f810b060e052a01dc079226e00ec02cc6cd054e445201dc0351d8e00ec870823702fa3e7c03490cd00b21b0c36a93e100f604848084069806a00ec870823702fa3e7c03c9137045601a4808810d257e44fc0b0812d08e2120c4c6416180f244dc01a817d1f3e08ac83e81fd08d22114891927b09ae512caae9140825b00ec8708237006a05f47cf810d257e44fc03c9137045601a4808933d227a1c1c351907d008207244f6936f123e49ec48a944b03c61ddc8a082d30d7e55fa086c079226e08ac83e803500f6020c03f904d222a42a422b80fb02c2448c414848324f64c7c23e40698076438411b803500d2450494c8f9f03c204b40b080f721524134a72810c83c301e489b907d03fa11a4422912324f60782034c03b21c200d403c913720fa512c430884303ea01a40fec443046e115c88a937f252e47549a290a883eb41f4a25927b123e01e49b79136807700ec8668079226e087c0fa81fd1f3e00d4096816102ea42a2096c079025a44da0c7d123031e12220fec17d006907d601d90cd006a01a4084c44300f244dc10f81f5006a018422b8469222a448c08480150026014caa3901103c221848fd81fd051a03c42c341e1806a41f4a2581e12282557c89e4109806a3b1c7659559227a04241348271202224cc26b867d285e5b6c11f85510b0610fa084d559227a01e489b821f20fa01040fa886b10c221948fd892b03fa1d7c89f8587126213e4256867d085100ee01a8079226e3b1c76586c30482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc0108a3514a60f0c12a879b06124a32010c01903aa00840eb81d1004e0ecc1c282fd077e4b1207ec21921ea092c1268fa12a7244e206dc2b3016603340e8802b00d6433c30180db06820b6cbb18a3681b700ac035860307da033e45688db081500ae0158aea819b00ac012880881874794461402b804a00ac57a409d8c324aec3b98714805700ac01294f3022500ae01286850d2e1e8c54c809d0056228429c85c5018500ae0128a99013a1864055839b00561a1434b87a30d261a3453389cf15c2033453d80b3055e417c52480df2095030e30c80cf0186198a067c6190ee61984061cad70bd64bb2055c63d29d216fc046c7730cc500ae54c80250056027203cc613011900aea41863f03261a1434b80250f461a4c34681d3003200ac0e880270c32023403c85c90b7e000421585370bf602ac332876f01860fbc1b981c30382539c2b6817305663e8c19d89eb117a45dc8c3845b2305030e0e981d102de05ec0bc81c12a963e8c1df833b13ce27dc49d87c681570064010802b004e1484a7c40798c7e01e423b408d8c7e54342e280798ee61982037ce1b07ea0ef2035c02515e901a606f8fe680bf38e471e922280bb0ecc09880cf29a101660ed90ca80774a5c93340398c421fc2019c5bd25e1002e019910504de44dc00584430892116c231911522463e7c01c926900de0a1a01cc26f226e00cc882800b08c63e7c22d91230892445401c806f219900e601c90f30016110c019910504de44dc224911500d6118c7cf845f225e49a4870817920fa495443091fb27fe042201cc26f226e00cc882800b08c63e7c22f80c2801700ec7cf800b222a018c02f8033220a00e4046826f226e002c88a86cd0066441402f9560801700cc882803b1f3e017c137913700161b1c36786c921c244fc150808324ae496ca9682a5209a017497a8f86801700cc882805f04de44dc35092a700be00ec7cf8059209a01f403480790016404203cc03b1f3e09bc89b9259259a205c87040698066441402f826f2ac244da02cc26f226e017c01991050d424c8401d8f9f00be09bc89b8033220a01747c340438cde070201dc05f0066441413791370d4201a489e8059224612c401d86f9116e4cfc48f8043008a4044925907d219a0a0c20a952f228214ec0bc912e807709bc89b86cf0d9200ec870406980d21d5c89f406980664414ad290cd00be09bc89b86c900b2448c99f9011276a261202cc05f00b209bc89b8033220a123c23d912f107a445202fc05f227a01e40348f9e80f302ac870821904de44dc7638ecb045a08ac8798079219901a602f913d00b201a489f826f226e00cc4c884b8815709bc055913680d309bc89b806921c202ae112821f1f3e56948664069843209bc89b8ec71d9601a403c93ab219a08ac7cf405f80b200cc137913700be438411282231f3e02ac879405f80b200cc137913700d2017c866822b1f3e02ae0be84b880bf016403482190066441413791370d423b1c02f92bf227e1b2436a805120220c5c18d406984de44dc87989871329017e10c826f226e3b1c765801d002601ec03a8083209a3e7c88a822d21e6502c02f827d092611e202fd40b03d607bc173867d0cfe49cc108826706490166019910504de44dc3508ec71d9601a47cf803900be08641168225045643cc87090cd00b201e489e86f5123e492cac7831b095a404402882832db61b5203cc6bd050a533c0f6801500260bb4173821524e61a1c1338325041d017e05580db222a01e40348f9f124a20ac019910504de44dc02f8f8681b700cc88280691f3e09bcad1913680f301a47cf826f226e00cc88280db00f2568c88a40db84de4bd489b407980f2448c8798033220a01a47cf803904de44dc35080fb10e241348549447227e1b2437d8327123e404492580db225e4fa4aa6907d21c2074c02740db80d23e7c1379137006644142c491d50cee438203cc033220a02ac48f924b00f2404418d876b227902ae019910504de44dc35092e10df601ac88a407980d23e7c019910504de44dc6228039123e492cac784ad0ed61dcc15c913d193e034438e94b91b4101ae13791370d9e091a02fc06100be43849bf90a880b309bc02c913680d301e4035911500d244bc1379137006620f4882406984de44dc03490e100d64454bfe90cd0d9a05e483e817d061643ca03cc26f226e01e4866822921e602ac061c17d225d02ae137913700f2433411490f302ee41f403591150d9a00cc88288b1116649e41a6407980d25ff4870406b848e01a603490cd04de44dc035822321e6086401991052ece05f488a856f225d01ae03490cd00d6569489e406b80d24334035911504865d9a035c033220a09bc89b86cf0d421be448f924b0636404448e91fb289a5014b3a406984de44dc10f806b123e01a2035c26f226e087c0199105008a49ec43586a103c6492cace958f0d9e072c04283fd00d644f41008719097612bc29482c5106e1df2035c26f226e087c3678033220a1a843ab876b227e448cabd82f120224ed4826406980664414350944080774eac89f403589be089c4314033806601e489b4033807601a488a806b219a00cc46289250d46110c36686f4806700cc7cf803b091644bc2218069222a1b344c1803480d700ec0198f9f006a01ac8a08097286501ae01d844300d2445436680331f3e) (ReplayFast.packedGroup 6 0x23411f8801061608f41648715077908fe11f808d06160a9a11fc08d061608fc31f8362847f141c4e883c705890236046827b047e2bf2164c507067508fe11f935124c202c457b823d07fa0b244df89ad0a121302164c60d0f9e08f41fe84030802063431d8877113a257c46794b7097e142450b423f847a2674164860d0f9a100c200818b06f618ec11f43bd877a2ad21c4c2c513a90cee4ed8309878a0b12182c5990dd20c12164c3891561023631f827b0c260c2c046806c84f708f4556827b06122b7c19d86190592264a19dc30b0c7e0d8c56e823d08021984283833b2cba1b2c4c98a1f147e006e1db91db017e0fbc062801a86c7185c1b1430984f60fcc40083090c0e08f419d8af7070a2674a798a6887e70c2c11e8715067626721dec2c913490e2616489a0870b0ff420194af0f1e4a72184c27b15b20c242008afd070a145ca9183df0d96292a13dcafd04f62b621c2c5a715c509ee3e78401080627440c686070c7609ea1bdc2c9137d0b1607082c486c72004331430b86162bf21a6c7ad0af90cee1648aac864f0804a1842c98a2e0b22192c67f09550c6ea778af6862f2b6457186330f9e08f41fe840307fe10043e28a7d0f6e15f447488e1107215140c58f23022e2674a1792d486170c2c18b4267860e099a18cc7c500150c5e2df89d10c7e47fc3e2800b15c61edc53e4315a7fa1512185c63b031a0f1c3e785a307fa100c20085c5062e186418a889b114a237c1858545022e0fbc1c983ea862f171418b860f0c0e264a18bc5c50c7606341e387cf0b46100c200889b04020a2c42488a511be259cae783fd0806267456c89210e661d1cb788543022e28a419f831114d21e241d894ab14f90c56256823d07fa181c3068add100252e4bb691068617171456c4309847a2ab217fc97f084d08f629185c904790bce210953084cf1f143db800a847b08f44e8823d05e6099c4ae8ac70a1a0b220fec41d03fa1e24af297d50e2619d486f42fb8c22062c3e68403080218cc11f42f393a24e8c4ce42f1840223a42bf42ed8f121f7c38995e484cf148c13342e793b6075c4d242dd8c7e186433242d7900a0ebc30b83d92fd218fc1fd81750cc50b261fe8401144a183c3c242c587fe100431c926b037108f611e85c90a460a9e4008666854b0ffc200850d09f90a86a0d84be8523100c1ff87b70b010a2e0c684030802177c42f81b6850f148c0194285abf6479445296a284f720e4137c8570f75096eb6a81b7078a2a8a11ec5c9047a148c12d426b8c2a498a11ec3c50c7208f442b95fa84cf172412dc667100e2a6a12cc4a9026d095e2018401113a2084123c3ff0802038427e4245a8aa2272121c7cd0806100411fc5df115e5a8a11ecaf70f9a063420184010eb6080456c86110c1a2674563851d038d08ee1fe80050f1208c408b94712f7e263a11cd47311f108d63c4800484671904a4842318a92173c2a540ff878e1f3c12a839701fd08568c48fe3044245b2108c2c705fd07c60f885d10d9508260f78205a48a0e02100c401080620e20e3c41d0b8e186c09994f7021e4ebc298852f038e03040f08701093d07f630d96312406045c4af95cd275d07e66978dc50f1e3752096c69f10390116022812c83eb192c2e6862d2ef107c61e885130e9608ea0f7c6010aed07b61dd978a83cf0e5cbd2404f876e06b200cc019009d078600c86948037006400d41d780321bda0eac01904b5074e00c837a81d7006407541d180320bca0e5c01905b904de00c81368393006416b41c780320b220e1c0190629063e00c825882c3006411e414b80320822017c019005d04b6ace86af1035048699987ec822704e42e3810f918217ccb62410d8bc20702084c74b13b9036e310970a819b148c33340b3872a5e92037c61929d101aebd38fa50601017e3b7805d8eca52e2013c3472ba5009654a916522ae08747e040218c06102a00cc0250d0a074c34b802700420af415d805d07f20fdc1f987690032064491185e70bee0004b0c88c12b821ea445e831913f9006601082bb0032009c065805d07e60fdc1fc82bd0f06017c0c9922304f63a6470d821b0f61017e01082bb0032009c065805d0eba1dbc15e82b50d261a34342869720be1e64148405d80420aec15a86930d1a1a140e980190d2e009c035905f019a02cc02f80cb00ba01bc1c496112b0501be70b806f07e20ef202ec0b303a626ac4d7897300ba26d202fc02100d61a5c3428693056a1a3482f80cd075a10640e981d1207240dc02f821b1299033615e89fc80d7008415e89fd00420aec1ec81930032009c03580cb0f3201ba035c3d90326074c1d6966b244617bc13d8e97038208740b88dee80bb02d40fb8ffc8057180ca4294ae80432a64035802b0c0603340e8839b219e008415c82af00ba266c06d89e107861e743eb91c90f12299c08b82fa81b7033401587f50a26449202eced11d9e0e6c30183b724460efc07e4021805601ac1cd8603019a02cc01082bf01b60a2c02e40fd819e0faa02ec1d1219e279450681db00ba294a06dc0b30032009c4cd80cb202603e41c480b513560f0435b826a804302cc06681d1005601ac86781d321c6006401380211336032c809838907821f5c53380fd067e071a010c2b3016603340e8802b00d6433c0e990e31da23b34767839b0c061f3406d8a2701fa)) (q (ReplayFast.packedGroup 6 0xa843118239138e4f5c8ee81a914be287c1d08367151e4eec91f81250182075419b8adf23f228fa1b3c6030f9a100c2008257a2b60d9c4084239811a18a41de82a10c52188c8ee93d70352095c30183fd07fe0e1411c878f1d363ab47508ebf0d7e50e21c2c3fd0806295c9dd81170629095e30187cd0806100412b838522b624445058367115e5ad2150c9d515ba4f5c2ff91dd14da28bc1ce82a115020fcc9e68a9e87e706a42ff862307fa100c1ff8401277648fc08b80c10a8a075428988df2772494c06b84fc854317fc1ff84012a4e035c28982a109f90ef60468af7031a18a41a7c40108061f34301915a866f0f7c07581bc864f18241c242398f9a0ff420184010c121e3c11c43178bfe0c562a288e125150bee1fe8403080217fc18a42e7800a2bb4a5a862907760ff420196a70f122b642ff93850c910b162ff8ad885432354323429187fa100c1ff840122b63a6c7508ead08e216b213dc245138d095e3018648848f0eec312843b11de015c45c842d0d7625ea122c3d9021a4eea11ec0b1097e232c9c74235af921512046caed000b0b140028ae9046a00141a78317011a08f42008ab5134a0b9c1d680e128f242b4542423b87fa100c20083bc846b106404680050476091431a8235028e2a141ea81410542182c0c5834f06a642b4a6e837516060fdc19b42358542182c0c5808d07fa100c1ff857f04f623a43e688e1160608d42a14245854208f42d38aac847708f455682a1000a169c4ed8317011a0a841ff84012a065fa4118c0d7028223b2002c08d05420ff420187cf046218cc002818b0c160fd446f823b048a169c1f983270a8a150c0a087b7022e047c3c497e9136e24144d942458c661f3c10088e9011a08f44df97e902820a44a418a76847708c431987cf05420014305818b0402215c1fa8849069e023411e823b2bce5bc453b94bf14b108ee00282310542182c0c583f511be231c18b808d07fa100c1ff85a708da0fcc2a280850282045c08f817f06ae29a2002c99d000a185411d82310c660d3c04682a1047a075c12289bf0b4e1052122c23b062e0912002c23b046218cc1a78317011a0a8411e8005048e095c552898f0b4e18640eb841484af08ec1188633011a0a8411e83fd08060bec0c682571192233447388e3083e18640eb93bb137e045c2d38544883f0234150823d08060ffc4c489750b4e24e4bf44257862e02341fe840104ad0bee11d8231062e02341fe840107ea232412bc4bd097e1c740589453057625f2123c08d07fa100456589a128a6075c05889d5097e06341fa88c8800b08c431987cf062e02341508539047a0ff42018401299a1c4cbb680050b4e2a9474d946a800b02340028789299a1c4c31982a107fa100c1ff84010a86237c47288e707ea233c2bf818d097a0504bf489c4847708c412382a10c12181c319808d07fe100412b898f1596075c15a823b138a28f446f80e70e96494c2824257811a0a8430485fd046218cc18b84012f7e14844d095b923ba0ad44ea8a2f149e0f4c070874b04aa222a123c2a10c12181c1a7823d0b46169c3338ab11312136455242318f9e0d3c18b808d05420b141fe841f132e0bec30c81d72776272408b82570c0e182455f8ae709b2001433382470f12168c46b88e10461095e162808d03ae27240c6831704ad107e3e78317011a0a8416283ff0802062c30586370402235c27d874b056a290218bc08d05420c5c304841f100a2bda20fc2a1062e182411e841f0a222ac220fc08d075e0c5c15086070fde2b1a18bc317069f201c0464317847a2ab457e8507062e199431f86270cce168c04682a107fa100c20087cf083210544ce818b11f20c9c13d88e30f5a1edc0a0854514fa047c1a74415811a0a841fe840307fe4eec1d68117215a151446f88e707ea15f40c687b7136d0c5e28386670b460c5c30a8509159d0fde3e687ad064d0c5e30c861507ee18dc20a8141133a0a8420183fd08021f3c47c88e30a8a047c20c83270f5a02341508539058a0c5c1a7c34f14d110661628ae2882b0b141f98ae287ef062c284898e87eb100c20087cf0c66226a150c2a115f90c9e20183ff064d0a8604682a105d62b62150c2a113390bee16286330c76265c0eb89c885430fd404687cf15b20bec2e288070cce141c29082a1158d0fd604682c52fd2520c0a08ae314fa18cc148881f12d251ba1f9c7cf0c6609ea1dec60706d312fc3e885448593148433242c58b7e0b22123c639048d09160c6840307fe100416280e10c720da412242a18c1e0a8219dc6150a421982164c08d059218f440386e485930ff411e833b095a0b244039131220e519c0438427227201342358fa0859318f4164833b047a2624558867b0576285a150c3fd080610040c580b705410dee253814a8677201c31e823d07fa44c4883866328ce199c269842509962aec35f907f0a7e450a184c2eb15750bee31c89d085e3575c4e242c98c2e2014331408d811a2a6a13dc40307fe0bc2046c08d158e0b2431f85210c2a09ec9728af684f70c2413d8afd0b8a2b8c2d182fb15b10c262df827a85f70bec3048385133a4f5c534427b811a08f4556830904f50c2e14585752b9d0c2656386150a424aea164c23d155a09ee288827a854f00042fd427b8612274211fc43924de19f40098428811b0c2c04688010cce) (q (ReplayFast.packedGroup 6 0x2d45ba43278a1a03841934285878a0a12237c39b083f107c236c8a5087f47945ff83c52bf62ffa21dc8a523ca10ec1fa89370f762fba1fac3f5176110ee6da8937196d108629187aa883f10141f544198c6e527220ac3c707823572204c7d5252510161e28bfe8037186400d44038e460ffe49583fe802329145c54005800a0042200c00510150ffe00288fa87fb001447e43f7800a20521fac7bb196d0fce6358a45196d0ef6ab893a119ed0e26b40884f10fe33d41c2c2550e890d9e8e995b0869f55c47c48100864f485cab8431f8f365a8c67b431b81d64e2218bc5132f490c56161831e8617356c3e296e100150c2696188d914890beea8e8cb485e31fa465a42ed8a2607c2162c6032ea10a9617687dc81f303e420442a396222f0c3f48bb085170b1c109426fa9ae083c03f93b884870f7c39a81c1029e03aa11ac74b0a1651fa118c62512c9039e316850b09464e84073874b23ed080630a85212b7104bea778125246a54d419b80c103a903c6285874b2f4102361e297832741001657e808d000a181420184012a660a8a033c399028e18d43b1400787860522002c005000e2bb2014c3c50bd100364468066800f267409780f1001a03c4162812f000e03c457e8231005208f41fe83ff29de48d4a9a812504025494052802f00fa43da100c62d0f9e27440c6820104dd00a6097800701e22bf411883bb0c4a168c1fe83ff246a53c411a824313a224b4299802921ed090e31687cf031a0f4c14582010282259c497859c846b53bc0929535246a0ff421b802f018e0294123952504862742118cadd0bfe16ac2d28ab115ce08c4283862d0f9e100c20086cb149e147c565823510720634178423591ae0a9406b80e12a4a2752118c62d0f9e144c753820111ae08d4118874b01c2293c178c6b713a90a4626b8246847b0eec1489511047a23ba173c15d246a031e06080c7005d0b7e35986b112f5096e0d583732a4503c600380f08487038481e40f1a96a2bda003cafd025e0ff40788ae30b4a001c12d8abb061256ec93081331516090c52e83c71d36394c96e88ff05be3a3212dc603001a49849a880b105ce28a2006cae30b4a2b62003cae30b52169412d800705f60c2a003cae30b4a16a49eb91dd0c060f1c12182f107fa3a6c96e8e8d07fe3a841e3800d000e2aa450f8a5f08e611d40ed94ed11fe3ad42598dea85e347741fe8e9b25ba3a34099841d1ca61e8452c41c78a3e071a12dc7cd0c0618b457182f10b520ff412d89bf05d610744dd8e9b04850bc62018401031a51d4178430ba4824ec40998a8e85f7030406385a303aa2b6417581ab02662a1c1b996712d890bc61e9830a84b727242d289c6848718b4301824281e3180c07881ab2cc60e4c3c487dd047309ec4af40f18c5a04bc2d18ad904720564a91952506e60efc1ef825b00fa03c405281ad0bc64bbc3d687fb12da09ee46d802084b718b420183ff080216743d687fb12ce3a843ad4047814a0604b068047005d08e631686030f9a168c11c813127e64f5ca6880b104b60d5c0c1818902820574023802f017e09ec1e9828a84f70ff417889ad0a32130212dd2090bc2178c4e8862d0c061f342018401031a0f4c41c896710ae1fec3d6859b0282096a11cc27b0c5a180c3e684030802226c11c427b831a274211cc955295e29a2097c12f15fa023413d8ae30c061f6431687cf000a100c200823913a2575c18b42398c061f3c11c429180ae4e9ca52897a84f7267418d827b153604bc5718afd0f9e02343168117133a04ccaeb8ad913a2063417d427b95fa02341f1862d0f9e267409780050806100413d829129de0c5456e85ff062f456c4048ecc862b53bc00282578b76095a148c62d022e04c4099829114be0e541e383eb05431014456429187fa100c18b427b87fa100c57394ef296a045c18b8ad084af2024898423dac0225ea11dc62b120108e62018401031a18bc8ad423587fe100431584fa825714d40b1812b276d08c61ff8401034f18ac27e412f933a023411c812f034e53bc31483fd0806045c09982a1062a2aea0d3c239025e1464a778117026648d4058823b15b104be0d3812f04620234314834f07fa100411a8a8b0a32191448189091426232c1db94e3097d08d631487cd080610041cd82568463023409797f505d6069c1a787cd04f60d3c3e6823d0a2618a42018401046208d44e24231a77617841ff8401048a0f6411891ee847b18a411e97f484f718a405883fd08060ffc2008abb0a3212fc46488e7113615fc0c6814104f504be0d38131026600141938133025e0d3c3e683fd08060ffc200862922b63ab474d82911d410c9e569832714c508d60c68dde834f00141fe840315962bc428c86290c02069c08b8133046a2b720d3c00515e21804314851907fa10041b386471212232c25f80b9145e0edc0d34367800a2bc43008629047b14641fe840104790d3e00286030c1a2b0a150c00505422b4c3038ac285cf0ff4200871d11461312150c5ff0c022aea148c471084d08e6173808d0c520a4411c818d069d08e614881b104720bac0468a9f078a144c1c442918472023414889d5035606a49a88375018257540ea83370a262c0c0f88a4e852308e4175808d0c5215ac3e68603052226ec1cd8366852306ac0d4935106e603040ea8291037908e60468629077a) (ReplayFast.packedGroup 6 0x18045bc4505ae263682280d6f1172513f627e8501089224fa280d10d08c63e4a27ed0f721fa115c7c844fb809a015c0c044f986821f2a279c62f2e9d13660ae815309b113ae397942712f5137e289864a89bb34446c6878f1af9136608c923489a7134ca4944d58bc64fe2269d49b2cc509f613e8214899f0f1c1e88cc6898b3f6483380f7204d12f6299878683df07bc5f94489872a19e20efc15d0911046605f81de809f046402784bd23ba5d443008dbe898305742cc8077030104ae2ff812a897b363c027c1190e1e17f402780b107a61c8225dc5ff0c0236aa25ccda1081e372225bc6030c02370225ac51309670e6c30197a482c71ce44bd40eb8c820f7c8f781c102c603aa11ac5c10ff104ae3008dae8233477408c8be318122fcc28c86010aee2444457812b055e2f1a095c79b2f4a301c1ca94f1179904661db81ab23ba548c1c49525077e035c08c85130256363c6ed8dcb29e217fc3158e6f072a34d2095c513095e17fc0958235096653c41768cfc846b18b41ca8e6e825735d411a8cda8233548c1df91dd0c861f6430188090256363c6df839b0a320462095c6032a460efc24595250712056432083b7035612d40959209026253442f180bf008e00bc2d1807d2d5a56da25ac4af0fb21e948a1878f09670bb466244af85da33b2254cbf90f1e2f32244c153005d120e0a98125030511de2e0802f03c253d2238d46326150a563a58295148910fe15d81a0880b0e7c5bf43fb8c5e209446143f58036200c0d042a387ea006c0d082b510060a8a1fac01b0c4a06849dd83d9075e5efc401896503da09ee1fd816d2771096640089f08343006c12c9487100209ec39b8521181e1fbc1da8405087e172428097cb016210745c481a11712374c5ff87bb10ae212cae38dc283430fd463c8cab10ae212c0d0443f84b211c42e2801b04f61014a438801181e11dc058843f19262d8c5ef8d691af6038428896d888ef006c12c827b0c2e200439b8521278511c600d8259100209ec28095cb0c4e02c42028471087f10fc6cb8511020603845ff443f887e20ba238cbdf1b0a35a407083d32cdd101600d82590c2e200413d85210c7e199213dc2590036521c13d847101a22004809427b80360964a43827b090610142448bff196a11dc6d944899b6a300465b80b90a1a5912241c801290e1c54a7781ed02de4ea223bc0b9064d09ee00d8259290e35c464980b904f62f7c1938d8488db1364333427b9b0a15641ee827a861703843f942fb87be156212ccdcf0616120c17d410fac76230408797ad04b10c2e2418d831ba60c2c1e3846d09110c2e1858477025e006a21dc43b196d0c2e2418dd31b060c2c1e38911115e1226b5a8cb48907374c15782ed19e90d6e238901285ab21ec1ca83c304aa0b54b8d41df818a00ba0eec1dd03be0d6a17dc2fb171111be1e38752887754745c5441f81e6412a1f9c39b103254ea1ded24308150e261ef825d076e122c021833701d60754b4191ee8087053c092804285c722341714059873e067a00dcdd100360ad402c431f809a062202cc31f00b2006c1c4820107e60aec5ff83bd10ae55f465a44158b9209aa1c4c31f00360aec65a83891b650c7e00d82b500b2006c18f8b8905d653cc18b87a509050c7e0eb8b888037016418f8d830736006c20f8611290610548eb82af1969006e6c18059063e006c237863f07be47bc0e080e90952075200dc01b080a12bca79843b24c2122418b879c887710141cd843b07d512be5888285171512a60d48b88803736ccb2e8b89003632d218fcd83063e22944b18cf5148a374a036c5c500d9124e1b9964c891318243068da6890703cc1f9904a88f3103c25f427b9a7e1f14bc2800a80b309ec1f18058862f11e4696427b9b9e09ec2378d8284f7360c301839b04f6120c18b82af09120f1ca8e8cb689070abc24483c7082a120c0ab91ff0352123e19b85eb024a4eca18bc317171509ee6e78d8304f60c7a245c3b72e5912261cd83eb04f709ec45643ff87fe4d22241ccb72cba36d223ec0c72481016602c82b51b0511e63c78dc286b70fdc1fe42f18c4649040d493bb018204940ea8336855b102c92f96be8187180c3259243296d016602c8d83055a030c6e742a381e60fcc82740c3857633d430182f103320a8c28980c285e30bc417593d717fe34b46e188c310aa52ba178cb3523f22e2a156cdcf19ea0ab415d82f0855b0aec156847d08f22d12156cb8906ae0d6c1d6862324825ccc4bc93bb001604940b6817b02ee031c9dc807b00fa0fe425a90ab22623e84156911708aa243223ec47905da2e2a23cc2eb0c464f5c920966b03524eec06082bd0ede04940ea80c7277201c403d81872c1e168c62e8c270dce314a23bccf505da374a151c62f0545030e325951b120e030c5d844738e1a230a1f9c0e101c62f0a140d32b2a5109f61168fb483eb09f4140839080b3360c0fa805907e633cc6d88b8717fa0f3c1d38b7e87e736cc28c8cf5171225245ff405983ea0bac1d683f3013e34ac0fc87a5057a0aec62c973300b232ca1f9c2bb19ea32d45ff85b11b650c2e0f78db283eb07d46e782bb01a211c4185851320090c2e3b9901283eb0eb40fa830b2a4e47fc15d85e12c2d07d617582bb1b66180c28c81f5120e24244b191eb296e0fca238c471017202dc59a44719946)))) (q (q (ReplayFast.packedGroup 6 0x32fa276c4ed0af91a4e2d2951e86070c0c39e8b9305761a4a395c5a517011a4e1ec94d910061cf41ec94d92bae0fd41ab8769057a0a2c397896712d625b443d882111b61a4c395811317222ce41c28b788e571d2c8fc80e30e562cc2349c5130d251cf61ec92090bc2594a349c6292eee19142d291f916650c0e5b38d8f02621d442f091ff29e24f5cbac83b3035618b41e88303009e5d14289873910190c0e09887510bc247fca7893d7076606aca68862d2eb2144c181952503425d1432289071212258c8f5946f0d2634ea339c7b716b918868f5884b074e56c4b3e87df0162045c38986728a87147c0fe44038d4a100a274ccff19ea099c66740118e5e0042062c0c5198a03143a9879b087e53c45a486050816242442588e1144a5e5467580b10c42487439e87890f3e33b42d285270a86103427484a12a6633fa3cdcc6f2a3a53c45a44753818a33f428984b319fd0316062853b85da34d2062c53b087e0314a78979d0c520f0c1be851305da1d4c737453b818a53c429d83c307c65e04289850b0f3639bc2b788248a77031429d87e70cee22b446d840b0bfe0bb46e547e785da32fa3cdd78106fa03f229dc3b50f3e5a9a1bec6050a750c0eb5d92c8818b1f9ca6880b1018a1e6c43688aa818b48242f091ff076606aca68813107c6190cb26837d101220f421f804f018a02fc14187c503aa0c0c00581bf21565d4c9b6857b222d20f61e1883c8fcf0f0c42f843f107e18a41e187e71721217e1e1976b07d6229c456884b11b6008442248559b962e4cae38cbe908b32f4a948b90907f144c815483d997a37241cb88378a2618ac2ff8e6e905700845ca40fd878603f2414c8db05cd209ebb597771021209631481a08e0f18144a743ff8e0e0ffa170c2c307920b82411c5bb2b0d167e86094c70b3d20761129050863b051c18e8da889cb0544b86437b89ca4a44211837a902f205c7d4915d044a4532405c5871015206e1ba93c690330dd408a4817902e087c1158fb2902f45ac10e8fde8b0f205c2c3877c902f116423284671f9120567ea976f08a63f2a405d7bd1fa5201602b842885ab2ecc16a8bca8feb3e8c3fa42338f8a5c1c2dd86e9046515e61ce82550af11f261ba87c88ff30b3409494968feb251462147f198520b0c61647e199f635840fb8c608faf375c3e296c100150b560ed8ba08337212cbdc819b0ba60b523e8c3e30f971e8c697427584aa19dcab3827480ab0eec31294bd00a90bce3c483b8826f00bc09b82f28af31d2c2bc47c783b630b2109c3dd04251ee639887a68f630f1c905473387321cca3d4c2c728751e8eb928c5e8f43215c6d441cf824e04d401741cd839a073c44c44c389461fac96884c28e8b128c30687cd0e3a02e4261941d11a60db444087448f3359cca5b45098c6253ea23cc6070946142423c45638c26158a3cac34507c91e1e30891d68f0b0ddc13196188e675bc41a3937a817b02f4b4a873281ff0d0416180fe8f07244ca59477da32a46dc2308fd48ef75e4c32a877a8eef0f143794005821600123b2c2b519d51d8e1d48ac08eb710c469c475983ee42e23abd32b2ee90d7e1af95aa8df3098c37c4755872e0e54640475387322e4a39cd7851a851cbea378a45167d1c6666d8a451b1d1c563a58bc68e1b144c0f34709878e0f046ab403f807e173237ec2b5192d030e28c80c28d97034436546fb878e5ad2101c20304a51be61ed92ae8def14648e646f59a6652dc63e46ed9746076c5da46d5948a3022369c04f0b6232fa366c0b9016e2ce2346c6010d191b2e80986bf81722c2235ecc0b296e2ee2359d3a1162d0bce30e82f28bd3015c2f440f18c0203c2033c3cb00cd0b9e2d286fc82a7054c17342678ad6099a01ac0370069033e1e280ce887f013c21f46b1874e1f82276c63709d91abe1cb886e8d530e644a346a7878a1d8a34fc5a50f71138611484e08d3708a491e43b987721ce43f8469787860f1c1e28bc88d2b18141cc83348d273514a5b8c828d230c0c38995e08d1b030ca5b871d0bb2516a342ccbf0cef0f0cb5a4675a9c2325a337c0b92d2119b6484884b2ee919ae1cb895681eb03d45224665926e320202ac1f300aa0144477464d88c619da1fbc04d0859097e12f859c81bb038c0708bc681b3037406c83f68bef0b6c846404f8576013a2f9c5e1263117be34092268a6718143268b0684bf14cc3e140af84be02ba2f4d2f9274e1fc22efc04d009215822e7c07300ee52422dbc6030c0a2e422d3d4211b81154e29985528b4349a4a3183388aa71ef4353427d81c2038c5e4421b8aa6086c11195ea8437431410d90da842b085413e8fc1044a45922cdd4170b2d15064e5912d0a8243ea2c4c62f15aa230a2c3c46b08be3f12027c04f055e07c628981f11b1d14a629491388b0315245f1457785da363a2b7c61d0f291566296859701024c2a027c2af009d033e1e383c117b1013e2ac804f01f20e642b7804f0c0a033a2b7c9d7178d1566157804f073218142058911115e54b42ac456d878633fa2acccd307d5013e02782af17260bb45a4455196de16ac5c045498e1e363a29dc5ff170114d61ca95ec895312a460345318c0618145b4452f8a4a4492295c6050bfe2d82294c449222d07c60f88cda8a3b20248a145019a6a14046e545178c5a5d52182c1590c820c14977450b8c0a) (ReplayFast.packedGroup 6 0x240c48131026a48040c391311f4243d40128051045a0432031d29711761b8424e4037805a00240c481310a2600da028c3db02be1d8c3754045856a202201bc53300a2473201ac2c7041600d40e7403182d20cbc03f857c8013168c01682b5001200dca7880310282011406a87751f4243d40688b732e96404c07b81b4808b00b42d182b5001200dca78877b0b8216ec044876f10a60d143158566806300b42d182b5001200dca78817f027204d403187751f4243d45b9974b0c5e1924484884b00620112031c17f027200b42d182b5001200dca7883b50ef61704044876f25d6214c17c83452d4e018a044c513079900de32188091f4243d4ba5803702fe05040448221045a438c086c569227102261b5916307a60f2c61840378c5e04e409a81312eee192448888af06e200c6116822722724fc486740098c860ad413b828d07b60b1c1058009076a0e3c01a81cf02fe08448a996af2d86057c3cb93e30062172c22180371d9e3e8487a927304ca438c3638958806f1dbc3b984990112156c9474035832e1be2004c7a9058e0f6c2d1802d0c8620247d090f5001204e42dd85c7060605fcbda895b220e050488b844b16e2192448391e50276088411690e322720834b6387048013190c40490f51f4209dc3d485a3005a5ddc004814102be5ed401a8c390442089411390e32272433c14f961d209e03dc8094035aeee1924484884b120e47943278827078e12b2004d0f51f423b3c18385a305a6190c0bf90ab021a0e4c17b82f52286433c3568037044e00d40f1844310c2219c2e58843112e15ac00492e70691138eb4485f3270d0d1648888af068a56fc6b6434597a2321470f8d3881d303a41f6432fa5d6583c03f81691176005c9fb43038aaa155a09dcb9f0c9e30ca08ac0d12bed03a6074974a821b0b1c19784f681d30d141818d6280a301444844063ae821732028c84b008b3054a948b24805b0ad41ef82d3005a53c41d993d729a206ac09892090bc204348f7814125924bf4028813b2a4618ac0d08dad0c8620247d0907f220e433c0229131113e5d14bbc870d195d0116a9186430b46539c2e5864921ea110c48382270dde0114473806309c500b61ef882b058e055c016835104164b4c106952323fe549c2f580e9039e05fc08a833700964d5418045b585ee16d2429d2eb2c1e4f8c94b84fc90570ad41ef95230ef7099c0d046f78bfe0b9c29393848dd70684bbc97450e561694342c3c70c0a475c65743cd879a1544342974d08de30521e6c5cd122222bc484884b182a54a458d8b1d16322ca41e696b484cf099c5ae951d1915099e1338cbf2a3a2e4a36ac0d50ed25b4a369c397197903c6078870e8d973264a8f8b68895b2c5ca858bb8853b2d5c2568c8285370e8cb5297b8844b3b3c1168225045643d487190cf053a0a6a35ed29728c21bac2ce46598afa583a2abd3e30aae0c0232ad6ed1211162ebc9877b0caa162c32c438d88a246b214dc29b071915a603f85688acf159c324860516d90856859857b2345009610a93f1004912b61d186050339097e12f859881e317fc6be40e781e20aec07380f10492031400d94f12f7e5ed45ff90dd10ae212c2569529196912b659a85b116e9039e07886d50492031425680e70da512b602784ad0dee241c484925323d64b0c35e44ad895a53c4401804f0d951bde30086f68dab092436a80f1018a214c1e793d72f7e20ac302850f04fa144c279482b8c5e43748f2885d120e25b4522882a803300640c346d5849203141768c088c8f18ac324890712c61b52078c0f10492191c42fc6011079191e07882490c8e214e2878dbe907f0e9c317953d22c619249228004907b14641fd40f1818a0924323883d17e603c4604483d818a2f8a40fc2552981162628d85888d0b372c2d58da28c8f207c3238249087e1a12412c6030bfe3722342c50f274247944528684903f191c12487e98a1e363a323c249018a2ffc3238be3009e2edc45688db0042301a323cbe30e6e5b4ca78874d29e2013c17686468e9b18142ff8b0e8e0f180c2ff8bfa8c8f2c5c8ec8bb886cf2ed458a874d17e5092666281f58e0e191c0628bc706ae0ea40fa8ced05d62d241b38c6f087e18bc30187e9049219243258ce50b46141c28c81fd19d507d61ab83a90c06207c21f81f51692169431785670fd3241c48491e5291e579c1638cce83eb10fc9eb81f519d6333c28c87e8903f18bc637881f16920d9e05a80e10a260d9a40fd3d7018633aa0fad2090bce04c40c8835707520f5416381f522a51c1e32380c5178e0b1466d400580ca00140ce4647818a1c1c5e38cfd29e2191c4a897bf169233b467585a5087e31bc67f83a307a62dfa323d4f10c5e2544bdf880d19d61464323890910960aec3ef4707818a1c1c5e38cfd103e33d42d28ced071e33fca538cce903f336c2b78ced0bfe5d42406c6050bfe2d0a383c0c5178e33f4a78862f19b60f143838b488fd3051c2a647e78c0617fc6774775876a1fba181c6030ee90a2e4b487b7103e13b2062c0c50606331466d83d92bae0d5c15e828b09d11f7e5a4952918dd1e6e34496ee8ea7259c37ad1eb0dea34823a8cd350a771edc6834303860614ea39ed63d2771059603d81648afb4fc442945779b0616a46b644ed8c0a062c29385a509da1a7a181c0c5060615dc17682bb0fd2)) (q (ReplayFast.packedGroup 6 0x1407482d30006039c062808d162a301c33d8bf30c52042a032c0e92b760194302800505a6000c0628b1480cb03a4add80e90f3e001416981390006039c06281f500ca168c2d4856517d610741b3895117c502361698005024501961698003018a001432381f4800b019404685b700090236add80e8800b0b4c00180e7022601940fa8005011a0e94314813b017502360468d8c817747a45b3400585a6000c07380bb0b5201940fa83cf01d204e429c862901ca001205dc0e92b7602ea089c06501d20b4c001811303e9001665e8b39074e0014901411385d616dc23940e5993e1e2441e95f9194d02ee03285b7036d0196169800303ea0f3c07480e70f3e5b4c1c78713022656ec05d80650b520394093867704ea22940ec91e52cbe579c19f8b5d1a96574cb098d52824f0e3c2b585771a86584c3ab95e681cb0b4c00180e701d20e3c64594a7197d02ee16980e92b76044cb6987130f3e0ed400181f5079e063409c85d30c0a2d9c59c82550cee0e5c13a88a5113207646a8406585a603a4add8113071e000c0fa83cf0a72039c314856b2a7a19248b180e5120e2424488814723ca212c45781270cee2d5c14e97b901760192093c0e92b760e3c0938b2c82272544074c2d3000603140738629022604c40748b1527ae2ed460380c317e503a6169813103c6044c00180e703ea03a40db41e3a8225dda074c56b020e03a42d293d70b6236aa0dbc2d3000606da098c2d300060314098811329e22c52098c11305a6000c0fa813129e2078c2ff852b011a2cca0f1c2d30006039c2b5811329e2041c0dbd74903e904c6001811329e20df416980e703ea0f3c09883d5058e15ac08383570c520314324890723ca515c35941318ad6041c1be9163028e2d72093c2d3000604c40fa411385a6000c07386290ad60314089812682770a04b2d411385a6000c0fa80e70c0a044c302819904425d22098c6052e91049ebbe951f05a6048e00180c51769044e2b580e92e91042ea8f85a30b52301c2a18bea800b25544af91e510a20012032c1b9036e01940858123107610045388147152100160db91e50f9a06340dc81cd000904363018d8c80070acc00140458b522dba016c097030d0026a8e8b148007000c36a800329e2002400187d3076a0114016837d044a0842083c72b171103a60938cb4805b0024042802d176a2c5405a9529109e20cc289810680cf1734484884b2a162c52022c2c706a204ea001c0e92b7603a409c80030b460114086806702260d5cb1c8789026206d6a8e8b908263180c1de97ba822718bc09c85a30226594429881e2822715dc6c68b670186589c6ba87130225043602286fc81d30114004802d01d20834113810d056a5e1c0da410d82622f8c60393d72fea2fcc058810c844f0024074820d005a2ed465e8c8b0c060ab2074c2b501d1089606a951d07962d72110d51d0e5508461568c8a824f169465740e980ce5ddc02285488007000cadd8003008a00b415a853101d218bc36581270c5e192448491eb109614e41698a0f165e20fcb4092030796323c3c4914706a21882074cbad16165424a8f4003808a0ad46c680670c5e180c324890723ca0024001820d008a03a2106c13107660b1c1a896cc8007019c31797770c9224244258003108904ee01a96cc8007019c31797770c92241c8f2804502765afc1eb8357075218bcbbb8649121247ac483820d2a3e5eec3c48b5d058e241417e80030069083664582c728ae32fa09dcc97024f547c5b34067808a00b415a8be2808b0114add8067104a5d42033c3e3005a01149eb8066808b5dacaf780448113534c4524045805a2c545da846f181100c628d8bea804b1afc5868bae80130114004835706a200c4012856f0112350c1e594f10a560352044c031004a15bca78837d2ea2011601880250ade53c40048357067e00b43a6813a804b00241a88357067e00b401285a3008a04c490493d7030217f40a080670112350c289854c811318bc353839b0da5019e5f98c0717c624dc5da4045804a168c004835106ae0cfc022862f00ce04e40c08141011214c409381e3855a54745ab4127855a320a044d76b0d4d019e022800906a20d5cbbb81b52eee5d42022c00906ae0cfc0168126804b00c400483570c86095c012800906a20d5c19f8088804b00c40048357067e00b4033804529a24f5c058802517ca2eb45ed810d8a321a32033c64304ad01160048357005a0cfc02280252a1100c6004835106ae0cfc01681a1006253c408681270daa1694395974500ce3562093cb150c0a04ea086d4f106ae06841a8833f0daa18a4022810d0a56192448391e52bce350a086c629078a04341f68695115a20a45ac40458e9a192448888af07da049a018c00906ae0d4419f802d00620114add85b702765d440dac2ad1a8504ee58a8be30bea2ed2093d78f17590436af391e504c1035628980e109e50226044862f0c92241c8f280d501d35afc6a140d58c5e131a028c1470d4d011600d80450b4a5df4ba282c51b910116314804500a202263c8978680a318a40228649120e24448f288af2bce03a46a140458e0e192448888af01d22f8a01bc053293500c61b58ba32ea230e2012c2a107d9002601686430012061c0c48127026a00dc01280450fa60ed401a803102ba196445d867d0dc258b49754025806e) (q (ReplayFast.packedGroup 6 0x5a1402c8117016232fca37812f2ade1f743898c8b0f120d4cb6792dd0d6104bebdf8cbc8253048c15a80c4824703d43028045000631f41cf8cbf2f4a325a07acb39008b54742898123008a004430d800316a60e740948603025e2dbc2e3851f054a25544af896310a251bc5ae815723fe0d4c2f580f523f21f7a097c6290b521914483896324a6239ca378b5d02ae549c06b91f908621fac5a485dd069a04ea094d7bf1721048e02297bf0c5200445c9951b2a3e141c28d85a31b4607f46ed40458a2618a4a8d8123008a180c0f38b66808b048c314951b16ce18a4a8d8011078e5ad45c888ad0e6e236c08780450b99048e314951b1725043e2e3810e82172cf45be965d172903d60c385df01e9041e85a91bb0ae646a207ac3370252060a021c34302990046008804301ea041c8fc8cec81eb010c6e540118086004407480f5195e59746d540f5808600440018dc9017703a41ef81930fa653bc31281d307760494b0c826307220b441c14043802202ec02180c5021603d415195d70c86202400187a5041a17fc6c6870d197903d606285130b4a18b42ff802b01ea33f2085c011021607b4a9282a32a4e010c05d85130b4a18b42ff8645120e258ca3780f5199d010e08580bb00221adc1518043024604bc28985a50c5a17fc322802b120e258ca378d8d0d3e1eb46b181570276549a097c5a50bfe144c37381e71979048e2d2862d0bfe000c28986450dea2422021c0110d6e0a8c29385a5021602ec31685ff29de54d412381230086237c470814102de05ac47389090afe19142178507092e5d02085c0bb0022000c3218623035203a4062810b025e15ac32095d72a4a0564a91952d2e120dcc1df81ad018e01ec038807d101204c42d1825f0b3a19f436e81f322723e8470e91168263190c40480030f4a17fc0db8513026106de316800318fe1a6419a91431f42245c871412f8216004407480c50c4602ec15185a50a4e04bc9dd811702ce33f428985a50c5a17fc07a412f825e16942ff83c70dce52643a58cfc826318b42ff802b01ea3372085c01101d202ec08582a32bae04bc00880bb02160a8ca9183bf2a4a06a491a80c103aa53bc09280c701d2031431685ff072a04c42d18810826301f4b93859d067e1eb4489882c821703a408597bf025f336c8fc8c968217169407480c50c5a17fc1e38395102103a60d48043029e0c6c0ea404387be0cdc0e08125008617ac40c40bb802202ec08580e92bae549435b8d791936337c0f694e11b2103a608580bb00220a8c31485a5025e031407485ff0a2606dc322802b121236446608dc110f60e7412a80b904e6076c15e8c6681d3004405d810b054648d405894ef022e04bc06285a50c5217fc074412f8a4e169431485ff0a261914483890910f62384091812f005636446608dc105620e7405c84a318ce076c139836d06de1422097c0031902349411d8d36824753bc08b85470f120e0a085c0bb0022000c3aa810b05465494a9186b701ae07b41df80c507d6229c45591eb1066144c08194af198202e46e0410b817617fc00886290b4a149c091810b0a2600ac6ed85a50bfe18a42898645122222bc0e984891ac9048e2d286290bfe031409185a50c5217fc0db83c303b1048e0f6952719a60762085c5130006320469281230e8a074c69b40bb821602ecaeb8d8e8177042c008862300060a8c31597790a4e07d4062812f03c64eec08b80ba825f000c0fa80c50bfe53bc91a8117016203a6945852710f623842a38cbf19fe1e241ce825501d1042e2ff810b2a460efc31580030eaa1cfa085c62b2ef2042c2b685ff03b1042e00897790c560f8c0d485ff0006190c097810b0f4a20240918131041b1e3c8a141f585e204bc68a81e38dc636420ecc0030eaa20420dbc6e31a0104c60018755279a359a091c0030eaa4f34684410ba3fe055c24740e9ac9625ea072d51d192d01960018c7c802303a4aeb806500220394342810a81d303a40328011021618ac072860500065474289840b195631dc4838909073e258c425946f033a321c08b815706a6549c0bf80d7010a1e32085d51d1921041e1768c6881d30194008868501cb54746584065970200462ff801101d2019415496f080cb039431680c50246042c03281572a4e04ec3d68131020e006a098c62d05ce241c47384ec8247000caeb951d18e5019600180652a3a31e2032c62d00061694a8f806518e1042e00181a10d2631ca083c3f5075e42b2074c0110bfe039431680e92de2212c48484de81d30f1c2ff800323ae31f2072c5ff00060aa4b7895c71901004609880e9018a17fc001862b0246575c08380110c9224248f594af021603940898b3a8247048c5b5401181d218ac2ff81b7020e1924483896300221cbc5a241b784ce2e2a098c0e9026203141ca883682630f0c1e38b4c81d31adc09880e9034104c62ff86b7020e000c133813116ce17fc35b862b020e19240ab95270a4e241c4738963036e04ec3d687f72e7e13c434f413b86a604ea0dbc5ff0d6e18ac08386491212212c280413b853e0ce2098cb390c56192448888af1212212c37d8854824f51bc8ef848882472cbc8fc8b40822747e45a5410b875e200c85640e9abae2e22073c673172503965aa86e3172902ee0b38dda811b16940154065851651ba002c3310e21000e07495bb00ca) (ReplayFast.packedGroup 6 0x2de2053c02b014e147c00183a50b8e180c11c82a4814f5474011802b05d62dbc00186030012008c01582eb0a360fec15a8b488007000c15e80228007008c01582eb1722008c01582eb00062d4c0158023075e200c17597bf00065c8c0688b25239e076c80a4009804600ac1758008807f07848fa802e805700ac657803f0bfe00ac033c70f197d01461cf814c807f00445da802b805600fc0288dc91b96180c387403f804600fc01580110006015440197bf057a0ad40f68bf9219e413c06f824903b6306a028c02b024500fe015951d170100ae0118011000600ac01f805100ce029c08685ff180e1c3c6ed40a7875a17fc6998bcd0c5e030c690862307de04940228353055a341a033c067014e043611c94ae814f00fc0da4067800654745a94051807e008c00880030036014401885a50bfe2f34ba4815080a316942ff8c072e92064a022c1a92482030423b403f8bfe008c00887d3075e200cbdf803f032253bc91a82bd056a27c4a2790ad2db6083c053811107220efc06a800300aa2f343768ba3178e01445ea403f80465efc40180d1239e404a004c011001100ae001802b007e17fc68c8da1077a52ba01fc023007e0eb40019535246a08f440182bd2f7e0ad4a5c944f215a5b6c398952b041e026438280448057008c2ff85ab0a36019c08685890c5e05440158193856a33f20a8c2b50491043600180670a3616ac0088c07179a18ac0154067804600fc03392350162146c2ff85ab0c5e191448588332a2616243878cff05623192033c023007e53bc08b92350162043400897bf17e500fe0118011000600fc2d5855117d6064c317951b2f7e5d0201fc0670bfe2dbc289803e829b17fc08f814c80cf004403381510a3617fc01f8b9280cf17fc28d8066803300640c441939a3214145b7417f80f6018a0a6c62f0caa1922028c1f7229d01168838fa12272193487140238046011400886010b01008e02280231ae9011602286012ea20142022c0450046329a028c04500a104ee0af9204826f18b409d410d8c02145420785ab021a242432285d90bae0da2086c8cb11c21d3a078c78f1b790036006867880cb16946d540458022008c0568045078e5ad445688db03dd01165fb86010a3204da011c0110046542402280650a2604343254065920e47946c787bb17c50116022802300ca05346c783d301e204cc0e388ef1ada144c05880e12bf6102ca8b834f10b6174422a8821034d05462ff870e829b019448391e50f76008c6c7413186aa080a032c01117c6008e0088023176a01941ca95ee804702b40114031908e0b9a011c0450022000c098814d17f2071c018801102620544008813100060e5c5e68c070c56008473789110d2e22bc011810a82a3180c603414d8bfe102c48491eb179a52bc60341318a26000c0088045026201541cb8bcd17f204cc0e388ef18120f1c1f588a5115a258c46d891b0b9a05340d0949309ae430438a82b30dd905362d48bea8263144c098413b878e0cd209bc1e7181104c61cb85ff2f4a302207ac78f295e4a6c2a540e58b764882022c04501ca03d2094c3d3079e337a091c01117f1044e0a887f882170acc5d140f596ce011602280f92a3a0142022c003008a18bc0568535165502b60448e1e80a300445da404786820142022cb150023004402280470226004402281a10c820564986825b008e03d4056851316f61eb4316864b0a2e19b2056c011008a06840568047808a011caeb97bf003500e62dd852d0c8205642cc930d0dd2064c3e99285094e063c2dc97cf060a136cb4f8373007103d6022801101ea042c089c2eb2bae03441fa835a821703d402281a10022144c12d8113021602b63208159261a16ec296859903261f4c30e933902465a643fc830500fa02b409b41238c82056498681930b7614b42cc861d0fa64ce437487c30d1e12ac0569524822718ac0918b3c8217547408540f58022011c1758045008e575c21d4047808a0684a968011008a06843208159261a16ec29685990c36064c3218233086616e4be79339060a144ca31933b09925a7c26283732d4e2022022c04500224d4407a81ab06ea57541b9813305d652d432188090a26011c022801105d604a4098811300c904c6008804505d652d432180f5025220249a881ab06ea57541b981330a2604c4023c157008e171c2974131800604c409d8d752cba363209dc1e7024e12cc3008d548263144c0988d0d2cba344a098c1e7096618046914047808e06f2097c1c1023b0b0c1a0811c825332fc0228011296a03d49a881ab01620e4c1758629000612dc2898129025e192c7378909121624441b283c110f647ac41988af04e6040c1f682db01ae5eeca938d66825f35e4b2e8d90825334dcb2e8d2481eb004402281ab06ea57549a880b106e604cc17581a901d2030406381d5018a06f406b807102fe03d465f81290227325c0938c8a81eb05fc19f80f5025e47e4089412f82fe04a61aa82be822715ac27440f58a2620d46c740458a26044c07a80450c52000c0918c7d0412329a091c605000632a464082050c95044e59c80f58c52546c022801101ea2e4c0918b792cba0ad408941238ad6187440183af29b642b43b586730f8a470207ac04517262d9c28581e6808b144c07a8605008a18a400880030c96241c4848963109647ac0918129073e))))) (q (q (q (ReplayFast.packedGroup 6 0x10e02882eb00862fe4008805105d6010c1d682d30fb21e94079878f057a0aecb9980dd0dda415a021c04300a20eb440390ad05d603146768dcb11d63562062c01100a20bac16987d90f4a1e3c07980e1209501465f1804300221f64169805101fa044c0628cda8227171430c8133067617ac97685d5021a030c005410da6a206ac0998113018e056c0c08075103503f666d80110fb20b4c26e87a501be107a062c6751ae901469308d7d0022336c30491dd1b1e11046ba404381b2000c601800305d60b4c00887d90f4a07e415d80c501c2000c67c83ad05a615ac3e28065057a5ccc02891610086032600180fc818b000c17583a107aa0d4c0628955295e3712062c0030c6a06343e691e5110602cc7d680df037605041499717113102ce0018cf880cb000cb714043879e06341d087cd028e0b0c3db8da92996215c42d88591026221c448828f064500460088cfd0086004406a923501622f1c67f832719d5010e0018cf90023010c603801100860e54032834718c6376c15c8109197901961e1956d2cb5010e021861900220b4c0c880d51002521ca5a9235289e52e420b86b90f4e1e04313806518122ed44478bf28087000c0088c03072a18d48f44011816603240088cfd0166032400883ad0062201c85680c517ae1d2c02182bd174903161d68807215a23ac6b1401185d60eb42b586252f7e48d4a778803057a08c40588117024a52e485696172db61c4c0b48011018a2eec5cc94c9175103162b587c5018a038408640c59996332407080c4802353bc1d68803215a48d4a5c82bd2f7e08c4b6d81250ad605a438980b10246046c5d58011172d048e1d68803215a15ac3e2923529721c4c31297bf0462585c05880df021a322c08dc39d04aa09e443c8883052d04360a387b7206503f63e38c8881f3000c6e240c9819203646c680d59002303a064c0b301922f9466e8d7701aa49844478c98819352d491a80b101b2521c40094b901922f6c5de888f1759032638987cf0192335466b85270c0e14340d140c99aea03244478c9081b3000c6c340d59aee35fc064c607088102ce05980c92f7e376a064cd8d000602cc1dd8d8b28a2030412c40c58a4e14343038e3b034502ce001863101e602cc1d682eb018a37646058dc11b9a09f4403818d0946181c2938e51215a20e43d08d66818b0eb407982d30ad648d4a779535024a200c15e8231215a07acb6d816904fa416481a80c5028e06da062cc8d03b630c2059cd8d01e648d4a5a80b1011a2004a5c871317ce36046bc827d0a4e181c2868e51034502360018d8a80a3000c6028cfb0fc231846b080df0245013e00194871b1500c60018dd48057000c6eb4021812a061a008c74b0085000e00882af0005004602881ef005600c40f88011004203145a486050a2602ca018c1fd0056004401080c500064774673804f011a00c425a8cee806300840628127072a000c1db8011006216946688699026e0f748ff87ad068e178460f81f5035902362898cdd011a335a027c00300221894a7783b9022e1e241028cec805733fc008c2ed002200ac01080c5009e18145c9404f872a03f2015c0030576363a008c1fd0022008406281f3054600c46e5401183fa008401591dd002100ae01080c503e604ac15186290a26192c48888af041a04ac0f982a30c52144c325890911c200ac6ed802104620042015c1f3054604ac6c88d810c4a53bc00185a50a4e045c1798546804300845e382ed181200860158021009e0f4c67e860301a9013e67f802191864794483802b0a1e00846ed402b8056013c06480d91382000a06ccb4901f2336a064c003009e00ac31789c12f3a230c42e896d0e3247a407c839516a5013e015804f049208241758cdb072a1c6c6754065872a47a2027c3cf246a02c4390402b8056013c03287e70e1d019601582ed009f013c1248d01021a33c2028c43f0005013e1e788c323ca241c02780211b99013e2ff80d480570194064804f2f7e0bb4406802a809f000c06c843f009e5de4ba4805081b318142ff8b848193019439b97bf12f61e240648002805700ac06a40c9805610fc02780c9022e081425797792a2d019606c8003087e0194028c249169201446764065800610fc5b9885f00ca5d2206cc1f305461894317818d000608c41dc802b0f1208443e782210492339c6768ceb148e336c2d285270252080c28c950f0a2e52648ad84110826046c3da87af0e1603641fe422190be037c03284bb2a7908460f9812b2ef25d2467f420d872a275a104c5f100050236314808c80a3169402842058bfe080e17385270b4a1b620fed261000507d61aa84e50232056ca8241f3809e000a0f7c2bb0005039e0738b88835f4ba4a2c81ae83cf038c5e041e3a3a601620ecd065045241720e9c343062906f61ca96c8817b1f3c3e68dda804f009c0ed8365017906de5dc81db174d030e0618d8e836b49bc915807d0379069e0ea81be83271f3ca1e4151899e337c1e48d46829b0e54a58412385860d0c09140438586010a07ac60901e900d61a880348253169437b412387960c7205ec3a3017904861f187a2818715ac39c40a78792207a033c5a30b0d00ae1e281288047092466140098faa0482001c0090022000c5da860500cd0026001802300560bac59c4003aa3a0024011802b05d6000c053862f0186) (ReplayFast.packedGroup 6 0x47606c833f02510296001923529de0494a9a804700aa00341518477014a54940a280970113042408e97370212043485d83e90112046a08ec11d2175051691a953529de049423b80a90b8252d431287d30322061c2c98143893a0a4424d4137a972513c1dd8625008e0034151933d292604bea95942702c2303c2ce96db24d904ae26b942e8253000c08c8c0280cf202c03381290efa11748ce412988d25e7a091d52b0f4e1dfc21e859c82431c04240848d0b3a524cb8387bd0f4d04760018c952e56343a08dc00305a9046631c830a8227202c033918508c645ca086c0032e3d042e2ed866a8213000c3e540e9800635ac6cf829917d103560018c9d1b3e2fa40848ce2819b000c6ce40c5adbe2512023c2bb008d02feaf4814a808f011c04ec619001a02ac1514047855e000c1db81ab008e1e940fc851c808f48d405f83b7035613ac00682a323ba036425580c5008e0272062c00302c653bc0929235023247741db81ab048e136431281912a5a1904a9296df2dfe1e0403e807b00e2167411a87a702f60b7c36082b90fe902760018bc517e20c2460240478006481c8f288a519f2083469740298006357a006c00d29e6010a006c00d056a0024006804701d203340148bcd1a660a1469a402980520354023c009005203140668047013a34d43198bcd290614ec3a994b281a717244bb409d9a660a143328d24808f003401480090ad62004023809c819b002468840bd8c7e090a05dc5c90199011e1ed861903220eeca5a94ef2a6a513ca5c81250d721e9c167840904ba098c3c2802f08da05ec1054009824200a400680090176011c05e80d302520e2431f80e907be070408e812281a735946048341071203a465f811b1b7d02f605e80d3180e358c31f83df025d034e17d8128817b376c17d8c08808f0e5431a80471aca02f41428d62817b18641dd948701aa2004b0b9686817700240068d431b1e02f45f1838901d202ec64b8d750f32363205ecd8f294e350a004c00d0052520c1ed8009017a044c069810b295e2fe4930810d176a52dc5f9410b98120f1c1ca8961115e0f9c1a3810a81a700a400683db0012044c14283db0012034c6e59261021a32fc49b8dbe8227520c0068c07055e02b465e410d8b8a04cc30c810c817b003401483db0012363405e9261192e59740898d74817b520c5f1818d1b1e0f4c31980bd152e363430c8d7d0a4e1824a57895523ca258c44d87fd0ff6128438587af0f6a0abc64b965d1aea14840d4972f01c213bc252837f218205140a181dc821b0cec08685eb24b9002630c8191077652d4a4380d510021e14004944f0f7252e2094c12717a9048e645965d1aa500a60018d2f0052048615a800c81eb000c62f40298006036400680f501d20abc1598c031972048401440f58006036407a800d018a03f415981211b6e046e38e80b90d5e52da07ec003197103d6001800d01ea0e2405d8dd481eb000c06280d9180602b465c40c5855e0032028c00318050036006805129e6331404fc05129e6003469a809f23f231f204fd4f323ba0c24690409d8f8a1d440054051801a013e00880438006027a008c0031a5d003604e800d00860044028813319d9003604e800d0022010ca41805102660312006c56b00220034021948303ae013c3ec82d30f8a030c04e805102661e9426e8d811a7a32447b78578813b0044021800d0a4e014408b809d0b46059a028c6190c7e4b5424983ee809f004400680430c32075ca41863f0fb20b4c1db91dd0386498424583ef003a05540d3807b00fa013c02880c59ab2049c6e54051a3e635941848d52809f15ac3e287a509ba030c8b790b7236a15cc8e385c902f61d6c186918a8087000c67c800d0086000c1e196b100060b4c15c87d11276000c9308dc48087000c00687d900220b4c2b5804305d61e940fc87d700060bac1d682d302ae549c1a990ad23fe0af415d87690ede1dcc12285e12e66045c91f96170e7a49642f98187102e10342d180f518a9010e00180431b150036008804f03ae520c0068cdb072a33fc66783410f61013e0018cf9001b0044006948300a2013c6ed81271ac5013e00882d3009d0146006801103ae520c16980c302a2013c6c8863301c61d2c3ff896b110e208496f8b9b193247746bb404f8c3218fc0c894b5246a54d4400948705ba513ca3e94b88087010c8fc8c948087000c8ee8042801b000c0278dd5000600441f1839505a615ac006805100ca5b7c4ab88a512c600ac31994b280a353bc08b9235296a0eec3e9839505a606441ee81572a4e59b403d81ed0e6e5a9c49a87892a561bfc9aa839106720b0419f8050801b000ca778117296a18941ca82d30ad60ee43c4952b001a4d546af80030c4a0ee43c49535246a02fc0ea94ef024a046408b839505a60f740b281f5067a1f44160805185c6255a027c01100063754001804f00a25efcb594051a9de0eec312961701b20f64401827a809f000c31291dd12ca013c021c3091ae500460288c09178e00445fc926123f22ed2008c051181218cc00880430d2e52bc4aa89630e2a1ff2028c0c5008600441d0856b0c6a01442e2926123d233fc2748c6f126e53b467587ad021901460288ced01a752bca69895480a30b4c3ec87a501be034c0288dca818b000c60180030022010c1d0863523d233e2028c78f083d)) (q (ReplayFast.packedGroup 6 0x258c090946f0376044c14e814680c300c4163806101fe0f7c0dc83190d6e03fa0dcd52300c906b6bdf80d8821b04340ad839f038503fe15480fe82430a3c10140ffaf7e000c02182350072036407f81ff02ad03fe00183ed114a258c147406185660ae401882c72f7e010c02e823100625efc07982c90432000c81d824d0482092c11b9045206e3de481c86cf00c207ec234904100625efc39b85070ee61fbc1c9800301e6089c02182d101fe18e40708e150372479412088a5101e0f940d440ff83ea06b409081f103e603fc11042d1800603cc81d82c981c20142163c03105520acc02182b100210aa615e82a8858b03440d58ffe85630834286809b016602dc30780e303c5048e071812283571b3415881aa8337062c1ca80b503350a4e021838103850a46251850d097d0a3e52280b285170a2c148828f05263f32160c681301105a63cd9354804f000c02e80270386054cae983c70375009e02e800301b2026c01395d3078e051a011c16900460d1c09142b1817202d40aa42ada71a198a046c2ab02460f4404642ab878e0f0c08942a9a9e2017211dc53d04750a96b7880f885435c4407c41ff8732044c0dd81ff07865c4214fc399121e275a0a2c16102c6050c0d181452de206f690a81bc853b0c54454814c8533045c1d8879d0de61e24348421f97c61fa466d421d843e3e0482d821d20a9087e14c8f7d043e3dea14cc22b10390a4e148844f1fb50a46145828f08ca11347e7428f88d2119c1c6428b902a5dbc235845523490a1623f93a48503178c9f6427d973a305c2878c3a80674bcc019842a84f70dcca3d42799b4e353c3db8dae844f089c09183cf03e109de7d18c3884eb17949e0426b8bca4eb2133c4d529d1099609c882284c30f043ca425d878e1e0a061c7390186361212dc63d100e1854164425980520d0c008425781fa076c0084249828600bc0b2424780a200bc04d4213806a454a0c8d0ad06a60dd41094111875a1894401924d0e521fb43e9819106a648d4a7781110dfe0fc41c84245856a02ca0ebc0e302d100be15a82bb03ae00ac07e91f90165000e06c8043005600bc04d83990316000c008824501fa02d415980b304aa066cb7e4245848a0aac059424587863332121d75325f508f6246804d085508ee22f923b1161000e00187d08473000c3f8423580061f5a0fcc00303f108ce0018d408463000cb94422d80065bd2113c0032c3d089600188b48443000c5e24211800636e2106c0031b6d082e00185ae8413000c2d9420780062d6a102c0031a09080e0018d6083ff000c6e341fd80062c4a0fac00317a507ce0018bca83e3000c5f041ef800635ca0f6c00318f507760018d1e83ab000c69341c38006343a0ddc0031a6106de0018c88835b000c5d941ab800632920d4c0031929069e0018c588347000c6144169800630720b3c003182505960018ba082c7000c6164161800630da0adc00316c9055e0018b8e82ab000c5bb415380062d420a3c00318c105160018c548287000c591413780063132099c00319d104be0018b468247000c66c41218006301208ec0031b75044e0018cfa8213000c65d40d58f4a12f2063c3c70d0503163b3934e81831864904805c814b16f431e826a813b027458c80b91641027605a80b71821026e0018b8c811f000c64487b71965020e42b91e5114a0fca03ec1ff090a002a02ec09d005d00deaf784a8805f0034151802f006e017403e808f2cc6524c268848d26c60eac041405d801a0a8ca77923505be52d40bc816b00ba513c090813680bb0b7c3b0897b0242048a01bc00d0546017404d807d006e023a04dc02f001a0a8c2e0809b026606240c0815f0e060d7204dc00300ba07e43d2807d22850176017805d00fb1dbc01740378266598c9a885bb292600dc0d48181276203040ef402f80fa0034151802f04b60472044c003192a36246b994e119b101f600682a300fa026c01780838c3e04cc29693510b76177c269848303060574063402f8006020c0178088813701f404b8109010643d203ec083005e0034151807d0b76023e001808983f21e948a1407d800600bc00682a3030e06240af81332dbe01f2041c02f101101f63d281f921e100be023800d054618941dd94ef246a52d4052802f02f605b403e812f289d01f6a77802f02ee05eca5a80a5047a03343b98066805f0294a5a94ef001a0a8c017944f29721ae403e817902d6048a03ec047005e513ca5a952b014a08f491a8c0f2db649b427e80cc805f52d4052823d29de0494023923507760034151802f2a5a54940ac81ed0e6e5a9c06396ff00fa1dcc271402f8006011c02a8089246a54d4a7781250106023c01780a9008e05ac0bc94b5014a18943e9800d0546026c06283832a5610f2062c59d2dfe0e0a04dc00d0546064404d933911260ce204dc7730566026c06a4083800652d4052823d008e015400682a30106061c0ae815f02a65b7c06281430a4a044a062c25307060acca95926481070034151804729de049405294b5047a54d402a92350c4a1f4c0c880c50212050c4a28583015200bc0418fa301e9050e00192eb18850316001823d00aa48d412982b30286031c93480d5040e03120a1d235077618943e981912c3202a42c184fd01a9029600682a30b8253bc09294b5008e48d40528177028610dc06381ed2a4a) (q (ReplayFast.packedGroup 6 0x16e254912d00b6429a10fc21f221a449c0f990fc84cf099c11682352231099e87d81bb21f109860c9911a84b344c48838235227105a6160866706a210ac400816926c90926160842881e30134078421f843e084c11a90f6843f442c0fa90fa82330464074817102fa087c1248257a91a09362f184d528c61e4a124c7730471087e0d08119036205c40be93a524320384821903f0ae640b208cc11101d20cfc0428119017620045b38d8d01c206c410f8fb1055e325a080c0b701c21434080882f10624794425835f2bf5091e31e93e508ea0a042cc4241809a109c09ec613027908f68d08193238508e631e82810ca606ca0fbc35d07c20ba4177839082275d7c9d9835c8223030407441058e960a54b4581f71a7503e60b880e90c7e07041ef96bb275103a60b8817d02ee03a41a88353020a025402e80f5022247fc2f593b3066e023404d801101b200ac0598733022603e4b62820c822303a41a8835300ba0cfc03480d900a20f143ed410581d20d4c06c80f506a20044042802b078e106c45288ab23ca20cc0a2810501ae549c903805081d304441ab82bb27be03a401480f5056a0914aff875881d30d5c07442098886082203fc46100fd08de231807e846b117c03f408b811601fa119c45d00fd08b622d807e844f119c03f422188ae01fa10cc45500fd084e229807e840b114403f4203889e01fa0ffc44d00fd07ee225807e83eb112403f41f3888e01fa0f8c44500fd071e235807e837b11a403f41bb88ca01fa0dcca25052506ce2df8266835b0d4410941ab85a6096204fc28d013d05466698150834f1ad411e410f838e043a0ccd3a50dbe019a0c9c45900fd059628185d909fd058e985852d0b35055e1fa81a129b6006a03ec07d0f65051e31e82ac828b144403f41298332091a019c6690065019e033849f00fd049e03f8529220d0486218807e82370af407a41138c6e038c3a596ab06c21cb2088c04306b9043624e828b00fd03be2c5807e81d30aec12b80f4819b17bc9df40ad8fb20ebc856803880ff01fc6b680ef16de0e646d180cd17d618ec8f48ce501d201fc0568d6c819b03bc5b78da300fe35b41e380cd021a327c8eb86110c1636846ca88012a19043603f8d6d1b460334a438da1055e352467240ef819a01fc06040e9855e327a03fcda300fe2dbc01782b517d633945df80dd0f761d2c42d888710424b7c9618c9f23ba364a03fc07f0576327a03fc07f1b420e9c30880cd016a03a41008d9329c20ad467240e99b462fac0cf932b0f7501fe066861712ca327cbdf8d931b460ad44478ce4803f10e4344868724de007400f80ee80c73fac7f285731fdd016e2b9911280b301640ac817100b60ca403f833f046e4dfc59b80630516043415a80e8821b18f4140803a81ff519414840f188525fec21340598ab6016c0b8849d00b20ca43e2800b2b4e368a02cc05b02e20a2a01bc8010db5002601b80f1001100de06484dd078a00dc3c7805d172206ccb7840379b9200dc02c8316806f03246e483a103f2372c00484dd024e00dc6ac4059801201745c084dd03f218f42df805909521adc19d8ced0107001c6d540598012137402e8b811b9203240419206801303246e481f9100e03fc2548009062e18f42df95cb0dca36ac5c0840507a6372a004c0091702184402c40ff900e02ec6ca95d70576540c1008dc3195e035c2618daa80b3201c07f885710960e046d5852104ea016207fc63521ba0ad4676405980b20e04a8580b11b5632bc30a873a81e307e440380c90f1e03fc0788b9081ff1864004948d1ba103c60fc8807017603243c78da10c165bc408f8849109e21348f288cf11c603c433385a30b7e006c2938545097236f410084a90f76376a078c52101e202dc23c40c981920aec63e80ff056a331207fd1f91a69035640380ba8193032402e8b52819307e426e80d51a66032469440d5878e34d2064c18b0c120e6c3e683eb0de6052445288a70e26348442586150a42067c05884e7094209d4a74850907e900dea41803680c316fc0c0405f8c761a9a02ac15f0f7a0b3c98680d4808f081c0fb812e807300c4030803900aa0aec01880610072010c02a804700be01a603481c30732054a034c395073e056a02fc061006200e40218055008e0abc02f82b103b9017e03080390062010c02a804700be01a410281c302a6289490a826080d300c4030803900aa010c02382af0561017e11981a302c604dc0a18161037a56aa02ac04300aa068c0b3823902c604dc1ce80b9004e200c12282550792017c0cc94b904921c4c0c68193028d017e0b38255026e0e740b181430316017caeb81a70af2051a02fc1430792059418995aa80ab010c02a805f04660d74162406583ba009c0f6405f808601540d580d110060ebc15a82452e463fec02f80651ff9017e13794d700d2046a02ac05d00aa017c40182b513e2044400e820f043501960fb80c9040900e603080312f7e00e40218233025206b201cc0432f7e00e40d6823300ba08b403282af028a0fb4452896301f203fc399801081ff0a3c0ab4065845a08cc08680fd07ca229c42580f92b8e026a01cc1ad2f7e010c119805d0e6e00e41ae822d034201943e2913d1e223c3c07f810d021e517c1f29155114a03f4066827104da407444c97d10472022c7df40ffaf7e08cc15783ed114a) (ReplayFast.packedGroup 6 0x42e07e80b30cd6229c455887b1066042c1c2820c821719bc10840b981b2000ca5c871305660aac05980fd2b92229412a810b110602e414b811c817f074405f4107816e026a082c1792dd1002600484a881f7041c10a85750ae242ba07bc0f701f615d42bd906081f740c481740f985b2425a07bd06320d215cc81940f1846a3e42063cb07174e031c5d240df81c22f8a06bd2a3027d003600682a2819f446c11b90f880f701ec7c88f9903ea3e4a056c04300b9029ea438c96814305140909108813f16fc91b409d843e015c18f408f865630ba03dc07b21fa07ec886407b844208dc87b407190e623da028c67d0879013e04b80c4808f004c2154045a1fa0984893402fa24a441c11681f1019e44e2012c045004a00a429082010c2a201cbdf82bb056a0af405d948d0cce09d400d80f30b8a0144017804701ba01c45e3804f176901c65d38bcf028a0d5cbe6824303b1011e0148807008d01469f193d10512493a027c255028a03c2022c029100e0114023c07901ad00be079802e808b0af401282bb00521484169973504020ad412d80f30dda00be86080a11f1603ec81b402985760914014825501f900a608d8105009e0b4c12280252f7e0aec15a82bd00520d4c056807b005e188c04f82eb277604941518051008a1e940fc847d01be022c82b80711f5100be15d80fd057a0ad415d8025013a013c169811b005202b403d81050742091407c81fd01be03cc81b40298236041404e804f05a60094bdf82bb056a0af4014802f008e01eeb9a93df03d61dcc28f96bb01160b247c14047857a0aec0128245013a013c082811b056a0b4c02395ff041e01ecbd6935f0b3e1dcc28f808b1f55011e1d0804701f2026a023c759036d00be122802f07421f3431182eb2776490408b80b1008e06ac17082e510fa06da023c2d303f100be16982310c460eb417581af0f4a07e4771402982360ad415e802f04de00a40c580471d2500a6aeb811b013a013c1d087cd048a0aec01481b7011e0f2416194c503a500a6017811b020a027402783a10f9a091415a8029008e081c1e482c3068651b4b8d887510f2221411796a101ee029a014c04f013a0e8412287cd020a02d4139887928da00a2082c2bd020a03d2047c08f021102b61ec802f05760ad415e80ac820b013c0ed82bb01f903e605a96a12caa578a078c121022102b68ff9527032258ccb5d85e125b61dccb1f409d804a5efc0184025815a03c404e8025057603e430682450d9a03f412a871d0536026a07cc0f1006102b60788803015903c6078809d813a010c12283ad005e009415d82b5057a5ccc28680e3025203cc1e78639206e410455e8e150ee202e4822822b02cd027640380798c320412012c20d0eca0aec15a82bd100e03e40688025013a038cb8182bd16420aec06880d5100e0ad403c95032fd20b5caeb814f07b206d462596bb00365364bfc8121184a047c7fb402581aa0ad415e808b004a540c16b95d707b206d4b5d801b2bb604847c9402585761d9440380f901a2035415a80f30226009407181451fda1d7c7f8874b17ed044e3b280d50c72051455e4111852e1d2c44488d102c903e630c809f01f1041600680f9a91a0a8a078c0d705760ad415e80d501e20804bdf8c0717462ed458a80dd01163ec2078c2bb239e0344403901281af0ad40d880d501c203cc15d80d70a42051482040d7a39e0384b8240cf8dbe445a062c0e900c603140be81770cce124411240c587f2016a041c59d08f606ca031c05b02ee03a4a38817102fa201c333825700c61daca664063a74a201c3338521018a5fa490c801b100e199c29097e905760ad48e780dd00c5016e074817d02ee016c04180cf0c7a0cec07840cf80b6020c026809900ee03a40b8817d02ee068403e8249067614842f58169019d020e0bb817d01d2016c07c80d7010503e630993d50bd60a042968663274a1db410f40d786c6200431e8667274a1dc410f408380b6020c08c80e902e205f40bb80f906a2035c05580ce81af05dc0be8119010603e41a8805b01d205c412680cf83424e943e2807c80b7020c08c811101d205c40be8177067e065405d852310020a0408981e100b6035c13193d501f20d4406785e70c2a2fe40f287892d6e0ba4177800b03660e4406180e7077e58a43548bf4819f05dc0be81110232020c07480bb1002016c291828127aa03e41a8826b012205c414381a10f8a002c03e80c301ce496c067975302921da40f293d117d903e63d281e517f1016e0be80e90a460a0405d880101220254041811902e205dc23a8247034201f416087c50cd20d442ea856300b5035e08c808302ee05c40be80e90a460a0408980bb10020654048809502220cfc07c80d706a20414210866109521e942fe81e517ba2fec34b893c820b17842b080f309521e9482581e503cd03e629180bb082a1da42f940d78a460a0406b85e10c7a158414540d78a46108433085e717f207940fb82b7057d020e08880e902e205f40bb863f29064ea40e0833b06c6035c03883bf07be03e4aed80d30842178c14592ef048e5adc0f28083186a36040828cd6810733b40418b831a922e12145c1a10f8a13a4005807d0186039c23a925b000e5d4c0f2827884e31354a4641e583ca1502112c667227244c483f8487044a441a136c6ab07d906560cb819503c1)))) (q (q (ReplayFast.packedGroup 6 0x15c941411186a205ec0b6813502ee05a42f780330221068e87d910b03e2446209ec13d2326463c101919c827b04f48d181f5236d04f60f8822d235900ae0cd852d02d604f2008c02b002100260048010826704cc00841138226004208cc119002101860308010808b0114008419bafa60042041c083002106561388010814f029c00840d581aa00420c8c793002104f609e8010831f0904008418ba7aa004204fc09f00210296052801082e34f440084147828e0042037c06f002100de01b801082d306cc0084033806600420b3c28100210586135801081a7034c00840bb8176004205ec0bd00210306060801082b70cec008415586c600420a9c869002103b60768010829f1cd4008414daae6004209dd4e900210496a338010821f520c0084107a5e60042082c669002103f695d801081eb1eac00840ef8c7a0042074c651002103962e2801081c7184c00840db9002004206cc63f002102fe40380108173148400840b58cce0042059c663002102be3308010815b197400840ab8cae004204dc6170021023630a80108113022488481f321f102260ff819321ed01e688481bb221901b60ff8213223501a66ed87b71ac5017e000805d8b92004202ad487002100fe24d80ee80730e6c02f4031856603ca016c16b020900ae30b88010cbd008635d83f68013057c00180230b8220043ae802101aa00b403783390f7e1ef43d683872906029414381872b0e09ac07985e70bfa02140488247057e074405f8009050609fcb0d86c5027e1e242da83bf043609f43ce8b2700d22e92004c00302be17040c380912b0e0ce43df87bd03a202bc01f81cf059a002413d83328013202431e8055005a5cc49f38407290603cc004802a805b057c00185c1005900a68df9199046a46e2001c0030ee600a2001c029007200c42dd94670a4a036c012800322625b2c02e87711f42071c89c403182be00c40a685bf00f252341388061030e022405c87bf2e7a49b2018c15f00620532034c0e10202169a014c029028a4492014c029008716fc2dd814c805301a40af80430b3a00a408687bf007214b4a4885e10abe1ad409d870480d3057c0218029030e0d4c04494e90119016e11381ff03263f0a014c15f0472016c0218029000643a487581ff21cd002640080088087057c02185a100b70d54062404382be49a4021833906a6206c26a81b30302044401c88092d4e17a2021c0010072154c0af87bf0b221634936801d00261dbc0338043030e06041a9805b09b64cec434837b0119016e2658429020e153a021c04300b63cf40e38dfa80b7089c0dd8e02808704946ff403980b618f401c806900861dcc036404380b6010c3d2406980b6200401c405b829a00e42dd805b0052000c3b9876f00ba43ac87681bb21d101761aa80e880b716ec3b9876f00ce4e9c072403982be00e402e835306aa016c04685bb03021574071405d807205340af85bb00ba49a42ce94910f7a1efc2f085ed0136063c03481c906ee1c449d5818680bb057c3e483390f7a1efc2dd805d29221784034809b8b761ef413292d72dd6087a034c1c9249901760af85bb0b42061a01cd46700ba0d4401c87a480bb01742df933680bb16fc0af8256808702e405540398c2e5232018c5bf04ad00ae06e904a8023009401580d900860174018801100060f1c04d962904190046001809b0e8e22944b188a70086053439b8011007203f408780b5033602cc15980f5028a022c1364039855e0a3a018c043078e1f3c00180ad013601a40c587472c52229445381cd109647ac01886a90c6e106401c825c829b00a4046c0d900860174034814d0022000c04682a10135053601580d900860174034809b078e000c1f288a710960abc15281d52b8e07b201cc779007104be09790f882870c3c0054137826e464c7e28219231904de09b807f03f6468a09bcfcb03e63f4a099c65b054d04be7ca81fb221104a67c8820521ed049679c81bd1e95048e7c8822d1f31047e8399077037a3e1208ec23321f9046e7578e9d00fe03c208cc76f0ccd044e31e929700761e4a088c76f00cd042e3b7810c82131f140058841011f023c62d41078cfe108c25540cf819e3e52081cf9704263e4a078cf9901e23e5a071d107226201fc7d040b9808616fc0af8351049a061a022c2590cb6099c02240898bc2178c044406580ca02e487e81f1221902e6116820321ed0226196859680cb442487c81f5223500e63688743004f480cab795e30805008e012852300860174291851f041a148c01c851f00ca0224283809b0086009c19f8069016e56ac427884b1066229c08183e50172008c0eb40b9878e0abc08440898086141c0b081ef02b602e405b82af00450196291851f041a148c0838523008600e428f80890172019409b802702cd02e60d4802703dd019629180430a3e00e40448065068e0b12044c523008600e428f850701120abc011815b02aa054c09796910bf20532011c043004607bc0e181230c1e078a011c04300d2042c4198103011a008c453884b0372038c099402381720f94b4880228217213c45581b9017307740a681328113010c28381370346050c30781e3055e075a01cc5230a3e0ae401280b901121f6401c800306aa0b12044c0250572148c28f80030566042c04440b9804a0ae4291851f0ee6000c06c80b90566) (q (ReplayFast.packedGroup 6 0x1fc10281bd2219020e14280cf0106048a044ceb71d3a07d411b8ea3050a37b2043c09d2fb5021684f90a504064282035c06b010a45e40de917a810b0884102917e8107033c0de811c80ff3e641018f9280d73eec7dc82031f79005e09481f104663e4a00ac0b9015603a402180e5084a109c340867f002a005c255853700d5011e02180e5029a49bc33e804680eb01d47e882131fc101d610c81c7236501ce8938203223101c6071808d285d01260788049046e071c87d406b826617ec02f80b280b71d9c93740519fba471411091b0809303c4893807f21f9011602291270ae24432022c103038e0884885403d810e109400784270cfa56640864035832604f2004c13700b604dc0048fc703e23f32019c107047e0662016d789034e015c0c4402b8112068a010c76f0ee202d2004c137040a08cc8c7400581de02bc0b38495020a17bc2cb400181de010c0ad8001000a025c04980430852109c028802a800300140168021012e010c10f82bd012e518c125800102d6010c3b981948003025c049804301de060c0ef858f001200040bd400981de010c0608033012e02140768155087a5d4c0044033812e010c077852d031605ac238402180420012016c24f00090086021809701de02bc1278044800b010c2b580c5006601cc0248167000a1bc403580210006026411694df046a044c02581ab0362060c84a90c10b2a06da010c04301de02bc2fe8161004205c403780c50ad600b487490eb21de08ec25880251aea2de436b8dbe805b010c378849501de02bc04d85e702c200840b880b500de00b4042856b00ea446411d907302d6020c850807121ae085c080968d0f4a00f401a407580861bc404a80ef015e026c2fe8161004205c403780c5010a15ac03a91290962313cbb880a3275644aa051c6c916f236f43a084f523a101d610488f124964c1447a892512521a84aa18725045219c403a900b0152431a03ac4b103521c8c38f80252cae05da035c00500e601240108033018a010c2b5807521ca43ec87f869d041223d449295430e4a088c36490d327564402002c033000a01ac87e4035808603140c186bd006a52ea035c0730092065a002c04301de01cc02480af013600cc0108167005a15ac03a80050902165c38b91092216443c0d49112800b010c01080c50ad6001403580eb01da50cc88d9127014644ca075c0f301ba4112035c095017a010c012856b00d650cc075911b224e028e0d4913480d7010c0b0802102e201bc016808500121b041579448801307940804005a236010c05a80c5092a10d404a80ef015e026c2f38161004205c40b3806f005a03e40b5808300d61ef400494bb000a1b1401e81ad0f4900160a581cb000900263e48009035a0c8409f406b8086031401280ef015e026c0b0802102e2059c037802d02265adc03580eb0962028a07cc0c50086561c08980a3096244ca051c21b189d01d60218073009200cc07780af000601d49a98044813b17dc07c407582ce03bc2cb80cd043d01ce019804300e601dc0488003035e087a024c033018a010c03a80950092060c04e80a3211642248479353046a4242051c56b0146439411d90ea8147028c2ca90e6814743b49a9876d028d027602180c500ea01240c180950006012c019856b013a4a5c2ca9353014606d40a181b70436500443388f3224e14f410541b785b208ec114925510ce225c86c834b0015050e0da90fd09c2050c86941b5a0ee41d411a906e8147028c8409085046a420a051d0bd218a08ec861409d8ee2031404a8043013901d60118098807b0bdc3f2402d81de010c07181070a5a173c2ef818b005a0262019c0ef008600cc08385cf27c900ce026803d0d860714019403d819642fc01e80cb018a439a01ec1a70196443401e81a701de010c065804d018a15ac351822900ea599cac38183090e08240b388f50076249405186cf271501d61148043019605ac0c88167090e4f940018075213e500c86a403d834e010c065804d235a06d4849816b032242c40b3848727ca04ac8fe8075203e46bc01e9166836b010c06581a7235a08a402680c5022e4954b33927b123e550a051d169210e452492a927d04110106020869a80e3028c03882088197013403b8475013102a614180cb01a202a40b841a983522252080cbf91b5604045c041af8b3a1b74077825e8327064c0dd81aa832706bc0ff8193232106be0d791948367354c6ba8b791b5636f427c8d20836345fc11a917c835f07cc8d241ab827a084c11a918c835348e41044197808604620c0c6b5006505ee0468197243d05de5af977f16f905b6296818a805300a411e81bb045a467a09ac2530566495a010c043016a1d8409d8107004204d402180b50e2601bc033816b02d21f8c01280eb2b4a01aa075c0430276023404d85fd020e01bc075968d0a1a35d46de877717e503ae5c08dab03d2372201ec03d061a1a6a035c16b02ee03bc02480eb037e01acb84813e8043060435c802102da05ec09d808d0136041c0d482cb261d06a6ad2816c830300840b6817b2b4a0c02010c043016a1d8409d809b020e1e940b6817b0086561c046802102ce011404a80970226525410d81e518ad05ee09d808d020e008402180c5009e0944022416d808606040ac816d020e04ec94196f9020e5804afb416d808602d43b08066826b) (ReplayFast.packedGroup 5 0x4e9491580130cfa0ae41298185085604e496e4021802e0082004c0290002005c0cc8035049e0022014c1450002005c05a816701b600b401780370306062cb33804b218200acbd7939d2ea600a41808087019100ae00b802a806f537c03b802a805f002403381870102472a016c001002e06840178057005a00dc01c8186805b005c0b080b5000600b49e28761252100e6915810c806f032c0b580fb26620012017c68b0311005e00080250342028400086df0071000e00180e5006e5e6c01d80170006039401b81a700021dbc017403b806e000436f4037806e000c01cc001008e020a01bc00301ca0004032805323fa10ac2c282c1001600dc8899109221a42fc03f817d02e605e4873808520e20c44020403780060194038800101ca014c21582c1001647f499e81570af602140ba817302de01ac03f811f223644840968f948007000c010c021000b00140368072803b10a40c782c102d601f2002c0792215000e000800d00065eb493740038002003402d808d01fa47540588055016a056c05f86270dbe4e9491585ad030e0ae41578283067e000c13e80c701ba1fca001c0dd04390006077804302b600140008003003a010c3b9803c803b1dcc0834003824a001400084250cfa109c009926d000a000c00084250bde010c0a34001803a010c0028049003a010c0028037000100763b8801d000a010c01c803b001249d4a0b806f000a000c02180ef02ce05a426081872e7a0d64066403b800a00e40219353005500e6021806700b200d200ec04301c614b42af8005000603bc00e81630efe593a00ec04301de00e40aa801c807305b40cd816b007d0076021816d0272038c296855f0f36001400180ef087a49b408d8067003a05742ac80b908664b641929338806f10bc10f4027874e038430487cd031a0f4c3dd88dd16fe215c3a48743109647ac2e187dd0f16009a002c02300ba00dc03780ef01aa041c0b380a5007201840028189030e045c0a0815f01360274033942b026a00ec7d1827717462c946328c63078a18dcbe1409d80ba008c08c409b821a125c02b8180800b008c02e8167016a0254000842f0322057c3b7800480c3027c4968059885e000201cc0a50046041c02e804f007205a402c810f013617bc03384fb08590166011805d020e013c01c8061016a04440b380ef0276179c052816100de0164b0d81a480b357dcb7c80d68073013c052802300de056401c82b3057203cc08a4039814a008c083804f00ba026c033942b00b205640a0833f006e03544208c391746319401c8c628137008c0cb4017802e04ba04cc0ad00ba1dc40934093a002400c0fa900880ff))) (q (ReplayFast.packedGroup 4 0x3d402e815b0022002406a80c1067e013c3b780672856002c0738069018617d41f688a710962894ad8967d194e06cc38480b10531002600180d500020682002c0db0175000e0048003000a017c05580e901ca000405c800d008e022400f400d8006002400280e50002003405c800f025603443b382b92fca01ea007c003000a000400680b9001e473c04c8005000602e400a928106f20e2c3e0400f8006002400280931c2e0052004c7710005001600187710002000c00280b9047e4e9402440058002004c10f800301720004002804d001e038c00e85eb0ee602ca002c001000a03640aa801b021e1f140228008800b00040028013804a0682002c003017200fc94085070002048400982bd002e35d45f9920701c2216c0028dbf104200243db81651aa61d2c0988cea802f00040068013057a00fc2068017162a2f8c30780b701fe289200bc121007e000c05c800101c213340028141006203da009c1210c6200fc20680010006003405c8013189e2c945d180b70c1e00940708291187253acaf9401381163e4a004c07500a1001694082c10f8a20140988355258e0612001c009002e02d4001810b00c60944002400380021b7c9d28001002e02d4001806700261da40a9401380660bfa004c025002e00a400480210002475493784390dbe) (q (ReplayFast.packedGroup 3 0x1400180d501825dccaf780010006035400480c1181218cc1e38b15139a301c00386112d4653b413486f30f3a22940a487b50f5e1a944b183ff0ff9001e58a8c070f0e2ed2000c00301aa0024060802300ba000406c810f01a600440ad80f50f8a17f4006800f012e024404a80bd02a2083c00584e901ce01a4061808f000e0a7c3ce8279022e1e2429f81e52ee21ad41fb400f801a000c06985fd0002043c3e280d5018201740c48117001e00640a7800b01ce030c14f84e8801f00340018001021e008c06c80f500ba056c05d876f00ce0434a1595f7026a05fc084400d800602ec06985fd0002043c3e2802301b2) (ReplayFast.packedGroup 2 0x2800100060354060802300ba2f8c6c78b6707a6001c6c683a70c2200240ce9681033e045c6ba80b12dee009c6be4009800603540008be3001221248f280df2be9001e00180d5001203045b3800117c6008c02e8011014e037c1d195f516fe215c6ba884b0e4e571c6be40058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35051 : (runProg 6 (evenMask 217) (s35051,get4 s35051 0) p35051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h64 h72 h76 h80 h88 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s35051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z3304 120),(R (R Z6936 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z962,(R (R Z4304 u60 60) u124 124),Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5302 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2331 45),Z6004,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3534,Z7205,(R u65 Z129 65)⟩,⟨(R u88 Z1132 88),Z4507,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1854,(R Z5442 u127 127),Z1854,Z1854⟩,⟨(R u113 Z2508 113),Z6272,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3739,(R (R Z7449 u16 16) u80 80),(R (R u8 Z375 8) u16 16)⟩,⟨Z1357,(R Z4730 u127 127),Z1357,Z1357⟩,⟨(R u39 Z2001 39),(R Z5586 u127 127),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2660 120),Z6500,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4138,Z7708,(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2215,(R Z5737 u127 127),Z2215,Z2215⟩,⟨(R u113 Z2927 113),Z6742,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3335,Z7009,(R u65 Z26 65)⟩,⟨Z997,Z4346,Z997,Z997⟩,⟨Z1753,Z5340,Z1753,Z1753⟩,⟨(R u109 Z2363 109),Z6064,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3596,(R (R Z7299 u16 16) u80 80),(R u1 Z206 1)⟩,⟨(R u88 Z1181 88),(R Z4550 u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1871,(R Z5472 u127 127),Z1871,Z1871⟩,⟨(R u49 Z2525 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3795,(R (R Z7465 u16 16) u80 80),(R Z481 u12 12)⟩,⟨Z1383,Z5079,Z1383,Z1383⟩,⟨(R u120 Z2070 120),(R (R Z5622 u60 60) u124 124),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2756 u56 56),Z6560,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z696,Z4183,Z7756,Z696⟩,⟨(R u29 Z1507 29),Z5203,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2241,(R (R Z5786 u60 60) u124 124),Z2241,Z2241⟩,⟨(R Z2993 u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,(R (R Z7074 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u88 Z1026 88),Z4399,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1817 u103 103),Z5376,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 Z2421 109),Z6128,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z3644,(R (R Z7403 u16 16) u80 80),Z282⟩,⟨Z1254,Z4602,Z1254,Z1254⟩,⟨Z1947,(R Z5508 u127 127),Z1947,Z1947⟩,⟨(R u113 Z2557 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z512,Z3847,(R (R Z7486 u16 16) u80 80),Z512⟩,⟨Z1414,Z5104,Z1414,Z1414⟩,⟨Z2156,Z5658,Z2156,Z2156⟩,⟨Z2787,Z6612,Z2787,Z2787⟩⟩,⟨⟨(R Z773 u80 80),Z4216,(R Z7817 u64 64),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),Z5228,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u76 Z2277 76),(R Z5816 u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6838 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,Z7138,(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z4450,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,(R Z5411 u127 127),Z1833,Z1833⟩,⟨(R Z2483 u80 80),Z6204,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3708,(R (R Z7421 u16 16) u80 80),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1328,(R (R Z4682 u60 60) u124 124),Z1328,Z1328⟩,⟨Z1971,Z5545,Z1971,Z1971⟩,⟨(R u113 Z2605 113),Z6388,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z550,Z3879,Z7564,Z550⟩,⟨(R u29 Z1470 29),Z5141,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2184,(R Z5701 u127 127),Z2184,Z2184⟩,⟨(R u120 Z2877 120),(R Z6672 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z906,Z4258,Z906,Z906⟩,⟨(R Z1604 u127 127),Z5263,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2313 109),Z5938,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,Z6872,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3313 u124 124) u127 127),(R (R Z6940 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z971,Z4318,Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2335 45),Z6016,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u8 Z148 8),Z3542,Z7238,(R u8 Z148 8)⟩,⟨Z1140,Z4518,Z1140,Z1140⟩,⟨Z1858,Z5449,Z1858,Z1858⟩,⟨(R u113 Z2512 113),Z6288,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z406,Z3759,(R (R Z7453 u16 16) u80 80),Z406⟩,⟨Z1362,Z5058,Z1362,Z1362⟩,⟨(R u39 Z2031 39),(R Z5597 u127 127),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2688 49),Z6516,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4151,(R Z7722 u64 64),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2224,Z5745,Z2224,Z2224⟩,⟨Z2946,Z6770,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,(R Z7021 u64 64),(R u65 Z30 65)⟩,⟨Z1004,(R (R Z4359 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1761,Z5347,Z1761,Z1761⟩,⟨(R u45 Z2383 45),Z6076,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3616,(R (R Z7305 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1200,Z4563,Z1200,Z1200⟩,⟨(R u109 Z1906 109),(R Z5480 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2529 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u76 Z489 76),Z3811,(R (R Z7469 u16 16) u80 80),(R u76 Z489 76)⟩,⟨Z1394,(R Z5087 u127 127),Z1394,Z1394⟩,⟨(R u45 Z2089 45),(R (R Z5635 u60 60) u124 124),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2762 120),Z6572,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z719 u80 80),Z4190,Z7774,(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),Z5208,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2247,Z5797,Z2247,Z2247⟩,⟨Z2997,Z6803,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R (R Z7078 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1031,(R (R Z4410 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1821,(R Z5381 u127 127),Z1821,Z1821⟩,⟨(R (R Z2458 u16 16) u64 64),Z6148,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z293,Z3671,(R (R Z7407 u16 16) u80 80),Z293⟩,⟨(R u93 Z1286 93),(R (R Z4612 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1951,Z5523,Z1951,Z1951⟩,⟨(R u49 Z2576 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z535 u12 12),Z3854,Z7492,(R Z535 u12 12)⟩,⟨(R Z1434 u12 12),(R (R Z5112 u60 60) u124 124),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2160,Z5667,Z2160,Z2160⟩,⟨(R u39 Z2804 39),(R Z6628 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4231,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5234 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u76 Z2286 76),(R (R Z5850 u60 60) u124 124),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3051 u127 127),Z6842,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,Z7156,(R u1 Z101 1)⟩,⟨Z1095,(R (R Z4459 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1837,Z5424,Z1837,Z1837⟩,⟨(R Z2487 u80 80),Z6220,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z340,Z3718,(R (R Z7436 u16 16) u80 80),Z340⟩,⟨Z1337,(R Z4691 u127 127),Z1337,Z1337⟩,⟨Z1975,Z5554,Z1975,Z1975⟩,⟨(R u113 Z2615 113),Z6408,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z564,Z3883,Z7599,Z564⟩,⟨(R u29 Z1476 29),Z5146,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2188,Z5711,Z2188,Z2188⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6692,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z924,Z4273,Z924,Z924⟩,⟨(R (R Z1629 u16 16) u64 64),Z5272,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2317 109),Z5968,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,Z6888,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R (R Z6944 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z984,Z4326,Z984,Z984⟩,⟨Z1729,Z5318,Z1729,Z1729⟩,⟨(R u45 Z2339 45),Z6032,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3575,Z7242,(R u76 Z176 76)⟩,⟨Z1167,Z4529,Z1167,Z1167⟩,⟨Z1863,Z5457,Z1863,Z1863⟩,⟨(R u113 Z2516 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,(R (R Z7457 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1370,Z5067,Z1370,Z1370⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z5605 u60 60) u124 124),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2731,Z6527,Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4156,Z7735,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2232,(R Z5752 u127 127),Z2232,Z2232⟩,⟨(R Z2968 u60 60),(R (R Z6783 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3393,Z7061,Z35⟩,⟨(R u88 Z1016 88),Z4364,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u39 Z1770 39),(R Z5362 u127 127),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6092,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z247,Z3620,Z7363,Z247⟩,⟨(R u88 Z1232 88),Z4583,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1936,(R Z5493 u127 127),Z1936,Z1936⟩,⟨(R u113 Z2549 113),(R (R Z6323 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u76 Z497 76),Z3818,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u76 Z497 76)⟩,⟨Z1406,Z5092,Z1406,Z1406⟩,⟨(R u109 Z2116 109),(R Z5646 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2771 120),Z6588,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z724,Z4202,Z7780,Z724⟩,⟨(R u93 Z1531 93),Z5216,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5802,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3012,Z6812,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,Z7082,(R u65 Z67 65)⟩,⟨Z1035,(R Z4418 u127 127),Z1035,Z1035⟩,⟨Z1825,(R Z5389 u127 127),Z1825,Z1825⟩,⟨Z2466,(R Z6167 u64 64),Z2466,Z2466⟩⟩,⟨⟨(R Z297 u72 72),Z3677,(R (R Z7412 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1304,Z4651,Z1304,Z1304⟩,⟨Z1960,Z5530,Z1960,Z1960⟩,⟨(R u49 Z2586 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z541 76),Z3866,Z7516,(R u76 Z541 76)⟩,⟨(R u76 Z1442 76),Z5122,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2173,Z5675,Z2173,Z2173⟩,⟨(R u120 Z2820 120),Z6640,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4243 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5248,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2299 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6854,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R (R Z7193 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1114,Z4469,Z1114,Z1114⟩,⟨Z1846,Z5431,Z1846,Z1846⟩,⟨(R u49 Z2495 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3726,(R (R Z7441 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1347,Z4703,Z1347,Z1347⟩,⟨(R u39 Z1983 39),(R Z5571 u127 127),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2628,Z6424,Z2628,Z2628⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z3963 u60 60) u124 124),Z7688,(R u76 Z599 76)⟩,⟨(R u29 Z1483 29),Z5155,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2197,Z5719,Z2197,Z2197⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6704,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z933,Z4277,Z933,Z933⟩,⟨(R u88 Z1637 88),Z5280,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2321 109),Z5976,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z6897,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,Z6963,(R u65 Z22 65)⟩,⟨Z989,Z4332,Z989,Z989⟩,⟨Z1736,Z5330,Z1736,Z1736⟩,⟨(R u109 Z2359 109),(R (R Z6043 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3589,(R (R Z7293 u16 16) u80 80),(R Z190 u72 72)⟩,⟨(R Z1173 u24 24),(R (R Z4542 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1867,Z5462,Z1867,Z1867⟩,⟨(R u113 Z2521 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z465,Z3773,(R (R Z7461 u16 16) u80 80),Z465⟩,⟨Z1378,Z5073,Z1378,Z1378⟩,⟨(R u8 Z2045 8),(R (R Z5614 u60 60) u124 124),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2744,Z6544,Z2744,Z2744⟩⟩,⟨⟨Z671,Z4170,Z7745,Z671⟩,⟨(R u29 Z1503 29),Z5194,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2237,Z5777,Z2237,Z2237⟩,⟨Z2982,(R (R Z6787 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3410,(R (R Z7069 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u88 Z1021 88),Z4378,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1812 u103 103),(R (R Z5370 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6110 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3637,(R (R Z7398 u16 16) u80 80),(R u8 Z263 8)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4594,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1941,(R (R Z5500 u60 60) u124 124),Z1941,Z1941⟩,⟨(R u113 Z2553 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z501 76),Z3841,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u76 Z501 76)⟩,⟨Z1410,(R (R Z5099 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2136,Z5653,Z2136,Z2136⟩,⟨(R u120 Z2775 120),Z6602,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4210,Z7800,(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5221 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2270,Z5809,Z2270,Z2270⟩,⟨(R Z3021 u60 60),Z6830,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R Z7094 u64 64),(R u65 Z71 65)⟩,⟨(R u29 Z1057 29),Z4431,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1829,Z5403,Z1829,Z1829⟩,⟨Z2473,Z6184,Z2473,Z2473⟩⟩,⟨⟨(R u8 Z302 8),Z3684,(R (R Z7416 u16 16) u80 80),(R u8 Z302 8)⟩,⟨Z1321,(R (R Z4663 u60 60) u124 124),Z1321,Z1321⟩,⟨Z1966,Z5537,Z1966,Z1966⟩,⟨(R u49 Z2591 49),Z6366,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z545 76),Z3875,Z7527,(R u76 Z545 76)⟩,⟨(R u76 Z1453 76),Z5131,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2178,(R (R Z5690 u60 60) u124 124),Z2178,Z2178⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6656,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z883,(R Z4250 u127 127),Z883,Z883⟩,⟨(R u93 Z1582 93),(R Z5257 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2303 45),(R Z5868 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,(R Z6862 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R (R Z7198 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),Z4494,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,Z5437,Z1850,Z1850⟩,⟨(R u49 Z2502 49),Z6256,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3733,(R (R Z7445 u16 16) u80 80),(R u8 Z357 8)⟩,⟨Z1353,(R (R Z4724 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u39 Z1996 39),(R (R Z5578 u60 60) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2651 u56 56),Z6440,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u76 Z606 76),Z4126,Z7697,(R u76 Z606 76)⟩,⟨(R u93 Z1487 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2205,(R Z5724 u127 127),Z2205,Z2205⟩,⟨(R u49 Z2895 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z953,Z4288,Z953,Z953⟩,⟨(R u88 Z1650 88),(R (R Z5295 u60 60) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2326 109),Z5996,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3233 u64 64),(R (R Z6917 u16 16) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3305 120),(R (R Z6937 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z967,Z4306,Z967,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5304 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2332 45),Z6006,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3536,Z7208,(R u65 Z130 65)⟩,⟨(R u88 Z1133 88),Z4508,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1855,Z5443,Z1855,Z1855⟩,⟨(R u113 Z2509 113),Z6276,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3741,(R (R Z7450 u16 16) u80 80),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1358,(R Z4731 u127 127),Z1358,Z1358⟩,⟨(R u39 Z2002 39),Z5588,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2673 120),Z6504,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4142,Z7709,(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1492 93),Z5176,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2217,(R (R Z5740 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u113 Z2928 113),(R Z6747 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3337,Z7010,(R u65 Z27 65)⟩,⟨Z998,Z4350,Z998,Z998⟩,⟨Z1755,Z5342,Z1755,Z1755⟩,⟨(R u109 Z2364 109),Z6068,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3613,(R (R Z7300 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u88 Z1182 88),(R Z4551 u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5475,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2526 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3797,(R (R Z7466 u16 16) u80 80),(R Z483 u12 12)⟩,⟨Z1386,Z5083,Z1386,Z1386⟩,⟨(R u120 Z2073 120),Z5623,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2757 u56 56),Z6561,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z714,(R Z4186 u127 127),Z7769,Z714⟩,⟨(R u29 Z1508 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2242,(R (R (R Z5787 u60 60) u124 124) u127 127),Z2242,Z2242⟩,⟨(R Z2994 u124 124),Z6793,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3422,(R (R Z7075 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u88 Z1027 88),Z4402,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1818,Z5377,Z1818,Z1818⟩,⟨Z2435,Z6132,Z2435,Z2435⟩⟩,⟨⟨Z283,Z3647,(R (R Z7404 u16 16) u80 80),Z283⟩,⟨(R u29 Z1255 29),Z4603,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,Z5516,Z1948,Z1948⟩,⟨(R u113 Z2558 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z525,Z3848,(R (R (R Z7487 u16 16) u64 64) u80 80),Z525⟩,⟨Z1415,Z5108,Z1415,Z1415⟩,⟨Z2157,(R (R Z5660 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u39 Z2801 39),Z6616,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z774 u80 80),Z4218,Z7820,(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),Z5229,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2279,(R (R Z5840 u60 60) u124 124),Z2279,Z2279⟩,⟨(R (R Z3047 u124 124) u127 127),Z6839,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,Z7143,(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z4451,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R (R Z5415 u60 60) u124 124),Z1834,Z1834⟩,⟨(R Z2484 u80 80),Z6208,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3710,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1330,(R (R Z4683 u60 60) u124 124),Z1330,Z1330⟩,⟨Z1972,Z5546,Z1972,Z1972⟩,⟨(R u113 Z2612 113),Z6389,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z551,Z3880,Z7582,Z551⟩,⟨(R u29 Z1473 29),Z5142,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2185,(R (R Z5705 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u120 Z2878 120),Z6676,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z907,Z4262,Z907,Z907⟩,⟨Z1606,(R (R Z5265 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u109 Z2314 109),Z5956,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,(R Z6873 u64 64),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R (R Z6941 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z979,Z4319,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5312 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2336 45),Z6020,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3543,Z7239,(R u8 Z160 8)⟩,⟨Z1146,Z4519,Z1146,Z1146⟩,⟨Z1859,(R (R Z5451 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2513 113),(R Z6292 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3761,(R (R Z7454 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1365,Z5062,Z1365,Z1365⟩,⟨(R u39 Z2032 39),Z5598,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2693 49),Z6520,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4152,Z7730,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5182 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2225,(R Z5746 u127 127),Z2225,Z2225⟩,⟨Z2952,(R (R Z6779 u16 16) u80 80),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R (R Z7038 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1005,(R (R Z4360 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1762,Z5353,Z1762,Z1762⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6080,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨(R u88 Z1228 88),(R (R Z4578 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1920 u103 103),Z5488,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z491,Z3813,(R (R Z7470 u16 16) u80 80),Z491⟩,⟨Z1395,Z5089,Z1395,Z1395⟩,⟨(R u45 Z2095 45),Z5638,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2763 120),Z6576,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z720 u80 80),Z4194,(R Z7775 u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),Z5210,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2253,(R (R Z5799 u60 60) u124 124),Z2253,Z2253⟩,⟨(R Z2998 u124 124),(R Z6805 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R (R Z7079 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u88 Z1032 88),(R (R Z4411 u60 60) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1822,Z5383,Z1822,Z1822⟩,⟨(R (R Z2459 u16 16) u64 64),Z6156,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z3672,(R (R Z7408 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R u93 Z1287 93),Z4615,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1954,Z5525,Z1954,Z1954⟩,⟨(R u49 Z2577 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z536 u12 12),Z3855,Z7495,(R Z536 u12 12)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5113,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2162,(R (R Z5669 u60 60) u124 124),Z2162,Z2162⟩,⟨(R u39 Z2807 39),Z6630,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4234,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5242,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2289 u124 124),(R (R (R Z5851 u60 60) u124 124) u127 127),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3105,Z6848,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R (R Z7188 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1101,(R (R Z4460 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1838,Z5425,Z1838,Z1838⟩,⟨(R u49 Z2490 49),Z6224,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z343,Z3719,(R (R Z7437 u16 16) u80 80),Z343⟩,⟨Z1343,(R (R Z4698 u60 60) u124 124),Z1343,Z1343⟩,⟨Z1976,(R (R Z5556 u60 60) u124 124),Z1976,Z1976⟩,⟨(R u113 Z2616 113),Z6412,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z593 76),Z3884,Z7620,(R u76 Z593 76)⟩,⟨(R u29 Z1477 29),(R Z5147 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6696,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z930,Z4274,Z930,Z930⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5274 u60 60) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2318 109),(R (R Z5969 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,Z6892,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3323,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z985,Z4327,Z985,Z985⟩,⟨Z1730,Z5322,Z1730,Z1730⟩,⟨(R u109 Z2356 109),Z6036,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u76 Z181 76),Z3581,Z7258,(R u76 Z181 76)⟩,⟨(R Z1169 u24 24),Z4532,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1864,Z5458,Z1864,Z1864⟩,⟨(R u113 Z2517 113),(R (R Z6297 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,(R (R Z7458 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1374,Z5068,Z1374,Z1374⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5606,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2734,Z6528,Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4163,Z7741,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1500,Z1500⟩,⟨Z2233,(R (R Z5758 u60 60) u124 124),Z2233,Z2233⟩,⟨(R Z2970 u60 60),(R (R Z6784 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,Z7066,(R u1 Z36 1)⟩,⟨Z1017,(R Z4366 u127 127),Z1017,Z1017⟩,⟨Z1789,Z5363,Z1789,Z1789⟩,⟨(R u45 Z2394 45),Z6096,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z259 8),Z3632,Z7370,(R u8 Z259 8)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4584,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1937,Z5494,Z1937,Z1937⟩,⟨(R u113 Z2550 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z498 76),Z3823,(R (R Z7474 u16 16) u80 80),(R u76 Z498 76)⟩,⟨Z1407,Z5095,Z1407,Z1407⟩,⟨(R u109 Z2121 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2772 120),Z6592,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z745 u16 16),Z4203,Z7785,(R Z745 u16 16)⟩,⟨(R u93 Z1532 93),Z5217,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5804 u60 60) u124 124),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3015,Z6815,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z7084,(R u65 Z68 65)⟩,⟨Z1039,Z4422,Z1039,Z1039⟩,⟨Z1826,Z5397,Z1826,Z1826⟩,⟨Z2467,(R (R Z6173 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z298,Z3679,(R (R Z7413 u16 16) u80 80),Z298⟩,⟨Z1307,Z4655,Z1307,Z1307⟩,⟨Z1961,(R Z5531 u127 127),Z1961,Z1961⟩,⟨(R u49 Z2588 49),Z6352,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z542 76),Z3868,Z7518,(R u76 Z542 76)⟩,⟨(R u76 Z1445 76),(R (R Z5124 u60 60) u124 124),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2174,(R (R Z5677 u60 60) u124 124),Z2174,Z2174⟩,⟨(R (R Z2839 u103 103) u127 127),Z6644,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4244 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5253,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2300 45),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6856,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R (R Z7194 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z1116 u24 24),Z4470,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1847,Z5432,Z1847,Z1847⟩,⟨(R u49 Z2496 49),Z6240,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3729,(R (R Z7442 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1348,(R Z4706 u127 127),Z1348,Z1348⟩,⟨(R u39 Z1984 39),Z5572,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2644,Z6428,Z2644,Z2644⟩⟩,⟨⟨(R u76 Z600 76),Z4122,Z7690,(R u76 Z600 76)⟩,⟨(R u93 Z1484 93),Z5158,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2198,Z5720,Z2198,Z2198⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6708 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z934,Z4278,Z934,Z934⟩,⟨(R u88 Z1641 88),(R (R Z5282 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2322 109),Z5980,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3228,(R (R Z6902 u16 16) u80 80),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z6967,(R u65 Z23 65)⟩,⟨Z991,Z4334,Z991,Z991⟩,⟨Z1737,Z5333,Z1737,Z1737⟩,⟨(R u109 Z2360 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z194,Z3591,(R (R Z7294 u16 16) u80 80),Z194⟩,⟨(R u88 Z1175 88),(R (R Z4543 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1868,(R Z5463 u127 127),Z1868,Z1868⟩,⟨Z2522,(R (R Z6309 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z469,Z3774,(R (R Z7462 u16 16) u80 80),Z469⟩,⟨Z1380,Z5076,Z1380,Z1380⟩,⟨(R u8 Z2048 8),Z5615,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2753,Z6548,Z2753,Z2753⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4178 u60 60) u124 124),(R Z7747 u64 64),(R Z692 u16 16)⟩,⟨(R u29 Z1504 29),Z5196,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2238,(R Z5778 u127 127),Z2238,Z2238⟩,⟨Z2989,(R (R Z6788 u16 16) u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,(R (R Z7071 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u88 Z1022 88),Z4386,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1813 u103 103),(R Z5372 u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2398 45),(R (R Z6111 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z264,Z3639,(R (R Z7400 u16 16) u80 80),Z264⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4595,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1943,(R Z5502 u127 127),Z1943,Z1943⟩,⟨(R u113 Z2554 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z502,Z3842,(R (R Z7480 u16 16) u80 80),Z502⟩,⟨Z1411,Z5100,Z1411,Z1411⟩,⟨Z2150,Z5654,Z2150,Z2150⟩,⟨(R u120 Z2776 120),Z6604,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z750,Z4211,Z7801,Z750⟩,⟨(R u93 Z1536 93),Z5223,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u76 Z2272 76),(R Z5810 u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3023 u60 60),Z6831,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z7101,Z88⟩,⟨Z1065,Z4434,Z1065,Z1065⟩,⟨Z1830,(R (R Z5405 u60 60) u124 124),Z1830,Z1830⟩,⟨Z2475,Z6192,Z2475,Z2475⟩⟩,⟨⟨(R u8 Z303 8),Z3686,(R (R Z7417 u16 16) u80 80),(R u8 Z303 8)⟩,⟨Z1322,(R (R Z4664 u60 60) u124 124),Z1322,Z1322⟩,⟨Z1967,(R (R Z5539 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2602 113),Z6368,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z546 76),Z3876,Z7553,(R u76 Z546 76)⟩,⟨(R u76 Z1456 76),Z5133,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2180,Z5693,Z2180,Z2180⟩,⟨(R u120 Z2874 120),Z6660,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z894,(R Z4251 u127 127),Z894,Z894⟩,⟨(R u93 Z1590 93),Z5259,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2304 45),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3176,Z6863,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R (R Z7199 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z1121 u24 24),(R (R Z4502 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1851,Z5438,Z1851,Z1851⟩,⟨(R u49 Z2505 49),Z6260,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3735,(R (R Z7446 u16 16) u80 80),(R u8 Z360 8)⟩,⟨Z1354,(R (R (R Z4726 u60 60) u124 124) u127 127),Z1354,Z1354⟩,⟨(R u39 Z1998 39),(R Z5580 u127 127),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2652 u60 60),Z6444,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4130,Z7699,(R u76 Z607 76)⟩,⟨(R u93 Z1488 93),Z5163,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2209,Z5732,Z2209,Z2209⟩,⟨(R u49 Z2908 49),Z6734,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z958,Z4294,Z958,Z958⟩,⟨(R Z1655 u80 80),Z5296,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2328 109),Z5998,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3234 u64 64),(R (R Z6932 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3306,(R (R Z6938 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z969,(R Z4310 u127 127),Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5306 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2333 45),Z6008,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z141,Z3538,Z7209,Z141⟩,⟨(R u88 Z1134 88),(R Z4511 u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1856,Z5444,Z1856,Z1856⟩,⟨(R u113 Z2510 113),Z6280,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3756,(R (R Z7451 u16 16) u80 80),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1359,(R Z4732 u127 127),Z1359,Z1359⟩,⟨(R u39 Z2003 39),Z5593,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2678 u124 124),Z6508,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u76 Z615 76),Z4146,Z7712,(R u76 Z615 76)⟩,⟨(R u93 Z1493 93),(R Z5177 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2220,(R Z5742 u127 127),Z2220,Z2220⟩,⟨(R u113 Z2933 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3339,Z7011,(R u65 Z28 65)⟩,⟨Z999,Z4352,Z999,Z999⟩,⟨Z1759,Z5343,Z1759,Z1759⟩,⟨(R u109 Z2365 109),Z6072,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,(R (R Z7301 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1184 88),Z4555,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5476,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2527 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3799,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u76 Z486 76)⟩,⟨Z1388,(R (R Z5085 u60 60) u124 124),Z1388,Z1388⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5624 u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2758 u56 56),Z6564,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z715,(R Z4187 u127 127),Z7770,Z715⟩,⟨(R u29 Z1509 29),Z5206,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2243,(R Z5788 u127 127),Z2243,Z2243⟩,⟨(R Z2995 u124 124),Z6795,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3424,(R (R Z7076 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u88 Z1028 88),Z4404,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1819,(R (R Z5379 u60 60) u124 124),Z1819,Z1819⟩,⟨(R Z2456 u64 64),Z6136,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z290,Z3649,(R (R Z7405 u16 16) u80 80),Z290⟩,⟨(R u29 Z1261 29),Z4604,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1949,(R (R Z5518 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2574,(R (R Z6341 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z530,Z3849,(R (R (R Z7488 u16 16) u64 64) u80 80),Z530⟩,⟨Z1418,Z5109,Z1418,Z1418⟩,⟨Z2158,Z5661,Z2158,Z2158⟩,⟨Z2802,Z6620,Z2802,Z2802⟩⟩,⟨⟨Z776,Z4219,Z7821,Z776⟩,⟨(R u29 Z1556 29),Z5230,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u76 Z2281 76),(R (R Z5844 u60 60) u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6840,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,Z7146,(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z4452,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R (R (R Z5416 u60 60) u124 124) u127 127),Z1835,Z1835⟩,⟨(R Z2485 u80 80),Z6212,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z314,Z3712,(R (R Z7434 u16 16) u80 80),Z314⟩,⟨Z1333,(R (R Z4684 u60 60) u124 124),Z1333,Z1333⟩,⟨Z1973,(R (R Z5548 u60 60) u124 124),Z1973,Z1973⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z555,Z3881,(R Z7587 u64 64),Z555⟩,⟨(R u29 Z1474 29),Z5143,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2186,(R (R (R Z5706 u60 60) u124 124) u127 127),Z2186,Z2186⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6680,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z920,Z4266,Z920,Z920⟩,⟨(R (R Z1627 u16 16) u24 24),Z5266,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2315 109),Z5960,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3197,Z6885,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3318,(R (R Z6942 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z980,Z4322,Z980,Z980⟩,⟨Z1712,Z5314,Z1712,Z1712⟩,⟨(R u45 Z2337 45),Z6024,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z165 u12 12),Z3564,Z7240,(R Z165 u12 12)⟩,⟨Z1148,Z4520,Z1148,Z1148⟩,⟨Z1860,(R Z5453 u127 127),Z1860,Z1860⟩,⟨(R u113 Z2514 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z429,Z3762,(R (R Z7455 u16 16) u80 80),Z429⟩,⟨Z1368,Z5064,Z1368,Z1368⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5599,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u49 Z2694 49),Z6524,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4154,Z7733,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2229,(R (R Z5750 u60 60) u124 124),Z2229,Z2229⟩,⟨Z2956,(R (R Z6780 u16 16) u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R (R Z7053 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1009,Z4362,Z1009,Z1009⟩,⟨Z1763,Z5358,Z1763,Z1763⟩,⟨(R u45 Z2385 45),Z6084,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3618,Z7323,(R u65 Z233 65)⟩,⟨(R u88 Z1229 88),(R (R Z4579 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1924,Z5489,Z1924,Z1924⟩,⟨(R u49 Z2531 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z495,Z3814,(R (R Z7471 u16 16) u80 80),Z495⟩,⟨Z1396,Z5090,Z1396,Z1396⟩,⟨(R u109 Z2110 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2764 120),Z6580,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4195,Z7776,(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),Z5211,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2263 u60 60),Z5800,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2999,Z6807,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R (R Z7080 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u88 Z1033 88),(R (R Z4412 u60 60) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1823,Z5385,Z1823,Z1823⟩,⟨(R (R Z2460 u16 16) u64 64),Z6160,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z295 u72 72),Z3674,(R (R Z7409 u16 16) u80 80),(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),Z4616,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1956,Z5527,Z1956,Z1956⟩,⟨(R u49 Z2578 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z537 u12 12),Z3857,Z7498,(R Z537 u12 12)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5114 u127 127),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2165,(R Z5671 u127 127),Z2165,Z2165⟩,⟨(R Z2809 u56 56),Z6632,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4241 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2297 45),(R Z5852 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6849,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R (R Z7189 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1102,Z4463,Z1102,Z1102⟩,⟨Z1840,Z5426,Z1840,Z1840⟩,⟨(R u49 Z2491 49),Z6228,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3721,(R (R Z7438 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1344,(R (R Z4699 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u39 Z1978 39),(R (R Z5569 u60 60) u124 124),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2617 113),Z6416,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z594 76),Z3885,(R Z7622 u64 64),(R u76 Z594 76)⟩,⟨(R u29 Z1480 29),Z5150,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2193,(R (R Z5714 u60 60) u124 124),Z2193,Z2193⟩,⟨(R u120 Z2883 120),(R Z6700 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z931,Z4275,Z931,Z931⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5278,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2319 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,Z6893,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R Z6958 u64 64),(R u65 Z20 65)⟩,⟨Z986,Z4330,Z986,Z986⟩,⟨Z1733,(R (R Z5324 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u109 Z2357 109),Z6040,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3582,Z7265,(R u76 Z182 76)⟩,⟨(R Z1171 u24 24),Z4534,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1865,Z5459,Z1865,Z1865⟩,⟨(R u113 Z2518 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3767,(R (R Z7459 u16 16) u80 80),Z455⟩,⟨Z1375,(R (R Z5070 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2041,(R Z5607 u127 127),Z2041,Z2041⟩,⟨Z2742,Z6536,Z2742,Z2742⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4164,Z7742,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5192 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2235,(R (R Z5771 u60 60) u124 124),Z2235,Z2235⟩,⟨Z2978,(R (R Z6785 u16 16) u80 80),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,(R Z7067 u64 64),(R u1 Z37 1)⟩,⟨Z1018,Z4370,Z1018,Z1018⟩,⟨Z1799,Z5366,Z1799,Z1799⟩,⟨(R u45 Z2395 45),(R Z6100 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3633,Z7375,(R u8 Z261 8)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z4587 u127 127),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1938,(R (R Z5496 u60 60) u124 124),Z1938,Z1938⟩,⟨(R u113 Z2551 113),(R (R Z6325 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z499 76),Z3830,(R (R Z7476 u16 16) u80 80),(R u76 Z499 76)⟩,⟨Z1408,Z5096,Z1408,Z1408⟩,⟨(R u109 Z2122 109),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2773 120),Z6596,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4206,Z7794,(R Z746 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5806 u127 127),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3016,(R Z6817 u64 64),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,Z7089,(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z4426,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z5398,Z1827,Z1827⟩,⟨Z2469,(R (R Z6176 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z299 u72 72),Z3680,(R (R Z7414 u16 16) u80 80),(R Z299 u72 72)⟩,⟨Z1315,Z4656,Z1315,Z1315⟩,⟨Z1962,Z5533,Z1962,Z1962⟩,⟨(R u49 Z2589 49),Z6360,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z543 76),Z3873,Z7520,(R u76 Z543 76)⟩,⟨(R u76 Z1447 76),(R Z5126 u127 127),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2176,Z5678,Z2176,Z2176⟩,⟨(R u120 Z2867 120),Z6648,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4247,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2301 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6857,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3508,(R (R Z7195 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z1117 u24 24),Z4472,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,Z5433,Z1848,Z1848⟩,⟨(R u49 Z2499 49),Z6244,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3730,(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1350,(R (R Z4722 u60 60) u124 124),Z1350,Z1350⟩,⟨(R u39 Z1987 39),(R (R Z5574 u60 60) u124 124),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6432,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z601 76),Z4123,Z7691,(R u76 Z601 76)⟩,⟨(R u93 Z1485 93),Z5159,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2199,(R (R Z5722 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u120 Z2887 120),(R Z6712 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z936,Z4280,Z936,Z936⟩,⟨(R u88 Z1643 88),Z5283,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2323 109),Z5988,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3229,Z6907,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,Z6990,(R u65 Z24 65)⟩,⟨Z992,Z4342,Z992,Z992⟩,⟨Z1749,Z5335,Z1749,Z1749⟩,⟨(R u109 Z2361 109),Z6052,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3593,(R (R Z7297 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u88 Z1179 88),(R (R Z4544 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1869,Z5468,Z1869,Z1869⟩,⟨(R u49 Z2523 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z476,Z3793,(R (R Z7463 u16 16) u80 80),Z476⟩,⟨Z1381,Z5077,Z1381,Z1381⟩,⟨Z2067,(R Z5616 u127 127),Z2067,Z2067⟩,⟨Z2754,Z6552,Z2754,Z2754⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4179 u60 60) u124 124),Z7748,(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),Z5197,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2239,(R (R Z5780 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2990,(R (R Z6790 u16 16) u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R (R Z7072 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1023,Z4387,Z1023,Z1023⟩,⟨(R Z1814 u103 103),Z5373,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2409 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z267,Z3641,(R (R Z7401 u16 16) u80 80),Z267⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4596,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1945,(R (R Z5506 u60 60) u124 124),Z1945,Z1945⟩,⟨(R u113 Z2555 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z504,Z3843,(R (R Z7481 u16 16) u80 80),Z504⟩,⟨Z1412,(R Z5101 u127 127),Z1412,Z1412⟩,⟨Z2151,Z5656,Z2151,Z2151⟩,⟨Z2780,Z6606,Z2780,Z2780⟩⟩,⟨⟨(R Z771 u80 80),Z4212,Z7803,(R Z771 u80 80)⟩,⟨Z1552,Z5224,Z1552,Z1552⟩,⟨Z2273,(R (R Z5814 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3041,Z6833,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z7120,(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z4435,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R Z5407 u127 127),Z1831,Z1831⟩,⟨Z2478,Z6196,Z2478,Z2478⟩⟩,⟨⟨(R u8 Z305 8),Z3688,(R (R Z7418 u16 16) u80 80),(R u8 Z305 8)⟩,⟨Z1323,Z4667,Z1323,Z1323⟩,⟨Z1968,Z5540,Z1968,Z1968⟩,⟨(R u113 Z2603 113),Z6376,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z547 76),Z3877,Z7554,(R u76 Z547 76)⟩,⟨(R Z1461 u124 124),(R (R Z5135 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2182,(R Z5697 u127 127),Z2182,Z2182⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6664,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z900,Z4253,Z900,Z900⟩,⟨(R u93 Z1591 93),Z5261,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2306 45),Z5874,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3181 u64 64),Z6867,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3530,(R (R Z7200 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u88 Z1122 88),(R (R Z4503 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1852,(R (R Z5440 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2506 113),Z6264,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3737,(R (R Z7447 u16 16) u80 80),(R u8 Z366 8)⟩,⟨Z1355,(R (R (R Z4727 u60 60) u124 124) u127 127),Z1355,Z1355⟩,⟨(R u39 Z1999 39),(R (R Z5584 u60 60) u124 124),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6448 u64 64),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z611 76),Z4131,Z7705,(R u76 Z611 76)⟩,⟨(R u93 Z1489 93),(R Z5164 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2210,(R (R Z5735 u60 60) u124 124),Z2210,Z2210⟩,⟨Z2916,Z6735,Z2916,Z2916⟩⟩,⟨⟨Z959,(R (R Z4302 u60 60) u124 124),Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5298,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2329,Z6000,Z2329,Z2329⟩,⟨(R Z3235 u64 64),(R (R Z6933 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z3310 120),(R (R Z6939 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z970,Z4314,Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5310 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2334 45),Z6012,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z147 8),Z3540,Z7218,(R u8 Z147 8)⟩,⟨(R u88 Z1137 88),Z4515,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1857,Z5447,Z1857,Z1857⟩,⟨(R u113 Z2511 113),Z6284,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3758,(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1360,Z5057,Z1360,Z1360⟩,⟨Z2030,(R (R Z5595 u60 60) u124 124),Z2030,Z2030⟩,⟨(R u49 Z2682 49),Z6512,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4148,Z7720,(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1494 93),Z5178,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2223,(R (R Z5744 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2942,Z6766,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,(R Z7015 u64 64),(R u65 Z29 65)⟩,⟨Z1003,(R (R Z4358 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1760,Z5346,Z1760,Z1760⟩,⟨Z2382,Z6074,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z226 65),Z3615,(R (R Z7304 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1193,Z4556,Z1193,Z1193⟩,⟨(R u109 Z1905 109),(R (R Z5478 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2528 49),(R (R Z6317 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u76 Z488 76),Z3800,(R (R Z7468 u16 16) u80 80),(R u76 Z488 76)⟩,⟨Z1391,Z5086,Z1391,Z1391⟩,⟨(R u45 Z2084 45),Z5633,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2760 u56 56),(R Z6568 u64 64),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4188 u127 127),Z7771,(R Z718 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5207 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2244,Z5796,Z2244,Z2244⟩,⟨(R Z2996 u124 124),Z6800,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3427,(R (R Z7077 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1029,(R (R Z4409 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1820,Z5380,Z1820,Z1820⟩,⟨(R Z2457 u16 16),Z6140,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z291,Z3652,(R (R Z7406 u16 16) u80 80),Z291⟩,⟨(R u93 Z1281 93),(R (R Z4611 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1950,Z5521,Z1950,Z1950⟩,⟨Z2575,(R (R Z6342 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z531,Z3850,Z7490,Z531⟩,⟨Z1424,Z5110,Z1424,Z1424⟩,⟨Z2159,(R Z5662 u127 127),Z2159,Z2159⟩,⟨(R u39 Z2803 39),Z6624,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z830,Z4227,Z7830,Z830⟩,⟨(R u29 Z1557 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u76 Z2283 76),(R Z5846 u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6841,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R Z7151 u64 64),(R u1 Z100 1)⟩,⟨Z1091,(R (R Z4458 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1836,(R Z5417 u127 127),Z1836,Z1836⟩,⟨(R Z2486 u80 80),Z6216,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u39 Z320 39),Z3716,(R (R Z7435 u16 16) u80 80),(R u39 Z320 39)⟩,⟨Z1335,Z4687,Z1335,Z1335⟩,⟨Z1974,Z5552,Z1974,Z1974⟩,⟨(R u113 Z2614 113),Z6396,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z557,Z3882,Z7598,Z557⟩,⟨(R u29 Z1475 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2187,(R Z5707 u127 127),Z2187,Z2187⟩,⟨(R u120 Z2880 120),(R Z6688 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z923,Z4270,Z923,Z923⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5267 u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2316 109),Z5964,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3202,(R (R Z6886 u16 16) u80 80),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R (R Z6943 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z983,Z4325,Z983,Z983⟩,⟨Z1723,Z5317,Z1723,Z1723⟩,⟨(R u45 Z2338 45),(R Z6028 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u76 Z175 76),Z3566,Z7241,(R u76 Z175 76)⟩,⟨Z1161,Z4527,Z1161,Z1161⟩,⟨Z1862,Z5455,Z1862,Z1862⟩,⟨(R u113 Z2515 113),(R (R Z6295 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R (R Z7456 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1369,Z5066,Z1369,Z1369⟩,⟨(R u39 Z2035 39),Z5603,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2713 113),Z6525,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4155,Z7734,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),(R Z5186 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2230,(R (R (R Z5751 u60 60) u124 124) u127 127),Z2230,Z2230⟩,⟨Z2965,(R (R Z6782 u16 16) u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,Z7059,(R u65 Z34 65)⟩,⟨(R Z1010 u24 24),Z4363,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1765,(R (R Z5360 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u45 Z2386 45),Z6088,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z244,Z3619,Z7362,Z244⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z4580 u60 60) u124 124),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1930,(R (R Z5491 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u49 Z2532 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3817,(R (R Z7472 u16 16) u80 80),(R u76 Z496 76)⟩,⟨Z1401,Z5091,Z1401,Z1401⟩,⟨(R u109 Z2115 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2769,Z6584,Z2769,Z2769⟩⟩,⟨⟨Z722,Z4198,Z7779,Z722⟩,⟨(R u93 Z1530 93),Z5213,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z5801 u127 127),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3011,Z6809,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R u88 Z1034 88),Z4415,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1824,(R (R Z5387 u60 60) u124 124),Z1824,Z1824⟩,⟨(R (R Z2461 u16 16) u64 64),Z6164,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),Z3675,(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),(R Z4619 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,(R (R Z5529 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u49 Z2579 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z539 76),Z3861,(R Z7500 u64 64),(R u76 Z539 76)⟩,⟨Z1440,Z5117,Z1440,Z1440⟩,⟨Z2171,Z5673,Z2171,Z2171⟩,⟨(R u120 Z2817 120),Z6636,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4242 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5246 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2298 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6850,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3503,(R (R Z7192 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1113,(R Z4466 u127 127),Z1113,Z1113⟩,⟨Z1845,(R (R Z5428 u60 60) u124 124),Z1845,Z1845⟩,⟨(R u49 Z2492 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3725,(R (R Z7439 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1346,(R (R Z4700 u60 60) u124 124),Z1346,Z1346⟩,⟨(R u39 Z1980 39),Z5570,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2626,Z6420,Z2626,Z2626⟩⟩,⟨⟨(R u76 Z595 76),Z3886,Z7630,(R u76 Z595 76)⟩,⟨(R u29 Z1481 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2196,(R Z5716 u127 127),Z2196,Z2196⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6701,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z932,Z4276,Z932,Z932⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5279,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2320 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,Z6894,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z6962,(R u65 Z21 65)⟩,⟨Z988,Z4331,Z988,Z988⟩,⟨Z1735,Z5329,Z1735,Z1735⟩,⟨(R u109 Z2358 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u76 Z187 76),Z3585,Z7269,(R u76 Z187 76)⟩,⟨(R Z1172 u24 24),(R (R Z4541 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1866,(R (R Z5461 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2519 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3769,(R (R (R Z7460 u16 16) u64 64) u80 80),Z459⟩,⟨Z1377,(R Z5072 u127 127),Z1377,Z1377⟩,⟨(R u8 Z2043 8),Z5611,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2743,Z6540,Z2743,Z2743⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4167,Z7743,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5193,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2236,(R (R Z5776 u60 60) u124 124),Z2236,Z2236⟩,⟨Z2979,(R (R Z6786 u16 16) u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,(R (R Z7068 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u88 Z1020 88),Z4374,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1800,Z5368,Z1800,Z1800⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6104,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3635,Z7395,(R u8 Z262 8)⟩,⟨(R u88 Z1238 88),(R Z4588 u127 127),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1940,(R Z5498 u127 127),Z1940,Z1940⟩,⟨(R u113 Z2552 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3837,(R (R Z7477 u16 16) u80 80),(R u76 Z500 76)⟩,⟨Z1409,Z5097,Z1409,Z1409⟩,⟨Z2133,(R Z5652 u127 127),Z2133,Z2133⟩,⟨(R u120 Z2774 120),(R Z6600 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4207,Z7797,(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),Z5220,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2269,(R (R Z5808 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3018,Z6829,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,Z7092,(R u65 Z70 65)⟩,⟨(R u29 Z1051 29),Z4427,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,(R (R Z5400 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2472,Z6180,Z2472,Z2472⟩⟩,⟨⟨Z300,Z3682,(R (R Z7415 u16 16) u80 80),Z300⟩,⟨Z1316,(R (R Z4662 u60 60) u124 124),Z1316,Z1316⟩,⟨Z1963,Z5535,Z1963,Z1963⟩,⟨(R u49 Z2590 49),Z6364,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z544 76),Z3874,(R Z7521 u64 64),(R u76 Z544 76)⟩,⟨(R u76 Z1451 76),Z5127,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2177,(R Z5679 u127 127),Z2177,Z2177⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6652 u64 64),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4248,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5256,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6858,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,(R (R Z7196 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z1118 u24 24),Z4475,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1849,Z5436,Z1849,Z1849⟩,⟨(R u49 Z2500 49),Z6252,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3732,(R (R Z7444 u16 16) u80 80),(R u8 Z354 8)⟩,⟨Z1352,(R (R Z4723 u60 60) u124 124),Z1352,Z1352⟩,⟨(R u39 Z1989 39),(R Z5576 u127 127),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6436,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z605 76),Z4124,Z7694,(R u76 Z605 76)⟩,⟨(R u93 Z1486 93),Z5160,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2203,Z5723,Z2203,Z2203⟩,⟨Z2893,(R (R Z6716 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z941,Z4286,Z941,Z941⟩,⟨(R u88 Z1647 88),(R Z5284 u127 127),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2325 109),Z5992,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3232 u64 64),Z6908,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,Z7002,(R u65 Z25 65)⟩,⟨Z993,Z4343,Z993,Z993⟩,⟨Z1750,Z5338,Z1750,Z1750⟩,⟨(R u109 Z2362 109),Z6060,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3595,(R (R Z7298 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u88 Z1180 88),Z4547,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1870,(R (R Z5470 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u49 Z2524 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z478,Z3794,(R (R Z7464 u16 16) u80 80),Z478⟩,⟨Z1382,Z5078,Z1382,Z1382⟩,⟨(R u120 Z2068 120),Z5620,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2755 u56 56),Z6556,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4180 u60 60) u124 124),Z7751,(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),Z5198,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2240,(R Z5782 u127 127),Z2240,Z2240⟩,⟨Z2991,(R (R Z6791 u16 16) u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R (R Z7073 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1024,Z4395,Z1024,Z1024⟩,⟨Z1815,Z5375,Z1815,Z1815⟩,⟨(R u109 Z2412 109),Z6120,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z281,Z3642,(R (R Z7402 u16 16) u80 80),Z281⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4599,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1946,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2556 113),(R (R Z6337 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z510,Z3845,(R (R Z7484 u16 16) u80 80),Z510⟩,⟨Z1413,Z5103,Z1413,Z1413⟩,⟨Z2152,Z5657,Z2152,Z2152⟩,⟨Z2785,Z6608,Z2785,Z2785⟩⟩,⟨⟨(R Z772 u80 80),Z4215,Z7805,(R Z772 u80 80)⟩,⟨Z1553,Z5225,Z1553,Z1553⟩,⟨(R u76 Z2275 76),(R (R (R Z5815 u60 60) u124 124) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3045,Z6837,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,Z7122,(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z4443,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R (R Z5409 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2482,Z6200,Z2482,Z2482⟩⟩,⟨⟨(R u8 Z308 8),Z3707,(R (R Z7419 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z1327,(R Z4671 u127 127),Z1327,Z1327⟩,⟨Z1969,(R Z5541 u127 127),Z1969,Z1969⟩,⟨(R u113 Z2604 113),Z6384,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z548 76),Z3878,Z7562,(R u76 Z548 76)⟩,⟨(R u29 Z1468 29),Z5139,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2183,(R (R Z5699 u60 60) u124 124),Z2183,Z2183⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6668,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z901,Z4254,Z901,Z901⟩,⟨(R u93 Z1593 93),Z5262,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2312 45),Z5922,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),Z6871,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨(R u88 Z1124 88),(R (R Z4504 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1853,Z5441,Z1853,Z1853⟩,⟨(R u113 Z2507 113),Z6268,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3738,(R (R Z7448 u16 16) u80 80),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1356,(R (R (R Z4728 u60 60) u124 124) u127 127),Z1356,Z1356⟩,⟨(R u39 Z2000 39),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6496,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4134,Z7706,(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1490 93),Z5173,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2211,Z5736,Z2211,Z2211⟩,⟨(R u113 Z2921 113),Z6737,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z960,(R (R Z4303 u60 60) u124 124),Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5300 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2330 45),Z6002,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,(R (R Z6935 u16 16) u80 80),Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35051 ok35051)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 1062952877763674252) (lf 9298122883533751631926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223437) (lf 1130534361642156102) (lf 6510223437) (lf 6510223437)) (node (lf 7584210991) (lf 747687703466000420) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 116558836432926) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 698134917183275016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 828737102790721544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513849524) (lf 9076861034940148318264) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087049461892) (lf 112162266251316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575901) (lf 137998239301646) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 891789697402585100) (lf 16980353181) (lf 16980353181)) (lf 3162371)) (node (node (lf 10551816850382935736334) (lf 8855392013067104190508) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 40136939708425) (lf 1044925283906158628) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 7969669061156398088212) (lf 16040911047) (lf 16040911047)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (node (lf 131404458745999) (lf 9371900858127027437632) (lf 131404458745999) (lf 131404458745999)) (node (lf 1089988771796639890) (lf 138005219033168) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1144045712696983726) (lf 9076689887159191650340) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049477) (lf 7084369466302363254814) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107859607) (lf 137997836746760) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 8560181037701221892104) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310192311) (lf 1071984262045827140) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488007) (lf 116561655005256) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564735) (lf 698140415546802196) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 6789068429939049660430) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 1351717) (lf 100067235512366) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 1062940781927301158) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957033582820) (lf 81369229721620) (lf 131957033582820) (lf 131957033582820)) (lf 3457359))) (node (node (node (lf 1543577607) (lf 7896017197248293535772) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 131954818023496) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 1099008061853302892) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584161873) (lf 972868784883269670) (lf 7584161873) (lf 7584161873))) (node (node (lf 1171593) (lf 8855355976573503766558) (lf 1171593) (lf 1171593)) (node (lf 4362543159) (lf 1130484879725854732) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 6124958620587021942796) (lf 2056413) (lf 2056413)) (node (lf 8389566573) (lf 1071975465952673872) (lf 8389566573) (lf 8389566573))) (node (node (lf 3825377289) (lf 1753174) (lf 3825377289) (lf 3825377289)) (node (lf 17114325167) (lf 1071941933398343700) (lf 17114325167) (lf 17114325167)) (node (lf 133056612319460) (lf 8560027918612425900046) (lf 133056612319460) (lf 133056612319460)) (lf 3522845)) (node (node (lf 1324114368627269638) (lf 138550143057966) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1679437) (lf 1130531062167699512) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 738672807629848598) (lf 68726792478797) (lf 68726792478797)) (lf 3539291))) (node (node (node (lf 11208417415) (lf 116558702215196) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025331) (lf 138552693194836) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 6789068426640514777096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 972878680487919672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946329093) (lf 95669054717996) (lf 1946329093) (lf 1946329093)) (node (lf 1548459) (lf 1044920335097200652) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 7305649320498383061004) (lf 6510321693) (lf 6510321693)) (lf 1148555360443547838)) (node (node (lf 33537050976269) (lf 9371756731943835041836) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 1071941933532561430) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1071934784022282254) (lf 16443547813) (lf 16443547813)) (lf 3326247)) (node (node (lf 15772016811) (lf 117659824472116) (lf 15772016811) (lf 15772016811)) (node (lf 129756131049612) (lf 138004547862596) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507057823917) (lf 1062931982679834646) (lf 132507057823917) (lf 132507057823917)) (lf 3195245)))) (node (node (node (node (lf 1161938600137375748) (lf 3244417) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3154468903) (lf 138550679928886) (lf 3154468903) (lf 3154468903)) (node (lf 7584096337) (lf 1130538759688732742) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735787) (lf 8560118002699601379364) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887652997285959254020) (lf 6641602572536254922782) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 65424767508503) (lf 698139315229851656) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 8560117987306438590472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260759) (lf 1062958370958917700) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 2080563219) (lf 109963377180726) (lf 2080563219) (lf 2080563219)) (node (lf 8389107765) (lf 137998239399950) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 8781541968785162420236) (lf 8523620447) (lf 8523620447)) (lf 3293443)) (node (node (lf 10671546511) (lf 8855401020266358947884) (lf 10671546511) (lf 10671546511)) (node (lf 57730333745223) (lf 1107975678689460260) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 747678906567671828) (lf 15503777959) (lf 15503777959)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 131951865233436) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 9371909865326282195008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 1071975468972752984) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211053) (lf 1071946878650286116) (lf 7584211053) (lf 7584211053))) (node (node (lf 2080497675) (lf 8855256897381701435422) (lf 2080497675) (lf 2080497675)) (node (lf 135801968418983) (lf 1130531058946473992) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687700) (lf 972852292208951304) (lf 123159866687700) (lf 123159866687700)) (node (lf 1144050111280234678) (lf 1044943972181082182) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 819742003734659206) (lf 1638472) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309039) (lf 828747553519894548) (lf 4228309039) (lf 4228309039)) (node (lf 15101305049) (lf 9002677718788222386190) (lf 15101305049) (lf 15101305049)) (lf 3162383)) (node (node (lf 10773348927599370608644) (lf 105564793733166) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 128107668906121) (lf 1098969578946330662) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033566408) (lf 7969885233938512265236) (lf 131957033566408) (lf 131957033566408)) (lf 3244369))) (node (node (node (lf 2617368583) (lf 100066027552796) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 8855392030659290234956) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1108015258960576620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990184) (lf 1098969576328691750) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1543675923) (lf 9298113863140357341214) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897460) (lf 747682759690207244) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 639588118269378572) (lf 2056415) (lf 2056415)) (node (lf 139104664527037) (lf 1099005860212703312) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1261038683465875464) (lf 138554572243056) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 532541) (lf 85222218039318) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 9076536752677232869390) (lf 7047258181) (lf 7047258181)) (lf 3473695)) (node (node (lf 127005875364007) (lf 7822284277342989189172) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162629) (lf 1071957876786708536) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 7969741119849947774998) (lf 68726792233005) (lf 68726792233005)) (lf 3440993))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (node (lf 103916265447589) (lf 9298239994716249522262) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415315) (lf 7969660047360073564168) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 891813886658396216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704687637) (lf 131952938975276) (lf 5704687637) (lf 5704687637)) (node (lf 1564843) (lf 1071941932861472780) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 747674509326467084) (lf 8389369933) (lf 8389369933)) (lf 8523849825)) (node (node (lf 10478164998020038606868) (lf 7822284272944942678060) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 118210990497927) (lf 747687708499165220) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 7969885230639977381902) (lf 7047274567) (lf 7047274567)) (lf 3309873)) (node (node (lf 3020201997) (lf 139650057355316) (lf 3020201997) (lf 3020201997)) (node (lf 5436432455) (lf 138005084799044) (lf 5436432455) (lf 5436432455)) (node (lf 139104127590605) (lf 972859988790345750) (lf 139104127590605) (lf 139104127590605)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 6715326497336932417564) (lf 1138823) (lf 1138823)) (node (lf 7449468943) (lf 7896125303430559924288) (lf 7449468943) (lf 7449468943)) (node (lf 1728595) (lf 138004279394384) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 972867685371641892) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11610988683) (lf 9297933719155262193694) (lf 11610988683) (lf 11610988683)) (node (lf 93694038668630720082395158) (lf 747682759421771784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288983) (lf 74772159954952) (lf 6510288983) (lf 6510288983)) (node (lf 13798732086116386390102) (lf 127550328799300) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5838921751) (lf 1490998) (lf 5838921751) (lf 5838921751)) (node (lf 12953559213) (lf 1130531059349127182) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 1098955282677628940) (lf 6376054815) (lf 6376054815)) (lf 3449251)) (node (node (lf 1302685) (lf 138550008840236) (lf 1302685) (lf 1302685)) (node (lf 57729796874309) (lf 891803996086911014) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551800420) (lf 7305739396888977145876) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 6641611578635998052380) (lf 10000343173) (lf 10000343173)) (node (lf 7583686701) (lf 138551351017536) (lf 7583686701) (lf 7583686701)) (node (lf 64327135043605) (lf 1130533264412213352) (lf 64327135043605) (lf 64327135043605)) (node (lf 925807) (lf 8781695104366632828964) (lf 925807) (lf 925807))) (node (node (lf 10671480971) (lf 7822284265248361283614) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925158) (lf 1130534357481406472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1098953083654373384) (lf 761939) (lf 761939)) (node (lf 1040507) (lf 1107994367903793222) (lf 1040507) (lf 1040507))) (node (node (lf 963870386419851398) (lf 131955086458956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341855) (lf 891797948303196180) (lf 8523341855) (lf 8523341855)) (node (lf 876647) (lf 675618014800035854) (lf 876647) (lf 876647)) (lf 3375385)) (node (node (lf 98967590576260) (lf 8855392014166615818286) (lf 98967590576260) (lf 98967590576260)) (node (lf 1044953874296258696) (lf 101165472186424) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 1044916484390387732) (lf 16040960235) (lf 16040960235)) (lf 3359063))) (node (node (node (lf 4765048839) (lf 105563585773596) (lf 4765048839) (lf 4765048839)) (node (lf 31339638464533) (lf 9298167931624653324364) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1108016360619688046) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 1044926379995037734) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 9371909846634584522782) (lf 12013707411) (lf 12013707411)) (node (lf 516157) (lf 85221546950668) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 8781289767206029213708) (lf 1728667) (lf 1728667)) (node (lf 1139548160517701820) (lf 9076861052532334362712) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1261056277933621256) (lf 139654889193596) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 46734412161093) (lf 137998776270870) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 828740401325604878) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 126455515504774) (lf 7527172400960118521908) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928551661581) (lf 138001997414468) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 828744800177422358) (lf 139104396091627) (lf 139104396091627)) (lf 3195235))) (node (node (node (lf 109960357789828) (lf 138548935098396) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025301) (lf 9372081014206750490710) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 7305586267904576503816) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 9076689898154307928120) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283283) (lf 109962840309806) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466523) (lf 698139315632504846) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 828739302619283468) (lf 15101305037) (lf 15101305037)) (lf 8523620417)) (node (node (lf 12684861589) (lf 9298023798844391161900) (lf 12684861589) (lf 12684861589)) (node (lf 117661167575174) (lf 891802896575283236) (lf 117661167575174) (lf 117661167575174)) (node (lf 7986798663) (lf 1071934784022380558) (lf 7986798663) (lf 7986798663)) (lf 3408183)) (node (node (lf 95119232770189) (lf 8855301946572114755638) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005647) (lf 138001997496390) (lf 6376005647) (lf 6376005647)) (node (lf 9298240007368016167116) (lf 1107967979624726550) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162487)))) (node (node (node (node (lf 1089541) (lf 9297870667660967264284) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 9371864829330008408128) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 138004682096720) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 8560181053094384680996) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13758472325) (lf 9297942726354516951070) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957927) (lf 137997836648456) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 1098953083654275080) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421687) (lf 135247849717828) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84023517546408279781031942) (lf 1572928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980091061) (lf 1130534357884059662) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 8707908114877520871436) (lf 17114603743) (lf 17114603743)) (lf 3211529)) (node (node (lf 1581213) (lf 98967723868206) (lf 1581213) (lf 1581213)) (node (lf 57729259970569) (lf 972868789379727398) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551784008) (lf 8707691946493453205524) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 95667980976156) (lf 11074183301) (lf 11074183301)) (node (lf 1369155863667130412) (lf 9371864833728054919240) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 134704738771155) (lf 1108013062084804712) (lf 134704738771155) (lf 134704738771155)) (node (lf 925805) (lf 828753596270444582) (lf 925805) (lf 925805))) (node (node (lf 11745353871) (lf 9298023791147809767454) (lf 11745353871) (lf 11745353871)) (node (lf 9076653868811560468630) (lf 1130538755527983112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 9076861008551869251592) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089211) (lf 8707908146763358076998) (lf 2089211) (lf 2089211))) (node (node (lf 5972877333) (lf 117661971955796) (lf 5972877333) (lf 5972877333)) (node (lf 12819292335) (lf 1044920335634071572) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 738668408778031118) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 1026919682631049348) (lf 117659421818926) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15772262603) (lf 101165472284728) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 9002983966861419020308) (lf 16040943787) (lf 16040943787)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 7822338307344378200092) (lf 13355786375) (lf 13355786375)) (node (lf 93089501971846011145191444) (lf 117661971955796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 639585918440816648) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662547) (lf 8560262118987189125158) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 9372026940224896368670) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007679) (lf 85221547048972) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 7305586270103599759372) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718)) (node (node (lf 1286299) (lf 95669054717996) (lf 1286299) (lf 1286299)) (node (lf 11953868503918762827780) (lf 1044920335768289302) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443580645) (lf 78070694838286) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 11745468587) (lf 116560312827956) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 138003205521476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 891795194289618966) (lf 139104127639725) (lf 139104127639725)) (lf 3228009))) (node (node (node (lf 13624254603) (lf 95668115193886) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759972) (lf 138554572243056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 738665111048454152) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 1071957873766563896) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283269) (lf 1425454) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 747682759824424974) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 891789696731480076) (lf 16980353237) (lf 16980353237)) (lf 7584096321)) (node (node (lf 121506572181645) (lf 8855355984270085161004) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 90170356006948) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 8781623034677966864398) (lf 16577798375) (lf 16577798375)) (lf 3473723)) (node (node (lf 130303739076749) (lf 116560447045686) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879407054918) (lf 1130531063107223622) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9298226494919463764140) (lf 9076770944255903072278) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 8707709974640019669132) (lf 9371909859828724056118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965261) (lf 1098987171132375110) (lf 7583965261) (lf 7583965261)) (node (lf 8523735147) (lf 8560036937906308562980) (lf 8523735147) (lf 8523735147))) (node (node (lf 24740957888523) (lf 117658348077086) (lf 24740957888523) (lf 24740957888523)) (node (lf 1499191) (lf 1130480481410842632) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 7305739390291907379208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 108857020432452) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230220957683957892) (lf 116560312827956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389140541) (lf 891797947900542990) (lf 8389140541) (lf 8389140541)) (node (lf 9298167940976408625308) (lf 7969885229540465754124) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3187075)) (node (node (lf 10551960965571011592206) (lf 116559775957036) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933703852103) (lf 1062939682415673380) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 7305649324896429572116) (lf 16040911015) (lf 16040911015)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 112160655638556) (lf 1409392645) (lf 1409392645)) (node (lf 855780147877691534) (lf 8855401031261475225664) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 1130531064315183192) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 972867685371740196) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 7379517371482252951582) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669479) (lf 972862740790706184) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 8707754990291166740488) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 1108013059601662020) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 117661166649416) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592311) (lf 738675560972320788) (lf 4362592311) (lf 4362592311)) (node (lf 6510288977) (lf 666610814739972110) (lf 6510288977) (lf 6510288977)) (lf 3195149)) (node (node (lf 1315079681447600132) (lf 9371765740242601426990) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128107668906183) (lf 1130533259983028262) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 1044916484390289428) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539279))) (node (node (node (lf 2617319431) (lf 98966515908636) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 138551887888456) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206549) (lf 1130537662727225452) (lf 134705007206549) (lf 134705007206549)) (node (lf 925777) (lf 1044926379994939430) (lf 925777) (lf 925777))) (node (node (lf 1155209) (lf 112160789856286) (lf 1155209) (lf 1155209)) (node (lf 4362543157) (lf 698140415009931276) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 6789041407241773760524) (lf 1810587) (lf 1810587)) (node (lf 8389566557) (lf 1108004263508508752) (lf 8389566557) (lf 8389566557))) (node (node (lf 5972860937) (lf 138552827412566) (lf 5972860937) (lf 5972860937)) (node (lf 17114325151) (lf 738675561106538518) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 8707601871202370748430) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 1324114369164140550) (lf 139649654702126) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 44535388921925) (lf 1062950677531951160) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 7969732112650693017622) (lf 68727060930637) (lf 68727060930637)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 9298113862040845713436) (lf 13355901063) (lf 13355901063)) (node (lf 99517816152213) (lf 139652204838996) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511405016791359471638) (lf 666607516205088776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007157) (lf 1044936275599589432) (lf 2007157) (lf 2007157))) (node (node (lf 3557007381) (lf 109962706092076) (lf 3557007381) (lf 3557007381)) (node (lf 1548443) (lf 1130531059214909452) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 738667310071709708) (lf 6241820749) (lf 6241820749)) (lf 1148555359906676926)) (node (node (lf 51129237020685) (lf 7084369473998944649260) (lf 51129237020685) (lf 51129237020685)) (node (lf 5839069255) (lf 1098963531296833558) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 1098956382189158414) (lf 1892455) (lf 1892455)) (lf 3178801)) (node (node (lf 1053937981860438154) (lf 9371909858729212428340) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1062970472097464460) (lf 130852286480452) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 891795194960723990) (lf 139104396091597) (lf 139104396091597)) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3342721) (lf 1106053) (lf 1106053)) (node (lf 3154468879) (lf 139650191573046) (lf 3154468879) (lf 3154468879)) (node (lf 53331750395977) (lf 118757658394704) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 8707691955289546227748) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9887797112474035109892) (lf 7822194193255813709854) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 30239992635415) (lf 698140414741495816) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 8707691939896383438856) (lf 1777753) (lf 1777753)) (node (lf 69826975260727) (lf 1098987168514752580) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3691175955) (lf 112162400469046) (lf 3691175955) (lf 3691175955)) (node (lf 4094009373) (lf 972862741193359374) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 972854491232206860) (lf 6510338079) (lf 6510338079)) (lf 3318163)) (node (node (lf 14966579351) (lf 117659287601196) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 1130504672680280102) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 747678907372978196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 1277980) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 123158187999296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 1130534362850115672) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 1098968476817162276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3154239499) (lf 100066161770526) (lf 3154239499) (lf 3154239499)) (node (lf 135802505322663) (lf 1062934733338279944) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311374647496) (lf 1044909887320621064) (lf 119311374647496) (lf 119311374647496)) (node (lf 1112522164304265398) (lf 1062958370958999622) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963857191810515078) (lf 138551887888456) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309023) (lf 1130504671472320532) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 6051207674188580175886) (lf 123709958095064) (lf 123709958095064)) (lf 3211535)) (node (node (lf 99517413499013) (lf 9371810776238875213870) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557845983430) (lf 1130537658029604902) (lf 127557845983430) (lf 127557845983430)) (node (lf 1925227) (lf 8560181044298291658772) (lf 1925227) (lf 1925227)) (lf 3391829))) (node (node (node (lf 4764852231) (lf 7822284264148849655836) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 116561923440716) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070630109332) (lf 1130538762238869612) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16175186156) (lf 891803991053746214) (lf 16175186156) (lf 16175186156))) (node (node (lf 3422724115) (lf 9371900839435329765406) (lf 3422724115) (lf 3422724115)) (node (lf 12416630964) (lf 1130494775330652172) (lf 12416630964) (lf 12416630964)) (node (lf 1826971) (lf 7969633027961332547596) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703836) (lf 1108013059601662032) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1261056275651919880) (lf 139654083887216) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 532537) (lf 137998776172566) (lf 532537) (lf 532537)) (node (lf 7047258149) (lf 747675608032788494) (lf 7047258149) (lf 7047258149)) (lf 3490079)) (node (node (lf 127005338427527) (lf 7896071253637961613364) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388872717) (lf 1130534360702631992) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623630630956) (lf 8560036930209727168534) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473761))) (node (node (node (lf 1188989884648439812) (lf 9298122869240100470812) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103916265447573) (lf 9372026971011221946454) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 8707529810309797806088) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936101522781798452) (lf 7969885253729721565240) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46732801187861) (lf 1409068) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564827) (lf 1130534357749841932) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 8707610877302113878028) (lf 6241755165) (lf 6241755165)) (lf 8523849793)) (node (node (lf 10478164998020038606860) (lf 7896071249239915102252) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127007083520135) (lf 828752501791981604) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274535) (lf 972855590743834638) (lf 7047274535) (lf 7047274535)) (lf 3391797)) (node (node (lf 7315234853) (lf 9372080995515052818484) (lf 7315234853) (lf 7315234853)) (node (lf 5436432399) (lf 135250333057092) (lf 5436432399) (lf 5436432399)) (node (lf 139104127590573) (lf 1044917583902015510) (lf 139104127590573) (lf 139104127590573)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 7084261378811794538524) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 8855355995265201438784) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167571) (lf 129752774836304) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 1044925280483311652) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13758472331) (lf 6715398556030482104350) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855638) (lf 1130494775062216712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401673) (lf 972852292208853000) (lf 5973401673) (lf 5973401673)) (node (lf 13798732086116386390070) (lf 129749620490308) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 30238650327059) (lf 138550679928886) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980123837) (lf 1062934733740933134) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 1107962482066587660) (lf 778271) (lf 778271)) (lf 3482023)) (node (node (lf 15100797085) (lf 139649520484396) (lf 15100797085) (lf 15100797085)) (node (lf 44535120437257) (lf 1130512369261789222) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 828743700665794580) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 6715398554930970476572) (lf 11074084997) (lf 11074084997)) (node (lf 7583834159) (lf 139650862661696) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726248130400632900) (lf 1071984265065775208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211025) (lf 9003056033251550101540) (lf 7584211025) (lf 7584211025))) (node (node (lf 11745222795) (lf 7896071241543333707806) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 1098963530357309448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1107960283043332104) (lf 761931) (lf 761931)) (node (lf 1007731) (lf 8560262136579375169606) (lf 1007731) (lf 1007731))) (node (node (lf 7896026205551422750854) (lf 1671244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 85222083919892) (lf 12953575607) (lf 12953575607)) (node (lf 1594336947366314084) (lf 7969669057857863204878) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3408153)) (node (node (lf 125356406571173) (lf 116559910174766) (lf 125356406571173) (lf 125356406571173)) (node (lf 127557845983368) (lf 138001057873976) (lf 127557845983368) (lf 127557845983368)) (node (lf 15906726091) (lf 1062930883168305172) (lf 15906726091) (lf 15906726091)) (lf 3424599))) (node (node (node (lf 9597689991) (lf 9298023790048298139676) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 131955086458956) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 1130538762373087342) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 1062940778772955174) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 123155906297886) (lf 14161191059) (lf 14161191059)) (node (lf 499763) (lf 137998105083916) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 666609715228344332) (lf 2056395) (lf 2056395)) (node (lf 9335178535360133824700) (lf 9076861061328427384936) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269787) (lf 6641611587432091074604) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 972859988789911574) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 828740402130911246) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 126456052375686) (lf 7822338320538517733428) (lf 126456052375686) (lf 126456052375686)) (node (lf 100344827939109294114947140) (lf 10402529348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 7969822184643240591382) (lf 132507057873101) (lf 132507057873101)) (lf 3342691))) (node (node (node (lf 1006739467) (lf 139648446742556) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 131956428636256) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 675614716265152520) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 972878680488017976) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516339626117) (lf 112161863598126) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 698140415144149006) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 8560117989505461846028) (lf 16980386013) (lf 16980386013)) (lf 8389533793)) (node (node (lf 14832345237) (lf 9371810775139363586092) (lf 14832345237) (lf 14832345237)) (node (lf 126457260597382) (lf 891802894427799588) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986798631) (lf 1098956382189256718) (lf 7986798631) (lf 7986798631)) (lf 3424567)) (node (node (lf 130303739125925) (lf 105565330604086) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747471) (lf 972886381565771846) (lf 7449747471) (lf 7449747471)) (node (lf 9298240007368016167084) (lf 8707836062781040951318) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3252619)))) (node (node (node (node (lf 872488965) (lf 95667980976156) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 8855392024062220468288) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 134150821412944) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 8707755005684329529380) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11611119757) (lf 7084360459103108497438) (lf 11611119757) (lf 11611119757)) (node (lf 135802102669491) (lf 891797947497889800) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 1107960283043233800) (lf 6510288969) (lf 6510288969)) (node (lf 135805995245751) (lf 1044953867785797700) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488019) (lf 138551351017536) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992669) (lf 1130537656418992142) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 8781695091172493295628) (lf 17114587351) (lf 17114587351)) (lf 3227913)) (node (node (lf 1843357) (lf 7084369475098456277038) (lf 1843357) (lf 1843357)) (node (lf 57730333810761) (lf 1130522264866586662) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404873) (lf 8781478922788425629716) (lf 132506789404873) (lf 132506789404873)) (lf 3539277))) (node (node (node (lf 738671712145571973) (lf 9371729701549977747484) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 167133284139054) (lf 116561655005256) (lf 167133284139054) (lf 167133284139054)) (node (lf 119311307530389) (lf 1130538761970434152) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194641) (lf 7969822193439333613606) (lf 7584194641) (lf 7584194641))) (node (node (lf 783713206178758790) (lf 9371810767442782191646) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 698136016963354636) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 5460875833932270125068) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 9076861042636729712710) (lf 2056435) (lf 2056435))) (node (node (lf 3825393673) (lf 131955623329876) (lf 3825393673) (lf 3825393673)) (node (lf 12819292319) (lf 1130531059751780372) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 7305649321597894688782) (lf 1925351) (lf 1925351)) (lf 3440925)) (node (node (lf 1368103) (lf 9371909855430677545006) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 138001057972280) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 9076861015148939018260) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440987))) (node (node (node (lf 10134610055) (lf 112160655638556) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 9298122900026426048596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 639585919246123016) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443662515) (lf 9076861025044543668262) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 138549069316126) (lf 1220629) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 137998105182220) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 675616915288408076) (lf 6510321749) (lf 6510321749)) (lf 140204310388927)) (node (node (lf 1302683) (lf 7084360466799689891884) (lf 1302683) (lf 1302683)) (node (lf 11953940561512800755716) (lf 1130531059885998102) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241445) (lf 972855590743736334) (lf 15638241445) (lf 15638241445)) (lf 3211559)) (node (node (lf 11611234443) (lf 9298113875234985246772) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 127553751547972) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 82468741349398) (lf 130307900154029) (lf 130307900154029)) (lf 3260777))) (node (node (node (lf 11476787339) (lf 105563719991326) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 139654083887216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 747672310303211528) (lf 122609976533143) (lf 122609976533143)) (node (lf 134705544077493) (lf 1098979471933440056) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 810733704834072708) (lf 138550143057966) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150015983770) (lf 1130494775464869902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 76971183210508) (lf 14832803997) (lf 14832803997)) (lf 1729451534465237056)) (node (node (lf 8117414155484147122316) (lf 112161729380396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453701) (lf 90168208523300) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 9076861011850404134926) (lf 15638257863) (lf 15638257863)) (lf 3506491)) (node (node (lf 846771849111306380) (lf 9298113876334496874550) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322848423588385046542) (lf 1062958374113345606) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9298240007367613317292) (lf 9076861016248450646038) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 1062952877763625100) (lf 131953610063926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223433) (lf 1130537660177088582) (lf 6510223433) (lf 6510223433)) (node (lf 7449960495) (lf 8781397866791225835556) (lf 7449960495) (lf 7449960495))) (node (node (lf 42333143932939) (lf 131951999451166) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772698647) (lf 698136016694919176) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 828737103596027912) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041811574325428) (lf 972886377069330500) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 954862087519248516) (lf 131953475846196) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074925) (lf 1130512367651176462) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 8560181039900245147660) (lf 6510338135) (lf 6510338135)) (lf 3195139)) (node (node (lf 10551960982613777399830) (lf 9298113870836938735660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874311) (lf 1071946881670430756) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 738671708118220820) (lf 16577781959) (lf 16577781959)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 116558702215196) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 117660629778496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 1062968269717995608) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946281) (lf 1044925280483409956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7527046286980775231620) (lf 7527091324072197799966) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669463) (lf 1130522262853320712) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 9002902895471056437256) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280365782) (lf 1108015258624950340) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118209782210711) (lf 123158724870216) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 747682760227078164) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 666610815545278478) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244301)) (node (node (lf 1315106069726666756) (lf 7822284274044454305838) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 119310502125705) (lf 1071947981182058534) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108541542600) (lf 1062930883168206868) (lf 128108541542600) (lf 128108541542600)) (lf 3178833))) (node (node (node (lf 4764803079) (lf 9297969746852769595420) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 139651399532616) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854716114) (lf 1108015258624950299) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 132507192107241) (lf 1062940778772856870) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9530605704) (lf 8855392005370522796062) (lf 9530605704) (lf 9530605704)) (node (lf 1405158271937331252) (lf 1130485979237498892) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827027) (lf 639588117464072204) (lf 1827027) (lf 1827027)) (node (lf 8389566525) (lf 1062977062656868432) (lf 8389566525) (lf 8389566525))) (node (node (lf 5973155861) (lf 1835104) (lf 5973155861) (lf 5973155861)) (node (lf 1581121) (lf 747682760361295894) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 8781388847497343172622) (lf 7315726437) (lf 7315726437)) (lf 3408159)) (node (node (lf 10847144912193109417990) (lf 100067638165556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 1062950675384467512) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930605) (lf 6789149499130388987926) (lf 68727060930605) (lf 68727060930605)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 9371900838335818137628) (lf 13356032135) (lf 13356032135)) (node (lf 134702322573477) (lf 123159664394326) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215052822) (lf 7305577260705321746440) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329415253) (lf 1062950674377506872) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5704491029) (lf 112161729380396) (lf 5704491029) (lf 5704491029)) (node (lf 2056381) (lf 1062934733606715404) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 6789149493632830849036) (lf 8389369941) (lf 8389369941)) (lf 9408965512754617893054)) (node (node (lf 10478020865789331144716) (lf 100067101294636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12027736550504451858438) (lf 1107970730551590934) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449944167) (lf 1107963581578117134) (lf 7449944167) (lf 7449944167)) (lf 3211569)) (node (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 138004682096708) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091565) (lf 7969885235038023893014) (lf 139104396091565) (lf 139104396091565)) (lf 3309933)))) (node (node (node (node (lf 1138821) (lf 86871887822876) (lf 1138821) (lf 1138821)) (node (lf 3154436111) (lf 9372080996614564446262) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192781) (lf 138003205521488) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 891802890871013412) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887797121270128132100) (lf 7895981169550786134046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638307581975) (lf 1130485978969063432) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 8781478916191355863048) (lf 53332287348821) (lf 53332287348821)) (node (lf 65428660084791) (lf 1107994367903711300) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3691241495) (lf 117659958689846) (lf 3691241495) (lf 3691241495)) (node (lf 8389107741) (lf 1130522263255973902) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 1044912086343876620) (lf 778327) (lf 778327)) (lf 3326211)) (node (node (lf 105014031999119) (lf 9298122878036193493036) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259986953) (lf 91269867536422) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8560036929110215540756) (lf 1908841) (lf 1908841)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 138548935098396) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 131954281152576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 1130537661385048152) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211049) (lf 1107975676206120996) (lf 7584211049) (lf 7584211049))) (node (node (lf 3154370575) (lf 9297978755151535980574) (lf 3154370575) (lf 3154370575)) (node (lf 135801968320663) (lf 1130533257969762312) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 1062924286098538504) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050110474928310) (lf 1071965570347958342) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 963870386419851410) (lf 139651399532616) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341879) (lf 85222083821588) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 6789077437138304417806) (lf 843877) (lf 843877)) (lf 3244303)) (node (node (lf 125906229502117) (lf 8855355985369596788782) (lf 125906229502117) (lf 125906229502117)) (node (lf 118760746303624) (lf 1107976778201088038) (lf 118760746303624) (lf 118760746303624)) (node (lf 7449976939) (lf 9002902902068126203924) (lf 7449976939) (lf 7449976939)) (lf 3424597))) (node (node (node (lf 2617434119) (lf 7896071240443822080028) (lf 2617434119) (lf 2617434119)) (node (lf 1089971177462849682) (lf 9298113888429124780108) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1098999269653364884) (lf 1099009161364930670) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175186152) (lf 7969885243834116915238) (lf 16175186152) (lf 16175186152))) (node (node (lf 5570207763) (lf 8855401012569777553438) (lf 5570207763) (lf 5570207763)) (node (lf 12886417590) (lf 828747552983023628) (lf 12886417590) (lf 12886417590)) (node (lf 1728715) (lf 8559928838321111941132) (lf 1728715) (lf 1728715)) (node (lf 1139548161054703804) (lf 1108015258624950352) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1261056277933637652) (lf 2064508) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953559225) (lf 891797948437413910) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 747675608838094862) (lf 7315693637) (lf 7315693637)) (lf 3522847)) (node (node (lf 100067236438150) (lf 8855301945472603127860) (lf 100067236438150) (lf 100067236438150)) (node (lf 59928820162573) (lf 1130537659237564472) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 828744799372115990) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3514795))) (node (node (node (lf 13490004103) (lf 9371909845535072895004) (lf 13490004103) (lf 13490004103)) (node (lf 101716973625493) (lf 138552827412566) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 6789077433839769534472) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724904574675183108148) (lf 8560181064089500958776) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626131) (lf 138550008840236) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056383) (lf 1130537656284774412) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 8781397853597086302220) (lf 8389369885) (lf 8389369885)) (lf 8523751521)) (node (node (lf 85837127663780156267462668) (lf 8855301941074556616748) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023044231) (lf 90170355908644) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 1044913185855504398) (lf 7449927751) (lf 7449927751)) (lf 3424565)) (node (node (lf 7315234829) (lf 7527136373262611120182) (lf 7315234829) (lf 7315234829)) (node (lf 7449747527) (lf 138005219033156) (lf 7449747527) (lf 7449747527)) (node (lf 130307497500845) (lf 1062931982679932950) (lf 130307497500845) (lf 130307497500845)) (lf 3195253)))) (node (node (node (node (lf 1204363) (lf 8855148809891132719132) (lf 1204363) (lf 1204363)) (node (lf 34637770711055) (lf 112163071557696) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 138004547862608) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 891802891542118436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537246853) (lf 7895990176750040891422) (lf 10537246853) (lf 10537246853)) (node (lf 93696104703966975552176150) (lf 828747552714588168) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332425) (lf 1044909887320522760) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798700558169410289718) (lf 130849266335812) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832446984211) (lf 112163071557696) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685058221) (lf 1130533258372415502) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 8560262104693537964044) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 1581215) (lf 7084360467899201519662) (lf 1581215) (lf 1581215)) (node (lf 57730333745221) (lf 91269867634726) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353597059760200) (lf 7969822183543728963604) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 7084333436405832597532) (lf 10000375941) (lf 10000375941)) (node (lf 7583834157) (lf 7822338331533634011208) (lf 7583834157) (lf 7583834157)) (node (lf 102762089264516544363790356) (lf 1130534363923857512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 9076861023945032040484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671480967) (lf 8855301933377975222302) (lf 10671480967) (lf 10671480967)) (node (lf 9076626847213796245654) (lf 1130537656016338952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 8560262102494514708488) (lf 778323) (lf 778323)) (node (lf 1007723) (lf 8707836089169320017990) (lf 1007723) (lf 1007723))) (node (node (lf 1543675913) (lf 138552156323916) (lf 1543675913) (lf 1543675913)) (node (lf 12953575599) (lf 137998642053140) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 6125057700878335901710) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 125355869642884) (lf 9371900848231422787630) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 891813891691561016) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1098959680724140052) (lf 15906726059) (lf 15906726059)) (lf 3211609))) (node (node (node (lf 10134560903) (lf 9371810766343270563868) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 138552156323916) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 1130538762775740532) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852679251) (lf 1071947978161913894) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 131951999451166) (lf 12013723795) (lf 12013723795)) (node (lf 1007677) (lf 891797947766325260) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 666609716033650700) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 9076870070726705397868) (lf 2089087) (lf 2089087))) (node (node (lf 237595) (lf 7527055302971760164908) (lf 237595) (lf 237595)) (node (lf 46734412128261) (lf 972862741730230294) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 8560117990604973473806) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 1035927981531652230) (lf 112162266251316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344237589254090412032012) (lf 16844980292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 8707691947592964833302) (lf 132507057873069) (lf 132507057873069)) (lf 3178857))) (node (node (node (lf 9597722763) (lf 9372080982320913285148) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 138553498501216) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 7969669054559328321544) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 1044936275599687736) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525670533) (lf 117659421818926) (lf 117108525670533) (lf 117108525670533)) (node (lf 1400987) (lf 738675560569667598) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 8707691942095406694412) (lf 15101304989) (lf 15101304989)) (lf 8389533761)) (node (node (lf 12684861581) (lf 7527172396562072010796) (lf 12684861581) (lf 12684861581)) (node (lf 1035945575462789254) (lf 1130512369127571492) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 6912794663) (lf 1107963581578215438) (lf 6912794663) (lf 6912794663)) (lf 3277113)) (node (node (lf 130303739125901) (lf 7896125297933001785398) (lf 130303739125901) (lf 130303739125901)) (node (lf 5033746447) (lf 1130522267014070342) (lf 5033746447) (lf 5033746447)) (node (lf 8855504637150434525356) (lf 8781623039076013375510) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309943)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (node (lf 131404458746023) (lf 116561118134336) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 138005084799056) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374702) (lf 8781541981979301953572) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 13758603405) (lf 8855247890182446678046) (lf 13758603405) (lf 13758603405)) (node (lf 105015777091751) (lf 1130512367248523272) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565960) (lf 891787498379329544) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310323415) (lf 1062968266563715140) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171532435) (lf 139650862661696) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 1107970730014720014) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 9076861010750892507148) (lf 14967038111) (lf 14967038111)) (lf 3293449)) (node (node (lf 1843393) (lf 7822239238048180518958) (lf 1843393) (lf 1843393)) (node (lf 48933703852041) (lf 1044926383417786406) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789388489) (lf 9002839851673342902292) (lf 132506789388489) (lf 132506789388489)) (lf 3359055))) (node (node (node (lf 1105927) (lf 7084360458003596869660) (lf 1105927) (lf 1105927)) (node (lf 167133284139052) (lf 117661166649416) (lf 167133284139052) (lf 167133284139052)) (node (lf 134705007239381) (lf 1071986464089030764) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584161873) (lf 891803990382641190) (lf 7584161873) (lf 7584161873))) (node (node (lf 9597722761) (lf 109961766567966) (lf 9597722761) (lf 9597722761)) (node (lf 35737953558581) (lf 1130481581190922252) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 5534662810227242549260) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 1044953867785797712) (lf 2056427) (lf 2056427))) (node (node (lf 5972877321) (lf 1736788) (lf 5972877321) (lf 5972877321)) (node (lf 17114325175) (lf 1062934734143586324) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 738668409583337486) (lf 1990887) (lf 1990887)) (lf 3473693)) (node (node (lf 1324087980348203014) (lf 131953073193006) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 15772246155) (lf 972878684984377400) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 6789140491931134230550) (lf 1941613) (lf 1941613)) (lf 3473755))) (node (node (node (lf 11208351879) (lf 9298077833243826683932) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740197) (lf 131955623329876) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 8707502788712033533960) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 891813885987291192) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329107) (lf 139648580960286) (lf 1946329107) (lf 1946329107)) (node (lf 1564861) (lf 972862741059141644) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 7969669056758351577100) (lf 6510321741) (lf 6510321741)) (lf 1148555360443678942)) (node (node (lf 1269907) (lf 8855247897879028072492) (lf 1269907) (lf 1269907)) (node (lf 11953940565910847266820) (lf 1062934734277804054) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443613413) (lf 1044913185855406094) (lf 16443613413) (lf 16443613413)) (lf 3227943)) (node (node (lf 15772000427) (lf 9371900851529957670964) (lf 15772000427) (lf 15772000427)) (node (lf 129757137707210) (lf 138004279394372) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104396091621) (lf 972859988790247446) (lf 139104396091621) (lf 139104396091621)) (lf 3309929))) (node (node (node (lf 13624270987) (lf 109961766567966) (lf 13624270987) (lf 13624270987)) (node (lf 9002839869819446395028) (lf 139654889193596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 7969741112153366380552) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 1107986671322398776) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954848892909928580) (lf 139649654702126) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575925) (lf 1130504671069667342) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 972854491232108556) (lf 16980353229) (lf 16980353229)) (lf 1729451533659799616)) (node (node (lf 1302559) (lf 9298077842039919706156) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 137999715794980) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 6789077440436839301140) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 1062952877763674276) (lf 8855401025763917086774) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879407054862) (lf 1130533262130511942) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1957999) (lf 747687702660694052) (lf 1957999) (lf 1957999)) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 9298239977124063477814) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 1107994370387132486) (lf 7583965257) (lf 7583965257)) (node (lf 8523735087) (lf 828752496758816804) (lf 8523735087) (lf 8523735087))) (node (node (lf 42334217805837) (lf 1294366) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 1130481580922486792) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 7969822176946659196936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1044943972181000260) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1474612) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 85221681266702) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 8707754992490189996044) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 10551960982613777399822) (lf 9371900847131911159852) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120453641) (lf 1098968479434702884) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 6789149498030877360148) (lf 16577781927) (lf 16577781927)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 123155772080156) (lf 4630618117) (lf 4630618117)) (node (lf 1071952929991475342) (lf 9298122889031309770816) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 46734814781461) (lf 1130533263338471512) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946257) (lf 1062939679261327396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 7822239229252087496734) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 1044920334828765192) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905638600) (lf 9076689871766028861448) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1144050111280365750) (lf 972886377069412422) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118209782145159) (lf 131954818023496) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592287) (lf 1130494775867523092) (lf 4362592287) (lf 4362592287)) (node (lf 15101321433) (lf 8559955861018387841038) (lf 15101321433) (lf 15101321433)) (lf 3326221)) (node (node (lf 1315106070263537668) (lf 8855301942174068244526) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 128106595147913) (lf 1130534359494672422) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582792) (lf 891794095449096212) (lf 131957033582792) (lf 131957033582792)) (lf 3211601))) (node (node (node (lf 1543626759) (lf 9371756723147742019612) (lf 1543626759) (lf 1543626759)) (node (lf 16308936883) (lf 7896161338824648720460) (lf 16308936883) (lf 16308936883)) (node (lf 990910679573217428) (lf 1108015261108060268) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507124990184) (lf 1071947978161815590) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1204243) (lf 116558836432926) (lf 1204243) (lf 1204243)) (node (lf 106115288719541) (lf 738675560435449868) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 7305550241306580729868) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 1071984262045827152) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5973155849) (lf 1966192) (lf 5973155849) (lf 5973155849)) (node (lf 532543) (lf 828744803063103510) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 9002749776382260445198) (lf 7852597349) (lf 7852597349)) (lf 3440927)) (node (node (lf 100617059360903) (lf 7379562419573154644020) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 1130533261190987832) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 747680006884605974) (lf 62129722466349) (lf 62129722466349)) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 8855401011470265925660) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 131955757547606) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 666607517010395144) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329415221) (lf 1107986671322300472) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3556941829) (lf 116559775957036) (lf 3556941829) (lf 3556941829)) (node (lf 1564851) (lf 1130533258238197772) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 747674508521160716) (lf 6241820701) (lf 6241820701)) (lf 8523849841)) (node (node (lf 10478164980977407000588) (lf 9297978762848117375020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127008023060679) (lf 1130538756467507222) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 891790796914212878) (lf 7986815079) (lf 7986815079)) (lf 3244337)) (node (node (lf 3020251173) (lf 138550545711156) (lf 3020251173) (lf 3020251173)) (node (lf 129757137707148) (lf 134150821412932) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057627309) (lf 8560181045397803286550) (lf 132507057627309) (lf 132507057627309)) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 6420178592157042720796) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078755400) (lf 127553751547984) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 90165322743844) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537246859) (lf 94568603549726) (lf 10537246859) (lf 10537246859)) (node (lf 65424633159703) (lf 738675560167014408) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 891787497708224520) (lf 5973401685) (lf 5973401685)) (node (lf 69826975031351) (lf 118753162035268) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838725143) (lf 123157516910646) (lf 5838725143) (lf 5838725143)) (node (lf 12953559221) (lf 1044920335231418382) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 1062926485121794060) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 131952938975276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933703852101) (lf 137999849914406) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282160193960349040712) (lf 828743699860488212) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 4362461229) (lf 9372026958916594040896) (lf 4362461229) (lf 4362461229)) (node (lf 51132995510293) (lf 1062977065811017832) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584211025) (lf 8560262117887677497380) (lf 7584211025) (lf 7584211025))) (node (node (lf 9961448981879698046982) (lf 7527136360068471586846) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7010591510958326464662) (lf 1071941932593037320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866671304) (lf 1071931485487497224) (lf 123159866671304) (lf 123159866671304)) (node (lf 1024123) (lf 1098987168514834502) (lf 1024123) (lf 1024123))) (node (node (lf 963870385950048390) (lf 116561923440716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228243487) (lf 137998641954836) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 675618013994729486) (lf 942181) (lf 942181)) (lf 3227927)) (node (node (lf 125905692565637) (lf 112161863598126) (lf 125905692565637) (lf 125905692565637)) (node (lf 127556839325832) (lf 1130538757541249062) (lf 127556839325832) (lf 127556839325832)) (node (lf 7315742795) (lf 972858889278717972) (lf 7315742795) (lf 7315742795)) (lf 3539285))) (node (node (node (lf 4764917767) (lf 8855301932278463594524) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716052) (lf 1130537662861443182) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16175169768) (lf 972868784883367974) (lf 16175169768) (lf 16175169768))) (node (node (lf 10134659219) (lf 117658348077086) (lf 10134659219) (lf 10134659219)) (node (lf 12886417588) (lf 1130504670935449612) (lf 12886417588) (lf 12886417588)) (node (lf 2056403) (lf 8707502790911056789516) (lf 2056403) (lf 2056403)) (node (lf 1139548161054572732) (lf 1108016358136594512) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1261056277933637640) (lf 2080894) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115624304824) (lf 85222218137622) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 8781397854696597929998) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 126456052433063) (lf 105565196386356) (lf 126456052433063) (lf 126456052433063)) (node (lf 51132458639373) (lf 108862053597252) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623227781164) (lf 7305739397988488773654) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3162467))) (node (node (node (lf 13490004101) (lf 131951865233436) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025317) (lf 139652339056726) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 675614715459846152) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664576213) (lf 8781541992974418231352) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670547) (lf 100067235512366) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466539) (lf 1107970729880502284) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 828739301813977100) (lf 15101305045) (lf 15101305045)) (lf 8523751489)) (node (node (lf 10537312397) (lf 105564659515436) (lf 10537312397) (lf 10537312397)) (node (lf 126458200129735) (lf 891802890870751259) (lf 126458200129735) (lf 126458200129735)) (node (lf 7449927719) (lf 1062927584633421838) (lf 7449927719) (lf 7449927719)) (lf 3359031)) (node (node (lf 59926403915789) (lf 7896071254737473241142) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436399631) (lf 108862053679174) (lf 5436399631) (lf 5436399631)) (node (lf 139104127393965) (lf 1071939182068891670) (lf 139104127393965) (lf 139104127393965)) (lf 3309941)))) (node (node (node (node (lf 80273610948740) (lf 86871887822876) (lf 80273610948740) (lf 80273610948740)) (node (lf 61026049777679) (lf 9298077853035035983936) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 130852286480464) (lf 16309199059) (lf 16309199059)) (node (lf 1144046262788374758) (lf 7969885242734605287460) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11610988677) (lf 95668115193886) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407757334) (lf 85221278515208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 1062924286098440200) (lf 6510288981) (lf 6510288981)) (node (lf 140204310421719) (lf 134148203872324) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832447049751) (lf 131954281152576) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 1071941932995690510) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 8707836057283482812428) (lf 15101321431) (lf 15101321431)) (lf 3178761)) (node (node (lf 1843359) (lf 8855247898978539700270) (lf 1843359) (lf 1843359)) (node (lf 48933166948361) (lf 137999850012710) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621357445551800392) (lf 8560117993903508357140) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3440973))) (node (node (node (lf 11074117765) (lf 8855220867485170778140) (lf 11074117765) (lf 11074117765)) (node (lf 167133283991596) (lf 8855355999663247949896) (lf 167133283991596) (lf 167133283991596)) (node (lf 102762974726248130400632852) (lf 1130537662458789992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 828753595465138214) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745222791) (lf 105563719991326) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 1107970729612066824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 8707908112678497615880) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 8781623065464292442182) (lf 2072827) (lf 2072827))) (node (node (lf 3825393685) (lf 139651667968076) (lf 3825393685) (lf 3825393685)) (node (lf 17114341567) (lf 972862741596012564) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 6789140487533087719438) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 125356406513796) (lf 8855401021365870575662) (lf 125356406513796) (lf 125356406513796)) (node (lf 630859) (lf 1130512370469748792) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 1107966880113098772) (lf 16040943819) (lf 16040943819)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 7527172387765978988572) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 139651667968076) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 630578719991365640) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 1107976775717748774) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 9298239963929923944478) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 1130512367516958732) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 675616914483101708) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523800687) (lf 9076897092324469669996) (lf 8523800687) (lf 8523800687))) (node (node (lf 253979) (lf 8855220876281263800364) (lf 253979) (lf 253979)) (node (lf 11953940565911115726917) (lf 972859991139221526) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15906709733) (lf 891790796243107854) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 3154485291) (lf 7896161325630509187124) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 118757658394692) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 8781478923887937257494) (lf 139104127639757) (lf 139104127639757)) (lf 3211625))) (node (node (node (lf 11476770955) (lf 94568603549726) (lf 11476770955) (lf 11476770955)) (node (lf 6936804533563976614036) (lf 139653010145376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 8707538817509052563464) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 1062950674377605176) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136348821) (lf 131953073193006) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 1130493675953225742) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 9076626823570268815372) (lf 14832804045) (lf 14832804045)) (lf 8389402689)) (node (node (lf 103914386137229) (lf 7896125292435443646508) (lf 103914386137229) (lf 103914386137229)) (node (lf 126458200121478) (lf 90165322481691) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040927463) (lf 8560262105793049591822) (lf 16040927463) (lf 16040927463)) (lf 3391803)) (node (node (lf 103915460010125) (lf 112162400469046) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449665551) (lf 1044943975603830854) (lf 7449665551) (lf 7449665551)) (node (lf 9298240007368015970476) (lf 9002983967960930648086) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342711)))) (node (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 9298113881832055013440) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 135250333057104) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788341934) (lf 9002902910864219226148) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 13758734477) (lf 98966650126366) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091735) (lf 85221278613512) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509781) (lf 7969885227341442498568) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310323383) (lf 1062977062656868420) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145171) (lf 112163608428616) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091037) (lf 1130538755930636302) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 6051198666989325418510) (lf 17114587295) (lf 17114587295)) (lf 3326217)) (node (node (lf 123158188507292) (lf 7896026214343152943150) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729796874249) (lf 1130531060959739942) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 891794094777991188) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408207))) (node (node (node (lf 1006706695) (lf 7527082315773431414812) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 1130534364192292972) (lf 121510599237781) (lf 121510599237781)) (node (lf 925801) (lf 91264834371622) (lf 925801) (lf 925801))) (node (node (lf 1171597) (lf 7896125284738862252062) (lf 1171597) (lf 1171597)) (node (lf 3825655861) (lf 698139315498287116) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 6051171644292049518604) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 1062968266563715152) (lf 2072701) (lf 2072701))) (node (node (lf 5973155863) (lf 138552693194836) (lf 5973155863) (lf 5973155863)) (node (lf 12819226783) (lf 1130533258775068692) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 7969732108252646506510) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 1324114369164197927) (lf 9298239972726016966702) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 128656552321162) (lf 1044936279022436408) (lf 128656552321162) (lf 128656552321162)) (node (lf 68727060930667) (lf 7305649325995941199894) (lf 68727060930667) (lf 68727060930667)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 7896161312436369653788) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740181) (lf 9372026969911710318676) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 5534689829625983565832) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 101160439021624) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509587) (lf 9372080983420424912926) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548467) (lf 1130522263121756172) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 6789140486433576091660) (lf 8389402717) (lf 8389402717)) (lf 1148555360443678910)) (node (node (lf 1269899) (lf 98967589650476) (lf 1269899) (lf 1269899)) (node (lf 11953940565911115702276) (lf 1130533258909286422) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906676901) (lf 1062927584633323534) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 11745452171) (lf 8855401024664405458996) (lf 11745452171) (lf 11745452171)) (node (lf 120960038027404) (lf 129752774836292) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507057823949) (lf 1044917583901917206) (lf 132507057823949) (lf 132507057823949)) (lf 3342697))) (node (node (node (lf 7453250302387237781643) (lf 112160789856286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 130852286586990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 8707610875103090622472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 8707836081472738623544) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 954862087519248530) (lf 109963242962996) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575917) (lf 85221681168398) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 1044912086343778316) (lf 14832738461) (lf 14832738461)) (lf 1729450434148171840)) (node (node (lf 34636696838159) (lf 9371864818334892130348) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259987013) (lf 972867689868099620) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 675621313334919188) (lf 16577847527) (lf 16577847527)) (lf 3547567)) (node (node (lf 1062944631225090188) (lf 117659958689846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448841) (lf 1071965573368102982) (lf 5436448841) (lf 5436448841)) (node (lf 8523751535) (lf 7305658340891777351716) (lf 8523751535) (lf 8523751535)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p31853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116c3bcce2d0ae23fac1b28dc108a215f47b08e07008a400403587190ffa1e0c0a08d851f921bec0cb84a88df7108c2d7c35d1c1d116e0558e01008a4004035871d0f861da422d8dc10b5e0a8c09d8e068d5b20043e385248b5f15f40e9445b8afa3d841568e0703aa081c146c63905170d2c11d40ab808a4004035871d0f861d7c38f877d0f2615d40558e2d1fd6070c6e082831c5a15d45be87190e3e1c743fe877d0f861f443c9875f06ca070c0e084510d1a081c09685330b5616b471485770c420d0c28f86e0815715d402280ab1b82407c38e828b0f860a0c3af81c2851715e42ba8b7b16ee1c6438f871d203a1ff43be87c30c461f443f6879310161d7c1b2902303860704228845b0ca2195c145828d041a082410786ad0a6638ac36a85af07fa1e8436087eb0cd61bec3bc82fd05b502ae2ba804508ee40a4152812d025e031c0678d85003a01ac38c871d0ffa1f0c382875f0012070405581891a7940a62ba804520520a0c815c1c3204340843ac50299c0e11dc0a0812f019e3612813c20d0381408e2ba81c306ca0a0c22886aaa037388c80d9023204b04f46e050239c46408c15282cd028606547938d84a03b15d438c871f0e3a1ff43be87c30fa21e4c3af836503821144103901d0d55408e70a8e23008a38b4809878b20431fec38b901fa00201aa80ec53f0ca2186c29985ad1c51406e7119019828e381a80bc16f202b00d47be50138ae2114c1b24ff59fea1d82808cf0b0f19403e3be8792a01b002c0098441201709c408050098f861d7a803c4c707b9401629f862088e311c423584d6a0070fdc71450018042383a7ffc20f03813ff62a8842906b9121e35386130a81121624284c5090d3fee0328f2a9ff310ac1ae4ff7851e3f427fac77d0fbe16427f9c3791fe316547f7c5491c1d3fb600f801b19c53fae2b8845d06c93fa60c58fc89e93159c34786e70dd6165c7a482c49fcf1f0c38e4fe580aa01c215bc58500b20dd215ac2b505ce0ada7f1c5590b493f86023807300111a4631187f50ebe14bc34881c10daa081c30e4fdf850e070c7ce85969fbb08340e08fdb815e3f663ae87f30e593f5e23a83749fab003c00581289fa7002c0954fd18ad601340e1428180be0dca13ec28105be09f2784c0651e113f3e239836e8263130425d833d0dc104b6098801302591a4e2b385470ca6163c3ea87fb0fe21a4a342c0cf01f51a0633488608bf71a1429c86808bef17ec29b85f69f9b15a42ca4fcb86720aba7e4c0cf02553f1e3be87de9f8b00940f781a49f87033c0804fc189920bea7dfc6570d051aa6354853d0d593ef62c381d48ee71fe43b94fbb854a12027dcc4170cc13ede3fe87ec9f6b0a1c0e14fb380a20d927d8c24305f53ebe2c185409f5b187c38b4fab8b063ea602b81d09f4f01ac3a8c7511f4b1ff438c4fa38fb21d9e3f987669f43164c7cfc1c11f3b187c3ea4f9b8ff61d8a7ccc1d904451eb63fc87ac9f2f150435d865d09ad3e562bb85a09f2700940168cd29f231fec3c54f8f898613541ef4f8d8446186a7c5c48909553e1635d8f849f1315241c8835a9f0f3c5c3a94f858cb2135a7c1c2510a9600a40d34f818a920e542ca4f7f8cf21b3a7bec0cf01f90f561db84dd07a93dee28f83430dc53de627b83de8d431ae428d86a10dc13dde77d82a304553dd60ab832b021a06127b9c157065e02b40c34f718cea19bc2a04f6f8d720cdc37146d188c21c443a3410589fa1b4207fc6b70d9e1b4432b855d0a81001e07f800f0209001600380050796022a7b6c0331ed7158413781b68e0f002438387049ed316dc1df4f6780c63d9a39ac7f90e693d9e23e858506ed3d961a086e49ec7156c2d14f618542074a7afc62d0aca165a7aec54b03493d6e19e8efa9eb311042544f578d2a14bc2ca4f5584960bea7a9c4f707c53d4612182b09e9f00540954f4d8ff61f527a5c0cf025d1b9635c86e49e931f6c3f487749e8f105426b47ef83b207ea385c70b0fdd2c5e58c8b1709ad3d1679f87d69e871f0c3c34f418b020dda79fc7fd0ea13cf632b86aa9e77093c16447578af60dca387c70f0ead01fe0af807e9e733bdc1ae4f378b0216241124f25866a0d3a3a1cf250e853cd61fd8f338e261d22798c6b90dc53cbe2d886169e5b1ae40ea85830b0e1b92795c58906e53ca62c381d29e4f033c0944f25900a1f12077c0f501de005a791c1d904513c8627b84469e3f0aec1a74f1d8b120dda78dc58903a93c663c28f178fe61c923cec8050f391f8e3f987e29e2b195c33e4f1389e20f7a788c4f31e1f0c64786c6b70da13c2e3fe87829e1316240e94f07800215342e68f0586b61f8c3f987848f6320143d84f038e721f1a389c7130f411c4638887b29e031e1c3e187549dff0c4477747b58f061ff43da4efd8eda1fe439d4efb8d721b7a77cc0010a920d6c2ca8ef78f061ff43eb45a983b208922d3c5a70a6a16a277ac5350a6e185a779c5bd1ddd3bc615c82ef04593bbe0ec82009ddb029c116473990021ce23b5c8010ed53bae20984609dd309747714ee780c60dca772c2431dc7076418a82fa9dc3055427681688f9f1d3c30fc7fb0eb1187630e853b0c3d1c0e38187cf0a653b7e06780168893105422447ff90021ffa76ec8050e851d2e3e6874a8e7f0c540fe47158e2a1cfa76dc3b907b93b66204840114a5) (ReplayFast.packedGroup 6 0x31e480d805b1a7a00f48109026a03731e46e0900104be3854700803d201f01ac2ba871f0e3a1df43e187930ebe400e1b281110f413f8632b86a48feb15648118e0e84bf31e40308dc104be1de609e8e2284bf017469e80611b821c942be8e15007a04d46c2900d0ef2097c7158283054638b42b88feb0ca640c212fcb7d16f20b2c16681cf04be09ac19a82fb0432400a3bcc57d08a2117471682a30d561aa40e785390b42184480147258e4a015c02a806d1c02381c6e0828520b11c9670a8c790e4a381c80d8c788e4b381c01e800b0e4a018470081411b0a15d4800806b203a1c6438e8e2d0ffa1f0c23b87830ebe1bec3d08f7d09520a0c0c9812c8e4b3f0c703470d8aae16c432285f48df7410437d46df8a7e186a297c2850f4102ae0558c791c4a14bc227c57b074e0dca225c44b097a113a297ce15015631e4712852f0e4a370422d8e010dbe0ea47118e0f0186338c013870c8dbf1c946e0845b1c0201c400c802f19c61b7c3868e228dbf116c70080711c1e00642ba80510ef203041418d3d041a071436f85430b4a1e3e2bb90028e4b013c39283a91c46383c09c84551b0a030c6718027018234f40398fe11c0215d4382820d06ca04243fa878e9fc3013c5be8b790afa074c0e882a3053a0a647168feb0f1a1ff43c18ffd1c560fdc1388e29059e08641a682fa8e1b15d402880c11a7a01cc1068fe1059a0654094812d018e11440048365201e1c327f0c57505060a940e28e2d0ec2403c80947f58fe61cb405747798ef23f52392c7251c02030c6718071003200c46c280c9018234f4382c57500a201cc1068fe10e1a1c24382877d0f861ff43c9875f0e560d940e28117015d1c962be8f6103a63f8c6e08283054638ac0278e2d0ca615c422e90311fd514be70a8e070e4a0ea47118e0f027e37040618ce3018234f482d804b004e15f40e98283055a38b42b8845320261e343c887fd0f861e0c3fa8ffd0d2a38ac29783f70ab20d6c71485a107a21914713472580e200c40178d8519c604dc6e080c11a7a1c9482dd05b1c011c962be87250a86169282fc57500a21d6c3b087fd0efa1e0c3c9836508a212ac37d80271c1d417629b861aa0b715d4028820d00e607047ee875b0ec205f43fe877d0e0a1e4c1b284511f9204ac6c280c70046002282cce01018234f4106890911e23f2c19c905785de088a392ce0f004e15f42d285571c4e0f441ad87850fe61c940f6808d00e641560608d3c9f373e6c3ac5053850a070a818c79120621a52820c4412081414623b904f854a04b2826c271059d412e15282cca09309ac12f82faa08f13bc0c5852aa0871b5c10788fca07b0d6c1e88e26a07716b42e6502f84e2001a7ebc57b07463f5a815c28f1fd61e84804d0090f21408e2188e2a8dbf1d6c3b087fd0efa1e0c3c9835d06ca108c81d40ab9c4a1b7c055501d80860a1c81546df8a5a40f4811902f203a40f481187ed1c4615ec36f9018a06b196c17d501d8a5a40f4811901d205f3804021902ea03b408c2bd9035203a408a155c2a905560bea811c52d1c2a0114811857d0aee3804714900100d61c743e1875f1ffd408e70a9023008a40f4800806b2086411c70050439c5a0114800806b0e3e1df43c98feb1b821c743e187690a863d848218e06a047408c70a50478a5a1c743e1875f0382081c1078e29208b19147a55023808a4004035871f0e3a1df43e187930ebe1da48228e012046195c8205045a06a150c821c5a103a2188c1a5820704754106715903f8aa2383a81ece270a9a383a7f6c06b028e04f40a180191fda381c6e08d8502de09c4342503b88a212aa81cc7fd0fa214ca818c7c30fe91c2e3858786890f1fec3f840ab9c4a02ac243857b206238b480e8e070dbe38040218573205f407c38e87c30ebe070481782070af6083c7a58e288dbf38b42ab8b7d03a6168414e86450dbd40de0218fb58ae63ed2818c7ed1c4640dc7008043203e1c643fe8783028e40c470350378af6407481ace0720670a8c0e9460580420d72243c0ab1c4a121c3028e00a05f19141078e289e9716c430d46059c2a40043024779832a0b32302c575008a01ac38c871f0e3a1ff43be87c30fa21e4c3af83650f42070410387791c5a1a3429985ab0c0a38a4405c6450aee186a3bcc5750382081c7a546e388a20a0c09744879c4a15f4055855716fa121c70381d30b420a8c14e86451c5a1b7e36f8e290dae253a243d01b1c4a121c055428b8c460a2a243ce15008a4004035871f0efa1e4c38c87fd0f061de4800857d0aae2df481781d51c1e0d742438e2b0862361409d880b1b81121e32b86ab0d4e121c23783410dc540be1568fc3827637027a5c579204614fc32885330c0a38a4322861a901711dc7a540ab9c4a389c05587ed1c4640bc7008043203a381c80f87190ffa1e0c8198e0f00420d741ad8ffd0856202c21183d11c5636147168ce304e20a3c01a8fc31b8140ce02187190e3a1ff43e187830ebe070c2b98e2d2063383c405c02106ba3ff4215880b1c5609c46c2502f8fda388c2bd901d1c0e3d84812502d8e721d12814c1e105f53e967d28782a03b1fb480dc1471c453efe0108ffc901700841ae8ffd084638ac2ac8fbe8fdb15ec1d183728157389c7128e150156406a3d0c5750385116e2be8f6081570114800806b0e3e1df43c980ab1c02)) (q (ReplayFast.packedGroup 6 0x39e00180571c0e04dc6e08f291c0e38b40a28e231fde02ac70a85691f9a418c3eb87d50fb214843fe87fb0fe61e0c3c58809069618fc1b286ff0dfa3d2407480e70b5d418e0558e150ad23f343eb87d50ffa1fec3c1878b06ca114425484231c1e00ac1ae506180ae40ca82dc77d0ec11b8e3ac878b03861b8c1b250538ad24182809c00300ae02ac1c4856906ca404c2288e2d208f0ab4097503fa0b2163a812c1d320330a6417d4fef9fde02aa7cfcf5f041e3e7a800c7d50ff61d640e0820d20a93fb6107862d1f411e1e09680b90f0d1ece0158f811dee1a423c9c0ab1c2a10be1bf8e0e884f00ac3ad87610ffa1df43c1879306b60d741b2842f084e14341db84b90f6611827dacfb51f9f3e742ca4f29855a3ca27abc0c1000531e615182cc924b0a8c3fbc587039d1eae2c28fce8e3b20043d546918a923fe2297c58705463cf20c5c56b20a5035603082ad1f79000e63c80ab01aa0e840c584510a5e38548009069124a38042b5813d1b82018c23e8e2d0d22050c6c2871d05063c9c0be81891a7a3f74001806a8e3b15ac0e187610efa1f7c3fb8f568d2302ac2b5871f0e3a1df43e187df0b2a165c7af86911c5124967e190248a5f02ac1d08569008a0d943c8878b0f861fec3ee871720be3fb4715418b815631e406a89250a5e41a409e8dc11f8638042b5818b1fe71d843be87df1fbf3e04707418b815615ac0c58ff306ed14be49280ab18f203541d08e0702763704031852f00c602ac7b38e2d0ace3c747008fdf0c5a3d047144925815631e406a848b0b1a38541d8900101560e8449184531c5a11546e082a5091604b4248848f124a411c490500198f2406406a4ff38b1216047008fff1c5114be0218f1d1c01035663c80ab01aa0e64707418b8156019402f8e01087634f206ad05b1c4631e40c58d8501aa11d409a8dc081ab31e482d818b1b0a05047039069003a04d46e0892901aa38b4035852f0e3d0356031858520960a941a682cb025e3cf406a827e8a5f1df43ef852e8f671ecc3fc87ba8317416c7118c790156062c23984751c5a37042b38041125240fc7f9418b8316381c82d8c79015640046e08063019e04bc14182a1054a3804716856b0086070c3b0877d0fbe14bc4945001815601047128e01200216142c08e2d1c523fdc7ce8f5ea0034004831806aa07f40fc7075063815615ac38e87c30ebe419c8315069808601047008dc11f870a84784443b8ad6409a0c5d05b1c4631e40c584751f85062e834905b00c63f240678e2316fa2de40c4818b032e03142548035087e10ec00b807909ad41a67e18c78a0cf017c1bb50658a9215943168592a0c7409c69e46ad8d5a1eaa830c63f0b2d417e2a38fcca067161c819505b9c2a02ac63c838d0b1a0ebc49450598c7e02aa820c197025940fe010901b8fba3f1e3e1871d00d538960328f1c8b9f3bdc7e6452f8156159c7f9446f8e3e3f1c2c9428d9f8e1c7a12fc6370b2502ae712825f0af602ac1bc828d0f1e31e2146ce2504be15ec05583790b9e11bc14680ab051e14bc716500d8e3a08dc3e187689faf1d84299877d0fa53b9e0318fd69c4f10ec26b47e18af61c92237ce2504be15ec055837908de388c09e85cf9dce3702237c28d0086389c716857303861d843be87f701560de4712825f0af6173c23780631b8204d46c2900d1c56194c3f086949c4f14bc055489980c611f41ba47e188a20dba146ce2504be15ec0558379051a38022e7c25f1c4a15ec05583790b9e1e3e02c83728e4b0de41b945cf9c0e31e412f846f00c63f0a297ce251c1e0e5c711825f0af60de47e7446f84be02ac1bc87571c490a36032837284bf1c9470a8e2504be31e40298d3d0f1e097c63c828d1c4a02ac70a8e0f06fa388c1bc85a50aae389c7f18e2b0a72150c2d386230e4a014c69e80571c0201546e0803d16fa2de410683f71c521b04297828305960b3418786cd08de0a3c716446f85061aac353846f0db618440c7810d113114be1068575038a1d6c3fe87e1203607b41e885ce851b3854392825f18f2014c69e8e250f1e1c9412f8c7900ae380402a8dc11c0e38540298d3d007a083429787590ff61d8c05583791c4a16942ab828d1c4d097e12f8e14a0631ff43f050218aa210c433647e582fa04aa392c7251c291ca63fd87288e4b02ac1bc8e2520421de40388d85005e383c67187250aee1f94714502383da15341e8903a8fcb03043c3c3f71a791c9605583791c4a169c31185a51fc6150c2ab8e2b1c4e07b41e887250f0e1f0c3f286c10b9d408612f8c789f373e6c11b501f840e08da3fac7a103820a0c1038129002a02ea3bcc03100e11c9670785430fea00ac1af4705831204aa12fc0ab0702383a055ce250156097c02f8d3d00b231e40318dc100ca380401e8779074615ec80f871d0f861d7c81385731f9e38b212fc0ab1c4a3854392825f00ae38040298d3d041a00f402a8dc10aea1c14711845506ca1e343c887fd0f861e0c3af81c505060b2c70781391b0a09c47158ffd203b009c80dc0c319c51c1602b8e0100a634f4106803d00aa37042ba800b00262df41d480c319c61c146c2900d1c5640fc82f81c505060a3c16582cd1c5a09ac0cc857901fa1694707843f1efe155c713820507ce07b41e8897d8d8225f2382c0c900461c1212fce250156385412f8e010aea) (ReplayFast.packedGroup 6 0x37fc0398049041a1faa065cd3b06f634e2002cfe5005e0064007805500061f4c4e3812b025e0a0c00284790196350469d8cbf1a7215a43f480cd9e161f5c32087fc81970fbc70c8ce11c1a38843f485671e161ecc3eb8596800b05f4018802f0032000c0028d411a7632fc69c8d350fd21e0430f86e2800b0fbc1f583f11c322dbc5b98ce11c1a360c6ff80730fd201243c0878500121ca478b80cd01960014057816302c2084c10a8176938f01541b848999dee1ff23edcf9d0ff91f463ed87d090130e6c1c78e12900b1ff42a4802b1e7110ee024843a900315ac0e047fd8a92164a3fdc58106e91fe66a083911a711fce32086331c611fc680486e28fd702bc7ec81bc84ab09f412a8d468fd30f2c7c4425584aa0d2c4e347df832e12b23e9c7d30fb70e141bd8e128fa701541b887d19c320e4470647cd879634e23e1c5470b311f061e58e0c8f7f023c00b47bd8aee3cba3ddc3ef07da35123dcc58303a11ede3db8e1706f638423dbc38f070638323d9c6411c311ea62c483748f4315ec1ba479980923f723cac33d1eed1e4e2b58fec8f23151412f478b8ad63e7a3c3c56b1f691e0e01f843a8eff18a4811477d8086409a3bdc05120551dde35b8f7e87ab10041ea416982aa05a20c0c1570301061e0ab81868d8f1abc363416b82aa05aa0b6c15502d905960aa816482cf05540b3418582ae06120c1c15703051b6635886d88d230e54348474d8efe1d323a0c77f0e811c9e3be87268e3f1df438f46fd8f861bf23bac7eb0f311db63fc876c8e03200438046ff90021bfa3b7c8010f291c2640287088ec320143b747598fe61ea2391c7fd0e4500263fd80088a671f4c29944b98f8212e2397c7bb09711cb63de84b88e131edc25c47018f7212e216dc77b05b51bfe3bb82da80131c0400446fd8e12002237dc58106dd1b8e02887a08dc31aec7dc46dd8a9e3f12014c0291f25041635b81048da7144c7b946cf8afa3d8a06cc15d01b1198635d86608d9b1ae436e46cb8d721b820bdc15902f516ee35e85ba8d871adc36746a18d6e1b32340c6b70d95063e0ad818e88f71adc369447980c23ca222dc5851131110e030845a840b0cf435041738d723dea08cc0651e35039e02580511a69000e0018e1501ce012c37d40ab882a11fa001c0030232015434086c301563d9c71685670b120ddc2288e0f0a920de42ca87d70faa1ff43fd87830fe205cc102869482e704643408589000601541bb847b08f23d9c7168fc31c0e1b0c1d28e23028a36140678031002e02ac707854906f22de45be86510ca638ac0b984d7077a01e42a08ce30aba009c81e417382e6110c7be46818156000c3718e0f074a388c1bc8e010ad61ecc7c08d850fae1f543fe87fb0f061d6437e8e070d02000401381c119c6083405e8d3c8dfb02ac0018e0f0a920de42b581191ece38b47da804920a91b8e7008003023201541b8837308ea16047118e290dc61bee7ab8d3c8dc702ac2b58049042e3fcc0e04693872a1eca058c0b1002d1a0608c80cf000600c405585490d010ade2b58fcf038508161418f0883ff07fc17082048233000c15b80570232388c371869301cd1b8e00181191c460adc02b8dc1009e3854349c589074a0dca08cc0031b82046402390548233000c15b80571b8204e46c2877906f2046215bcdc11c0202ac02682b71c4615ac7ab8d3d041a07043b0877d0fbe3f7c055468186ba3ff4211900b1c5516ae312858e82ef12e416d81770f7d0ade001804d01ce02ac2b582b71c5a0a3c7e887610efa1f7c0018fef0156164431686811c5104660558e0f0a92000c3498dc120c238b42b380c319c603040138d3d00e60464084903f0e0e1f5a08cc5ab1c46370400180e700b21a4c09c8d850186338c01880c11a7a01cc01380ab0a9216240e882071e120a0c8308e2d08ae02bc395872d0ffa1fcc3c1872f06ba3ff408c84231c56031c80546c38b121e3c00146938b56388c3498e068d2300ac3484693827e37022d5c00301ce02ac7f782b71c5a159c3408e290b563fb47004681874a197602c85af8b020dca2d5c3a500b23caa15bc3a508e60ada22cc5b10be110be2b486e31e9a3f32073c0ab1c2a10bc0018fef01ce02ac70a856920023f32162c5691f9a1f543fd87590f16400a0e6c3391dc9039e3c980e682ef1f343bd40e79c02039c0bb81cd0f221f0c3ee80ab1c2a15a47f8419380ae3eac2c18219043a40920bbcd851c2a381c0bb8e23027e370406790130f221f0c3ee9053015505de7038d851fde000c02b80ab1c2a15a45be8b7916f62ddc7e687d70faa1f643ed87fd0ff61fcc3f487830f1620243ba836508a214340bb8e2d0b0e41642d78dc108b2044408786930a42149c294834b0dfe0b1437e83090daa1a9432b865d1c56135c36183b509721edc402873702d216ac33486810326231a349c003095216ae37d901d1c1d05de0558e150ad23fbc7e687d50ff61e2c1b284510fb61fa43ba87d70ffa1e0c3e880030062015c5be8b791fd637040678fc9025e0cec14182a70c7e0d2c162824f0d0a040422086fb1c1e38ac01386530d2614cc67186d50dae16ac0bb8e2905f6160c10c86208b5f033c82340e79c0202ac70a856901ce07343c887c30fba3fc405541cd800641847168057015638542b483651fd611446e082a103a607342c187871c51))) (q (q (ReplayFast.packedGroup 6 0x381a715c05900a63aec1f78d7a9c0f0f2c1f088e49a6f00940f481a49133155475247e5875200cc7f2472f8f5a1cba0e6c561036d03366258c471da21f9471a80331a6e01647158ed31d4a3b3432080cd1cb63c2444c858903a2090c19c81cd036a158476b8429127a251c225864904e6381a44cc0cd1cb638ac7698d371d9a190444c80590fca38d401981b1036e079429a81d11dcb081c3dcc2371f46165a066cd371dca38ac7698899019a1ee278cc4bb09053bc629a83729dcb34dc02c87e51c6a38c601980709c5b0c547774e2b889e34da714c09f07c1226669b805906f22264768839b1d99389e02b80709c473b34706c3ef1d75370601980570fd536fe1f78ecc9a7f156c0da4d3ba04e3e747c04d379d9a3aec1f780c11af534d679f8dbe9a571f742cb47e59d4a00b42aa8ed10182030c6bd8ecd1a3a0e3c0f483cb00e61f9268fc02d0aaa3fe41288af78f121c3c0d348998eae3b4a0fbc1f7036103361bc83a71d4a3b4c0668ecc8fd715f42ad87db83a607440db81cd0369113e02c844e8f770aec15a8285121903362b580bd019a34723dccecd1d4a35ec1f3c56b0fb50f861f084bf07cd173e0158dc0887f15242e787c083ab087c2c181d483eb087c3dc416191321f02065c43f1c4d00160b080cb000634d469d87eb1a56001469f8d370f762bdc57a8193027207d468f4d41818e03ea0fac26b03e934de0b087eb1a56001469f813f1a6d00160b080051a720ea46a0800306f2030c65f87c11e1619046a4c7d70b2d1fae0b080cb08f2352469a8d3b000600143f58d3f08a625023f5c4791a9215c40618cbf06f20ea46a08d39019b03343e0416180060fbc0b041f5869a0b3a0b0c0cb02c2015c0618005074e0de40018e0d19c20f2c3f5897d1c1e386a0b0c00307de058203bc1f50b6a01da70cc333069d380638087c68f67090c13b47998b0e07420b0c0051c320e9424587991c020de400187b30b2e1f5c78587c102c138660028d350755381e10c82fa9bff07842a047eb9e3a1faa6dfc7d70b1d360e29d85f09a6b032c02b8f1c80ef01dc0f147998f3238641d48e168f330e941d38e2e81cf3bdc2c740cb819634d400180051b0634ec2ba837901ce34fc1d48d410f3234e2073c0cb1a6a000c0028d831a76039c32185230aea34e41bc80c3197e009c1e5840f0f4e1e947858f9106b2123c1b24d8386f20e9c6a08d390ad61e6632087fd0fae3c2c3e080c3197d032e00183ef0006032c6ff80590f3125f62a68073004e07b43f2c08d1e320d6a0b0c0c319c1032e001800500da032c4be8e0d0752385c106804906f2030c6708073004e0f2c0b08dbf0c86148c20787a70f4a3c2c38387290c3e0d6c057852d022607120bec49114cd058667083cb004e01cc0b08d8308560d643c0872900121f9405741619f92033c0be8161025d25f61bc8e0681970de41d3805912fa032a710c17d1c3f14840cf4e1d888a040270acef51f29383e2bb85570c8a1682703c97d1c3138161e48f889c0338441d28e0c9b8310ac1ac4d8585063cea6a3c4f10a55350e19e82fa96ef13cc34047e5818e1f925b9c4ef088d1f6e21d86410fb525f621d86410c3e166245ec16f000d1e661f983770b023812065c3f306ee1604718400580060014065879900ae1ea445e8d2b1a76013c0388019005e00c469c8cbf1a3e0f2c4be8d410afa04dc7f18d371a8e41842a884311a920d7c8088fea92fb013c5bb845d1a9240cc09b8d36917b1e6402b87a901960014001807100622dcc1f78d830272385c25681970f6d1fa607880d88f9b151c2ca47c1804e1fa23ccc0cb000a000c3cc87d30f8234ac69d87bb018632fc3e688bd1a7e169c25686450a52350c0ff83e703da25d245ec45514791f063e083ef0005228e2a8835c8f83000c00280cb0f321f4c6df8dff008e08343f585770f82030c70b8ce100e63f8c70f8e0d004e3ff43c087df8e52002408480ae8fa3044408788a28f331e6469a80051a56032c6a080030fbe34ec2b5804d018632fc3e88d3f095a065c45e810d021e1fe60e1900906c91f4622a8b771a711e66065800500061f7c5b980c307de38646ff8ce10ad601cc491810f0f311ede491810f10f9032e3db80030ff21f4c06547b78f6e000c3ef87d107de1f06061800319c212b42d385290f821fac2bb86451fc607fc70d86811c3e0f9c0f6897c8fa31f7c3e880028f6f1edc0014d458af2169269ec42b1009338e262852a96fb15e47f04b7b886228d25bcc52d06b52dde01385690fd240441b24b75899a0f7a5b9c3ef1b7d20263ac87848f6f1edc02c87a1101238441c88e2e8b331f542cbc5990a5a165a5b7c641124d271e2a382b68fd70fcc1f78e1c8fbf01641b847d380b21e82253c51f031d0fc628c852a84ab2dc45ba84d682ef0ce477841638dfa1d7a002c00300aa3f940078019005e00c40028163025604bc1418177032a06441f78cbf1a72347c1e5825501ce34d42ba8821038603943ad8f0b06b1095668f84430afa34dc7f1825487d70f2c1ad41779fca003c02a812b02fa04bc0b180050f4200c40178019000634ec6708e0d1b0601cc1e5819702c215f40bb83590f0a3c5c04683f303da387470d82158aae084e32285a282ef108c21584a71c2d058614181611a75058e02a80050f423f9400780030f6e1f7c095416199c2) (ReplayFast.packedGroup 6 0x6343fcc1351bf51fd62178ea4831b005406b86610a8216e417d8221031a02ea382c0cd197206247fc8dba885f10c44514189858a3b4c76a872502ea07d472d80391fde400c0678575019a32e4021817503121c14793845105061fe2162c725019a32e476a817503ea396c02182c51d02400c0a08dbb1f6a06247938ed70506271a162ced502ea07d472d85750e4a033465c8043058a3ca41368dfb1b763dfc3fa80cd1972007476a817503ea396c02184279f8e1d7a162ced502ea07d472d8575019a32e40218c4518920b146fd842f1b76050c16582831d4a070c2a48426885f1c940668cb91daa05d40fa8e5b008600e406781b70a8610ba162c0cd19723b540ba81f51cb6010c09a8dbb00720b12392c0cd19723b540ba81f51cb6010c005805f00b63aec6fd87251da60e3479482c5836e150c16247258016156c0ba805b1bf63ca40db41f580ba07d20bacff3019a32e46bd803f1d4a008403587170c3e05d472d902720123fcc0668cb91af600fc752802100d61c6479f8f0b0e4a05d472d852d0ad60d747698423088238d40d3824f000e34dc0b78d1ca0133fcc0668cb91af600fc752802100d61c64785872520064024296835d06b6108c80b8d1d07963b32804cff3019a32e46bd803f1d4a008403587170c3e05d48138e5aa0073a04066901319711b7e29e86de9ff305047404ff1803a0e5c7fc4e2b806e06d2392cdbb0e4a38ac7694f4d88ea0dda715c1751cb6033465c801d1af600fc21d875f1fce40240354725819a32e400e81751cb635ec01f8f4d1d7615d4813875f1fce38ac03542538ebe0de47e34175819a32e43928ed304a63a042218dfb02ea3f7609a8dba9f2b1d440d341758e4a3b4c1298e81088238d40ba8ea4888300e47f741758e4a3b4c1298e811fe205d40668cb91af600fc22087551fce01ac1bc85a688833b540ba87251da6094c7408f951dae154c7f880cd197235ec01f8d37034e34741278ff300d605bc38c80071e16108c1ae4253819a32e480980cd1972400c71a801f0e4a3b4c6bd803f1fba1c6479f82531dae051c0a08ed11b76110475290170aaa34dc68e50038e4a3b4c0ba90031da93e562ac8f94849b196c12650038ab63e527b0c0611ec13ed601c856104ea06da392c0cd197235ec76a8583007e3ed475d80650e4a3a94010868500d53ed67528569019a32e41c68d7b007e00847b4c06b1fce1f74706c63f0ff91a167f387dd054f18fc2cb421d8a9634da0fbc0791ed105d63118d7b03ee3b4c7668685200638d475280cd1972312c62382a71d023b542c1868503a60a640e8821d04320bec7f8803f0726155403587191e163cfc1ae83eb034e108c68e824f02ea38340038dba9c1b033465c83931f6a3832801cc4b188e03343f58769806e0312153c0cd197200fc1a582a70d0b019470642a7819a32e476a85831896311c0e8820704761da47f38fdd0032007c80141f78c46033465c8ed50b0600fc0fb9023054e38d400f846f1d760dcc1bc900c854f033465c82a7007205046dd42a79daa160c0e8821d03a60aec0668cb9054e0b7c15981411b7605c41398684a047033465c8061202704ec6fd42a79daa160c0668cb91896311c10e821905f604ec6fd8061054e074a711c1e50a8606d20fbc1f71e12388a0fbce81019a32e43118ed50b0600fc6258c4705420a7414c8dfb2026081c10c81c705f607dc00c90231c6a00dc01c8d1d1d4a36ec0398399019201ac3838718a04700640668cb90a9611bc75d837306f201ac38c871b1b7f3cfc3b381a70476093c1a282ce83ef3a040668cb9007e36fc75d837306f207dc71a801f201b01ac695cfe71a5507de0668cb903ee09a468e81b11e920794806501d8ece08da237c569071a11ba809ced50b0607440328e2288df007c2a5846ea01716e40f150018a7e14dc3414d358a9615943168d351a6d3d2600d803f00d53b5680590011a3a3b547a48ed30aca3b3431581611d49404600d85650c5611be237806aa0173d2476980cd201232e2236c46d08ce135a804c39f1d993f7e1e0835a9eff033465c81351efd3e4e13680fa9e933b547a48ebb07da3b32396c35d06b6138c20983d70eea1cb27a4c0cd19723e4c02080431bf63d2472d4f939f263d346dd4fb5819a32e400e857b0aaa069c7fc82571da23b5c1d18fe29f273b340668cb91f263ed476a8fdf1d9a017c0668cb900d61c6438b8f0b0c3e3ffc72d900920023472804d009007238d41f58ea4a013312c6238ea507d6400e3f58e349fff15bc7ff5001817e3f7e7ef8d7a9fe73a940668cb907263b327f8c0cd1972006400f801d1c6a36ec7f7c55b1fdb09b40db4fb580423a92129c2531f693f7e76a83f31d993f760668cb900d6051c09d8ed11bf63b9c7ecce2b1d753f3e03187569f8b0f047dcc55506b53ed62a981a687d715541f54fa3877216ea7cfc35d1f3b1e2438f806a9f27033465c83931d493dfe0c48dfa9ef7017c3ab4f7780d63eb40e04f738af63d5e1d185a49e9b033465c8135028637ec7738ed09e93033465c84431dce3ce674081471da13cbe2be85a49e53033465c813b026a3a041368dba9e3716240e84e2b870e3b320fbc26903ed033606180cc9c0f19041c28592819b3b3468e80cd1c56381c0388379074a0ea475d8ea5087e3b4a703cd1d00663a9471a81ff03d2)) (q (ReplayFast.packedGroup 6 0x148c56e50bda18e42a485e838715b142f600c804500d61c6478580192179435e85081a5158d4356022815f02b602ec10f8ac921a715d485550d197b643345c650cf846e081c85780c4a19b010c2b590aaa1970de41cf817917ed43261c38bd2a18f07b417182f50402135426183e5217f428c4bd50bb8d8223b285bc15f02b6404610f80ba92fb0f444be4f0780d203124aac0c1045118a617a8955040e42a417182011e0e00648088629216e2a040198ad121422b1c2a68237034a42e679f8764a16f18a40f682370eca40c479f877f0dba2a5c0198b6ca02313542618ae903da42da783c955040e42a400c8f07214242e42a781a50ea61d9c31c82369e0f0bd41758955044a08a485482e30402135426183e50072081c00c815b1e0e404431490bb217e07b411b876520621dfc5968135028243165a48bb121830a847ea50bf95a20e0485f50bb8c5201ac38c871b1e161d9c8604f07a1763c1a860c23703da42f6568854d21460d6a783c041008a05740ad90bd1e0e04ac09490c10542430e5988141176943060208f071f86430423a8141028e2cda783c6290b5a2b0c7838b48a18318a42d68acd17623c1e0f683d11e0d42f6020804516822ffc5b081411f862f2285dc04506f242fc85e90bb17fd42fe1bc90bb15a942f631481ed046e1d94818877f179e42ee2c48280a17342845638b850c5208dc3b290310efe2db2859c15d02b6050409a8b6b16860a84094495585c60bd410090a912aa42e485090b3158e153c31485ad003242ec0d250b3898613541f282e305ea08044aa90b90c5216b485090b30a9e1b7485dc7530fc6428c2e650b3a1662db285cd0a109aa130c57490b787ca2f8c859c3d111c9255617182f50402135426183e512aa40465f18ae907a207b44bd497f8afa07424aac4c309aa0f94854803305c60bd410090b302be056c0f6901107a225544bf80bb216125fe4aa84cb05d607442c386e50c0e25fa808c1ed152e42dc5c681d10b1215f45e78bdb008a0e342a2901117a542de10788e0a16b0e7c5e950b382be056c05d8abb07e62b62850d0b321422b92859c1e903da2e0a858d0b1042208345d250b189aa132c26184d115f2083c58b50af82be056c05d50ad971a083457f50ab82be056c05d82071eed42a60ae815f002d429e0228f698ad23da2851d0a315a20f2456c50a59e7e1f5c2c850a387a20f345e950a183d62b1a84fc10f03051dde27c83190eed06ce13781b2a13b021c0b5509b8ba6177c2a0509988021374043816b1a3a421a84bc6bd212b16dc26b509389c23a02848c11d0246005a847c5e309fa1054250907d088a3b6c7b8508d8a121ac40aa84e10e01422e20a84a1088d06e613a81b8a113077c114508789ba40aa842c5dd0ba21502841c6710cee1502840c53d0a6a1a0a83fc3b3075a15ec1bb507d8b360d9c1d5507b9d2232ac1c08ea899070dec1c98c82a0f316cc1df5077863e1b0a83ac413091e10da81ec501207906e62b081b8878712dc1e184348457146c365422784560ba411350738b7a3c32838c4130e1141be308906d86823cc2835c4f31e1941a620e80d8a0c70c4c7865059897a120a82ac51b1edd414e2af81b4a08f079c12c4f2785420184793503f8abe06ca3b8c6ff0ee20a4281ec31f1e1940ae1db83d6a04b071c7e550238d321a7c809c5e10baa1502804c4f3063a146419e8f0d0d963cc42ec8fc69fdf0c747f75003812e024400b4ff989e61b0a7f9c3b707a53fbe2798ed6839f160c0e74fdd8c220d041128fd980ba08a27e3c57f01fd3dfe0e380b704453ce63a087ae9e53157c0db43fd876e0ff276fc05d002d311e29c8c469daf17947864ed58bce027c1004ed380c63c9a768cf3307f93b362c2836e9d773e143414ea58d1e299a740c0e302d1396e13f8e3585de07f26fdc335045136ee21c84d682db0c14271808701d605b26bdc57d039d34763ba873c997315840d94c4b877e135a624c7390e65311e29f85f0988b00e40d849c78ab606ca451c06306e122662aa8d368ff3156c3fac03303691f4e1d387d28e4b016c76f41d58aea07020c5cfa71a6d05d602e81d48267007c7d3821c819b3fcc0668cb91daa05d40fa8e5b008604cc71a801f00d61c6479f818b1a3a226469b42c58ad6152c3208592831b0d0c28f86ca831702fc0ba41898a321b2a0bcc05f0b5d04ce76a80cd19721c9409983790b5e3f62099c725019a32e476a817503ea396c02181331d7616042d78377031236ec7da8ed7031a3b4c2a382c508ea12847528ecd1bf605e43c0861f1fa2062c1418e811e520b2a0bcc0cd1972008423a8dfb1daa312c62387c106b634741e081f7027611b474081790e0b09b400342c5831236ec7da8ed7019a32e476a817503ea396c0998ebb0e4a16bc0c68ed30a8e15ac76885950fae3c2c7df8ea4831b00e40668cb907463fbc79c41898e4a04cc75d8ed50b020ddc0668cb902863b4423a87f882671c9476a817503ea396c0668cb9031236ec00e8705031a228c6fd82c504de3b5c3fa80cd197215d402181750f02187c7c886e306ca0a0c2288f7f02650b1638281891b760b14769855b036e00dc68e8ea51d9a0f841e58901059e038c0cc88229147033465c81891fb9063638280cd197206246dd82c51da6156c76a857702ea1c946258c47001e06dc12e826f04d2) (q (ReplayFast.packedGroup 6 0x56c0cf477d966e051c59445cf8ece0d2c11e42158b9e2a7c540877d0af613540ae84c309a2057c3f090dd002e0f7c54b8039042a0f2c54483a31546111c61250dd87ca1df43f086450b62155c26a82f505c6130c0fd86288fc3173c54882f505d60894557820f153e2a0426a84c307be2a5c1e588f28b9f1df41f285cf1592010c3f08f4900d61c5c30f8fff1c1e2ba2868c06b1f5a3ffa3f0c5cf15b20e4c56845cf8efa1f842e750cf972a0e4c5c64d35982e0e4c5f14215842a0f922e7c77d07ca383c00d815d02be34d400b8039219e010c03587190e2e3c2c30f8fff182e2f8c5a083cb0b9e1fb461450cf9a6a057c0ae8017007242d6592813502862d147738b989a6b006c69a8b95171a2da41f5c8991e020faa69ac01b008601ac38c87171e7e187c7ff8b8511322f8a3bec10315c22a9c6078b9d17b6010c00d83cb072601ac38c87171e16187c1ad852d0efa070469a8b0ea14b43045ac50a387ee2be280dc225215d3d2600d802115a13c9e7c3808c976315f42d04b6f85c6130c8514b63803e006c56341b9807206e2585c61f0efa2c3a081c103146b28d454f8391152d28d61cc90b48d0b152c852821c826730a48328bd682072ec4081813315ba2b64320901b21be2b1c2a5801f21ba3f9c3ee85930ac6159c5b1868482672ec4099863f1e4d04ce26a84c302660f7c1f2855f176228d40818b0b0b6217d40f28b6f1e921c6c3b3863f219d34d610390ae96df163460583b316dd2c2e26a84c302660f7c5d88a350206163458586411a6a2f5c1d983cb146d34d60818bb102662c2c320815f02ba005c01c90e9165a2f8c8738f5e9693435c5a44b0b9816305c5e9862d21d104ce5d8810302664344871821d1a6a2c2c3aa90e51fce19047a48c16a1c7000c32090e3170a15940b08b6ca1c7000c0818b7f176204cc8688f490e323c2c3e08b6c8267006c0af815b0ad20114099800307da43aa51acbb10206188c8718a351e4d43ae1f78b8515ea42ac05d821f16d1434626a84cb0986134412a81331a6a010c01f8bff172207d45815011979e11bc5b64f278036163426a84c302be056c1ef83af1e4e2f3c5e983ed07de2f8c57f901121a13c9e00d8d2b17de15a40228f269a570f2c48f4a359762040c871858d09aa05740ac84c309a2057c6958c0b16162dfc00b8bd707be0ecc01c83cb088e2cdc42b80e514692c2e0998d35008600fc6148b99216e2c2a695c1031762438c2c68d2b0c99439e3eb8f0b026a435c87350e9a1d61f5c78590e90f8204d486b8b4ea1d741943fe85630ace2d8c6284d2b8c4634ac7a450e982ba057c00b803916661f0459650e7969e1f045a44f4980363d2403580430082435c5a290b715e543960f4821d02661d4c01f80410ece08dc10390d7215e2bca871c62315ba406c86f8ac7003e43747f387dd0c46165a86ec06b0082437286fd01b02ba057c00b8039157e04d486ed0d71585406e56a8569008a2b440108f27a0361ff2237c04508dd2ec65408a9702062a8c54f863f0a921f0478587d70b1e158c2b38569156e2a6c5b1c47306ed0a9e239852e8207040c54b8ad1054e006c3ee8fe700d6051c09e804500862ec45a48bcf1f862e32342caef171204cc69a8043007e31445d690b71639040e342810321ba2d8c78590de96c700842a4869106ba3ff42118b63159a1f045dc4b6380d62d8c0218159175240bc5924b6382b2056c035813d008a438c793800704e22d8a871cb311f862c82870c15d02b200e407e4103a1ba2a0454a81030ace15ac55b90331521040e013854902ba05642ca86930fae2a247858f3f06ba3ff444c842315662a3c13880390205437686e90df8fae0a9a86ec15d02be3c2c79f8691028e2a045448899151e00e400b50d98b623eba86bc15d02b611d409550cd8ace1652863c1ab03f5428e85186c294731b5c51c50bf85ea0bac0af815b0aee15f4850c225017530f629d85f8984b10ac4974bc38aae135426186450b6218a61ef85f487cb42a417182f504021354261862915ca0f945ef8bc3155600cc8508c2500de2fec60983cb06f625d2612c62921522f0c555803317062f7c5728019184a30f46178391182530f631490a917862aac0198b8317be2b9400c90c6984b22643aa8f43217d2f0e31482e305ea08048548bdf15ca006486b8b8300722f0c6178399184a433486c8c3ca19b42bc10f90cd17414366316856502c2304a612c62905c60bd410090a917be006457290d7170600e45e18c2f07322c4c7a487191e161f046094bc397be2f0c1bc83810eae2fea5e1cbdf21ae2e0c2ad8b3d184a1c64785842f188206cc5e1428b851616825e1c141178530960a1813500d630945ae80451dce2fea86bc8990eaa3f9c86b8c2f218e2fec022838100d5435e44c87551fce0e647a4806b1a6a2c4c0218c3d215e087c5d050c791321d547a187e1217f0fac60950bd80e60232314c2e305ea08048548629217a135426183e503da42fa85ec4d509862a0401983e5214242fa851c5590b3d18a631490a90032431c85e8ad50b02428c57086370a8a436486b8f3f06e61f5c86dc3790b2d436631b8581003200e455f8ad10732151456c8e051e161f5c2c981430ace0ddc56e847315dd428e31490c7217a2b542c090a900322b6431d8ad1214615341c9835b0f0a1d6420783730746) (ReplayFast.packedGroup 6 0x62c1008a81155607b426a84c3153e0f8c1e6897a8317062c10f8631155d087e3f980df043e2404542418b81be2a04005818b0fe6037c10f8a8500ba2a4401e8955155e24062bb890092ab083c7cd8ffe8427155c2bb8212920319142d880b70c351fce06f821f150a017c54d805d152215d45408aa7153e19041c28161152d0a2e0f68637046d09461e38708831707940c5421f814e031210ac5570b45062e0f49053151d040e0ae8159003a2d8c7c98abe81bf0f94081821501be383c60740df81be05740af828b042a2b6410f81030b06074410380df17a60f942d884d509860f7c17a82e309a207ec5b78003043a42a44728753006201bc3b388e303160d442fa88e70aba113210ac2510fe608541f5c38507222f3a10ac15f02ba005c3f98251043e037c08181f5042a0bd4171803303f60fac3e087890e1e087457a83ef16e11fce10f80df0206160c0ae815f1202005a1f5c03307d601bc471425187ca135426180df07be040c707821505ea0574171815f17b60f2c00b803303f62e040f4897a842b040c1f282151c1e2b8210ac21f0206160c0e8820701be05740af828b15a20e44320815d02be005c5638ad1005a152410a903315de159c3fe87d71b7e1f6210ac031157e2b1c17182f1159a09dc128806f11fd040e4aa80df043e05740af87f302062b6460b8c0f0c5a085478d8017040e00cc0018975843a215e80e8752842b040c60b80df17de0fdc10a410381be040c06f821f12aa1fcc17a82e303f642a442b8589120301bc1b9485789aa130c1ef88570fc20f2c037897506f60e445fb47e18fc22f3a3f9c10316de0fac3f9839115c207a45c047f387d605740af8bc31202005c00c803115d207a45c087f3170a15940b04ae982b22b1c5708ae9157e15543208565100a419421587d715ba3cfc1d28821834e03ac4104bc386c2215c0f483ed1709255606f821f05ea0bac2be895503a12dbe56c8b4383d2000a1f5cb4315a1087e1f5821e9203135426584c309a22b540f48254843f0bd4480821f07ca0bac1118bc316de42c44058c031ee608743aa8f430f8242b27b9cb0f041a2e72601cb69041a2bd2405c5b110152dbe10f82eb05ea088c5b780de97870bac17a8223043e037c5648abb041a2dbe0ae815f002e135426183df00de23c41ff88f296d70bd4175901a968707a45b649018206037a470c3ef15fd0fae06080de843f037c0ae815f043e0a2e0198016843f2e5456c80df05ea0b8c17581fb000607a40608223160e0834470421581822c1a0c5c623046e07a40018103806642a206fc2f505d6057c0ad821f1202040c10a818b01be2a7c5f78f490afa01141f2855717a607441c0820700d61c5c38d8f910ece0fac1458bb887d7110c8198b4f1fd6307a10fc3eb07ca16c40818215031619142bb861b01be2a7c5f780451e920bd4175821f0446434c5ca421f87ca16c40818215031619142bb861b043e03121f5c21501be2fbc54f838117a5037e5a18f4901be040c10a818b07ca0ffc5b583cb15aa0fac42b4b6b979e01141f683ef17c62bfc2d886450aee186c10f90d31719215e42b8ad49687037c54083cb152d037e1f28103042a062c06f8e0f153627461f68aae9203428406248238aae208a06fc21501be0e1c1c98bce904716c4322857716de17ca06fc21501be208c56a485787da2ba2411cf4907da2ba41f5c3ef21aa2aea06fc103042a062c1f284d505ea0b8c261801b01be06841f581fb07be2f3c38687e187da2f8a06fc103042a062c1f284d505ea0b8c26584c309a2037c0fd825507da2f0a06fc0df042a135426183df0fc2057c0ae815911ca208c00b803903562cc407189008fc3011406f801b00d61c6c3b383e5020608540c5855702be056c06290bf0176081c0d9c2370c46168206fc01b07ca040c10a818b0aae135426181e503d2215c38c87171e163e4406f89d107be1c3485480390fc20fb45da8bcf166206cc2178c028fc32f8c3f08bc9085e06cc62649d189aa132c26184d104aa2dac02289d1088640cc5a18feb1711274602290c281bf215c38c81e903ca006c1f28103042a062c4e88f7307da037c5e1cbc31709430e5b483ef0aea42ac57a40df87da3c2c0f2801b09aa056426183df0e1a2f8c1ad8551189a06e406f8b409ee73c2c0f481e509aa05642618b7107be2f3c1ad8551180606e459880df9046020c06f49d1842a01145b890a90072274242bc1e9020608540c58857008a010c0208b9116e22d3485484430072430a4e8c1411661215e00d806a8fc32e145e484411681062e26a815d02b2130c0af8ae1154e303c5fb801b070e01143f0818b03d22e041ef83af17b6215c041801700722ce406f871900d5037e785870701be0d620c5cae1154e303c5fb87e1070e13540ae81590986057c0c58b8107be0ebc42b8975002e00e40d58b3901c627420c5c7e1008a0e1c00d815f02b60fb4035818b18661c642968723217a2c3c85580bb043e2e723f0c3cb17b5085608187e1181e2a9c570815f02ba085400b801917b60fac5c0803916723dcc09a8b589ee7057c0ae801700322b8460783eb170200e459c8fc302822efa1f5c39307d51f861f28557042a132c26887e11f863dcc819848320fe1e8286ed0dd17ae0e4c60550dd872e0e745e947e18eae0e8c17182eb069e130c265852b02b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad421782c50b62000c60d8f5d0aba07942fa862311c10a9e0d98035006e15243be806500d60a9c85b82c5a0ca305a153c03f160d04ce0a981030e5a11bc0058035006e0b14320871f216e20042a4877d20ca1ff45c28b410ace05046288bc905463ef410381330f0a1e243b3870f0476069c1a28f3a826741942178691189a0a9c099477d8016056c3eb87dd1e163cfc7f3835d00d6010453f8b212182435c3be4a7f8d6642ca400c15b16da2cb42a58be30aca164c3eb8f3f1f0604d4862471f8c8200dc01a81150e3e2db45968aff0a9600fc03587191fce3cfc3ee81a70b26095c2b3856517ce2fac4008be28e3f190401b803514fe056c3c48f0b0e3e1f5c03587fd007e01042b38af3163a0ab47ea4a7f8c8235242a4835d1e7e165c3ee8fe700d600fc57a86b315e123863fe856720ca3cfc2a4835d022a10bc3598b8517122e1c400c5b10cae15747d742c5820611bc01a800b0e5a054c162806b008601045928b4521ae050c5cc42c5820611bc01b80350e5a054c7f387dd10020b147f387dd0e323c2c08a8b8d17422c9432085b10b0210bc3fe8ba90ace15745d686570a810b167f387dd058920065b68b690a9219042b5859288df1cb40a9815d02be06cc23783c1100201ac38c87171e16187c7c48b8d0f06005c02f8afe900305740af803d002d11be0a981b30e5a040c0ac815f014a07942378f5d0eaa3f9c0358043007e02fc57c446f822a057c0ac80a503f206cc5b48641008615ac03587171fce187c3ee878310021ff4237472d8206095608a8021003e0952237caff040e2dba12acb3d16d9054e081846f02a600845e7872d17a5054e12a808117de011403587191e16054c5e946b58782304c5e942558d6a095438c806b008a1dee01f80bf16050956040811509aa056426584c309a2057c7858f3f0ef63e241e080a503ca07e47ae815304a91dee5e7872d817e238235ac1150b62025c04c8037006a02040ad86b50e3201ac022804300822cc45c88b4d028243045da46b5822a3cfc35a8b2d20222db4311854b034e17d412b855d17cd1ad679f8f0b0a920d740a98b3116e21ace07481a682a715240a980450ad201ac38b8fe71f221f741b2872d0d661ad4381446f820605740ac815b08de1dec53f8bff179e41942a487d70fba3c2c7f3835d00d6108c01e8041169a04a41508bb5028240545984a7f8102054c022856900d61c6438b8fe71e163e443ee8365158629fc5f1872d8a1a15a42a48e0706b60edc3964ac387da41945e9477b80421dea3f0c04300160064855446f88de040c3f08bff09aa132c26184d1182e0fbc05f8b168fc3010c3c985490ef71f845e9446f820604545c88ba50c5a11bc59e8b688207037c5e18f0700ba040c3bd8b91174a0fb45ca477b81be3c1c02e810317862f7c5618f4901be00f403587170c3e200410780df007a15ac03587170c3e070c1418f9105d6016c2658bff16c21dec1b28c5108a23cc43544ac381be00f45708b9d1866006c8684103820604542d880df1e0e016c02e8bc3159236fc5618bf7173a2d643bd83e318712b0e5e18f071592037c01e8ac30ebe3f9c7a4806a95872f0c7838103159236fc08a85b101be016c02e83e315862e445a68ff7180d2b0e06f8f0700b6017401e8ac30c822e545a7877b183d2b265b28c0f071a2fba561cac300363dcc5fd8b9d16b21dec61c4ac395c22b0c5648aef071a1dea081c0df1e0e016c0058f1b00362b0c09d810315993c6e06f803d17863c1c02e805b0c463c6c7c98bfb173a403c5ac4f938c46037c01e8f73871a403278dcbf715aa2fbc00d839f2019310617184c3185f03fc26582eb0d95304e2a4835a97bf2f7c1c68bfb870e303a5efcbf7073e2fba5e1c0df00d22e0a5d0cb9d174a41945c64b8380be031259ec0371679249617a82eb124a3f648194b5d8e16408259ec55f03f206d2589c06d0e512b9605e80de9557002c01780de90ff0b8c26185f70bea157436147298186037a1f1c57f0c35045608a8c12836705740af8065002d04560d98b8317be155401684c309aa0f741f18b13022a2b94171815902be1ca45558393007e01ac1f2871903ca3c2c79f80a506ba069c01a8423049e2cf42178c411e1a17ea394c2f505c605640af802f03fa02921f2c555005a3e9c0d241b3822a2b940ae815f006e005c0d98bfb07c60fbc58941b3807a0f9443f8ba1022a2b9401b84d502b2130c0af805900be2aac5898bdf07ba008405281e5041a0f9c0358c2f0e36156c2bd876703650f9639483e500b22f7c1bd8bfa90ff0f9402e806516260fbc5fd43e5822a2b9401b90a887c7045405f8ae4822b020478d8b131ee63e4c5e18aab1e362c4c04083e50036010c03587171f22187c38c84d5098602041f1815902b6017c02d8bfb16ba15d43718365022e045443f880d010a1c1a7c9cba100ba037a7b9cbc30e531ca45554bc39e362c4c0408bc29e37020478d8aab07de2fec02c83e49e37029c0408f068e530e4c5ef41138e52187c0de80af022600226dfc0b701bd300e28a81869787014c1f24b6f80be42ba5b2c38721952d8e404835a95d315142c94ad9982e2b467ff8b94958f132c1758f30957f045c3478b6490fb23c4056887c9503087c1f9890187de2ffa3f9c0651e35087e26a84cb098613445838b1707da2c0a0c5c2e305ea) (ReplayFast.packedGroup 6 0x84c3948059009a09545f98bef071e2f3a12ac25517ae0e0c5e9425586fa0dec6054213809a1ca417a84cb05d613440ad805900da015c02a8223090223c43db8133968a0834579404d809a04cc02c8728809b0454051821306f204cc54b83a3154e152402681b30032062c01a8a89006e2a3c12a8ab30aba019454f864102ba400c04c8257155e159483288050fae108c79f81a7049e1a0c29f864d10fd095e051818b0266084c02681b3022a0de454b83a3154e152400c8035151200dc54782551566157454f86410b623ebc32b8ab70ace1ff440287d71e7e1aca026ca9707462a9c54f864106f22a442b583e70ffa2a143ea805f0c3e095c2c08b6f06ee081c23a81c1009a2a2a12bc05f16d5084e051818b022a084c59e8a8e8427028c0c580bf014604540998257154e2a7c0c58a850426208c1f242139dce2a2c0238115152e00b42aa81e5012e06940d9874f1522187c7ff8213155d095e51a80a30316045412b8aa7017e2a1454f821307cb0fcc55742578146062c54f8a970266190412b81b3152202fc1f38a8484af152400582570fae41942c98aaf0ace1fec2398ab6826704cc0518a9b02a7054c54f42579e7e3c2c2a48159003200d401b835d1512208454741538146062c1f7815282671ca4099825705ea0bac0ad805700a6088c1f28bef16060fac43e43e58266014c2b483e5160e0e1432080c31576058457f43e584ae04cc175805705ea014c111815b10fa0dfc1c28bd2826704cc5fb80a3154e303c1f2872884af2c4c12b43e580a611ba12bc133075d0956217825715ed054e05f8a848267028c08a813307522a6c54f81530c8a27420a9c0a302660ea408a825502a616c42bb842701460ea4153c0bf0315095608a8557176104ce09985a6843f00b42aa81a48267028c08a82f509960bac17884d10c8a3cc4099857d0af2089410f80df0316014c02a8489057242c40ad887911fa23d455f88ee843f045432280a30186054e54d89d1153d04ce08a81038aae1692051c133054e01a40518b8301bd028e05f8115014606cc08182f505d6088c1f2813306f2040c7e780a3036642c417582f5044604cc1bc84cb05e2433c86e8d350f561b9415c815307260fcc57f4153969e307c14786d7134504ce12a8133022a087c59e8b7101462f3c3bd8152884f0bd41758f8c84ab028c0af815d002e087c0818115014606cc17a82eb007a017c11183e5167a09521f2c57b208909561f2825517a62b64010842687cb05640af8b8517c6007c1f2806b03ca1c640528f0b1f8909560ac815f0c6609540f280a5078215b47ff875f1fce01ac1f9802115fd15b65b48b8d003e3e747dc425592aa2da41f28b8c843f01a406f8b830266037c7c7803d022a040c2ab806915aa006c03587170c3e031402e8b911ffe2ffc2d886450aee087a099c1331e920954099421f8c2e15b42f841338d6a04cc1b080bf043e2a041fb8c168d6b040c2bb81150c8a16c4099855705ea0bac30d80bf1762088a2b6c5b1188104ce08a81031c1e04cc26a84cb098613442b68b1707de305a2b6c3ed07ee2c1a099c04500d61c5c30f80df00ba04cc1f68ad08267011403587171f22037c02e813306ca016c30f8ba516c2044437141338ada15d45d240a38016040c17a82eb026615f4051870f0016186605f80de8147040c099857d0016037c08a85570b62191405141338c3204cc00580df022a040c2ab86b500162e445d28b6b21451866099800b01be04540818557054e186435ac5b10c8a15dc051c0a30b620b8c2618c2f0c2d18660dd801900162dac10f8043037601ac38b861f1ffe240456c42a7854e0e041c98bee854f43245e741338016037c08182a70fda010c2bd8037006a0064005811521ba04cc30c8b2300d60f9438c871703ca3c2c30f8fb91ffe0f043868b408c33437402180370032045403587190e2e3c2c30f8fff0c323fc41ad8b7f18520f041f281e50e19186601b81150a5a15540e08b85040e155c17184c30b62191430c8c2f014717c405185f2826704cc59642a782060a9c35a872d0e3e050c0a08bbc8e3f1344005811509961c7a396c1030016037c1538115006a1ad426584d1166e051c594871f8886383c49284831e391c3e11481d08d6b002c3f642a78206002c06f8035216904ce0a182a717ad040e0348103146a04ca153c135169104ce0818bdb0726303a081c13317b6008435a8b9d0e1e2fdc0818575008601ac3f08b0b0e2d040e09986b5173a010c0818115054e2cf45c0470f82661ad45ce804302062f6c010811502b2057c387800b00be0a9c587806b17021c6438b81f91e16187c052902707822de2387c133020605740af870f170200dc00b470f82061ad40998b9d00862f6c010806b0e323cfc7858555054e0d740d3803501d22ce235ac1330206056c35a81b3006a2ce40a0870f177e0104852470f8266040c5ed86b5036600dc5c08555006a2ce4032802100d61c647858f3f14fe0d7235acbf7181e02fc237c3ef161d0a9e5ed81538aaa00840ac815f00d60f9438c81e51e163f7c05241338266054c0108bd282a704cc5e9813302a60a9c35a803d00be11bc5ca46b5854e04cc5ca80430ad642ac237cb07084e1e0a162c0430f250a9e0818153036600d40998b3302a606cc0818035006e15243be8133022a0a9c38c8f0b1e7e)) (q (ReplayFast.packedGroup 6 0x1b0a740c6870bfa1b326dfc2fb0532088a65cc50101fd2ed61958dbe8cff158433f4b99863e2e6207accb9207e1a02050c4fb0636028407a432d865a2ed25fdc24117f5096e3a280db04b5082610482909c6b16147cb4e0781d241d26dfc7470ee62bfe12082bf15fd3526034814e9a7b14f4802425b8ed6096a69dc2bf04b534d632d89d09a3f0c7417d4c5183f616c4626c55f0be12fee1838bfb17fd31262ec85eb12492d3e5a78f0c98830afc1494b4f8bb22d3a61cc4f70899096618380e304b21df2619c1cd0d41107e20f80d8976b143c5da4c2f8b7a198c36342b7863a0ada614c66720712fee0758bfa983f178c3404c1b821e05325c6c3130d850cee2bd8540824b0cec092416380a2058c0ea421b971a1cea03dc21b00f5302e2af8c0a982f092417d4c1383fa00dc3874c0f81023de2605c033036d301e2de864e9807156c0ff4bff860e139c0758168822f0cac08b42598e761db412c4bfb9dfa096a0e6c20103fa00dc0e64bf7a05a18ca4e8c61313a12fce00580fc97df3df45de4beb84f600e413c4be78a2a0cc40c24be3863219e427c847a97bf0cc460145998c3e0de42cc472d86f21cb25edc36707612f5e2ad855904f92f4e29f853b0d552f3e25084151e412f268368efb0a362f0e2c386aa977f071c812805b044d2ef613b8b8903692ed634786d8975b1af48144ba9882a12845d2c4f7088904862ab85a10a7617ca08dc1210236005a5d0c30f1e492a6e35d8a9a973b00d401b827c945708a4111858303a5147e28f8a2a94ef13dc7a3407b80f6402a53aca7714e92e66280903d169e16c40b94b8789fa04142eb8b4e94ef2e1c53b4b95883a135a5a3cb470dfd2e463a38b8d8e6a05325c4c2770ac209ea5c3c6eb145521fe121887e966f14442478b36970b13a42e186c697072abc17d4b81806203f25bfc4fd0bc611ea5bcc05b02512dc628e818e96d72dac51541258a3a04940c74b6f866e0d3a5b6c4cf0982111a5b5caf714ed129e28884a696d331240a84b6189ce2d825b2c4e706022d86072816896bb014c02b822296b307cc13c4b4f831a3f1c0b94b4d9892059a5a4c6b7062a2a040fe84c304de11ea5a2c0e520e92c2e18a81ab16152d0618a86770bd61a82592cb250e8d2ce61868ee0966f104c2534b338a3641b2598c5b115012cb61bf8c9c9653090c1574b258e6a053a591c68704552c8676e8a7e963b01540944b1785de07ea587c0e5161d2c4e21084d6961f3ce483a426384c60bea3b0c7610e6d2c2e01781fa8fef06b41f241cf839e1fdc77d479980ae1e62583c05703a52aee1a08aba904317844104b03891e3baa57fc10d052528d627d8a3494ff14547ba416581b6059228fca7f14e905d628f834302e92be618c8af082cb02040b24af78dde29ca55dc6150c262aea57ac5e703fd2bce2f2903c95b302040b5417595b205d43724af18bc60412577c3d11cbd2ba635e81dd05f52b960ae82451dc5074603081d081e719f413d40ed81da03cc00b4ae18a263dd256fc4f707b92b76218880495b30354796805d05092b5629a905c82eb05d47968061031d2b461238660959b2d742174ac984f209ec561c03903692afe122801695773b8c1238540956f1ffc3634ab38c221932492c69f12492a7e1128a9f04512a9e18b815904862a9a557c3b90776078a553c3410d721a7c34c8aa39bfe0bea54fc05d03a52a6e12382fa952f14e429a86aa952b0bec0ee854095030c545404a91835a07fa097c015025d2a3e1d983ab00b20dda545c1d9062a013477481fa951301ec0f14a85835607fa540c1fd04bb097417d4a7f8dea29ca372c51f06861b9251ac0f702f5274630a8540924b1a642a04901882e1112470c6131f4521fe19d82fa90fb07742dd43eb8e9a0faa08bc1170a220612411c1b500660eca332c6652071208618a81ad03b207f2400c60b0c1e15023f6c56b1a75039e1d080e6896715ac57443c389660f0a3f0c30b213110fe1c2843e8f6f15a47034161872205821f3c39107cd084e2b282128f53151c86647898802421a3c1c511213d1df61838e808ef701248134633861618ca16bc30d05ad1cb60168fb883ab01440ea4729872e3efa217c02b085d1c7e02a8fc88e1f156c0db4267809e3faa068c26701a11b5e189906a8da3140483b46b580ca1ea2319c4eb213903d607a817a8bdf1394072830d02d116ae28c833d0d9515b6308817289a32b7c56e84d6894f1b440c2446f85d20b740fe44278a22043c0c243eb876e138c25c4075844a08a403a8ede87cb0c5471a827885af13b40b542b78bde041214bc3410c223bea14ac5130d961b3419085fd1da2061a142c343094d09562ae90d8849b0a5c16b82948307144c79a818281a3034412640e78a92039c7df42138a8a16aa0d9c10f022222aa0c5c5b10b02185a0a9c285056d028e02d80ba809b045417a82eb0146084c12a8a85153e0f940a98a9b0af6013411183f3208a2aba026c04d0146084c5518a9f07ca062c08a815315362a5c1c781b3167a00d45478a891a3e1c7c54a41538426028c0a943e58426028c54f8255150a0f941f78a9a87cb0134051821315462a7c553839b04aa2a141f281b315220f9c54b43e595462a7c553839b00162a5c1d983e71e562a42153c3951a79095e2a483950f25095605182a70427084c0298ae48427) (ReplayFast.packedGroup 6 0xf241e58a931f6a00e41b08051075e2ac40478f7d01862b3c5768ae3158a15440a9c04f02a60fb455a8acb03ea2baa55ac3ef1579023e7da8039011d2ac601c81b70abe2a960618ae6952714cc136855f188a2b9c04d8006951b3114003809b0361023e17b84d300da3e0c04780c100fd1cbe209872f20e92a1e1f68c4e92172f3435e86bb05da0bcc2ad85410afa15e41588bab18aa0a1c48548ff966a23fc4d1c289126523fe1e483cb0ccb2cfc59e8ac08c07180c2ff866512751fc61a7834b1231075630f86bd0d761ae449685410b0e15fc5c78be50c0e075210bc561042d1eee49589210cd223fa299c0391fd90db61db8e00842f1aec35b8fb516da19f2028c051042e0db41c3838117a90db6550837b1531085e0288217153a2f441c98bf08513134c26083df167a0f72028c21700660144387828921662fe2144c05100661c3c10b90b30fe101462998053042e1af435d90b300a22fc45828bf90ab615042bb83f318010146299821721660db402a805700a60de435e86bb0992130426787f10ff2156c0f285410f76188c1448f4700a10a2629a8d451f15014629a90b305da0bdc11184c906f20bcc26782af00a20dec5ee8b4b1a8a15dc24482888f770bb417b82230d7218743dd8b0907da2c623ddc6b90c3a0fdc1f78c1885130a2457d8afd0f762c7a144c9a317162ebc5d3845d051208444cf49a387ee2f2c62987bb88ba1eea3f8cbdd06f63042299c3791c6101466088b9700a215dc4aa8c1886db0db42998bf506f63032299c38f06fa2fc21b6cbd117aa0e0c5ec41b185ee0b940d881b70abe080210bc379042e38741b64217842e0cec5ee8217073e2f521b6ca99042f1af417b84d30d760be426482ed09821ae417990bf0a920e642998ff71c6a15042b185810fe200f4031805f00b20db454682b9045a2a1c5498ab915620a3c10b899f1346071430186891fad1fc685f839906f20e447188aa08a6742fc1ca839906f215842af85350a920a04778803d00c6019402c8a8d15262a945568ab5150e15ac3f88ab10b5a085c29990c5157114ce329828f0a66416c0e250bf867642fc55483791c3b0164718433b8ab60cea5e0cef7085d2cae31a85930fae3c2c8668b2f026a2d2a56ecbc117662f34595863515b9033e26084cf019e3d3470e50cd804238127fbc6bd0d763fda394cbc7019a310c2cb87d71e161ca409d8c2721922d7a133cb5104ce3082864c4772191432e7e686059dee1812864c6bb0d72161c35250c58d761ae42c290c388e61a92302c549073218122c8c62d0b2143063a081668cff1aec35b867e851b164c1468fb28cff09bc33f50bf872630423f8c6bd05ee0bb435c858102f2088c31046a78d761ae435286a708a20a0c3f88f0486771af435d833a9feb3fd481b50b987a20d6a3f6c0490fd942de1608a2c914711d445150b5931e26f41178a2ca16742cc5e8839117e142ce1bf838517a93d7e35e86b91ebd01465cb805117e13d7e2c086209c1b081c31047c38d7a1aec3e185410ac616047068f5f17c91f0e2af85610f2215ac5d18bab0c6e1f0a3c8c7910f9a310a858c5690ad62e4a5b1c3c90a9a2d8c20750af8aea1dec3e7821ea15b07ac0d250ab809208347d0423da17208f27e6c54906fe3f322cac56b0b292dd627b8b7508993e862b58fa0a153039410d8b60a14b179c3254abb8d722aea851c10d1eea0afc5c850a180aa1de284fc77b217a3c5c3ae4fb3808601aa782c5751f651dfe1e880271e0a1dfa84ec02d035142662778ce30889424e06183e097e7004c5f950878b8e23b283bc16720d73c0c292505d89e2401c295504586261a82356c4db0a0a1ab483a444989de127c224503f967240b40c250338efa40b4213502986262bc2813c57b06dd3e8e2eb8fa2a04b02b47685021860e05a257bc6f115ed25c6180897091c30784470501d860e424a80dc2f5009a16f41718200a02b007c0014113808e044a3ddc1070f751fde2ac87f6996b324c1c88cb4a02312444c5500f861605aa806c2dd056525c61858970a017004400580a4a00b1424285850511a13ffe193842686eb018c1ba4ff78b1215027f8c49b14893fae23c847e9f7f3ef46498fbf19693f7e18581689fb30c6423d4a3585ce0b7413c40d381a603f24b8c30d12e11fa618b8a34883310643f44dbb848e36ea7e3c3991d1d21fe0ad887e97c717945f14fc5860205aa7decfbd1d360e047594fbf86fe327a7dec38d07323a127dcc55f0bf1343e0f581e91a1d287e26f84db143d3e9e27084dd09b621627cec32f13453e6e537848d14c53e4e18c908308f53e3607e8bbc96270914179824716253e0e18b8abf01da09ea7a3c26d1e8d3dce04c80169ebb090c19e82ae8fd309143f447f58abe1fd261ec535187923ee47d8f49845e23b27a3c26f0899217626f84e109ba21726ddc6730dc128f6248849b147910f621e8dba9e7709f413d831503692a5618a8a9495df2bbc73b4f35942a25bc31988509cb70c5472d4f2d90f221ea134c74303090976134825c9a871ae41218d429e5715942c94eeb9dd6289251dc497093628ea02ec05b00ba2ca250bc4df09ba285a78ecabf05f53c6e24b88c69dfb125c50e4eeb891a287243cc87910ef08bc43b40f384f6195c5c480f29dd3124424b8a589dc31244512412f802204ba76fc4f91ee2))) (q (q (ReplayFast.packedGroup 6 0x23f447887d506ce187c47a868f037d033e01b81e517aa014c5f8833b1822152402886bd09a60be426484c10b7a099c60e80cf183216b4312856504261f5c3ea90310b96192438186530cce308448281ad1c69033e0298bf10676304431b80370d761af40298bf10b0215040d781ad0676304412f826703ca01442cb87d70faa033c2b58b971dca1fca067cc1d17aa3c2c2178b351822152426086b7099e033c10b8c0d088a10a41ab893f1206170461440cf9776304460e8bd50a921adc6108653019e3c245cb8787050e1c0c77c85c11225033e17682f305620acc03280ce84bf014c5f8833b1822099c60e8bd50a92014412f8b971e1201947e1828305462d4461086530ace10c460c81f5161218dc023858f0faa1f742438fe70d2a114422b87fb181a0e94550802100d510c62b386530a9216b410990390fad097e0298bf117aa0cec608854900a2097c3eb8f0b15622b6c31b90ab017e2c2212fc56b04bd099e0298bf1067630445ea80510d7a134c35d82f9099213042b08fb51fee38d42a08b350ac6160460c86250cfe30845cb854905da0bcc5dd82b1050e3fd4484869315420e94606403797aa014c5f8833b1822152414480510d6e00dc56d8353182a0f445588f0b0fae099c60e85611fee24d44728b970b8a12ca1a9c6bd0d6e3ee2133cbd50a920f445588f0b0fae1b0413390c51842159c12f42678cc62f5426086b7099e30342228429149900de01b81b50ac2307459e8c150d6e1b044a642178d761ae486141d58d7a1adc32285f083631af417b82ed0d72185c30e85830445054e1e4863b14a5023e35e86b71899014e0298bd5011e2b4c1f780bf1601023e040815300a6023c5978fb5007201440d8826d03aa07940f6905317c107565d98be917aa2f742b486410f9a173c3ec408f80a62f54144836100a21af435b808f17c2157c2f88929042e0ebc1f780c11601023e06d805317aa0a2402886bd0d761adc35c85bd02a62f742b485450c6a164c3ea808f1256247c49385c911c6192413381d51f5e2fb41a98b8e84cf014426086b7099e15840d6844d0f762fa2047c05302a62f742b4805117aa0d841d583af04ce14d42b0808f17da10c43538b8e8863036c83090c915ba04dc5a5408f80a6054c5ee85450ad201445ea86350b261f5414486b70d720d4c0478b8f03ea0fbc580426782a6014c5ee85450ad201445ea86350b261f5414486bd0d761adc35c826717da023c1a98faf171d0d4e7c8861f0dc63c14346868f0e0625442e08936811f023c5ea426780a62f5435e86bb0a8215fc047415380a6156c5ea86bd0d7615042bb808f87da2f92029c289011e0d4c0a9855b011e1534029802b01b60a240288431087e108c5b6835d0cfe1e045dd8f9102822a8401983a91fca3514133443f8d761adc33e443181b61af435d84c10d6e133c2268c1d156a10c4499893f0b8615042cd893a82a7023c029802b01b60a2402884c10d6e133c21f8561089a16fc2b48153183a10c449f892f0b8620120a9ce051dee054a2dfcc11186e0f24218892e887f023c2a6805300560a2402886bd0d761adc35c8605087e30441e48935126e0d6c49885bf0a821e0431385630c3e30d43818faf0afe2e7c61d868b0dc510fe302808f051210fc1e48635126110fe2b4808f00a6014435d86b70c6e10fa302cc07011f014c14480510d7a1aec35b808f182a157c2f88623042e30442b4843f900a108c218867d1839085e35e86bb1252166c2a0408f811e085c21f4533984e2cf4268443f80a6036c0478b6d06c2014421f858d075624842158431185910fe02980db011e2db4144836100a218143e8843112420eac3c88a92811f014c1448051011e14cc21f86050fa210c44908791152630c23c8c6bd0d761adc59e855f15c615042cd85f08c0b0f2c497843118862a1c7078c36887f014c047853300a210fc7e68bc10fa114ce35d86b70ac219f2047c289126601442008929094a2512029c2890f22014c1e5893280a71e4447f8fb5099e130404784450512014c1a9c3c91265054e2b486350ff9014e7da805306a61af435c81530a6609b429a855f188a30c40f286410f6e1f643b383ed187e407c31041539f6a1f440298353084618140a984a5126610044a246058c0a2ab48658c308c0b014459e8a830c0a2b8a3e8cc43167a2bb21a9c5490aa230da029c4231f6a0d84220890b00a60d4c3f88b3d0aa2310a029c4410ab6014426482ed0d720bcc26783a90fca24b43bc8d450912014c1598923031e24243e8868f16cd1fc60288353167a1fc4556490b8d6e0f2449a86c112151e4647f8fb5011e108c0288c1d0aa21e4455087f1808a00847cf46058c0a417a047c8ff00a2023c5468aa1008a00843f88f6918211fc622087f0956b1adc360892a951b023c3c888fe934709b4546479193463ed401c805105ee0b943c88c111a7e030c1004791982a30742a885690f221f5c7858ab101862b6a558c0272171268e2af85330fe32eec17282ed0fe1023e47f828913460f241e58ab1011d2a4e2ad86bd0d762a4a558c55b0d7a1aec1a98b3d15270fb461f83558aee15021a9c55b0d7a1adc57385f10c8a0fb4575408f87960f240288a93011e24841a9835502a62ac457190a715052ac659e8bc7155a04ec80b8b5e82a7014485080c3159e2b8c0a98ac4811f) (ReplayFast.packedGroup 6 0x35aa146c0c31a050a2e7de838b07420e5c74342898a36135a143c37d07123252133c3111e49097e1ca8ca0847707a4857421787322cb2109c5191a8d07560618b431a1506fe2b382a683630a7480c41af8b6216d411441618a6a14ec2fa40e78ef614c42e640bd81d2038c412408f9206039440e405383d200941e686dd1f0e42f2028c94f0dd2253201bca450dd2290a000c053017a3c2403285890676000403482ed05e600dc7fd8377076611d423984a116b60acc09a8b3b0072268a01bc08f000200dc14480510d6e1ae407383c9004218d449b89350dd22d8a073c053017a01942c4800101ce2ecc09d814716963d345ec40e7806e0004047863500a602f47fb85430fe6081c78480511f860a8c5f685670f722cac0f28212817b023c029833b000200dc02880bd0c6a15140738b8f0086085c3c982071ebe2f92073c037011e01440008053067602f48668f0b0fae1f0a05ecbdd173e00842a683c9037e0d6a047c0530676000401b8051011e2f8461880210a9202f45d1856b0c820a3205ec08f0d761af402980bd187e16042a08561188600045f08021067630c401b80510fe607d41038b150c8200fc035871b1fce1d9c3ee823b0f520d140668c790e5102f60478be100a60cec6188549000200dc02886b70d7217f43158565017a2e8c7fb85611886039c61386490ffa249c4a589490fae38942508602817b023c5f08053067630c42a4800100a20b12047c0bd00a60cec00080370512014435d8b3d0abe023c1a990131fee16040b083cb15c62bac565854905890586029855f1fee0cec000805117ba10bc5c780430f1502f6029828905ee0bb405e8be1085e157c2fe8ff7044a0a1c5c740bd80a60cec000828900a21aec01080bd1862157c047835320263fdc2b18581173e30d410781ae817b0004010806900a60cec01b80bd07660a2402885491f123c2c3eb8161011e10c43118f2a82c3152402881610b2a2e8a0b0c05300a23fdc2b08c430f52431406640bd8512014448f4053800201a401b828900a601445e880bd075e05845fe8b3d1a562b5a0b0c05317a202f401b800100d20ebc14480510792247a05ec00100a62f44010803700a2156c05e8bfd0a9a0f241ad87850fc606c40f281d502c230020eac627207506c60298bd1006e02f45fe83c900020084028854d06b61e0430f855b0d7a1aec4e385410af215f412f8c091726301481b826f176d000601b805305ee0b94000855b06762a743fc80bd04020a2c0b0c6bd0d760d5205ec05306762f442ad80370512014435e86bb0d722cf404781d515ae30041e585410af2166c51c8c088003014c0008a9d006e014c5e88bf904ce2ff4028816115ae06c45c983e7017a2c120d8c05300a200dc5e88bf904ce2ff40b08ad703620a2e60080bd07e62c120d8c05317f2099c0fa864f0361058631a85490efe25f40b08c0103ea2c12133c05317a2152401b828900a22cf4047835315ae188c0f2802707961f043c28f0b1e2e1f5c85e8b0502c207d47958c0082c342c40b04001806e0a24133828b00022ab454c8b3d011e10c454186230aca0582000c001085e10c45528001085e0be42188c270d761af461f85810a821584621842906ae00dc14483cb149510c601b82890d7a1aec59e855f011e150431185630b020584575442f8d7a1aec5f08be50abe095e2c08540800300dc14480510c5600045f0855f06a63fdc0f28b8f041e1ee2000c565006e18ac028854905f2163c3eb8f0b0f82095c34880010fa23ed4332425789a6132426084cf0a6500060288565006e18ac2a4858f0fae3c2c3e08ffd00022a9459e855f1fee095c56543578982133c5b68fb508890be602c803308610a2e133803705121af417b86bb05da30c45ee8b3d0abe2b8c7fb854107962e7c2c08c35044a0a1e10788f284cf01441338357050e2f740608b11018625f45714287850e2f9401b86350a8a014417c8b8f0ad6163c3ec87670c6a15148558b011ebe02f4103828b15a50be63f98207006e18d402887b903da030c569428780660a1c02c8430850f0be47fb856100a20a1c62781f5163625f40618aec850f0be47fb8561099e13042228037079218d42de8289085e19241438c2a885f014426984c90982133c0fa8a4b08522c344be80c309a10be601b83c90c6a16f414480510d7a1aec26084cf05f216042a08561085e2eac2438b9b088a10a43278a48890f2eac02c84c1099e0e943bc8b27089a2dea218c3a500e110be2b585810c6a151435e86b90b261f5c7858e05000238347d043578b7a00dc1448aa9153218d41e4864f1261099e01b826715320f2431385fd0b7a0a2417cc6491261099e01b86270bfa16f4144805104ce192417c83c912610be62a286270bfa0bdc17682f9017a08a458087f321562e3a17cc5bd05ee0b941008ad3079a07b44bc4267806e189c2de8bdd07922f742fe828900a213042678649146e0e9461182670ac230dc222828788522922133c051051228dc2fe82ed1fee208c5cf85a9041e26b212fc5630aee15e46008c090b5a194c381421780863e82109c26d188906fe7d28fb2835f010c7bb40cf9ffa3bdc7c0403780a6014435e82f709a61aec17c84c905da130435b86b905122fc45ea833b182200dc0678c150abe17c48098ff71c6a158c2c08b97044a308460c820f20ca)) (q (ReplayFast.packedGroup 6 0x2ed47ba4b91859e0ad25c7c51b05ba0b8c798909715792e2e28d841509f21adc3408f0d0cea0b741718abd212a3cc25bdc3131dbd2d9e2ac864e96bf16743274b5b8bba41125a8c4f91ee21a021ecc3d90e792d3e1638ba08dc313e4361868105be17a42eb892512fa1b844e84b4b88362b4225fc609097d2d0e05c8284967f036c259418f8a3a42440c74b3b83ba076c6254b3792422af448f83410b02186a33cc41509f619e407b844c92f340f436885d11ee202d63068978816302d40584b3589f22ac23cbc13918c510ce1e9879708652cbe1a08908965b13cc29543d98eea0f62595c74d03092ca61908426963f0cf44844a7594ea2c7c593c6f70de229f258fca7514621ba45194761848638ac13f45bb8efa1d842dd4b1b8bae150258cc2bf0582273a58ac05f0f412c4e279847a955328d459448f5866e0c4c27e8aa88e1f115c2298dce807300e438745a9868216a2478c8f511e106f6106804903792c4681a86c28cc30b7c3648660847b22640f4823c961b145c1bb40cb819612aa3f3c20505991c9e39387e696130c6434141a580e60692575c4ef15d52c1e18a8d42960b3c247f54b018c9a16c43274aff83562afa064c0c9008e002242bc24920d10be617c81eb10ad2bf6089874e82cb131c2628f7902ca3c8257dc4e9076e12e257ac4f915db15642ab868095d712942954ae38066389a3ddc15d2006406a35ec33903b2088c0e387bb0d7a2b8c80d82fb0622246456d894d03b21bd437589470992253a571c33915c607642648223038e1eec35e900302ba0bec1888adb15cf253c4a686eb12312b8e19c81d90446071c3dd86bd2006057417d831115b62b764a689190dea251a35ec3390d761ae479186bd03b2088c7d7826b0bc23bd23ddc33905be092412590030f752b6e19c81d90446071c35b831d15b6400c0ae8c1695b70c7435b833903b2406c7aa87ba95af365409a8c86900b0ce4177824b04511ff624688048fa3139c3e8442f898610ba143c38b050d085e1c882168fd700043f540ab893e02aa1edc55521390bde0008dc085cb0f6c3fe426b85ca0bda0b8c26b02e2001a569c3391b7d2b3e1a08bc885e30bc458947f78aae1fda12ec00104b92b2e1958afe958b0c745a74ac18a363d944978920957b146c49086ca9573251c376894e956b146c558c313066e2aa64918f6e954b0c5c2604aa1813e2bd254ec6b71a3d2a661a082fa834b009479381a4952704346e84a8d860213ac0b44a87a0b214aa541c413086d29362858f74949304348544a4589fa307a51bc49f146d12ce28084b29473382c0f48cf4946f13bc17649c7858615924d6c9ad138e369c1c98d9e938f0e041c38da0935b3194631837b18cd268e28c906e855f0b7415745bb8482310225fc5d1097e3cc425d84c71e1a0b842dd44bf85ba0ba478684bf0b7525f64928f5a92f31a7448f4975857a2fea4a9c40307f925464a88c731ba205046bf495192a2319c09d8d9292a304dc09a8c84845308a486c822292970a1c647493b84362ce2272c6af09ca1c0249bc7450e722d92498c90b0e6d24be0f08fa2925b156478a492390461b2a490c69d0d2e150247fd07511fe109a3ddc1d91e46088c77787bb03f5247e28d86cc923b2e440c2491b896e117a48bc3190d85242e76e86d29213146427986cb10463cc2482d0250da510de27380eb086d240e0878b3691ff1eb43a348fd88863f0c1d548f591ea1b9c377891a91eb254437a891c91e3245c4a586eb1291238e2bc865f0a8102360f6808c904b1fd41f048238afe3c342d880fe903b017c1b842578b62095a402c4130a0a117a055c517015509a628582690a491a963558d430d491ff62d98079077d1fc63f88d7907de3ada3f8c3ed07e635a23f4cf3f04391f964a980ad11111f8e2be8b068fbb1f744db85ff13751f76303860114d51f6e29a86a48fa303940b347cd85de0b8413b47c383d225d23dfc0931ee5025604a87be817b241c1618918811f02f404747bb8abe43623dcc00f1fa51ede52b86f114291ea63d487b71a160f2467e47b7879a0f4474747a99d7e345c1e58e9c8f2f1eb43cb47938a321b323c8c77709511e2e19e8f308d270cdc349478786162d823bfc331084d1a9e19b8efa85ef0bdc3534743870a0e7c64745f98bf2192a1f5c6af07d51ca61e58d1882f704040bd44a1861e1282218c49708611c6e28486048e07043c33346dd814e020406246a7800207f234ac30b03da05aa349c313069d1a362e387e08d1705046c0467f89c21812333c301215119968358bfe8ca7090c5de438d871a32421b6c41306d918d65b080e516d118ae24886031ffd13261a084c88c4f41cc3f0462585c22dba30bc0e9214518162928f032039180e3a185248b9f0cbc81945cb8bce38a22e0c111215116fe12082588b5b1b4c2cbc3b7015a1004768459580021f6a2c7c5e3207915a618e85e50d41159e18e8ed6886f2ffc79c84368acb3ffc0878b908a8b02741ef4543880640aa299c09d0fd1134627c84cf8bca418a264c61104510fae289815708260fac7ff44c189fe02740bd44b3863e05ea250c2c71c31121e2e487e08863039483b442f899614aa1f8c3f107ee0fb46a643f19caa0fbc6a743578a2e11fa1aac4f307e10d4e28b848086770cd47cc42f98a9e42b2179c4f305db145c29542c58182) (q (ReplayFast.packedGroup 6 0x3dc14a84318a4229d214ac0f70dee236c102851b0dee29545048c2d0a163dd43a387730e921c4c08680ad052a0ff43438f0481ef1be437880f711ba1be437887b714f6125427c85670861125626e86f10a16304427d40f781ee16fc20a84f917161ddc30284bf0bba2e3c24a853d1dbd181628582050a36294c50289e517261a1c14a45bf81ee081428d8e0b0b7e125c52589f90da602b414a82c1021a1d243a386870e261dcc77f824c8b7f142c27dc52512161f120a6ca051dea297207bc8d51186137428380f71e3613e42b3887681ef149407b88c712f21ddc08fc8170c0a227a07bc7c70e722d9440b8af310ed01e603c8a1702ea148445b8a75142a0cbc102811f13e60434134849b1dfa283c27d850b0a4229d410289f31eea1d1c3b9851b052a1a1c56589cf01ee422a03cc14d00f228cc30387b68203125c1344079942a146c0a6832f0d6e05d426e85bf02b21404368903d0aba19e43008a2d097e12544bc8c1d1f0a0efc03c81008cf3081433c8efd04d204344f945bf840a142c2df8efd13e621443bb8f751756273a2dfc4dd040a0cbc28582690a4a04343e28edd0b7d05360ba88b6823f05d470f4095820e047c0a68095167d226e0ed81dd077d1f2e5a089208f3f204c3be889a8b7f1b4c45045b98df226f22b0c4dd1e55063e319877d12b505d648c81750dee27040ba852114ea246437c86f702ea08140c68173185a282453c860912423d2452a84dd031e064461481ff10e206840d685bf13cd05d648c81750de2270c0ba87b7123205d40c886f1040610c6117899284071be4378850709ba21cc53d856709f2304453185251e062d920bacb991232141c0ba86f9031a216c529869d0d2e138424a908517163c9c525895313a905d65cc89190df2063434b869d09ba141c1018175137a20e44ac9085010e2e2c21889b282eb05cc2fe818d0d2e1a7410284dd0a0e42d424a90851e4e2e2c58c82c902ea0ff43cf87130e721f2c292849713b21df443041758d0e05d40538285020e11dc7078497041a38ea101c18d0d2e1a740b9834302b60c740c78561158a2f0c350822b09f216e48008ae904ca080a2b0c18f068612fc78c85690ac22af20c7c343012e024405f818e9e67077455e4f2b810e10c2793c3190cee1a824e4c0e513913c6661481fe9e0b083c1264eff841e0ff277cc0ed09652e260768b8889ab135456f47cd806600c43e68b0a9deb125c5d14a818d6e40f42808a809da718247694ef38c121502778c3110bca15a410081ff05d23dac1a74ee591aa1bb446e4d4f90e6353c5314ed793d209644394a8196222f0a1fec50707f91c6e43889e70e3629f2520ca410de6290a135c26b06222a041a74b318622187435c8337069e08ac16581dd16613b4e19b8abc9da31ba452a4ebb892e292a71ac49b006d38ae60886e9092e2982115c61d07c608aa242c9c10de626f20bdc48508fe3f5420a817a9c3b29843798a5c9c1f21844fc89d91c1e26ca70cc9470de62532707c3290b75097612e81fa9c1b24b407e8e5a85131ae41444e0b89ba136c5254e0589c210c2477ca4d11dd380609d8de89807155c6014dc18976401a240cf4b090136fe03e90789883076c03f461b8062111a240cc410c35035606a84809b07080433285f090af047c42b4c139826080268fc5351b0506be19a81d906223bfc33281af0be1309e6d78ca9026a37a2429c4bd184e3b4c23f46658402157c0fd4495897e24842a0860d123d0c26184830710a50f5627084950cc90f4e1db84dd07aa347c1e94d3b8482038c69d43a187420e546484d81893609a214ac3b7015a0a5269fcd3f1af31be437b8a789a9f141c2184d3f945a1bcc5184d2b94661bb45164d1f81023bca68bc51b20dd315628d85d90bd62aec4908f6498a73f547be4c4f9242247a626c4fd1f25312e4e88ac0988b137c27088529887138426d884a97ff27a45318bff10e52e560ae8b94988307741004a998d72076454c4c3f9ff6393a618cabb00e92c666188b1913e530ee1f18f3098632c646184c37824e047c00b4c35916e1b4c4d44c3185862712616c2c1141107d60fa8c229857273c5188669143930a61a185d50bc22af2613c4bd1e31308e12182b88bb717b42ed854098431a8c34d8540983f019c6bd83ae84c70004131438da0f6085c1c68e8282f712f420e817a983b005420e8c4a8203003408084b2983317ac3414c178bca3bba608c49714c509261248a9c981b0d842424c0991b6301e37988d4980b2374600c6e911b52ff61df8eba97f740744f04bf985ca135a0d8c1b117aa20041124bf5924a0a5a5f8c013001604025f6c68717252fa653386ed14dd29967748a6497cb12941d6417782ee07245514a9385922a4a5eec249002d2f663778a6e978717ac2ec854085570aac32f8bc297372e6c53849778b8617144bb4bd58d763d525e8c92503192f3616089fe97971bd43758a6a97931bd45334bc786ee0eba5e0c6d31371275e07180e513ad2eee1958bb7821a2ed6072903e97670eac2c28a8e8d4b2a6c3524baf8dd229ba435c4e110d52eae816901c974f1bcc5334ba3821a09a25cfc10d13fd2e6e3748a6c972f15e432642098e8a1d1c37f877304111806289860092130c744844953892e1812300c601015a1b4c79989528c0f142420083b70da602b43038ed09727) (ReplayFast.packedGroup 6 0x19fc447826b113d0cee36a8ee4829b345c26888dc80030004415410188021492000c14d00f2000419d84830b5a040236cc30b1491189e3e285ef9dba3dd450241018a1601e419a84dd0db2189c2f781010a362cd47b786cb0c26248476c8f270b7a1c6c29287e1132d1c6e3e287c71dba1ce47ba863312c91b66102894e8b5b01e4241850b09ba16b43138a1302023dd413587771dba29ec60887c5081a1492313c50b203a1cdc76e8f751416281428d8b35081a2a444fc410189ba27a44f289c50a362cd4206810d065604044ec45ad83b20cd4189834f057608142508adb016e02fc30c81fb153a068411f8ed689071bb44a3433b8a160cd42d68a7d0a3641b410286cb0c261a1c4908c17067632e431987371dba3dd4504433b861e16b453e86b9066a076433281ad15ca025c04880bf018607f400b833b0aae01941d78401071a290a000cd17129e000418981cd0906189c3bb84010662142c26e86d90c66158439b8b2113f11b664cb87ca8c4f142c26e82990e6e3b747ba89650802142c76e8f750ac227e427c86268907073428584dd09420a6439c87c70802149424b84830fc216f483184f91279120e0e688ea85331df4319895e839b0c4c792833503b215a42f289eb039900061988d170a1613741db84010e36122c71a8e2b0002264431987e10e6e16f476e879d0c9e192c7ba8be70b3a17f44008a09020e0fe434d8c0c80031054198850b066a13740ec82670002282453f87450e961ce4403877d13ce208483e8a9f0bfa200436c86730d0e2d2a000c1d906220cd400080bf0676071c151829905421eec7e084829427282c13589c491131df4319888893d717945a44961894227aa3f7cadb017e1c4a1e9c77d0c66258214ac10d06560a520a6c079066a13741e987ef0a361bcc603906d040a1b2c437850b0c26281434389211db204341958b95029a40fc134867b01b6122c22547ef87a61afc3748a7c87a701e468b86bf00f21ba44398c0507a6121c4c943d38a161ba435f833509ba0c4413384010362122c71587ef0942282c7ba810d06561d1481f87390ede036c16b83d301020f445b68a8a8fdf137420081b11c6a122c13381d90622142c19a89e9203a1cdc39e8edd0eea3dd450580010102030c3c483b30b7a304a0d8c50b0a4a19fc3e289e91dba12847ba8a0a800307643f7901b0cca00040d849f78dda21ba42ec6e90b5b1bb453c423d847a000a205c633081641aa2cbc9bd0dda270a03cc07911f1140e26e84e110b501e603c81990b2e140c26e8b3f1f4d165e281807903322172281ca1700f2140c2cb85ad16b627dc1948b31142601e2598c51b166a043475d82690812294a2d6ca1714ae165e2d68b8f00f2140c6c08ba304622cc42cb4ba3832a23522d6c0790b5a2e3a3e5cba312c909ae28d83370d961a7434b8ab509861f2c5e181dd04d52cc628d8ab509863dbc1028b30971f01e450b8b8f032a23725c7cd810a06285c03c8e05065e2e3c3bb84a11822282c0868269081a29ea6c0c50300f236045adc51b1ede3b4c2ee8b6716b538160cc88729b03285c4a745ef941617bc4c94d71880209a24eec9dd01ca2472281c503126534ee0ca8c0899732644379898e8a07140c70c4c178a162e544f38b9314112e5628586f3140a2e4c4f24a7d94f61bcc53e4acd880241aa281c50300f22b2e0ca88868b2f0654447450380f2285c2818cb90332142c2cb890b8a16282c43985ef97ee3dd22d6c50b0b2f146c7b785fd0b59140e03c8a171972242c47585970332148428185ef0d72146c19b8f6f1da61b2c2f081ad135e025c0fb864f172a38322f7c50b10e6282c7ba87450e7229f42f78a628b2f06642858acb10e6146c7b785fd1092165c7ba4acb9596146c7b78ed30bc206b433d89af1cb6020406d893102cd2b2e1978a0b021a2b2c2858f750e8a1ffc3b7874d049e29f4186903f080219560ab83b70e9224142fe864b0b7a1b1c7f986551599242e65c8c170a16146c19b86cb12161a1c4b28b9312bd32e610284a1182f06644398b8f971e27a2600c4010cfd2e3e498877c8c2f125c30b4a17942e24ca59fc079032a230c3bb89d50332216c57dc93120392b2e2058d80942f285c3768079032a181c46a4a91892e19fa50bca17033201e238dc71b04d212840868a08942f01e40ca860709a3142460088170802134478d88c70cfe1584702889f111e02042f281ff03563bc2268c31309a213e4313888e93ef295c10289f6942706544614997892e260a41bc997203a20da4d7c5e11521242e18882cb16dd08f6685823d1d1d08464858211041e35320e8c58303a125e606280672005035606a847e92b3166c3264953a1062b42485ce55041a35c243bc23114b91d263578afa87fb10041fe4273860e34ea131c27304c5152e2a581a68a3f34fc28f430985fa0c22389c31d182d1ab624886ac8c57144431540cf872a033a33cc31f1971181637c8a52864b0c9419388968b7f0c8c502407980f224ca27dc4bf09f501e6200807889f70c640ba9083097a1a842ee908512422b4224ac6f714a90a56071903e82eb0c6484186c281ef10242008a1280f301e407b86f7138203dc37880791386081407b86f900f205d444b89af137a268419384dd021a09a424b89b309f22e2c4bc85670b7a20e43f0895881ef26a403cc17500f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcee26e8507078e1ce43e38101202229b42438868865b137407881b104d71004128c4910a0a14943e287c71dba1ce421886d3039b26643be88388363233c1e3902d1781047608e8191023a06c40cc8a328363000408e84dd03320f4c7708a25021e0cc46b8411d823a00040d881cd065a1414248819504d50476290819f000206c44a0894f0002124480281cd0a420cec3bb84a109520aac0d986a9023a37e43bf868f04a21d1219dc49109ba04043e287c71dba1ce43bf8430839b073419d43c590e21ba4439433b81de0ccc802860f180a148453a833b078a128448543c58dd21dfc5fb88708677124426e833b10e630044f4433b8dd20cc4438903313cd0cce5d78b9a836300040d8832d039a159c27c85690cc6179481e81950666215451080e508021ab2199c50509ba1ac44288a1d02aa039439786ad20ea0f1486087ae865b065451241cd8a42065453a41b18362179481e80010a42181c0cf856709f2000429084a91dd20cb446e85e50002401426e810f066604b46f981cd0c0a3b743e2852507923772199c10f0ace13e42f2903d063a1fbc19984a1069e0aec19d88651076211c19780e912390cee087833b05a20cbc85489b48677043c81989dc865b179481e84d10ad2198c2b384f90bca40f43bf87450e96201c32585fd065a1a6c250833a8d371dfc3a2871d09ba1a6c4308e0710851a6e3bf874506621374819820313b1181e51285e5207a159c27c8ee9200a13740e6860710da23444dd832f080209a433f810d13c612845014607919e181c4dc41b1800206c233cc10f065e35c2302cf751f3a109a0d8c1b10c0a21c4307c5210c17066453a4605980a06c45cd810f0922148453a900509ba1004134867f06620cac4b08a0c836330145d786e90922148453a84dd080206c4702424d858209322f8c4bf17ea177478645bf8eee222a2ddc81504962312284c3451c3d04be097828485570c3c09687b904860b1c5f741ab93ae2104074885e816306ac058427f8ad212fc0c681730afe420a0fac6b906822b940ec831509923f7405987bb2006431c78e411b8496229a078c1d906220cdc35c86110b522b1c77d82ab153102c635c831510fe076c19e824302b62ba4058827f0ce619ec54a89250c1a1b92058c0f901e2046c058828483571ae418a887f03b60cf4121815b15d206b40d5892502361b940fa828489070c440ec822315a6071c3dd424b82aa104c5b087d101ca092a218c8170efa227a1e3cbfb10d10cfe2bf86a486772f8c128c849040627e2125c43505aa0942101c71d0e72124426e841301ca1f4484681c9878e10d2092c4911835048e4cf8f751129047646e81b311561a3c6fc40798c0a2852000c9330802000403c8123023a0cfc05c8b71020e064409284dd0a4216b428f818d02e6120c34b89d10e36263c0e48f270b7a1f8443741c98b5a06343438a2d0b7e281443785bb13c9048e0ca8000823b000403c833f01722dc40918191032a049468b811d039210c42838d1710e6345c26e86330e721f1c292808709ba3fc46a787e10b7a192c076860b16a1072637888511a2e10c428481e506761f8427c8a2b0b7a0b84786411d867e02e45b88123023a06440ca8d170392092c11e8d170a42080c53a424b9a2e14844b9824b14e9072619f80b916e2048c0ca812503920764515424ba0061c4a11ec99303931bc44b741b993261bb44c7418790ba29f2077c9930dd2264204ac3391f61000603c852100021cfc04a851b0682345c59986cb0a3e184c30a8678812b00042d680950e7e00041e980790a16061c37884dd0a4229d418f903d0ba2040460880ef1fe1061e03c850b09ba148453a831f207a1744080849b1dfa283c077cedf01db183c4ac4095800216b439f800107a61f1476e80790a163dd40768327030e029c37887c90e6a1f1c3b781590a4229d450586b7063e1f2c368903d067216f42ee8789100a020417d84b303be036c0778c11012a27a41618f0702a103b63e28edd0a163dd44f9840100f20ce42908a75207a17442ee85bd0da21f2c18f85010d6e188c3e3876f02b21e2404084b3037203b4307880110463b7c1258b111dfa077c10c83bf057211c411e40ed8f8a3b745198339207a17442ee87cb063e14045f38bdf020e029c1138805039203b416780ff05650c6e18d809b1dde1a6c2f846a38396089a34dc31b03b2026c3324095863e140419c8159048603b45d680951f26421420d869b12a5025612183390c1e1a8c1138c23056202dc15d80948ec302cc05b801681430ce40ac81d915b62a7405080b3016e2f72076c6b702b20c7c19c824305f6077c5d685010392071c7c990831df203b42ee87608f97026c38940ef81de19d433780b7038e2004113473f8002387a38dc6f912de1a3442846178c66263a241c3410a3641b436586970c2a1adc0ec831d09062f0c61945ad8a4234ac57b86f914f5120e18e834103b22b9424184c3009a406c2de80970e7e11ec03a81ad0ce22742241c34103b23154716873f012e06b461843d391ba1bc445b426b89ba09ac3bb833b10e62b34319897316ca261a19dc6f112de21442418a1c84d713741358873159a0f4a135c6f110a230044e74001833200020a6c50b0c2d000603c8001029a302419d88dd0a362cd478d826a890710042b0426b91aa205c2838ed90d1a) (ReplayFast.packedGroup 6 0x29844c882850162041c0628c2d1a9102868168ffe812b02540c8809a812b0284000811d035e0254428840d09ba078c28284910a4a1f143e387390e3a063c319824b0eee25a204ac1af0142025426e8001109e288c4b685050922047a0d7c11d0142026c04a8001035e103442884dd0b5a2b1427c8eeb144a141429287c50f8e1ce438e824b143906be05080951459047e31987390f8e06ba08ec0a1012a34fa07bc7b1160503464fb88728143065404dc11f033222dc04a811d023e09ac0cc903d0da215742de831f02b21ae426e80010a16026c2fa85b50b6202842068a250922043c29282690f8a1f1c190832f1dba1ec43b78efb05f61e0c34380a708c212dc1eb808109660344154822d1351028651180f7021e124428586b909ba149413487c50c4e0c841978edd1eb60bec4d3878305523bb204dc11d023e09ac0cc84dd0002026c206903d0bb21b442ae831f02b23b84512810f04d20c84197832b135227cc0ec897d0c2a2a0204dc095023e09ac0cc800114461b4433184dd01ee026c25980db021e124413486ad065e0cac50d89a7014227c2135c11f012a099e29081990a3d06be07b8524823f047404a8521035e047c0cf41e38d1a25aa08fc001023e099c0f18817081a13741358505092214943e287c70e721c744448633049616fa135c68d1119078e0f188cc84cf000408f84dd0a1609ac248810f04ce103429282690f8e0b4439c882b09ba18cc14c8b6104fd099e000811f04d6100408784910a16137413482d11052137429287c70e72099c5b0863304ff1ddc4c1426b8002047c135898b0d1a21a2135c50b09ba219c4c4817d03632b34319411f89ba06c446785050922078c20685250f8a1f1c39c871d023e1ddc40b824b118d047e24884dd0a0a047a0f1c401102a124428284dd0a4a19fc3e287c7113a1ce438e87770b7506c634982bb09ba142c0d88491021e078c206852504d21f143e382d1065e0cac76e87390f06029c135827f0eee0ab642490a913f109fe424867f138909ae1638adb0399078e26e86930362100408784910a16149413487c50f8e0cbc1958edd0e721e0c0538a05058e2b6c41b41b189ba078c206850b10d206c44ff8a4d065604343a282690e723ba43bb8bfa836321a434982c713c219fc77484f9171a418c0d886750cde31244e886a683c705f443384dd0802142c292867f0f8a277c76e84a11eea27fa0d7c095023a387c0d7800103c604ba133c4dd0a4a1f1c39c867f0c6625720f1ccb918123b6408784910a0a137429282690f8e0cac39c8633109212840f182518de621c20d7c001025e0cdc35c8ed9035d078e39c886f0efa27920d7cc09021e124428284dd04d21494168832f06561f143e384851dba1ce41338783014e120c0d78ad9109104be5d38a6c823b025408e81990b5904760008095030e04bc802811d17d209442068a7b1dca10340f1425189ba094429287c70e7221cc31981b884a31374772821b821e0cc4134411d812a3b940008095030e04bc08e8001030e10345f481e314f5080e071821a83c71dfc3a2833109ba21bc101903314ba1ddc4f2412f89222fa208ed00517d23b9426e810f0a4a09a43e2832f06620cac76e8783014e282c56d8596823705cc3068609031a17942b4827f16a2195c5b38682812b025408bc195123103c60b986090ada06341a1815b0d72195c32f856905f6078c544812e812b000408e80f1023609440cc81170c220a5c2488505062e056435c84dd116e043c200852504d21f141958edd13e61e0c04a8243154e029c0ef8795177e2e2208bc00101e2045c128c1991449046e000811d01e20664512811b0a0a045c14b8687139e27cc5c988b682470c7c25f819916320b246e984a9095a3b7c3068958822f066408b411b83322894248850509ba045c30882970d0e22dc200810f0a4a1f1476e87b10f06119405383f7044e0ab46f74117892213744d48679116d03c608e852104a209ac0cf8001025a14841878b6f0576048c07884bf0eee12a41e384910a0a13741db84010a4a1f143e387c91dba1ce438e8735022e046c0888b5316ae1c0420988808237046c4084117822e1b4c092899d01ca20ca078c123000203c4443849109ba043c2008269065e0cac4d04123849e000419d84bf0eee3ba409183c7a0de184414b84bb172e05d2091c8830a0e1374200860302450cee0008507119e0cec078c0f1078d0cee20084dd02461d1476e874d0e721dbc3ff87c50a4a126c536886913720c3432a8b3882471b4c091426b84a20474290826b033d0cb6088810f114109ae13582cb0d2509ae000833b065a09ac1e3c611052e2f4c54b85f884d71374135433b865a0cea128c11d0002148412884a1033d094626e8251078e141c770843107a6121e25f861120de2fd425d85dd15da191a218c84d1802272a1e3c3c70862121c20084910a0a137429287c50f8e3b7439c84c9099e222440744cf8922137428285250f8e1ce43e28edd0f06133c41886330fc9133e33f881a89931b4c444880c890f12fc26785e50ad204c45b38924886306c41e3c31320de12ec2f8425184a20f1a1e9c1010f8a1f1c76e87390f3e109c19788350efa26521e3c507139e3b84200867f10a1094626e832d06761004248850504a2149430887c50f8e3b7439c84310f06029c26487950c49)) (q (ReplayFast.packedGroup 6 0x1b4c3a2873909020946128886e890313842408e1d1ea61cbe040809f201e32e2240c7870fa232e404084808d5703c4443468d8d1a0254355868d149d1aae346800081ab046406a468d8d561a3410445f1862a3b5404f89af0be11c6e26d8ef48d1b2be42e586551231179e18a85e70d191c4e57c86ff916e1bdc46d46e589be138440c46df8a421b7a310c6210aee193a370c4df10d51b7e299819e8d57082407886ab14ce1ad637c8a248d571aac00085210a3e1ab615b90b48d57148428f86f9116e1aac30080788d570adc118896e8ceb1d3c0d442098412266216cc413021e125c26d850b02ae102429282690f8a1f1c16c8edd0f621c0433a87828b7340a410d420981e216e410484a10332086c81488970a1620e427089c113420c340868a4d065640fc3a280db01ca1ce43ff89b305ae165e04083e1185e2dd2104c4850b2e1ddc0cc88390436138415b84fd156a2e3433186ab136608244dc46ab9362255c4db8b0f0f0d16e635585b913511aae10d8af90d1f1a3c4d446a58de6279a08bc9e90dda2792078c0f1022d1a861f684648413102410440f781ee2d8234fc48b17491a6e2488911105624f4088867b861a42a220ac4f714ee105433d8aaf2092113233ac3f50ff9134e2698b8289a30c6415b8af10371082607286ac81e3086c10480f109a21be44f283d3831a13f452284310bc6195c1e9868289a303c4315420981e21bc44f440f1843619d434d80f109a21be410440f18d3603c4347469b8de2270a347c6f713811a368528ed50c9e07742bb86208ceb19d410d42338466251a33ac675068a189e18c86268cf31bd443746759af2195432fc5cb0435195637b8f488c8f0c64578821a8c571bdc4f34627970e2bc42d6462589c2136c430420b8dee21c2104c6f7137d06060ab810d04120604106820b0ee118662b68a748c1f1a7c34c8607a1360f82281c2410d6229fc28187448c0b17e41d0c60507420b42302c38f07360e7464a40a380b63d3c05145f9996a32a214cc00d053117d6037806d002d179604b8a848b772d042f285bb0ad117c61748f328b8f0c0431a44cb8afe1502261c4c30996248c56345bf801603ea08fc0bf040103c608f831902e602d430680f08b77192c33888008863178c25f8af116a20b7430684311df5158627c86810c9619d433788008a1b02cc84442af85be0aba284d02d17cd140e182876b208e1bfa091c61102462e5c14b44fb81020f8226ec01300163e32264c4c90dc2175c2f4866f13a225f2268c319170d133e18c88231e1a43647a844c991c21b845a886750c2a25f225cc4b90bae17a462589210ce22d2a25cc4fd1fb2238462686770c2a2b0215cc5d70bd2249210cc2fb04320ae225bc5e91899125624790a8890f415c15c422985ce04c617782470451048e25f829720de12ec07f40b5816a13ea08fc4bf024604c434f811e80eb0c740ec81fd1dde0d0435c8ae5035a01d430a86131576130c7c9448388063fca23dc1d9063a0d0456d80bf016e18643328eef17aa27446248f5a88c3143483843e39e621b2c36f857f07c61aac2349096886315e43234103987a040a206d00303fd0ff628c833d0b563cc481186990d3e18243278c030a810f5e49285aa86df19c484242bf857e0dba1e9caed0c9d0f1e27585c7010e18cc68e854286db13ac7e2433b85ca031218bc31d0bd6156423d42d19d223af41cb8caa8493076419c8248858f3efc145894a857f160435a8227016e0dc2154c3b30af60eb214cc00b017509ae04a84951429092e248822d821e0732078c18d01e21aaa10dc0951265080e79e844c83c70afc0e6c2030ef906be088810f1149048e25f8175020314d4080411f8d3224948428f26823b047441f80e910b1047607180e513a50406306897c816302c404a81990f6d03de07b8736816302c404a81950f6d02c60588001200a0254281810110b6230c08e877714ae043c0aa84910d62086c3bf87470e9a292c38884130ffa0fa425c411d94ae0cc481989d482033b4452b40b18002293c04ac1010322000404a80b10df2299c37c84dd11aa3b643154101812a02c437c84dd0202047424885050df20d14290851f10de1ddc52e8b650e721f1c76c8524823b1244282886f13ca3b6433f41018002025405886f914cd02c6000809501620474080811f092240f42ee86d1173212fc29081230eee1e44841860d12fa04b40d98b5716a61004248850509ba18ac292836d118d048e200811f09222e6457984dd0a4218ac447822f112e121c09681b30245047e81e85dd063e2e6425f834509ba233c1938401023e3ba476f860d12fa04b44ff8777179a2a4a08fc50b04d2149408687c5023727fc76e84871781040608e80b1012a000425f850902e606342b6860d023e1414248811b02020c6484186a10bba421449280f08203137408087c70e720a640e6818f845e20ba08fc1730c1a12fc434811b0a0e10044c587e10ac216f45a88a58823b047c0c8811c823f02c404a86f109ba00044398a6f0a0a124420085250cfe1f1c4f487390eee2d94531411d8802000404a86f109ba29bc31588dc816302c40c88001012a1bdc20084dd14da18ac46d40b1812a1bdc0008b270a1229b4248850502e617f437b84dd10e21004292867f0f8a1f1c3e489e70f3a1ce439a83fd1f8a2d9431980a70102) (ReplayFast.packedGroup 6 0x80a0efcaf900a1072e27b88690dc20ccc83782971566131426385791e7a3de4226808101b6059c39b8edd149a27fa0dccaf91a2e0142077c12f00762be403d85210372067c2908451095204bc087803b15f201ec1278037061e3c9425082bb025a03bc5598611052e37a44968df50d0e37dc0ef86c503960ab20efc10f039621244fd84b312cd072e087850b149a1d1c38886a0837300ec12780370a4206e453a8d17144906e6285803b049e00dc18783351e4a128415d80ef1a2e21a40dc8a59177627fa0dcca0106561052077c3c501de17c436c86e8825f00ec57c807b049e00dc37f830f1e4a12840cc82bb180a345c14b88cf20de12ec2628ab30af23cf4097844d01b6236c40b81b3127504be09788c7102e06cc33d412f9192224440c88ad0616170201dc21b049e00dc01d85210372147c1878335069e124424b849b1c3a2904145812e83731ddc77484b90d3900ee70c824f006e0c6408284fd0bae05d4049803b033202742d68ef90c2a02dc351403b89fa0c64290877700f6093c01b819f066a0d3c5a782bb00760fa42638ab1037100ee1278037063213f401d85210eee12bc361807b033e2d3c2d38335069e09c415d81cb0556309c32189270bf20e4c1cf8e9a83971ddc03d824f006e12e40dcc1b901a20c2c267403b80f6093c01b8521012600ec2998777033e30241878335069e2d3c1458261025a293420c87450bea1ce40ef848104a100ee01d807b049e00dc2908c090a3e3874187833503322d3c163403b807601bc1278037012601b455f80c3104a17d4060806900f6148418c84fd0d863be40cf8335069e2d3c15d827106ce12a4155800503963b945f481b9021e07a466e436780f6093c01b84b920d23b94083814f0e623b745268be7141500ee12780370126148401d8199013a147c77c80b7018900ee03d824f006e14840cf830f066a2d3c01d8c091c3a0b1e376832b04c328143798a088077148403d819f061e041427e85d702ea00ec25482a88077093c01b852100f6067c19a830f020a0d3c27e86c304c209bc13886710bae05d416382bb169e12e41b38ee50372034428584e1061612dc2928643095a02fc01d9069020e42a452e44ad875e2ec425644cf9dca24f4854810d122112de3e287c71dba1ce4526878713f1077e7bc83e1018a0ee42f98557016e14d45e341cb866a0c3c1a784fd0d862ac4163867104c209c413784c513a203640e587bf0077024c2fa80c5016e00ec00b409383be02cc1dd809300fd04c605b8130839702dc0e544b3861642a2163c5350a6e12da145cba904e22f3a0e5cdfb044e072c6ff42878b86150a12fcfbf058e0a2c143825e895b089c11185771bfd0fa606183de841f00cc3b440b99bd21174753407b832a086c127803700f602e4290820f0c310dae339909a841f0c642f18b7f0cee19c4400892f044e19242be908280f7148403d851e839f3f6c0e2413383b20c54863407b8c4e086a03bc68b18e900de25984a10456082407884b3110e0cbc21387450e721244228812d00ee086c03d86e9026606641e284e10832073c3018036839f13840c385cb01de0c2c80781690102036c7bc83e116ea0eec1dc85df0ce617d42a080c50b3602ec02f83ae82670cbc21387470e221d140878157092214142288521095217c45ab84db08261ff438d83e90e0101ee10d8451025a221c19784270e8e1cd40878491061e141429083371c32073c26885cb16de0aec48e80db02662d546e4820f041a37d4699860d00f602fc54d86068267106418784ad099e1efc05f813306d5133e7c78f7916ea0984269436b861e0aec0a78069183e0dac1d184cf0c9d134619b832f092206645b782bb0d361352240c4e10e5d01de078822b041212cc44387770b7201dc05882090332120203bc4510a421ddc254812d110e086c35b830f09fa041415b8b8d0bae0cdc248810f16aa0cbc21387470e6a0c3c5b782bb04c2053c17d806900ee1342267d09b00ee2a6a259c4b30456082407884e50a42067c267821b09222a9406d834b0ac9139627286df04351396267832f04362be42da8a1d0922043c50f8269084e1d1c388874502ae141420987fd07d213922dacaf91461133e389821a896734fc25982b70d5512ce69f85ad01e214840cf83190456082407881590a02179c368903d0cee19c4346833d1a8601dc2da84b312fa09c4267468d88a21ddc3688319025a0cbc34686ab812a01e2346c4c1013a036c13a84510a4212a47748505021e247466e8dc3069607a44b745e791aa1be445b44d19512031220ac52114ca296c2688a00845708ac4a0409b8782026a115c68d0d560664104822b082a179a374ca0b0dd228222f3c0012052179c39f83c501de1b4c270830b0e8a1ce40b480db179e00dc71a86028e7f0004814873e8c07142c36984050c051cfe1e280ef0da61d1439c87870be329843748a62882b1284000902903320c3c35c83370a363dbc5b785f11da6177c5af83e10102105451d832f0da61d1439c84d505ae20aa26ac913127e1344416441589aa1052376c50b0dda1bcc4378bb714091bb64388a0909a30394285810d1e3e2472115c20900020664187822b09a11a7624b8c110dda2972268c4810eee061a240c18701a2134443b89310f0d08ae0008199066e146c47a90550d9608ac34e83b90b62))) (q (q (ReplayFast.packedGroup 6 0x1e403d89ce825f01e404d807b13c9041618686af021e055420980e516c240fc39b8edd0f621184097878280f301e41e181b080f306c401b8079032a026c01d850504a2205c189821b05b204142eb886116f6132430a884917da1a9a0d8c03700f20d0404d84510362078c189869309f22cd43618f0d0492131c2ae866f13a21a9c2978225044e078405f862883c7026c70c41b18362138403c8195049e026c01d8201000e078c34982bb045a23520f1c4510a4212a4100824f0bf638740718db90cd229e20d8c09b007621ba03cc037013600ec282849100f21be411e885080f3148428f86ab056e21bc4c781e3140a1324290851f0682141410080eb00f213f452e8a830cc61a0436185e905723d6c36589d1098a1982075c4e1036100de01b809b065e03ac118820881d700ec04d832f060a03ac1e1c505092208f2075c03b013603ac1978195060a138446a85cf11ed0cbe0758037013600ec1288485062213842e78d3a8463086c15b89e50462257a188c6a513c90c1641c821b056e21bc118882e83c713840f140eb807603ac37c8851006e141424889cf047b102433f40eb81d6026c10cc6ad0d55078e24881e281df0b7c80640eb9a7e026e04d85b901de026c075831103b23b5410d40eb81de00ec028821b0ada0a5c30886870c9a192c03d857921361a640758843113e01ec4e28219149903ae28280eb17262442077c65f013600dc01d821b2052065411e830511f2026c01d821b205203bc2e7882a860b2b2c04d423d9086082444f832f084e08663a287ff0e7213844af89e706163f7c3c3900f01b6165c4ec40eb89221b9440b81e31155026e10c86470432026c07586f1060a13e42b3823d0436178c117856113850c16075803b01361bc443984e113d20864282845114c63e6c5ff8a830e72198c3e38525148a10043db40eb8432026c01d850509222144075821b02db13e42f1868102da283c76d8f710b36193a135c19f139105b627c8567047a05b43db840509f2178c2708567047a14943e3873909f6403a0b6c4e1081503ae10c803b08a203ac27e85e30d02198c7758a1d10a2104c0b640eb8432026c01d84511dd62874209885101d608f42b4866302db10dc4e740eb8076026c4288155143a104c2288eeb0f6e310c2828a330d62273c075816d0e6e1cec39c87090f5a1f1c1e185248433148404d8a74833f038c074884a81e318ac4e7409b813600ec710409b8076026c290821b06ce067a04dc09b0dee00ec282820b0dfe03bc248821b0ada05cc07886090cfe078c20282191411026e135809b043509ae01d826b09c2141424886ff043615b40b980f10c1219fc0f1840513e6086610c836b17a1078e08881e284d7204c10d83670415099e36989a081370d9c45b403b8332099c290830f01362e6401d803704ce40f4368831f0a021144290826b013a13042f38f590922043c1fa833d05721b2c26383de82fb05f418290a312b608c44e64305940a08c44b1426b8d56099e04d858f0435026e13385210c1600ec0cc809b013a064434780370b96195437f832f084e1d1438e810f08a2273c4b781d7060a09ac7bc84c707a60cf430786ca87a7273c37f8157025a27cc58c82c904822d1a135c9cf1856287c7038a1c8433283c37b8a4282fb0824851899a81370664135403b88a206640c883d307d20c7c091809b0df2086415b84c10076179c0be80db138e279210cc12303321aaa04dc3d307d2048c81e86d10aba0c7c1a086b9032206640ac84510a42026c15b84c10bae00ec2f384911eb2043c1fa84c9124a25f43418bf10d96196c7f4821887eb04b458c82c91ba5026e09181910332026c03c4123863e048a1f4c1991a7e0f4c83784bb098e151410d43d38332148453a80b1033214842c7830e849311ec1a0831d03b2092478686c315320aac2f58d35159e16a203ac6b9068204cc57280750ec216f42f58229009a3b8a105c20b10a10f1628989048743139c5a2436b8bbe2d7a1b3caf907a50d1624583a0861f16b45b54133812e04ca124c2e30985040629d810082bb05741244037849e00da115c24f045502561e08094858f12ec42942ad82ba3072155c6bb16210a2e687800284c30cac4e2425d943a0d4450742038a0a142c4594201891a29720efcec51d220f4468641cb8da627020dcc58520cd05fe6f88ec308aa3ac2098c98912ee2632097c17f07ea117a092c57b0b4903be26f84e110e101ee077807b062a093c01b81d90a42086c15b8ed50a3d03be03d824f006e03bc10d40938d720d045728315013e024c80d8a9881270c540ec809f012604cc10086650262005a077c31503b20cd45d0809f2036097203dc21b0076093c01b807b15f203bc0928d1720de28f426284c715be03b41b5869e824b124457c8521066629d471a830f05163c92077ce2b1a2e3ba203dc03b15f2093c01b8521025e01ec19383450dee29d468b906f052e29b42638687021e3ffc48184a70e8a298425887390a66082c6078fc480f701ec27f803b15f2093c01b8521033229d483784c70a8901ee03d852101de067c27b812f00762be41278037061e3c9425082bb0372072c08781df0dd2212483782971566138426284c70af23cf47bc844d0102036c5a6812483bf06e41878f250576128427b850b0656247406d81df20de0a5c55984c50af2) (ReplayFast.packedGroup 6 0x1e6c3a082d6812b04cc35c834115ca1d840ec822300ea024c18a81f500fe080c030828506863c8c09780810376065428f8ba1057602542898199065604347ba87450e8e1ce43b982d70522075c16984eb02d506560fa81330d720d04572876100ea024c791861306360652101c7bb04050eee2b582a686cf29ec7528a0485a30d9c4a641af85a206bc4fa43b58a721f6a1c6c5570c950da627980b086cf24f43348906869f1ee4038434d833a02c21a2c345069a421c49a434d8b8a170c472434594a623a42e4894886870ce47bf43378672121a135c3cb0f8220240d8419f84d6067c41e43359cbe39a41c08c8485571b0c78682ab18310cce2f48b1a865f29b451b8a6086530c1440f43238dde253a18fc6ef11bd0c4e36688f086231bd452a430f9ba2321409e8e7282fb05f44a642738c3a39ac73782730fb90c260878b25084d0c16377887285970b2c48c42fb867a24946118b9085eb1bbc43a42db859a2c1c16742738e1e39c210bc273071a085c3a142d99cca39dc1e58cf485a306bc08688be85970b0448842bd859a09da15cce7d19ee0f2c733429b90a20784512429780f2235a14ac8d50dea236a139c38d04e60e4c1bd8ca084e732541c38e8684d31eac37d879284c324cc44389470c0223e212dc2f5167509661e683c919fd01fe0ed809100fe0ef46c14251926e3ffa0eec51905d207640ee8c3b0311092e0588249833621ba0bbc33902ed08f627989168463400c601422d832e02c2115c5131725061628a8331164a061210dc663156d08666f58e75026e36c203bc21900ee051c0a28c5e843331b46e981431af9082e087811111510826317895084070c5417d8f1d15fe025c100c2df162d079e289818480030e4c00041e3876e138c1a883ff08650786288810f176900060008b6283af000452841b18002103a0d0c00109390666000890e832b00044134191800229ca0c3c001147d05f637a891882f736346e581391cb105b629384d682b736846d8837f1b4d056633c8870829b21cc3758870825f07646288eee8247003400581330175046e03f85f4822f155c22c410191721b9c45a40f1944e1b9c51140eb915e1bd446040d18682062205aca3903d607b466f40b180022512028c051119502763028345013a0b441c98e9a813b0e7c7e340958002234a03dc6eb14c501e637a86eb11b1014637788c4807715f415a40398976131401c8446806f35d46b584531acd000603d8907006e2ae402880010d2600ea028ce19006f00ec2dc8051006e025401d8195110e142c0cc8037013a01e480e8d170e6e3b7436988ee813b00ec19b8037109221a440b850716462e4a000c24f006e00041658ab9012b08144a04001849e00ec04a8001059640a41028050812b00ec01b8095066640a405840958076093c35c8337012a0a5c3088ac70596040434c829b069a2a8c32585570c99025601d8199006e0654434809515f600dc467409b8182001204ac037137101e64a18883052a243201dc03b00f21bc44a740798a4200ec53a830f01a22be42c78a45139e2144331901d0e761db4139809500f227ca04ac03b0a420c3c53a8037144a0344283858f10a205b4847849b141d01e601d8521061e29d4068858f10a22be44e78037144a141c522866309fa178c50e80071dfa400403c8857086e283c2088dc107ba0f841dd80990f7e17d461b836909120ebc2ce8c20807700dc290803b0a3e025437c8a670136027407589e4813b025401d86f90a42147c04d82b7131e0bfc01b8a67040a2814191851b049e090415e809d10de055427082c90432407412c83410e2a07ac0f386cb05b602d45e2409d8076025437c803714ce081450282bd0482148428f809b056e263c17f8191063e1b442f384c10cc6142c12d8f74812b148401d851f006e025404e809b139e03ae25c822a813b00dc01d8095040a027407585e70a1627cc4288bab1ee903ae04e85210076147c04d84fd049e00dc04a82050a36056c0c6834305922c6405a8b8b000e3bf40cf8d9507c611dc5a140b58bd2175c490409d8136148401d851f056e093c01b8095040a146c0c8831f207a02742f384c10bd2175c28580db166e248455e817b0682122c0be409b80761aaa04ac6b5144500ee01b803b0dee026c04a821b15f20adc4f0895f1a2e08bc104409581e20254536409b807600dc04d84bf043610c45788a4506ce0adc2c785e30c4a0b7433183e1010204bc52c88cf131621a4807897502361cda04dc03b006e1bdc5368d170d1e086c2e58f48807700dc01d809b01d602d44e740eb939608ac2b685bb15f21ddc091820312d6284477580eb109900ee01b8117097e289401d8af1148a178c16e812f96ce2af208bc24f006e289468b82050d1e27cc120832901a2045c62283090416055458c8259203a068438a8aa112de075c16d86af1461045e0688037144a08144f98d170d1e146c35c815903221bfc285814d172628743438a77123e1b2c1da85fd05ba0f14260852301b6428a068c0370075026e0788a25012b345c1154079880a0f5201dc001012a284201bc5210076026c01b8079061e03440c3833509c20c4c1a78195057601ec772824b022d01e601b809b007601e409781b1032a078403d8843113e1384248821b05b2043c20489d904d2132413041e180f60c420d8c12f0df2)) (q (ReplayFast.packedGroup 6 0x1b0c331852b0a2e0574048832901623fbc0cd801700d206740cb8355056e0c741b486c30cc614ac28b815d012201440728147143901460a48051091e04cc16b405182a21cc43998edd0e3a0e8402888b10efe2882028c56500a105260a487330e7228945b284148293052420588ce8123092c5298a5d086e13ac04883ae82bb02c41b4852b0a2e0c7478685eb03921b0c15b8355002e03040618197033a01a47f7861b0eee0b3c05e81b703f607640ae824b14a6279427580e320421cec39a83d30291057630e840107d2113c5be84470e3e09cc3218e7907ee354a0a3c13301ca0ec2099c41514b9048e03b8ad7027204f463040b38cde240202fc343028e380200bc369002e027418b80b11fde017c2bd85a0812f309c1d98139028631ca048c73b0f5a41d4533407d86d20bb4058405f802e02c47f783ad0809005e0588fef002e06741b4831d1e1a03140fc80970d8616f402685270d6e0b9421e819b09ae034c2f58f850d06017c15b819704c1017e2f5831d15b608a415e4017802e02ec03e805f016e1eec05981d9056e0da418e80970266199477785d917fa1b0a00bc12300fa017c05b87bb016602c40ce81d9045a005c0ae815f05922c64048812d094611d40b5c285125102461b4831d017e19943618091083e1a0a0afc05f016e02cc00b815d024602ec3dd80b1063a2cbc0ce81d9045a0adc7f783690d6e3c7455f822102be0ab409682cd057a09ec354826f059602fc0b5820914a60d9c15c416b991a375c09a8d9a82bf017c0ae807d0166076411682b701623fbc18e85370a76176458981fd10fa09d409685a106c5048e05d807d00be02dc3dd80b303b208b415b80b103360da418e86b7000e048c55f80170e4a034c26b83bf0b662c4c13a81fc8177149c0584091863a0b9c12282aa80fb017c05b80b301620adc7f78369093e129415f8217062e167c29d83bf0a4e1eec1b4831d0d6e024202fc0b100be127c252881d06d202c402f831d02be1eec0cb86b7017601f4293809082bf0da410b83170162017c2528fef0b3e14ec15b831d0d6e00441df80bf0a4e406c048c43d0d85017e1b4831d0d8608b40b580910176017c0588fef1212187421982990cc60da404880b1056e066c7f7831d0d6e02fc29380fd20363c342de85d9077e135c7c284110842128c49489ad07ba122c529815f01ca29720afc1e310c102461b4831d02be02440ed81fb153a1b0c13282aa82d708b421980b11fde0da418e86b705d605ac03e85270d86135c7c28421094611b42d3821682d708b421980bb00be107410b82eb02da19c40588fef06d20c5c17582b70d6e169c2d084a30a7605aa21bca5d01ca092a0b6c0b106d2085c18b82b70d6e1a0c8008659077e05b2219c015002602ea13ac4cd077e036413a90008863322c213cd99028639fa20ec369063a1b0a1d9cdaf1afe04f4633409d813a0ecc49444158dde298a207c8b70dde2372205c10f08132f6451244059252169c04e44018c8218b473c43f58c7e0fa63218e7487630ca412541cd94a6092c4f284eb076207321f1c0e514410f763218631195e3a541c08eac87b3273c1eac6ef13d10f4e0588fef07a6043c53343d381623fbc46a43c5916a043c51143c3826e04fc09d8c68877b27941d8c2c314590ebe529824b151a28b21b6c3cd15dd0d8e23a821686a3030c10b416789d60f640b34343995204fc6394335899a1074620801683a740f40e9431b9c4a419c11142fd86c624a216bc48f14390b562fd808f05a23672169c2d319c207ac68342d383d207b470d42918efa038c5b44285866a320c64083871cb9097e1d8825f1251090616c8cef079233c210bc3af042e24a2101c351125107d623284b508c50606120832705860bf40c041d78c1e16aa0e9cf0f000d072625e8ce2835b145c5434195821e2e7a0adc19502b506667f780b0832b06546d5837b1b4506561c283911b3d061e1e883cd1b4105ae1df842102d904be47988e5045e245206bcb7701610256150806103a604bc04a8443054201845ed85890b0e097c116812901ae11fc28b8186825f0254150812f160a14747ea88fd1fc904be150806101ae08b4094409581620a84820409389d61c7439c8b6101ca123c20982d503921c0203fc05f1e8101ee03d8a6080eb07d40498075068204cc35c8ae50ec23c8c309831b012a067403f80eb82b2214203fc1330d720d04572876103b201d4049831503ea01fc10183431e4604bc04080eb0a2605ac276819505ae1cf43ba828705ae17bc39b4195812602540ce81d90d720d0403a831503ea04cc572876100fe080c1a18f23025e0204075816b033227b428982d7032a1cda0ccc6f514a505ae03a809302d624d20cacedd1ee905ae0758075012a067451885130682076409986b915ca1d84049831503ea01fc10183431e4604bc04084eb06da1cdc39e8edd0eea05ac7ba8a0682d701d41a081d902661ae457287610446024c18a81f500fe080c0328b5d1e4604bc04086150a8616f40fe81ad0b42085c1d7892a81d704cc35c834115ca1d840ec822300ea024c18a81f500fe080c030828511b602540ce81330d720d04572876103b2088c03a8093062a07d403f820300c20a1407581f501260c5403a834102661ae457287611e4604bc04081d9044601fc1018061050a235427685c30a86) (q (ReplayFast.packedGroup 6 0x104628c80b0881714ac05844098a5202c2203c4f50161100627880b085ff049c72e416185fe05821ffc0b10f1616c41eb43e997a61b321f1ca3701610d5e1ab80b087bb09c42228b808337066c05843d39bb6378c1008dea8787368c6ef81391d35040602c8f4080f301e40804225844a01fc11143b59e020a1a158cbe5016109f62a98f9483a309f438f8aa881df0b7c07781d105610ece310864a84c307ec63841558a260bf4130823f123605521d8c00303c6049c709403b8b4a351401d4209848a08840938c8e83eb13c41d4852b0186131c78941558a2608fc08782fd03ea3a041fc414b897e03fa049c48f09ce0394209850f02aa043c198877f2066240c47f87450e8e1a2439c871d0e6a1c443e884350296117c0498551004e082413a870b0cd50ebe19881e087431734393808c870f06c4404827487070e0c1c3439f91ca080c473439d889e0afe1ce82bf024e0884744439d9d7e3a740fd8eb48737166421d43999d3e1ca4762401f803e01aa1cbc39707323ae40fd8ec4873309241008eaa872f3a7c74482291d2507be1e881ef12f509be72f8e7304de321218fc31f195d0e2e1c58c7a872b397c734820919090e4e50489f30dea28121c8ca1d071f298437a8a5c847b0e3c7478c91047a3a0a1c7c38f04de0824753438f993a07f46544387870e3a4a1c5ce3f0412392a18fc31f1d290e262ab855901ad0e1e755820919590e167fd8c7c87070e0c0fd822b192d0e0e744824d19450e06459810d13dd0dfe326807f042d0df601f806a84d709ac1be824d04923222135ce5f190a09ac73a437d990207e4731431f841209347564297821e144418580f70f0e1a1c39b81891dba2ca203cc079063e0a5a080c10111750dee1048de284ff09fc4af431d863a3abc65882091d2d0de61da8d4486df3b141268cb686db09241358cac86cf09341228e9c86cb14f429a816102d90d8e8408fe286bb153c2aa8e9286b7000c80a802d19210c7618e8e8b0456326218ec24d06390b66529824185b20db412042b7856e1b2a1acc86301c60d4e4ed80e510890d3e2aa81e90349065e0cb8a14868712ec25e8fbb08fd0d0673a833f9cbe080473442d58c7600020bfc00705a902e60bf80b908ae114c6f143379ada09946ac433599f634341328d0a8657326c0fd8ca686533a64758820919650c7665281fb19610c6e1b7819c862f0f5c304878a861f25bc7f78a2c86071bec10b42ff802e347a179c7d5052505be0e4835282c705bc5f940f185e603c4377816285e729c45e58a2885db04b43dc8fc90ca5034e6dd80d304f50b5e0938c8681a7034c56842c189460bca15fceab03fa3a4a15ec65709950ae64378a2d13ca299c0718564856f0cfc79842ab9a02342c22a8cda80d70de4035429386f2164a0d8c37903610a1e1bc835c850b0de41ac427586f20d6a0d0c379034109ce1bc836484df0e5c494426b873224a2132c39512510986203892884b70ffc494424d872624a2124c391125109161ce8928847f124c494423d871624a2119c389125108ae1c3892884530e144944221870624a2104c381125108061bf892883fb0df449441fb86f624a20fcc39f1251078e1cd892883bb3cdc18d41db8bb638a20e3c39104d506de27482868003008400040b389f202ca08bc645022d05d61b48174833b08f4058419794ae1bac52a419193861bac4e041879b66061c66a41818812299a0b1cbcb14d1004e00985be824f0e3c49440b7824e02dc0e3833681c30a6421980fc80bf017c1874083893224a2040c081137a08cc5164081832e29e40ce886f09da28b435781b7030227940c885190d720b04086832b040e0d0406886870a263dd45dd903f0e8a1d1c52e80db01c2037439c87ff0ee61c447e28293049a020411f808320363b8a041ca2d09da3f140c884ef0606263c34a80830d8e058c33184490a56299c24581f4833b066c0c84181830206744de41b791e2065e5168197036e29ec0ed8017131d076e53f87450e72064417f877714ba2d8412441b7832e0c640c88b2f036d065e4f2819714f606740dbc017216906760c880d10d0e08aa0cbc9e5145a0b040c8832b02ae005c0cd898f10de038c281416d9e1a2c2434041238ab62b0a073c1eb0a9e083411b87650ec640c430f80e680ef01dc09140658b1201945864077878601da0afc21702f219320aec57709e62bb429384a50b3e19143408b510872425a099c055069d02463b08226802b005407d4051801e004c0384017816202447f78017026601444a341338752169a028c017063a0da405886c3018606747f78051201207740fd8f6d0265014602880b1002e03040ce8fef0c3a2b6c0adc2cd02670b2c1fa4051863a0da405880910d86198c15b8f0d0bd6149c00b80c32036065c0ce806903363fbc35b813303f6080444d81dd04b610f47c2868302b601bc25180d304ee0aec19480510162066c0ae415b863a0da405880910d863c3429380170186406c35b82b7026607ec44d843d1f0a2f0c12d8fef03ba03040ce819b125212ac23684690b16015c19a803102b6057619480e5082a28720a4c05900e104ce18e83690d86005c7b680b1002e0adc0608197033a3fbc09983f4828f0f8c42a4091816206740cb8fef002e0adc04880c102670b2c56d8260812302c47f7819b033a0d5415b831d06d2) (ReplayFast.packedGroup 6 0x99476585730186070419a875b1e7e2262018c031010604a20a4cafd113104fe7be83e30e3d0236041808d006204a60a48232811b078c0938053010608cc1e1805908b63a8c0618e310ae633fc1d881e9004a096c84f408380aa169a029c05500a6020c046812703c6169c721408d80aa38fc13285a71ca1020e031808303c6049c02a808d0b4e08cc6d183c30b1205147b08e62811b00c4713408380c6020c0468ffb046502ae6d082651b610236571805700aa15f471385a3042a01441a6802f00621564118828b0896035c4b489810dea2612031c0550809014e0298c3f00a6018c124808d1ff63962046c05300c609342278384811315540f481a480c7014c7fd8e4080a7015411982090112018c72086cf0afa389c7088215005e0afc029812880c70224104823300aa07ec72686cf0afa389c2d18215005e00c42ac8c0307c20b4c0314089841208cc02a8e8f1c9e1b3c2be8e2708fe168c10a802f0062343c2ac8c0307c2018e225839e80ab12ec031813f06be08dc061821f01120154085808d039e3a3c7278ae30fc625fc23c81d5092e02ac35e839e839f018c1af82370186087c085808d025212ec2c681cf1d0a121c1e58ae3069e385a0e7c06306be08dc061821f07de042e6ad8d6903f635aa046c063046e030c10f8129021601cc04641299a1633f40fd8d02821708dc04480191fc9023611b80c3043e018c25d8623011a14c429685750ade3a9c7428d031d6e0f2c322839d03da0e82046c2370186087c1af8063097602341f78e851a060f2c3f88645073a07b484f408d846e014403182370186087c7538d0b041a01240448055097608b40948283038a0fdc3ad8ec10e4619141ce87a90119022611b80c3043e0d7c031823d1d1e342c6b58de91d4e009c039804b0112393c10681098aea02be05781090216073a057c6fd0e0e1d7c39581c5021a02ba044c0c31a1601cc013806915c6389c23f81d5006236bc06481370e421d3c85e808907b60f3c148423d846e030c10f835f00c608f416bcd5b04df0fbc742423d846e030c10f835f00c612ec0fd8d691a06379403980270796011c11e8da90062389c726820d0fe219141ce808d0fbe1c8211ec2370186087c03181fb1a060f2c013835f1ad201cc11b80c3043e0d7c03184bb01921c843f8808d098108de25d8209034709bc813413f85ae0f7a031c19b045a068c093822100c60f7c10f823d039208fc0418209046e376409f813905fe367c3bc801300a224e420983dc846f1c7c23b8a5880c7068c12281270186082417c8063046e1e5c63742f98eae12ea11bc4bb0186082425981628347068c061823685af0b5c0618209204e12ea11bc4bb041215ec0cd84b304de1e841ba8bf3012d068e10f81a31a0207f467d421f89760d7c062826f0fa5068e25d835f018a188c17c805715c6000c4bf8071004a07a41038031046e1d943918f3f043e068c6ac8da100e6038c044435f89760304104826f16290be625d8083018a0d7c71f8d590226006401180251b42000c220844f05fe3f9409f8dda8227083403980490c46044c00181e905f2255474986451d29044e10687f9006607947f282371bb6044c3b1435f8976188c0fe802706be000c3fc8033089e07947f28e4b1ace378c039820d02261d8c11b435f804e12ec31181e9113215543a987550ece3d0c11b835f04220f44260c645073912f67488e3f1ab208343e1449b893638ba25dc233013a12e602c84ae84df09bc25bc34d00fb01f4573426f869a081416682cb089e09ba25ac0a5018912ce1f1902689531ddc47843eb882a205c430887110b621441f5886886e729a446b856514610c4e1a6831286e30f8c1b8415f802e0da410b8373018a057c25443738336005c8058373042e12be2d7864c86e70da4805821706ca0dca256c0bd059e09aa254c3650501074e1b481d2894f12746d844a58452377a251ccd719b607ec66c44a19c96080471f449f9d223aa472890af1ad912766d382011b41126e1248e10834b0f2c0d244999d7a35ac21d8e4e890333f41248d14846708cc24043df88020f7c263840a892f08b4099423d9d063a1404183e304b6292a104c23d041208f424b8c9303f6327a24bc23d0456093474244938e0e12463ad81c4890f39642278e4c8467121c0f18232890f121c11081271d0d121e2438e90881f103c46a448d8192376a243c1fd1d5108ce240823304ca3a0a242c1b110121cb214ac295116d0b5e210843c84df09bc242824d05ad121664082451cc10bfe242848704420bfa243ce5f03fa39a2242ce6b1ce607ec730448189023a3c74282291d3512062408ea704023af2240c1fb04923aca23fc00303f6385a0fac55f0b2902c60fa80b0852f0a5c058447b9e2202c20ebc1d7016105be0b780b0861f0c3c0584317862e02c2160c2c1016111de5b980b080cb0194058415d82ba02c2232cff901610f5e1eb80b08393072405841ad835a02c2197c32f016109a613480b088c72cb405840d181a202c21fec3fd016111863c980b088b32c7c058445795d602c20c4c189016111364d180b08427084c05840ab815602c21aac355016110be21780b0889342640584445a0ba02c221ecd47016110e62d580b0886f1b5c05844359e2602c2210c5170161107e24f80b0883b12940584415894602c2209c4ef0161))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc57a81250079002e0e68019083a107c0f69027069a073400c841d083e07b400582cd00520d34166800f083a02ec57383170872155c2ac855b18f202dc18e800300ce07ac36080bf07fa23b2005c1cd0032107420f80bb069a066c0f6800f002200f4116800b072a0b2c0278ae700760cf43fb805d0969013e008805b018a029457387f7062d003e20e834d007a08b405d841f009e0e54165800f1f922f5c18b8ae6809f0d34166800f0053412c0fe400f883a00f405d841915ce0c5c2ab85590ab608c405b831d009e000a005c0bb083e1074007800b0f721e8401e877701f22b9c4a8906f00520b344bf820f12f20c5c00185570ab202dc18e804f83d642ea01ec2cf017a0e52014d06f0531006620e841f039a016406180c1092e0144014819b069a00f403880df0ef20064019809b0226032c325840d01220a2c1ae815d1f5625ec417844d030e038c1bc81a90e9e068c06680851ace013c6984085810a064424641a39a02128c689845d00a906461e88085019237b2065c34d0052107420f84970182030c01e877900e20064019809b0226032c2ab8f2e822737ac6b68d0d1d2208646d8807303d2155416780c9049e19d2065c41d007a01c420f81cd00b2030c060849700520d340658777022635b4754804b0345044e20e85571a8a169461e8b0b0f9a0ba4031403d839a107c20e8057007a024602c80c30182193c32585770b4a156c601809b0516024467d8d591c7e00940894091812207bc6808cc9215e33a2048ceab1ade42bc729403d869a00a420e841f092e030406181cd00b200f402b80cb03e60b3414187770016014431180bb0346155c32285a5062e02441088563187a07940c883f11c9506460e2875d0ece064411c41a39bd635b46868e911d52068c72841f38eee0d340f182cb1eba2b9a0f1ce391ba233c46a98e5f1cd2068e2ba8073041a009c05740cb818603041a68c0b059e02f404d8cf11aa6397c734823b1c71016602c81a2805307341a6841d0b1a19340fc8029059e02f432e833e805316340e6864d0c9e16f4026841d083e07e424b81e301860d343bb821500e20164014809b0fea07cc57383fd05b60b2c19f4029883a16340e6864f03f2107c32685bd009a125c0f1821500e2016402b84a100221ddc12780c303aa2c041a680bb15ce0d2c35c833f077e0b34065828300523f443e7854a842b1ddc127834d0016006401980f90346026c24e854b026e1d3c19f861f059a0a0c7e884a120c207f621c8ae683f307342c6841f083a07b6181864c83c7107432e83d283ab0d3448c41cd869a107c24581cd1231074e00b8a30839b0d340e9822d1282221c08781cd0eee2b720e9c34d039f08d456e801711d5070602c837083772f2453441a5834a07ec1248e6c834b398c1148e5c83471f4c3fd864c82c70ad458c836301ae05fa094c63f1d89034620e80d102520ea40b181a3086e0b3c05e86370c7639d20d1c5fb05a218dc31d8ec882c704a41d480c3069a0f8416780bd0c9e0b62094c0d1082a122c094834d045a066c31c83bd05722352094c12901a210741a6819b059e02f40b18007011e364a0b1c0070c4600040478d8e8253188c068841d069a066c00382cf017a31846428c8107921534015838681a30d34068841d03360b3c093c0bd02fd045640b80e5118d034621b841d059e02f40cd81d3011e366205bc0b70705033606e8087010a1bf43aa81a8816f02dc093836d06dd02de05b8409006102de05b85a70eae00448138421024e0454094840b08da0efc2db864a816f169c3ab9027084215ec1408fcf1ff6049c21e83e11db60f8c3d58163016e09346f681351b6502de06683e302c600f462e8c7f18ee31ac2b9828f005602dc0c6820501a2083405780a9112502de0668c7f051e15cc62e803d045a0ecc10680b7015e02a44554129955a093460a4127824e325c74f8fcf1bc204a409a8da48253049c74f8757204e04a464b8e9307c20d9c20f81628253049c5f08c971d3e409c3ab80111d260d9c09483bf0b6e051632585a682530454204846c824f325c0fc8e928217042c11482491b3d042e6d581fb1b4502ae73e81451b6d0236194832b049a08ac746408994661dfc45b40838c9a23c2031c2cf18460b3202aca6f144a1bac53640538aee16c43de854108220d5421e8c4680630154029803100c60304227810a80ab018c029844f00aa00c410480c11ace07f46ac405580a600c4093824500aa08247bd8c5880ab08840938053006203042278d5680a700c404e805300aa049c0f180c11ab90156029809d0062030419b4053813a00c4162809d006203046bb82491ab500c60318055046601647188053010600c402a820d00c6012424d808d0ac607043ad8f3f0112030c24040898112087474d408d80aa018c3c7823280ab018c2278083006209bc0318055011a3d8c041803103f611fc044828c811b020c01880a70af615dc3f8408380620234041857b0aee3a9c1fb8ec0810702340188e8f00aa018c0298f63000602ac0418ea68157068c046c05300623a3c03182330f1e06ec05384990c3e1f5475e856b0a9216042c88ec081070754857403180c601542d38031011a08cc0558059027238c4001812904ca020c22d8dea8253014c748843b01861d6c3f483348107023411980591c62000c029820d0092) (ReplayFast.packedGroup 6 0x4ca04fc64d0c1a10440cd805d069a115c1aa8a8f040a0b2458c817e81333d9c04c841507550266226805d1ece104422b819b000e08b400080a3025a0c5c2ee855d01310176116809f082a0d34000844d0336017429a859d06d615742af85e101b63ea40708a9703a20aec1a6800100ba027c20a8411033616741b585e101b601a42ee848b08ae047c1f589710c69038621c8189059a28d206dc64d042e039c06ad00b1e81017600085bd009a10440cd809f082a0d3435c8317059a0354304860d0c8a150412380e103120b7402e865901b60dfc062840917f1036e20a83a501820d3416682cb025a036a070c0d50c1218342a0824700021914208844d062e0d3416682cb013e105409685bd009a1b6c15e80e1062a10247cb82e501ce03041d281330225039e1bf80c481c3104415b8b59159103561a68411062e0b340cd809f0002115c22684611e62193417382dd0b360ea418d8f1501e609e40708b3d0189027e000809f01aa05cc614860d0c8a2a3a06ac4110002027c2f08317062a1754205840706aa0d3422b844d01aa3c544908bb3025a166c47182cb059a09ec5f980e106ee036e08981b3173e233a06ac34d0822102c203844d08ae000404f85e1062e0724230860d0c8a2a3c04e80d5058e030416582cd127a20ac0728d951a42365c6c787ed1b0d027e208840b080e13641aa834d08ae113411680db01ce049404f882e824b11344b881690e6e3b7461a844d064a049443c844d03c22f041028ae104cd04960e588da81b7036c08fc44d01cf28744c1822f1365036e22680e5105e039404fc851045e20e204cc2d1011e34a46da83ef1b59000604c834d00010266208846308f60342000c11f045a1044327859d062e0b2c166864b0b36036c0cd8457000201bc1078fd5018a026401a81f700ee05fc20a840905e22e7413b82e31f090006208864f0b3a0c5c16582cd0b36036c29f819b08ae188c04f812d18a61054490841b06ae084c1d38129000210c41e48d93024a3212000c0e70002109a094ce611902050c6c7400181ce00046c98125828639ca073cc87184a318204fc11f0822193c2ce831705960b342cd80db0a7e027c55e80e701620e9c09440e78c9e16742cd80db0a7e027c0c488e30c960af455e811f08220c5c16582cd0336113422b80c501ce37546e88dcd05aa31b2073c2cb059a05fc0998f3b07ca43840f88262813f047c208864f0b3a0c5c16582cd0c96166c06d819b089a35ec35c862305ce0b7417586db024a105406883a900ba031432c840909ae07dc1e0809f036a04cc6ea8dc51b7a039c6964133832a3cb2092c11f0822193c2ce831705960b34325819b0b36115c10981ad024a0eb4094c0c3022609040d7412586ee04045f98076823f1044327859d062e0b340cd859b08ae11340948189031a0b9c16e82e901c20a642198b79023e04940d69066823f034408f8bbc82531134094822d053104a6327859b01b61a5c0dc864b0b3a14fc47182bd0822066c22b844d024a034479d822d01c1049606083ac822737446e783ef1a5904367ff8a70821706843da8286820715541da83da81f3059421e40e38dd6237206dc64f0c96167477940d385ba0622066c31b08f5019e3608066809f05ac027813b026e254463281fb18c5032e10589fd021a2332042c08501e1020e1a5816a80b30f4c04180591bb102de6c98d8f03f63642048c6430c7204a2042c10f00f1013e0278ddb06f631ca027c04f045609346ec4083849207ec6f3406786a6093c074835880bb2fac0694059894a0f4a019c41d089100be21084150815003602c822d005e002c099847508d610240998051163a08147f290a1069a066c02d842115560034047803309ae41e41cb864f0bca11ec1a240338d6e2b9a017c34d045a04cc0288b1d21423f94451805b006601a4083800b0916066c017820511e2023c18c87b30576053c3988edd00ba21ec0c2814680bb0d1c0e781e7110900be116813300a22c741028fe5005e0f842f18ae680b7042c25340599146085a027c26118dd002e02d834d083a013c0058777059e02f402bc1a50681002e20e834d00b6013c00c805d0182107c24b800b00b210d41dc84cd07c2019c02b877918721574041864d1f560af412a8339100a0acc33982ce810702ec20e834d00b6013c00c805900160f8421a84cd00ba019c02b8779187215741ff88f080cf10741a6805b009e006402e80c1083e125c034800b00b210d41dc83e1033608b405d848b00ce01c40eb82fb067a17b42ae8ad504462dd417780db1f960aec0a887310e661e743d887390106021459c81cf06e502161258235105d020e5188b39109a213c409810f02a901c61a68ae680cf00643c5808280330b3416580190681013e20e800b00b20f841a680bb009d0176005805907c2016c1a680bb083a085c027c5a70aae19142f1804e80b7016420f841d103a07040624059883e107402c80c3069a02ec81384ad0eee016c76686fb0625016e37d864c80b30d4402c800b013e030c1a6841d0b4e19142bb80b70b4a3f8c57a831d0d8228c447d844d15cd016600580bb083a0d341a885a70c96178c2ef804f9a8a1b34573403d87de331201dc24f059d00a6120897a80330b3416581a480171074005825b1265003e32681030c95002e0e6834d083e107400c81ed0016)) (q (ReplayFast.packedGroup 6 0xc2208cd48077108c215842919aa40bc68840378062030c027802919e205946808d0b069a00dc66d82ab02723354826803314b100de06180c11992013c6788031033608b403781c9027e04b423b80ad0152231a014c031018208b403781c9009e009c02980291ad6354c01d84771a4a04e42158d31025a0a9401b8a588077013c06080291aa635ac018806f004e014c0cd834d088200140f4803b084610a400382711ae500ee01d8102805300c4037802700a602c4060819b045a01b4027807302e600a47538e690156378c02381391b4e1104002855503d202bc14381030f02093c6a08008815f108c214800704e23aba055c12b025a110c15280c70506392c75880490ae6124a029c19b039200c40278451005e0f8c0b7835702ca0da47be8e73125a364c73d842b0aa2042a014c04b006201b406180c1016205cc0398027085e066c116806f009e02bc7398029027e04ac0968d93018e0a0c215805308a602ac23c8e390e0e15d424840539b26072423b81ab148e0fdc5eb8aef00a639e2014c04b03c60bdc1fb8e79002a045c01440af869a0b34018806d018202c40b98073004e0d3405680af12fe418414e80b9087204240bfc01500a90426025850d0bea031c383878d04e60fdc2b88ece815f01cc013810907e2012c2ba80af07ee37ba084c04b00e6009c00a811701ce0f446f681091ca505ce103897f0422005440580e707a2083472940ad8506012c116803100da04ac22182a5018e1c1c0b48167015a04a20b4c5750ae2395a0b3c75b0f1a07141398e4f08a6395a0b2c031069a00bc1a182cc822304440e1415fa0a6000a0aec3cd0361014e3228052822304441394155a0c206b471241518b020ddc3f3818a828f42dc50240c980e6009c0f480c90e9e0f6a093c75100d502f608f809d02020eaa051c41d03923c8203bc641038d013e027841300ee10440514077817a013c0cd822d07c60d3420788f10eee005c1de818100ee049c16183d4824f08fc288810f033608b451988510112273c198874720661c4425882fd08bd01de209841d08160f641618851011201dc18387450e72059205ec04f069a02f400587770062021e0008ae680ef22dc0878126809f013c043815105760d3403b81470c9a08b40cc82cb017a090c0cd80cd063215fc2c184dd05da0ad20a8c087009e01dc075c00100e1021e0278087069a23c41c8819b01d6053c11680f70529053e5128bc914d903de128810f0a2228c414d830d064203dc3438188810f0d3416580bd128e0c6422c80d8809f0d340a7804f010703644a3404f82a210540aa815d0c46066c1a6804f08f616f41a58851143a285418780e5076e09740438166809f053c0a8841502aa05740cc822d0c46066c15d834d000e013c1a5800710a2287450a830f033e080c0438cd2809f0d3480580c302be1d5c041804f020e049a0aec34d15f202f20aac34d029e2b9a0a8c4b7029f08141a682ca828f166c06680bc81c716c40714137826e051a0a5c0f30465051e6808d05049233e209bcd0d040233ea099c49f03d2343201ac00100ee192c01a864e825308b444341279e6a28cc28488b6824b297412586671459047e200802e823b0cb41c0411b869a23c2031c33900c5044e1d6820881cf0d34008c0e7032e000400880310336044c08d8001040a0b34165816b0af611cc2d284610312155c2ad85af08de402c014411b832e039c000811307c608140cd80110062046c325860d089e0b3416580510b4a2e045eb811d016d046e2de81170aae013448f8c4f08d216cc20482888227065c073800101ff03cc01840f59ada35641008d668023039c0cb800100620044079c00b00ed00460cb80e7000200c400881890f5610440cd8b010c9e1ae41f189210bc2085c204811f055a2e0402d80e510b50046079822d0c9e16f40268b01000200c419e80f5003212bc233801108120efc14440f584d206bc02c40f38002003401840ef8c8618fc6f540e794a60c4450a40e38aba0af206dc41111e10366191891881af1044069c4130147002c20540998836105c255408f91b6038c45b4077895600c201ac00b006900a60ff80288073104c1ee8446806b00c4000834d15ce00562bb8369002e1c3421b8035045a033406b8f0d207a0b7c16e82e105c6034c06d808f0ac23dc40ae84bf0b6e00c423181c91fc200e405e80ef025a005403b408f81b6034c00b870d06d200d478682e105ba035c2bb80cd071210dc0b68657011e039c0188d3d017a03d40ee80a3075901de03b80d90131039e06884aa81b70da42bb8389005e1692069c0170e1a00d42bb80cd086e0b3a05ac61714a502964b98855145e0f1c50c4035802e1c3423d80348147030c0144035802e1c342d380d106aa385200ac015005302d40144015806a0054052409f876e144c1fc8b2b0f45026606180c10235023e1b480d31e19010e2b9804304a6070a02ec0bd074a10740cd80c1000e023c6c88d9307de3482000c41108ae01741a6819b01320b3c2cd80010c8a118479882dd024e0da40a540998822115c02e819b000e08b41a6844d013e105404c8439025a0b2458c817f0332023c0998d7c8133026402e834d059d026604f844d0822115c1a6805d045a066c326860d0812026420a8b01014638943cc8216814702f4003817f011e066407f8d7d055e) (ReplayFast.packedGroup 6 0xac36481930bc6005c0a583e30176102406080c30336038c2ae8b01069a188c1568b8100b6003402c848901322004341824f025e096c07a81370006032425e402b8012001400c802902960f8c05d80250c9e1934071855d0cfa0264006848880330d34004804f01fe00a400c8057040a0b3c0ce8ae68053002425c8024804f00440878054804b002407f85a7128e0d340ad820501b10026116834d004a2464034804f000a122c20a841d001218fc01483470692009c31a812906122962013c0010336053400b80cd031e03b440d4025800a0d34167805c80230d34116808e801300141d480c3002200241f0864f14a6077c12c8398801301b406180df001200141d28415075201bc1a680c1059e0b3412180270782009435b8017033a0c64829855d0ce200ac83082a104aa05dc32681611f5100ae04d80c1026623ac0f48d0507de3332012c005069a066c1168011083a105424580690049009e002834d033608b4008841d082a122c0348027004b021c0278125004a0f12013c009000a0d34167822d0022107420a83a90916013c03480270053049452e824b0b8e0f12013c19d0ce2157400b864d15f2200409740258692056431a8a5c8023188c00283a9012200441e081610c8618c476385b100120d34167817502f9004603780050752024432180c31a1a00947488027001200b413a878501823c5c85e8010804b07940f4815e8023190c6b64009800a0ea402783a51cda39d41f780c11aa90016027803100de030c0608005074e009400483f519e639d47318d550796009c24281b11c121e9c785872304ea388c85e40098062030c0608005004a0e9c0048d0d19fe00a405e80110c9e054c68c4029999a34341f98d1a802300c40368005069a00ea004c03100da03040028025074e0d3400480291aba00441e683f31d3e00ec7504011804a00c400283a7018235741a683f31d4202f408082c1002100a6004864300620304002802b004a0e9c0cd83cb004e12140d887a70f4a3c2c30f8275050a14b42a88423007200f401b877b005100de01b800704e238ca01ec17b006e380a01cc031004e3c2c13a852d050a1c8c0128005074e03040cd822d00de04fc01480730ef6022c0728d8c805335dc2158d26801300c403780c1000a00ac01283a7033608b40e48e911d7a35b4728802700e601240148deb027e11dc6d8842b005a0a1c3c0800901ba2182016c5550aa2000c7b68ec88053394410680731d22009c0cd81391b6200dc0a48002804b0014014802500573f0c0aa40258052009431e80310182030c0cd822d00de0d3401580390a9200f46658cc10ad60a9c1498cbb0fae1f5409f80371e7e187c65e8cbf1fa200b46c2854a807b00c406180c1004a18f4015803907ce030c01480250c7a0014018806d069a436c3ec875903620f241f98ceb19da00ee0a88101000201f201ccce707363312015c029004a18f401880c1033601dc0158d5b1a9615ac3428d391eda00dc0198d631a4610b449e402b804a01dc31e8031005600ec3ec80390eb20574722403b8062009431e90da807300c4002802500ee00ac7208029033601bc3eb8f3f1f6e08746fe83f31eda00dc2af8f291c8e39246c48257049e151c21686510cd900ae31e839a8053009431e80310182030c0278029005601dc6a8839b1c6d00ae6778cc307ce3392014c031000a0304061834d009e019478487f3087a102c1b480e704821af404385f6804b00c400283a700da10bc06080c300de013c01483f51aa633c401280650b121fcc21e840b040e0da43e180e7000607d45774029800a00ac0aa802b0062030c0cd80291c9e33a46e3863f0272362c01b8003043a3d1486d40379f6a09b40198006805300c400283a70182030c2b580290ad618fc1cd8cc91ab235ac0138685019e000c7da8d72805700c400283a70182066c116806f027e025401580370ad600a201bce3f1c9e362c72b863f037d00ae23e904e805318fc014803100563a3c24c85490c3e0bca015c63f073638fc6c585490d223bdc14940299ab235ac6928d4d0c7e0eea002c031000a0eaa012c04f07ea0e6c71c402381b6102a002c0c1006201bc1a680b10052008c01283cb00220da45768017005e06d40028643090900960118029006202c406080c3004a331c1f68cd1002a039c08b83c9199d00961f783f31a12005407381170792341a011c0290182030c16b8025004600f467c4025809e39741f78d50804700c40b28029016203040cd822d00de01b40e4834d0046110409f8005006e031c1678271004a06746ab80e7079a0fb46af81171ac10096015824f04e2009201bc0fd007203ea015c04b008e3762012c073004a00243a7802503d206a41f785531d15008e0b2822d069a008c015803707de367a01bc13907de3762015cd23027234ba011c12b025a110c14f82a5018e0a0c0c480231aae359422983ed02fe3582011c07307de38f46cf8e8d009208342b98023092500a601880c1018608b4036804f00523a3c7418d5919f6397c025807302ca00ac6d080230272376c095812d08860a9406382831c7e05a4106870702cd00ae018804f1cbe030c67d80c11ab23a3c058819b045a01bc1a68441027e00146ed81e908aa0fdc74a8015022e015474981ff000204c2014c0c30336013c0148d0b19e200ec01b802d0056))) (q (q (ReplayFast.packedGroup 6 0xd340048a31061a13b400d85bd033608b41988a250536022450e87450436009a004c00b023e00441a68a2500220d3411688b700460024008834d143a043c1aa80170d7e0084008834d0126123c4b9830b009e42a2011c0090d7e0084008834d045a008c50e8a25116e024c51940238036175c2f48011069a08b401183d7025a047400580ef0746190c001402183360d3442880118042002c0cd801b0bc60004008814c804f00cc00540218022008412540118042004400d85e30012002c08f822d11aa29745b287371dba3ffc53340238036178c00485e9069a08b4005841106aa122c20a83ff001900460118401001600bc0278301069a004402a80271ffe12543a2873900f6107407c40238802002c01780210822000421e841d00490086200834d033608b400586230042008c014802b052a00bc016c0f7029d00ae011862303360562014c023033600a401180210016188c200834d045a2d9439b8edd0dea1bbc03c802f021900a637a82f48047100400b8023001600bc11a898a8047005c010804f046a123c0cd822d105e1c0c44740218042005c00482351305002600d800b083a02cc1998009055100863118401069a002c010841d00450086311838e803f076c090401380161074200819b000a00bc051801320fd006e0058445083a006c20a80d108f6007c01080250dea00a4005844501a211ec20e893e8053006c222800b082a1074068847b003e00840128301069a08b45b087371dba00a47ff829480531bd45364025860208b446a8a5d16c21cdc76e8fff03750086222800b01a211ec1a6801f083a105400d822d1c5223c414a814f143a0a5c4b7401f869a066c428801b088a066c00580d108f6056200eca29010a125200dc00b1b82006c57c80d108c5006e075800a8033047c005400d828e032c0924003804a006c001800518e6013c642800b083a10540cd834d001a00b4633400d845a066c0068a5901ca21a2006c10f0229000e005801b000600240278c848007006c006800b0752107400184410032319a001c00b0752000c00f835b088631ec648841d082a08b405f9017025a316c6338283037a00743ad401f8016105462b822d069a07a40969051087200ac475401d8aaa3c2c79f86b3050d006e0348113045a007400d802100160d3400f80010b3600a4167401f801600e41a6841d09160aec09280bb006218e46f6801f0aae0ffa018c34d20a210e406c401f869a036200ec069042d006e01080690036085c089801d009e374200ec00b083a1054116819b0f7204b47be8283009e01140058bb91b26397c00e806b0e321c5c785861f0dc638e403087eb0006007c2aa80e9050d0086005810700d200c402f841d12a204ec0cd8007049e0d3420a801b008a085c72f801f0246005c013800115b9007e010800b0006007c2aa8f94804f0d340134031820e01a401890150042007401a825f0882025a01ac00b083a066c3828da08063002c00d804500d61c5c7c88037027a00d40188ec31c9e0a8c01cc34d059900c6005801b008a01ac38b8035026a3e4401b87191e7e10740cd834d007200c400340399b1631e46db403788ba15c413940359f22187c2ba81108063093c138826d0006069c2aa85531d2d006e0058005193a006c05f8d67007e00c46d380351bc604ec09e8e691d4e107445e824f04e209b47578003202a09f400f40358062369c002801b00160ac480b4031803602fc6b3822d000a32740058143028204d400e8ea71cd2378c20a9051025a0a847588e4b0ae61dec7d6837c803708b40028c9d0016340400d8025082a013c73482170062369c09a8de3088641440968e4b1d620a0c0214031800a085c7418025009e39a4005841d082a3274680801b033608b45f984411f92000c6f185551a6e0104093402d800e05c41388465010e2b72012c0050225006649e80e5033620aa007c005018900360068216801700c4079834d000a002c027816b059a0b3c102800f08f62b9a007c031000a002c1a680f3009e05ac16682050032169c32285570b4a15f4015800e8017002c01880190b4e15ec0bc838d1ead002e0188409069a066c00c85a701e6002c0128ee70af611cc7ab8fe30aae156c5768ae7089a08140708119059a058a012c031000a0d3400c85a701e6013c0b582cd059e081401285770051009601880f3069a0014027816b059a081406280190b4e192c2ab85a50afa0094015c01715cd006601880f3069a00142568217009e09ac1668205003219342c08029819a2b9a00cc031069a0014079804f04d60b341028082801f192c2ab800f0bc6174c6278ae6801f0014027816b0c9616f40268557006202ec20480191b7e003c35b85d109ae11c46278469011a0b34031812f04b60c7c821838a804b02fc00cc0190062118400287ab158e1ae405d840901fe11a426b82170676051200cc2270032036485a40198c9600a45734005800a0024012834d001a00641b4801715da002c2d2853d0aee15f4060816d0053178c113812f04b6084447c401980e2003401280090032155c3228d4508c10066012819b001a0d34004804f0c9615dc227909301ce00d412d83e3040a01441668fe30b4a2e0473d80b71cee2f5c033400d804a193c00480190aba00a40a583e3087e002400280190052013c02b8f6d004a193432785bd009a) (ReplayFast.packedGroup 4 0xfec36e81b680230d340cd80e5134a01d40cf400f801a0d345168009069a002c008802f07c613641b48a31001e039c1868b610e82200c39e87750252055c2e18b850906144c2128748802300241a68a1114520f1c37381d312d5003e1a686e71441003600686f50016003c20a845102520d340088355040a0cbc1c98b650e6e3b7457040138012039a007c00f00230034377834d11e2005c11a8992801f0034094834d0336104400380d3005a0e3a003c411001208b40058369002e0d5420e8365001e04b4003847b02ea16c41f44007800a0d340cd80070592190c4a8400f800a005c208800903361e2c00a821700fe0354007400d82520c9c0048a5309d6004400689e52066299a008c129069a0044102808114090046005802f06d2046a006c04f00220c04094834d001a29ac08784950952297a006c34d045a1044069802506aa0c6424584590019004636a812900120d3400588f106d2005c0178181014202d2004c011069a08b445b8019004200441a680091462008c009801d0daa1b9c07883af1435004e004801b00161074002801300660aa404e8673003d00760118019004200441a6800914620c34116804f004e007400c8009004200441a6819b01ee2892013c011069a2872011c011069a002c0008a330016000400c80210022)) (q (ReplayFast.packedGroup 3 0x66c005841506aa0562002c24b00070d340068a2d001200341a68a15001a003c00280090252043c228834d033618041db840300060d847128183014e004405289ab03b2089c11285fd0642027a008c40300060d8409483310bfe027a002c00d069a003c2288011000e28c427681290a22035c00983c7000a25a4247810480230d340068a2c801f0034094834d0016003c00a80111446144c20a83551462006450d8bbb040a27c200cc0d7001d0056007800d00120d340058a11082a0d540734011801e00341a683c712de0016201800306c20edc09486010a2610441a680171462034c002801116721cdc39e879d0eea) (q (ReplayFast.packedGroup 2 0x242758633206609fa004c0091265003600387370012293c319898a800f07540038128800b0f8c000c19b1056002c0018001069a2b9c09481d50016005c16080050e6e001e76e8fff128100160ea800916ca260c3198a4a8007000c0cd834d10a2000c0cd8005060a0014001819b001a001c0ac400d8006) (ReplayFast.packedGroup 1 0x33620ac0028001001603ac0014001800e1cdc0008423025207541938017001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31853 : (runProg 6 (evenMask 217) (s31853,get4 s31853 0) p31853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h24 h60 h64 h72 h76 h80 h84 h88 h98 h103 h104 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4301 u20 20) u60 60) u84 84) u124 124)
  have u81 := (R (R (R (R Z4302 u20 20) u60 60) u84 84) u124 124)
  have u33 := (R (R (R (R Z4303 u20 20) u60 60) u84 84) u124 124)
  have u97 := (R (R (R (R Z4304 u20 20) u60 60) u84 84) u124 124)
  have u12 := (R (R (R (R (R Z4949 u20 20) u60 60) u76 76) u84 84) u124 124)
  have u39 := (R (R (R (R (R Z5394 u20 20) u60 60) u84 84) u103 103) u124 124)
  have good : Claims4 f s31853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1145 u88 88),Z5696,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2032 39),Z6588,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2797 39),(R Z7493 u104 104),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z247,(R (R Z5201 u20 20) u84 84),Z247,Z247⟩,⟨Z1359,Z5954,Z1359,Z1359⟩,⟨Z2237,(R Z6829 u98 98),Z2237,Z2237⟩,⟨(R Z2995 u124 124),Z7725,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z5343 u20 20) u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1503 29),(R Z6132 u98 98),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),(R Z7001 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3317⟩,⟨⟨(R Z745 u16 16),Z5490,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1822,Z6378,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z7181,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5078 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1194,Z5737,Z1194,Z1194⟩,⟨(R Z2133 u97 97),(R Z6624 u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2839 u103 103),Z7537,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z290,Z5247,Z290,Z290⟩,⟨Z1394,(R Z6000 u104 104),Z1394,Z1394⟩,⟨Z2270,Z6850,Z2270,Z2270⟩,⟨Z3044,(R Z7755 u98 98),Z3044,Z3044⟩⟩,⟨⟨Z555,(R (R Z5375 u20 20) u84 84),Z555,Z555⟩,⟨Z1553,Z6170,Z1553,Z1553⟩,⟨Z2435,Z7042,Z2435,Z2435⟩,Z3372⟩,⟨⟨Z883,(R (R Z5529 u60 60) u124 124),Z883,Z883⟩,⟨Z1838,Z6430,Z1838,Z1838⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7249 u98 98) u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5121,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z6678,Z2178,Z2178⟩,⟨(R u24 Z2859 24),(R Z7590 u98 98),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5281,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u12 Z1419 12),Z6036,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2316 109),Z6888,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3169 64),(R Z7799 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R (R Z5405 u20 20) u60 60) u84 84) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1594 93),Z6218,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7089,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3458⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5584 u60 60) u124 124),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1924,Z6512,Z1924,Z1924⟩,⟨Z2742,(R Z7312 u104 104),Z2742,Z2742⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5175 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1337,(R (R Z5850 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2212,Z6753,Z2212,Z2212⟩,⟨Z2942,(R Z7690 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z5313 u20 20) u84 84),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1486 93),Z6078,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6950,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z688,Z5442,Z688,Z688⟩,⟨Z1765,Z6278,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R Z7133 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3506⟩,⟨⟨(R u93 Z1083 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z6552 u98 98),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2773,(R Z7357 u98 98),Z2773,Z2773⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3889,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z1149 24),(R (R Z5705 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u39 Z2038 39),Z6596,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2815,Z7516,Z2815,Z2815⟩⟩,⟨⟨(R Z268 u8 8),Z5209,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1370,Z5962,Z1370,Z1370⟩,⟨Z2241,Z6833,Z2241,Z2241⟩,⟨Z3011,(R Z7736 u98 98),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5353 u20 20) u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1507 29),(R Z6140 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z7005,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3325⟩,⟨⟨(R u80 Z755 80),Z5495,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1826,Z6394,Z1826,Z1826⟩,⟨(R u113 Z2617 113),(R Z7217 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5084 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1198 u88 88),Z5742,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,Z6638,Z2150,Z2150⟩,⟨(R u24 Z2844 24),(R Z7542 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u39 Z315 39),Z5254,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1401,Z6008,Z1401,Z1401⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6856 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),(R Z7770 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R (R Z5379 u20 20) u60 60) u84 84) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1564 29),Z6190,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2474 80),Z7050,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3382⟩,⟨⟨(R Z908 u17 17),(R (R Z5539 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1864,Z6438,Z1864,Z1864⟩,⟨(R (R Z2680 u84 84) u124 124),Z7258,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5135 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),Z5798,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,Z6683,Z2185,Z2185⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7594 u98 98),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z5296,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6050,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2320 109),(R Z6893 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3202,(R Z7805 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5413 u20 20) u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u64 (R u24 Z1621 24) 64),(R Z6254 u98 98),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R u49 Z2525 49),Z7093,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3464⟩,⟨⟨Z980,Z5601,Z980,Z980⟩,⟨Z1936,Z6518,Z1936,Z1936⟩,⟨Z2754,Z7325,Z2754,Z2754⟩,Z3760⟩⟩,⟨⟨⟨Z141,(R (R Z5180 u60 60) u124 124),Z141,Z141⟩,⟨Z1344,Z5858,Z1344,Z1344⟩,⟨Z2218,Z6757,Z2218,Z2218⟩,⟨Z2965,(R Z7697 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5323 u20 20) u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1490 93),Z6086,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z6963 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z694 u16 16),Z5457,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1800,Z6350,Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z7138,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3550⟩,⟨⟨(R u24 Z1107 24),(R (R Z5651 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u39 Z1978 39),(R Z6560 u98 98),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2777,(R Z7370 u104 104),Z2777,Z2777⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5061,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1158 24),Z5719,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2083,(R Z6608 u104 104),Z2083,Z2083⟩,⟨Z2822,(R Z7524 u98 98),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z276 72),Z5220,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1381,Z5978,Z1381,Z1381⟩,⟨(R u12 Z2249 12),(R (R Z6840 u98 98) u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3020 u60 60),(R (R Z7742 u98 98) u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R (R Z5360 u20 20) u60 60) u84 84) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1528 93),Z6148,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R Z7013 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3333⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5506 u60 60) u124 124),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1830,Z6414,Z1830,Z1830⟩,⟨(R (R Z2650 u20 20) u60 60),Z7239,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5102,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1205 24),(R (R Z5750 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2156,Z6656,Z2156,Z2156⟩,⟨(R u64 (R u24 Z2849 24) 64),Z7553,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u72 Z328 72),Z5261,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1408,Z6016,Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R Z6860 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7774 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5386 u20 20) u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1569 29),Z6198,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2495 49),(R Z7060 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3432⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5568,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1869 u104 104),(R Z6494 u98 98),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2708 113),(R Z7266 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5145 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1321,Z5809,Z1321,Z1321⟩,⟨Z2189,Z6694,Z2189,Z2189⟩,⟨Z2893,(R Z7606 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),Z5302,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R Z6062 u98 98),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6897,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3208 u128 128),Z7825,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5417 u20 20) u84 84),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1723,(R Z6264 u104 104),Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R Z7118 u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5608,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1943,(R Z6536 u98 98),Z1943,Z1943⟩,⟨Z2762,(R Z7345 u104 104),Z2762,Z2762⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5190 u60 60) u124 124),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1349,Z5862,Z1349,Z1349⟩,⟨Z2222,Z6770,Z2222,Z2222⟩,⟨Z2979,Z7703,Z2979,Z2979⟩⟩,⟨⟨Z495,(R (R Z5330 u20 20) u84 84),Z495,Z495⟩,⟨(R u93 Z1494 93),Z6102,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R Z6984 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u80 Z709 80),Z5462,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6366,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),(R Z7148 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3574⟩,⟨⟨Z1127,Z5659,Z1127,Z1127⟩,⟨(R u39 Z1986 39),(R Z6572 u104 104),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2781,(R Z7375 u104 104),Z2781,Z2781⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨Z35,Z5071,Z35,Z35⟩,⟨Z1187,Z5724,Z1187,Z1187⟩,⟨(R u109 Z2116 109),(R Z6616 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,Z7533,Z2835,Z2835⟩⟩,⟨⟨(R u72 Z286 72),Z5233,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1388,(R Z5992 u98 98),Z1388,Z1388⟩,⟨(R u12 Z2257 12),(R Z6845 u98 98),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3038,(R (R Z7746 u98 98) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z538,(R (R (R (R Z5370 u20 20) u60 60) u84 84) u124 124),Z538,Z538⟩,⟨(R u93 Z1533 93),Z6156,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),Z7022,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3352⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5518 u60 60) u124 124),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1834,Z6422,Z1834,Z1834⟩,⟨(R (R Z2654 u20 20) u60 60),Z7243,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5112 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5760,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2165,Z6666,Z2165,Z2165⟩,⟨(R u64 (R u24 Z2855 24) 64),(R Z7580 u104 104),(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R u72 Z334 72),Z5266,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1412,Z6024,Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z6876,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7782,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5397 u20 20) u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1590 93),Z6210,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z7085 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩,⟨⟨(R Z934 u81 81),(R (R Z5574 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u109 Z1905 109),(R Z6502 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z7275,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5158,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1328,(R (R Z5840 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2204,(R Z6738 u98 98),Z2204,Z2204⟩,⟨(R u113 Z2927 113),Z7612,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z5309,Z455,Z455⟩,⟨(R u29 Z1476 29),(R Z6070 u104 104),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z6923,Z2329,Z2329⟩,Z3237⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5428 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1734 u33 33),Z6270,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2550 113),(R (R Z7129 u98 98) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩,⟨⟨(R u93 Z1070 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1949,(R Z6544 u98 98),Z1949,Z1949⟩,⟨Z2769,(R Z7353 u98 98),Z2769,Z2769⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5194 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1355,(R (R Z5869 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2230,(R Z6798 u104 104),Z2230,Z2230⟩,⟨Z2991,(R Z7708 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z505,(R (R (R (R Z5337 u20 20) u60 60) u84 84) u124 124),Z505,Z505⟩,⟨(R u93 Z1498 93),Z6118,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),(R Z6992 u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3284 64)⟩,⟨⟨Z715,Z5477,Z715,Z715⟩,⟨Z1818,(R Z6370 u104 104),Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7154,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3594⟩,⟨⟨Z1140,(R (R Z5690 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u39 Z1998 39),Z6580,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2785,Z7381,Z2785,Z2785⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1146,Z5697,Z1146,Z1146⟩,⟨(R u39 Z2033 39),Z6590,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u39 Z2801 39),Z7495,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z255,(R (R Z5202 u20 20) u84 84),Z255,Z255⟩,⟨Z1360,Z5956,Z1360,Z1360⟩,⟨Z2238,Z6830,Z2238,Z2238⟩,⟨(R Z2996 u124 124),(R (R Z7733 u98 98) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z510,(R (R Z5345 u20 20) u84 84),Z510,Z510⟩,⟨(R u29 Z1504 29),Z6134,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2381,Z7002,Z2381,Z2381⟩,Z3318⟩,⟨⟨(R Z746 u16 16),(R (R Z5491 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1823,Z6382,Z1823,Z1823⟩,⟨(R u113 Z2614 113),Z7206,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5079 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1195 u88 88),Z5739,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,Z6632,Z2136,Z2136⟩,⟨Z2840,(R Z7539 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z292,Z5248,Z292,Z292⟩,⟨Z1395,Z6002,Z1395,Z1395⟩,⟨Z2273,Z6851,Z2273,Z2273⟩,⟨Z3045,(R Z7757 u98 98),Z3045,Z3045⟩⟩,⟨⟨Z556,(R (R Z5376 u20 20) u84 84),Z556,Z556⟩,⟨(R u29 Z1554 29),Z6178,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 Z2452 64),(R Z7043 u98 98),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3373⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5531,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1852,Z6432,Z1852,Z1852⟩,⟨(R Z2677 u84 84),(R Z7251 u98 98),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5124 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2181,Z6680,Z2181,Z2181⟩,⟨(R u64 (R u24 Z2860 24) 64),(R Z7591 u98 98),(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5282 u60 60) u124 124),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u12 Z1425 12),Z6038,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2317 109),Z6890,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3170 64),(R Z7801 u104 104),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5406 u20 20) u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1595 93),Z6238,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,Z7090,Z2522,Z2522⟩,Z3460⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5585 u60 60) u124 124),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1925,Z6514,Z1925,Z1925⟩,⟨Z2748,Z7313,Z2748,Z2748⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5176,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,(R (R Z5851 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2213,(R Z6754 u98 98),Z2213,Z2213⟩,⟨Z2946,(R Z7691 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z5317 u20 20) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1487 93),Z6080,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),(R Z6951 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z689,Z5443,Z689,Z689⟩,⟨(R u39 Z1770 39),Z6282,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,(R Z7134 u98 98),Z2575,Z2575⟩,Z3545⟩,⟨⟨(R Z1091 u81 81),Z5642,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1974 u104 104),(R Z6554 u98 98),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2774,(R Z7362 u104 104),Z2774,Z2774⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3892,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1151 24),(R (R Z5706 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2041,(R Z6602 u104 104),Z2041,Z2041⟩,⟨Z2817,Z7517,Z2817,Z2817⟩⟩,⟨⟨(R Z269 u8 8),Z5215,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1374,Z5966,Z1374,Z1374⟩,⟨Z2242,Z6834,Z2242,Z2242⟩,⟨Z3012,(R Z7738 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z5354 u20 20) u84 84),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1508 29),Z6142,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),(R Z7009 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3326⟩,⟨⟨(R u80 Z757 80),(R (R Z5496 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1827,Z6408,Z1827,Z1827⟩,⟨Z2626,(R Z7219 u104 104),Z2626,Z2626⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5085 u20 20) u60 60) u84 84) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1199 u88 88),(R (R Z5744 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,Z6640,Z2151,Z2151⟩,⟨Z2846,(R Z7543 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z5255 u60 60) u124 124),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1404,Z6010,Z1404,Z1404⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6857 u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),(R Z7771 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5380 u20 20) u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1565 29),Z6192,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7054,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3384⟩,⟨⟨Z926,Z5541,Z926,Z926⟩,⟨(R (R Z1865 u98 98) u104 104),Z6440,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2681,Z7259,Z2681,Z2681⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5141,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2186 u98 98),Z6684,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z7597 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z5297,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6052,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2321 109),Z6894,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3205 u128 128),(R Z7806 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5414 u20 20) u84 84),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u64 (R u24 Z1624 24) 64),(R Z6256 u98 98),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u49 Z2526 49),(R Z7097 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3465⟩,⟨⟨Z981,Z5602,Z981,Z981⟩,⟨Z1937,Z6520,Z1937,Z1937⟩,⟨Z2756,Z7326,Z2756,Z2756⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5181,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1345,Z5859,Z1345,Z1345⟩,⟨Z2219,Z6759,Z2219,Z2219⟩,⟨(R Z2968 u60 60),Z7698,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z478,(R (R (R (R Z5324 u20 20) u60 60) u84 84) u124 124),Z478,Z478⟩,⟨(R u93 Z1491 93),Z6088,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6966,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z695 u16 16),Z5458,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1801,Z6358,Z1801,Z1801⟩,⟨(R u49 Z2579 49),(R Z7145 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3564⟩,⟨⟨(R u24 Z1108 24),Z5652,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u39 Z1981 39),(R Z6562 u98 98),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2778,(R Z7371 u104 104),Z2778,Z2778⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5062,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,Z5721,Z1160,Z1160⟩,⟨(R u45 Z2084 45),(R Z6610 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,(R Z7525 u98 98),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z277 72),Z5223,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1383,Z5980,Z1383,Z1383⟩,⟨(R u12 Z2251 12),(R Z6841 u98 98),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3021 u60 60),(R (R Z7743 u98 98) u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z524,(R (R Z5361 u20 20) u84 84),Z524,Z524⟩,⟨(R u93 Z1530 93),Z6150,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7014 u104 104),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3335⟩,⟨⟨(R u80 Z807 80),(R (R Z5507 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1831,Z6416,Z1831,Z1831⟩,⟨(R Z2651 u20 20),(R Z7240 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5103,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1210 24),(R (R Z5751 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2157,Z6658,Z2157,Z2157⟩,⟨(R u24 Z2850 24),Z7554,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u72 Z329 72),Z5262,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1409,Z6018,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R Z6861 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7776,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z564,(R (R (R (R Z5387 u20 20) u60 60) u84 84) u124 124),Z564,Z564⟩,⟨(R u93 Z1580 93),(R Z6202 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7061,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3433⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5569 u60 60) u124 124),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6496 u98 98),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u113 Z2713 113),(R Z7267 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5146,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,(R (R Z5811 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2197,Z6696,Z2197,Z2197⟩,⟨(R u49 Z2895 49),(R Z7607 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5304 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1469 29),(R Z6064 u98 98),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R Z6907 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3209,Z7835,Z3209,Z3209⟩⟩,⟨⟨Z618,Z5418,Z618,Z618⟩,⟨Z1729,Z6265,Z1729,Z1729⟩,⟨(R u49 Z2531 49),(R Z7120 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3491⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5618,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1945,(R (R Z6538 u98 98) u104 104),Z1945,Z1945⟩,⟨Z2763,Z7346,Z2763,Z2763⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5191 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1350,(R (R Z5863 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2223,(R Z6771 u104 104),Z2223,Z2223⟩,⟨Z2982,(R Z7705 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z502,(R (R Z5331 u20 20) u84 84),Z502,Z502⟩,⟨(R u93 Z1495 93),Z6106,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z6986,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u80 Z710 80),Z5463,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6367,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2590 49),(R Z7149 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3575⟩,⟨⟨Z1128,(R (R Z5660 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u39 Z1987 39),Z6574,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2782,Z7378,Z2782,Z2782⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5074 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1190,Z5734,Z1190,Z1190⟩,⟨(R u109 Z2121 109),(R Z6618 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),Z7534,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z287 72),Z5236,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1390,Z5994,Z1390,Z1390⟩,⟨(R u12 Z2260 12),(R Z6846 u98 98),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3041,(R Z7748 u98 98),Z3041,Z3041⟩⟩,⟨⟨Z550,(R (R Z5371 u20 20) u84 84),Z550,Z550⟩,⟨(R u93 Z1534 93),Z6160,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),Z7023,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3353⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5521,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1835,Z6424,Z1835,Z1835⟩,⟨Z2660,Z7244,Z2660,Z2660⟩,Z3679⟩⟩,⟨⟨⟨(R Z87 u98 98),Z5114,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R Z5771 u60 60) u124 124),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2166,Z6668,Z2166,Z2166⟩,⟨(R u24 Z2856 24),Z7581,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z352 u103 103),Z5267,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1413,Z6030,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6884,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7789,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5399 u20 20) u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1591 93),Z6212,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z7086,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3454⟩,⟨⟨Z936,Z5576,Z936,Z936⟩,⟨(R u109 Z1906 109),(R Z6504 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z7285,Z2731,Z2731⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5162 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,Z5841,Z1330,Z1330⟩,⟨Z2207,(R Z6740 u104 104),Z2207,Z2207⟩,⟨(R u113 Z2928 113),Z7625,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R (R Z5310 u60 60) u124 124),Z459,Z459⟩,⟨(R u29 Z1483 29),(R Z6072 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),(R Z6924 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3255⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5432,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1735 u33 33),Z6272,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2552 113),(R Z7130 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3500⟩,⟨⟨(R u93 Z1076 93),Z5636,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,(R Z6546 u98 98),Z1960,Z1960⟩,⟨Z2770,(R (R Z7354 u98 98) u104 104),Z2770,Z2770⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5197 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1356,(R (R Z5870 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2233,(R Z6810 u104 104),Z2233,Z2233⟩,⟨Z2992,(R Z7709 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5338 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1499 93),Z6120,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),(R (R Z6993 u98 98) u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 (R Z3286 u60 60) 64)⟩,⟨⟨Z722,(R (R Z5478 u60 60) u124 124),Z722,Z722⟩,⟨Z1819,(R Z6371 u104 104),Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z7165,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3595⟩,⟨⟨(R Z1142 u88 88),Z5691,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1999 39),Z6582,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2786,Z7390,Z2786,Z2786⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1147 u88 88),(R (R Z5702 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2035 39),Z6592,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2803 39),Z7497,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z256,(R (R Z5204 u20 20) u84 84),Z256,Z256⟩,⟨Z1368,Z5958,Z1368,Z1368⟩,⟨Z2239,(R Z6831 u104 104),Z2239,Z2239⟩,⟨(R Z2998 u124 124),(R Z7734 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z5348 u20 20) u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1505 29),Z6136,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z7003,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3319⟩,⟨⟨(R Z747 u16 16),Z5492,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1824,Z6386,Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R Z7207 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5081 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),(R (R Z5740 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2144,Z6634,Z2144,Z2144⟩,⟨Z2841,(R Z7540 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z298,Z5249,Z298,Z298⟩,⟨Z1396,Z6004,Z1396,Z1396⟩,⟨Z2279,Z6853,Z2279,Z2279⟩,⟨(R Z3046 u124 124),(R Z7761 u98 98),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z557,(R (R Z5377 u20 20) u84 84),Z557,Z557⟩,⟨(R u29 Z1555 29),Z6182,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2457 u16 16),(R Z7045 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3375⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5535,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1853,Z6434,Z1853,Z1853⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7252 u98 98),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5125,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2183 u98 98),Z6681,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2867,(R Z7592 u98 98),Z2867,Z2867⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5294,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6040,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),(R Z6891 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3171 64),(R Z7803 u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u12 Z581 12),(R (R (R (R Z5409 u20 20) u60 60) u84 84) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1606,Z6242,Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z7091,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3462⟩,⟨⟨(R Z962 u17 17),(R (R Z5595 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1928,Z6515,Z1928,Z1928⟩,⟨Z2749,Z7321,Z2749,Z2749⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5177,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1342,(R (R Z5854 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2214,Z6755,Z2214,Z2214⟩,⟨Z2952,(R Z7692 u98 98),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5318 u20 20) u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1488 93),Z6082,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6960,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3263⟩,⟨⟨(R Z692 u16 16),(R (R Z5451 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1789 u33 33),Z6286,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2576 49),(R Z7135 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3546⟩,⟨⟨Z1095,(R (R Z5647 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1975 u98 98),(R Z6556 u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2775,Z7363,Z2775,Z2775⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5057 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1154 24),Z5707,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2044,(R Z6604 u104 104),Z2044,Z2044⟩,⟨Z2818,(R Z7522 u98 98),Z2818,Z2818⟩⟩,⟨⟨(R Z270 u8 8),Z5216,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1377,Z5968,Z1377,Z1377⟩,⟨Z2243,Z6835,Z2243,Z2243⟩,⟨Z3015,(R Z7739 u98 98),Z3015,Z3015⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5357 u20 20) u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1510 29),Z6144,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7010 u104 104),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3327⟩,⟨⟨Z767,Z5497,Z767,Z767⟩,⟨Z1828,(R Z6410 u98 98),Z1828,Z1828⟩,⟨Z2628,Z7221,Z2628,Z2628⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5086 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,(R (R Z5747 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2152,Z6644,Z2152,Z2152⟩,⟨(R u24 Z2847 24),(R Z7544 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u39 Z320 39),Z5256,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1406,Z6012,Z1406,Z1406⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6858 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),(R Z7772 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5381 u20 20) u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1566 29),(R Z6194 u98 98),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z7057,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3385⟩,⟨⟨Z927,Z5555,Z927,Z927⟩,⟨(R (R Z1866 u98 98) u104 104),Z6442,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u49 Z2682 49),Z7262,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5142,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1304 u81 81),Z5800,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2187 u98 98),Z6690,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7598,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),Z5299,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6058,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z6895,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3206 u128 128),(R Z7810 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R (R (R Z5415 u20 20) u60 60) u84 84) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u80 Z1644 80),Z6258,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2528 49),(R Z7099 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3467⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5604,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1940,Z6524,Z1940,Z1940⟩,⟨Z2757,(R Z7343 u98 98),Z2757,Z2757⟩,Z3763⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5182,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1347,(R (R Z5860 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2220,Z6768,Z2220,Z2220⟩,⟨(R Z2970 u60 60),Z7699,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z491,(R (R Z5325 u20 20) u84 84),Z491,Z491⟩,⟨(R u93 Z1492 93),Z6092,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z6967,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3272 64)⟩,⟨⟨Z696,Z5460,Z696,Z696⟩,⟨Z1811,(R Z6362 u98 98),Z1811,Z1811⟩,⟨(R u49 Z2587 49),(R Z7146 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3566⟩,⟨⟨(R u24 Z1111 24),Z5654,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u39 Z1983 39),(R Z6564 u98 98),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2779,(R Z7372 u104 104),Z2779,Z2779⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5069,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1165,(R (R Z5722 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u109 Z2110 109),(R Z6612 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,(R Z7531 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z284 72),Z5229,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1384,Z5986,Z1384,Z1384⟩,⟨Z2253,(R Z6842 u98 98),Z2253,Z2253⟩,⟨(R Z3023 u60 60),(R (R Z7744 u98 98) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z528,(R (R Z5364 u20 20) u84 84),Z528,Z528⟩,⟨(R u93 Z1531 93),Z6152,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z7016,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3337⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5510,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1832,(R Z6418 u104 104),Z1832,Z1832⟩,⟨(R (R Z2652 u20 20) u60 60),Z7241,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5104,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1216 24),Z5754,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2158,Z6660,Z2158,Z2158⟩,⟨Z2852,Z7559,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z331 72),Z5264,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1410,Z6020,Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z6863,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7777,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5388 u20 20) u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1581 93),(R Z6204 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z7082,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3434⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5571,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1871,Z6498,Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z7269 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5147,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,(R (R Z5814 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2198,Z6704,Z2198,Z2198⟩,⟨(R u49 Z2901 49),(R Z7608 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5307 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1472 29),Z6066,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),(R Z6909 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,Z7844,Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5422,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1730,Z6266,Z1730,Z1730⟩,⟨(R u49 Z2532 49),Z7122,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩,⟨⟨(R Z988 u81 81),(R (R Z5622 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1946,(R (R Z6540 u98 98) u104 104),Z1946,Z1946⟩,⟨Z2764,Z7348,Z2764,Z2764⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5192,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,(R (R Z5866 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2224,Z6772,Z2224,Z2224⟩,⟨Z2989,(R Z7706 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z503,(R (R Z5334 u20 20) u84 84),Z503,Z503⟩,⟨(R u93 Z1496 93),Z6114,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6987,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u80 Z711 80),Z5464,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1815 u97 97),Z6368,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2591 49),(R Z7150 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3585⟩,⟨⟨Z1131,Z5674,Z1131,Z1131⟩,⟨(R u39 Z1990 39),Z6576,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2783,Z7379,Z2783,Z2783⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5075 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1192,(R (R Z5735 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u109 Z2122 109),(R Z6620 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2837 u103 103),Z7535,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z288 72),Z5243,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1391,Z5996,Z1391,Z1391⟩,⟨(R Z2263 u60 60),(R Z6848 u104 104),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3042,(R Z7749 u98 98),Z3042,Z3042⟩⟩,⟨⟨Z551,(R (R Z5372 u20 20) u84 84),Z551,Z551⟩,⟨(R u93 Z1535 93),Z6162,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z7029,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3357⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5525,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1836,Z6426,Z1836,Z1836⟩,⟨Z2666,Z7245,Z2666,Z2666⟩,Z3680⟩⟩,⟨⟨⟨Z88,Z5116,Z88,Z88⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R (R Z5776 u60 60) u124 124),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨Z2174,Z6674,Z2174,Z2174⟩,⟨(R u64 Z2857 64),(R Z7588 u98 98),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5274 u60 60) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1414,Z6032,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6885,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7797 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R (R Z5400 u20 20) u60 60) u84 84) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1592 93),Z6214,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),(R Z7087 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3455⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5581 u60 60) u124 124),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u109 Z1917 109),Z6506,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,Z7309,Z2734,Z2734⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5163,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1335,(R (R Z5847 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2209,Z6743,Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R Z7688 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z5311 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1484 93),Z6074,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6925,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5439,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1736 u33 33),Z6274,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2553 113),(R Z7131 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3501⟩,⟨⟨(R u93 Z1077 93),Z5637,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6548 u98 98),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2771,(R Z7355 u98 98),Z2771,Z2771⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5198 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1357,(R (R Z5872 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2235,Z6811,Z2235,Z2235⟩,⟨(R Z2993 u124 124),(R Z7710 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5339 u20 20) u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1501 29),Z6128,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),(R Z6994 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 (R Z3289 u60 60) 64)⟩,⟨⟨Z724,Z5479,Z724,Z724⟩,⟨Z1820,(R Z6372 u104 104),Z1820,Z1820⟩,⟨(R u113 Z2605 113),Z7177,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3613⟩,⟨⟨(R Z1143 u88 88),Z5694,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z2001 39),Z6584,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2787,(R Z7491 u98 98),Z2787,Z2787⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1148,Z5703,Z1148,Z1148⟩,⟨(R u39 Z2036 39),Z6594,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u39 Z2807 39),(R Z7514 u104 104),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z267,(R (R (R (R Z5205 u20 20) u60 60) u84 84) u124 124),Z267,Z267⟩,⟨Z1369,Z5960,Z1369,Z1369⟩,⟨Z2240,Z6832,Z2240,Z2240⟩,⟨Z2999,(R Z7735 u98 98),Z2999,Z2999⟩⟩,⟨⟨Z512,(R (R (R (R Z5349 u20 20) u60 60) u84 84) u124 124),Z512,Z512⟩,⟨(R u29 Z1506 29),(R Z6138 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7004,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3320⟩,⟨⟨(R Z748 u16 16),Z5493,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1825,Z6390,Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z7216,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5083 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1197 u88 88),Z5741,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2145,Z6636,Z2145,Z2145⟩,⟨Z2843,(R Z7541 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z300,Z5251,Z300,Z300⟩,⟨Z1400,Z6006,Z1400,Z1400⟩,⟨(R Z2290 u76 76),Z6854,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3047 u124 124),(R Z7769 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z558,(R (R Z5378 u20 20) u84 84),Z558,Z558⟩,⟨(R u29 Z1556 29),Z6184,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2468 80),Z7047,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3380⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5538,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1854,Z6436,Z1854,Z1854⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7257 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5126,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),Z5796,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2184 u98 98),Z6682,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7593 u98 98),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z406,(R (R Z5295 u60 60) u124 124),Z406,Z406⟩,⟨Z1440,Z6046,Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6892,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,(R Z7804 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u12 Z585 12),(R (R (R (R Z5412 u20 20) u60 60) u84 84) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u64 (R u24 Z1615 24) 64),Z6251,(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨(R u49 Z2524 49),Z7092,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩,⟨⟨Z979,Z5598,Z979,Z979⟩,⟨Z1931,Z6516,Z1931,Z1931⟩,⟨Z2750,(R Z7324 u104 104),Z2750,Z2750⟩,Z3759⟩⟩,⟨⟨⟨Z139,Z5179,Z139,Z139⟩,⟨Z1343,(R (R Z5857 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2217,(R Z6756 u104 104),Z2217,Z2217⟩,⟨Z2953,(R Z7695 u98 98),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z5320 u20 20) u84 84),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1489 93),Z6084,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R Z6961 u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z693 u16 16),Z5452,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1799,Z6288,Z1799,Z1799⟩,⟨(R u49 Z2577 49),(R Z7137 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3547⟩,⟨⟨(R u24 Z1096 24),(R (R Z5650 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z6558 u98 98),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2776,Z7364,Z2776,Z2776⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5059,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1155 24),(R (R Z5714 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2056 u8 8),(R Z6606 u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2820,(R (R Z7523 u98 98) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z5219 u60 60) u124 124),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1380,Z5974,Z1380,Z1380⟩,⟨(R u12 Z2246 12),(R Z6839 u98 98),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3018,(R (R Z7741 u98 98) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5358 u20 20) u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1527 93),Z6146,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R Z7011 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3328⟩,⟨⟨Z776,(R (R Z5503 u60 60) u124 124),Z776,Z776⟩,⟨Z1829,(R Z6412 u98 98),Z1829,Z1829⟩,⟨(R Z2649 u60 60),(R Z7238 u98 98),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5099 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1203 24),Z5749,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2154,Z6654,Z2154,Z2154⟩,⟨(R u64 Z2848 64),Z7546,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z321 u8 8),Z5259,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1407,Z6014,Z1407,Z1407⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6859 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7773 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5383 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1567 29),(R Z6196 u98 98),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),(R Z7058 u98 98),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3425⟩,⟨⟨Z928,(R (R Z5556 u60 60) u124 124),Z928,Z928⟩,⟨(R (R Z1867 u98 98) u104 104),Z6444,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u49 Z2687 49),(R Z7265 u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5144,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,(R (R Z5804 u60 60) u124 124),Z1307,Z1307⟩,⟨(R Z2188 u98 98),Z6692,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z7605 u104 104),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5300 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6060,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2323 109),Z6896,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3207 u128 128),(R Z7813 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R (R (R Z5416 u20 20) u60 60) u84 84) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6262 u104 104),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2529 49),Z7103,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3488⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5605 u60 60) u124 124),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1942,(R Z6534 u98 98),Z1942,Z1942⟩,⟨Z2760,Z7344,Z2760,Z2760⟩,Z3765⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5187 u60 60) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1348,(R (R Z5861 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2221,(R Z6769 u98 98),Z2221,Z2221⟩,⟨Z2978,Z7701,Z2978,Z2978⟩⟩,⟨⟨Z492,(R (R Z5328 u20 20) u84 84),Z492,Z492⟩,⟨(R u93 Z1493 93),Z6094,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R Z6982 u98 98),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 Z3273 64)⟩,⟨⟨(R u80 Z708 80),(R (R Z5461 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6365,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2588 49),(R Z7147 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3572⟩,⟨⟨Z1114,Z5657,Z1114,Z1114⟩,⟨(R u39 Z1984 39),(R Z6570 u104 104),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2780,(R Z7373 u104 104),Z2780,Z2780⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5070 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1167,Z5723,Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R Z6614 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2834 u103 103),Z7532,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z5232 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1385,(R Z5990 u98 98),Z1385,Z1385⟩,⟨(R u12 Z2255 12),(R Z6843 u98 98),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3037,(R (R Z7745 u98 98) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z531,(R (R Z5369 u20 20) u84 84),Z531,Z531⟩,⟨(R u93 Z1532 93),Z6154,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z7017,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3351⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5517,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1833,(R Z6420 u104 104),Z1833,Z1833⟩,⟨(R (R Z2653 u20 20) u60 60),Z7242,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5111,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z5757,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2159,Z6664,Z2159,Z2159⟩,⟨(R u24 Z2853 24),(R Z7578 u98 98),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5265 u60 60) u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1411,Z6022,Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z6869,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7778,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z5389 u20 20) u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1583 93),Z6206,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),Z7084,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5573,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6500,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),(R Z7270 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5148,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,(R (R Z5815 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2199,(R Z6723 u104 104),Z2199,Z2199⟩,⟨(R u113 Z2921 113),(R Z7610 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z5308,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),Z6068,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R Z6922 u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3216 64),Z7846,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5427,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1733 u33 33),Z6267,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2549 113),(R Z7128 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩,⟨⟨(R u29 Z1044 29),Z5632,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,(R Z6542 u98 98),Z1948,Z1948⟩,⟨Z2768,Z7349,Z2768,Z2768⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5193 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1354,(R (R Z5867 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2225,Z6774,Z2225,Z2225⟩,⟨Z2990,(R Z7707 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z504,(R (R Z5336 u20 20) u84 84),Z504,Z504⟩,⟨(R u93 Z1497 93),Z6116,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6990,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z714,Z5475,Z714,Z714⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6369 u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2602 113),Z7152,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3591⟩,⟨⟨Z1138,(R (R Z5677 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u39 Z1996 39),Z6578,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2784,Z7380,Z2784,Z2784⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5077 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z5736,Z1193,Z1193⟩,⟨(R u109 Z2128 109),(R Z6622 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2838 u103 103),Z7536,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z5244 u60 60) u124 124),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1392,(R Z5998 u104 104),Z1392,Z1392⟩,⟨Z2269,Z6849,Z2269,Z2269⟩,⟨Z3043,(R Z7754 u98 98),Z3043,Z3043⟩⟩,⟨⟨Z554,(R (R Z5373 u20 20) u84 84),Z554,Z554⟩,⟨(R u93 Z1536 93),Z6164,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2424 109),Z7039,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3359⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5526,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1837,Z6428,Z1837,Z1837⟩,⟨(R Z2675 u124 124),(R Z7248 u98 98),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5118,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,(R (R Z5780 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2175,Z6676,Z2175,Z2175⟩,⟨(R u64 (R u24 Z2858 24) 64),(R (R Z7589 u98 98) u104 104),(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5279,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u12 Z1416 12),Z6034,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2315 109),Z6887,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,(R Z7798 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z5401 u20 20) u84 84),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1593 93),Z6216,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z7088,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z5582,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6510,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2736,Z7311,Z2736,Z2736⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5172,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1336,Z5849,Z1336,Z1336⟩,⟨Z2211,Z6748,Z2211,Z2211⟩,⟨(R u113 Z2934 113),(R (R Z7689 u98 98) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z466,Z5312,Z466,Z466⟩,⟨(R u93 Z1485 93),Z6076,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6948,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5440 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1737 u33 33),Z6276,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2555 113),(R Z7132 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩,⟨⟨(R u93 Z1082 93),Z5639,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6550 u98 98),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2772,(R Z7356 u98 98),Z2772,Z2772⟩,Z3800⟩⟩,⟨⟨⟨Z244,(R (R Z5199 u20 20) u84 84),Z244,Z244⟩,⟨Z1358,Z5939,Z1358,Z1358⟩,⟨Z2236,Z6813,Z2236,Z2236⟩,⟨(R Z2994 u124 124),Z7713,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z5342 u20 20) u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1502 29),(R Z6130 u98 98),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R Z6995 u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 (R Z3290 u60 60) 64)⟩,⟨⟨Z741,Z5480,Z741,Z741⟩,⟨Z1821,Z6374,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R Z7180 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3620⟩,⟨⟨(R Z1144 u88 88),(R (R Z5695 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z2031 39),Z6586,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2795 39),Z7492,(R u39 Z2795 39),(R u39 Z2795 39)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31853 ok31853)
